// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Levels, and which one is at most which.</summary>
public sealed partial class Steps
{
    /// <summary>A question: is the left level at most the right one plus this number, under these assumptions?</summary>
    private readonly record struct AtMost(int Left, int Right, int Plus, int Assumptions);

    // The questions that were asked before, with the facts that answer them, or 0. Without them nested maxima take exponential time.
    private Dictionary<AtMost, int> _byCases = [], _direct = [];

    // What is asked about a maximum on the left, by the level and the assumptions. One level can stand in another in many places.
    private Dictionary<(int Level, int Assumptions), int> _positive = [];
    private Dictionary<(int Level, int Assumptions), int> _undecided = [];

    /// <summary>For two levels the facts that say that they are equal, or -1 if they are not.</summary>
    private readonly PairMemory _sameLevels = new();

    private void ForgetLevels()
    {
        _sameLevels.Clear();
        (_direct, _byCases) = (Emptied(_direct), Emptied(_byCases));
        (_positive, _undecided) = (Emptied(_positive), Emptied(_undecided));
    }

    private int Zeroth()
    {
        uint mark = TermTable.Mark(Kinds.Zero, 0, 0, 0);
        int found = Find(mark, 0, Kinds.Zero, 0, 0, 0);
        return found != 0 ? found : Enter(mark, _rules.AddZero());
    }

    public int Successor(int level)
    {
        uint mark = TermTable.Mark(Kinds.Successor, level, 0, 0);
        int found = Find(mark, level, Kinds.Successor, level, 0, 0);
        return found != 0 ? found : Enter(mark, _rules.AddSuccessor(level));
    }

    public int Parameter(int name)
    {
        uint mark = TermTable.Mark(Kinds.Parameter, name, 0, 0);
        int found = Find(mark, 0, Kinds.Parameter, name, 0, 0);
        return found != 0 ? found : Enter(mark, _rules.AddParameter(name));
    }

    /// <summary>A maximum of one of the two kinds.</summary>
    public int Maximum(int kind, int left, int right)
    {
        uint mark = TermTable.Mark(kind, left, right, 0);
        int found = Find(mark, Math.Max(left, right), kind, left, right, 0);
        return found != 0 ? found : Enter(mark, _rules.AddMaximum(kind == Kinds.ImpredicativeMaximum, left, right));
    }

    public int Levels(int first, int rest)
    {
        int count = _rules.Term(rest).Third + 1;
        uint mark = TermTable.Mark(Kinds.Levels, first, rest, count);
        int found = Find(mark, Math.Max(first, rest), Kinds.Levels, first, rest, count);
        return found != 0 ? found : Enter(mark, _rules.AddLevels(first, rest));
    }

    private int Assume(bool isZero, int parameter, int others)
    {
        int kind = isZero ? Kinds.IsZero : Kinds.IsPositive;
        uint mark = TermTable.Mark(kind, parameter, others, 0);
        int found = Find(mark, Math.Max(parameter, others), kind, parameter, others, 0);
        return found != 0 ? found : Enter(mark, _rules.AddAssumption(isZero, parameter, others));
    }

    // ---- equal levels

    private (int AtMost, int AtLeast) SameLevels(int left, int right)
    {
        if (left == right) return (0, 0);
        int known = _sameLevels.Find(left, right, out int other);
        if (known != 0) return (known, other);
        int atMost = IsAtMost(left, right), atLeast = atMost == 0 ? 0 : IsAtMost(right, left);
        (int AtMost, int AtLeast) facts = atLeast == 0 ? (-1, -1) : (atMost, atLeast);
        _sameLevels.Set(left, right, facts.AtMost, facts.AtLeast);
        _sameLevels.Set(right, left, facts.AtLeast, facts.AtMost);
        return facts;
    }

    public bool AreSameLevels(int left, int right) => left == right || SameLevels(left, right).AtMost > 0;

    /// <summary>Whether two lists have the same levels.</summary>
    public bool AreSameLists(int left, int right)
    {
        while (left != right)
        {
            if (left == NoLevels || right == NoLevels) return false;
            Node one = _rules.Term(left), other = _rules.Term(right);
            if (!AreSameLevels(one.First, other.First)) return false;
            (left, right) = (one.Second, other.Second);
        }
        return true;
    }

    /// <summary>The fact for two lists with the same levels.</summary>
    private int EqualLists(int left, int right)
    {
        if (left == right) return 0;
        Node one = _rules.Term(left), other = _rules.Term(right);
        int others = EqualLists(one.Second, other.Second);
        (int atMost, int atLeast) = SameLevels(one.First, other.First);
        return Must(_rules.EqualLevels(left, right, atMost, atLeast, others));
    }

    // ---- at most

    private int IsAtMost(int left, int right)
    {
        int fact = Direct(new(left, right, 0, NoLevels));
        return fact != 0 ? fact : ByCases(new(left, right, 0, NoLevels));
    }

    /// <remarks>
    /// Both kinds of maximum only grow with their parameters. So a parameter on the right that nothing is assumed of may be zero, and only two cases need both answers:
    /// whether the right side of an impredicative maximum on the left is zero, and a parameter that stands on the left itself. Each part of a maximum on the left has its own cases.
    /// </remarks>
    private int ByCases(AtMost asked)
    {
        if (_byCases.TryGetValue(asked, out int known)) return known;
        RuntimeHelpers.EnsureSufficientExecutionStack();
        return _byCases[asked] = TryCases(asked);
    }

    private int TryCases(AtMost asked)
    {
        if (asked.Left == asked.Right && asked.Plus >= 0) return Must(_rules.LevelAtMostItself(asked.Left, asked.Plus, asked.Assumptions));
        Node left = _rules.Term(asked.Left);
        switch (left.Kind)
        {
            case Kinds.Successor:
                int smaller = ByCases(asked with { Left = left.First, Plus = asked.Plus - 1 });
                return smaller == 0 ? 0 : Must(_rules.SuccessorAtMost(smaller, asked.Left, false));
            case Kinds.Maximum:
                return BothByCases(asked, left);
            case Kinds.ImpredicativeMaximum:
                if (IsPositive(left.Second, asked.Assumptions)) return BothByCases(asked, left);
                int parameter = Undecided(left.Second, asked.Assumptions);
                if (parameter != 0) return Split(asked, parameter);
                int vanishes = Direct(asked with { Left = left.Second, Right = Zero, Plus = 0 });
                if (vanishes == 0) return BothByCases(asked, left);
                int zero = Direct(asked with { Left = Zero });
                return zero == 0 ? 0 : Must(_rules.VanishingMaximum(vanishes, zero, asked.Left));
            case Kinds.Parameter:
                int fact = Direct(asked);
                return fact != 0 || Assumed(asked.Left, asked.Assumptions, out _) != 0 ? fact : Split(asked, asked.Left);
            default:
                return Direct(asked);
        }
    }

    private int BothByCases(AtMost asked, Node maximum)
    {
        int first = ByCases(asked with { Left = maximum.First });
        if (first == 0) return 0;
        int second = ByCases(asked with { Left = maximum.Second });
        return second == 0 ? 0 : Must(_rules.MaximumAtMost(first, second, asked.Left));
    }

    /// <summary>The parameter is zero, or it is not.</summary>
    private int Split(AtMost asked, int parameter)
    {
        int ifZero = ByCases(asked with { Assumptions = Assume(true, parameter, asked.Assumptions) });
        if (ifZero == 0) return 0;
        int ifPositive = ByCases(asked with { Assumptions = Assume(false, parameter, asked.Assumptions) });
        return ifPositive == 0 ? 0 : Must(_rules.EitherWay(ifZero, ifPositive));
    }

    private bool IsPositive(int level, int assumptions)
    {
        Node node = _rules.Term(level);
        return node.Kind switch
        {
            Kinds.Successor => true,
            Kinds.Maximum => Either(),
            Kinds.ImpredicativeMaximum => IsPositive(node.Second, assumptions),
            Kinds.Parameter => Assumed(level, assumptions, out _) == Kinds.IsPositive,
            _ => false,
        };

        bool Either()
        {
            if (_positive.TryGetValue((level, assumptions), out int known)) return known != 0;
            RuntimeHelpers.EnsureSufficientExecutionStack();
            bool positive = IsPositive(node.First, assumptions) || IsPositive(node.Second, assumptions);
            _positive[(level, assumptions)] = positive ? 1 : 0;
            return positive;
        }
    }

    /// <summary>A parameter that decides whether this level is zero, or zero if there is none.</summary>
    private int Undecided(int level, int assumptions)
    {
        Node node = _rules.Term(level);
        switch (node.Kind)
        {
            case Kinds.Parameter:
                return Assumed(level, assumptions, out _) == 0 ? level : 0;
            case Kinds.Maximum:
                if (_undecided.TryGetValue((level, assumptions), out int known)) return known;
                RuntimeHelpers.EnsureSufficientExecutionStack();
                int first = Undecided(node.First, assumptions);
                return _undecided[(level, assumptions)] = first != 0 ? first : Undecided(node.Second, assumptions);
            case Kinds.ImpredicativeMaximum:
                return Undecided(node.Second, assumptions);
            default:
                return 0;
        }
    }

    /// <summary>What is assumed of this parameter, or zero, and how many other assumptions stand before it.</summary>
    private int Assumed(int parameter, int assumptions, out int steps)
    {
        for (steps = 0; ; steps++)
        {
            Node node = _rules.Term(assumptions);
            if (node.Kind == Kinds.NoLevels) return 0;
            if (node.First == parameter) return node.Kind;
            assumptions = node.Second;
        }
    }

    /// <summary>Without cases.</summary>
    private int Direct(AtMost asked)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        if (!IsMaximum(asked.Left) && !IsMaximum(asked.Right)) return TryDirect(asked);
        if (_direct.TryGetValue(asked, out int known)) return known;
        return _direct[asked] = TryDirect(asked);
    }

    private bool IsMaximum(int level) => _rules.Term(level).Kind is Kinds.Maximum or Kinds.ImpredicativeMaximum;

    private int TryDirect(AtMost asked)
    {
        if (asked.Left == Zero && asked.Plus >= 0) return Must(_rules.ZeroIsLeast(asked.Left, asked.Right, asked.Plus, asked.Assumptions));
        if (asked.Left == asked.Right && asked.Plus >= 0) return Must(_rules.LevelAtMostItself(asked.Left, asked.Plus, asked.Assumptions));
        Node left = _rules.Term(asked.Left);
        switch (left.Kind)
        {
            case Kinds.Successor:
                int smaller = Direct(asked with { Left = left.First, Plus = asked.Plus - 1 });
                return smaller == 0 ? 0 : Must(_rules.SuccessorAtMost(smaller, asked.Left, false));
            case Kinds.ImpredicativeMaximum:
                int vanishes = Direct(asked with { Left = left.Second, Right = Zero, Plus = 0 });
                if (vanishes == 0) return BothDirect(asked, left);
                int zero = Direct(asked with { Left = Zero });
                return zero == 0 ? 0 : Must(_rules.VanishingMaximum(vanishes, zero, asked.Left));
            case Kinds.Maximum:
                return BothDirect(asked, left);
            case Kinds.Parameter:
                if (Assumed(asked.Left, asked.Assumptions, out int steps) != Kinds.IsZero) break;
                if (asked.Right != Zero)
                {
                    int least = Direct(asked with { Left = Zero });
                    return least == 0 ? 0 : Must(_rules.AtMostByZero(Must(_rules.Assumed(asked.Assumptions, steps, Zero, 0)), least));
                }
                if (asked.Plus >= 0) return Must(_rules.Assumed(asked.Assumptions, steps, Zero, asked.Plus));
                break;
        }
        return LookAtRight(asked);
    }

    private int BothDirect(AtMost asked, Node maximum)
    {
        int first = Direct(asked with { Left = maximum.First });
        if (first == 0) return 0;
        int second = Direct(asked with { Left = maximum.Second });
        return second == 0 ? 0 : Must(_rules.MaximumAtMost(first, second, asked.Left));
    }

    private int LookAtRight(AtMost asked)
    {
        Node right = _rules.Term(asked.Right);
        int fact;
        switch (right.Kind)
        {
            case Kinds.Successor:
                fact = Direct(asked with { Right = right.First, Plus = asked.Plus + 1 });
                return fact == 0 ? 0 : Must(_rules.SuccessorAtMost(fact, asked.Right, true));
            case Kinds.Maximum:
                fact = Direct(asked with { Right = right.First });
                if (fact == 0) fact = Direct(asked with { Right = right.Second });
                return fact == 0 ? 0 : Must(_rules.AtMostMaximum(fact, 0, asked.Right));
            case Kinds.ImpredicativeMaximum:
                fact = Direct(asked with { Right = right.Second });
                if (fact != 0) return Must(_rules.AtMostMaximum(fact, 0, asked.Right));
                int positive = Direct(asked with { Left = Zero, Right = right.Second, Plus = -1 });
                if (positive == 0) return 0;
                fact = Direct(asked with { Right = right.First });
                return fact == 0 ? 0 : Must(_rules.AtMostMaximum(fact, positive, asked.Right));
            case Kinds.Parameter:
                if (asked.Left != Zero || asked.Plus != -1 || Assumed(asked.Right, asked.Assumptions, out int steps) != Kinds.IsPositive) return 0;
                return Must(_rules.Assumed(asked.Assumptions, steps, Zero, -1));
            default:
                return 0;
        }
    }
}
