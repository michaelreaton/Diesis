// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Whether two terms are equal by definition. The answer is the fact that says so, 0 if they are the same term, or <see cref="None"/>.</summary>
public sealed partial class Search
{
    /// <summary>Neither yes nor no.</summary>
    private const int Unknown = -2;

    public static bool IsEqual(int answer) => answer != None;

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public int Equal(int left, int right)
    {
        if (left == right) return 0;
        int answer = _equalities.Find(left, right, out _);
        if (answer != 0) return answer;
        answer = _equalities.Find(right, left, out _);
        if (answer != 0) return TurnRound(answer);
        GoDeeper();
        answer = Compare(left, right);
        _equalities.Set(left, right, answer);
        return GoBack(answer);
    }

    private int TurnRound(int answer) => answer == None ? None : _steps.TurnRound(answer);

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int Compare(int left, int right)
    {
        int answer = CompareShapes(left, right);
        if (answer != Unknown) return answer;
        var one = new Side(_steps, left);
        var other = new Side(_steps, right);
        one.Go(Reduce(left, true));
        other.Go(Reduce(right, true));
        answer = one.Reduces != 0 || other.Reduces != 0 ? CompareShapes(one.Now, other.Now) : Unknown;
        if (answer == Unknown) answer = CompareProofs(one.Now, other.Now);
        if (answer == Unknown) answer = CompareUnfolding(ref one, ref other);
        return answer == None ? None : _steps.EqualReduced(left, one.Reduces, right, other.Reduces, answer);
    }

    /// <summary>One side of an equality, and what it has been reduced to so far.</summary>
    private struct Side
    {
        private readonly Steps _steps;

        public Side(Steps steps, int term) => (_steps, Term, Now) = (steps, term, term);

        public int Term { get; }
        public int Now { get; private set; }

        /// <summary>The fact that says how <see cref="Term"/> has become <see cref="Now"/>, or 0 if they are the same.</summary>
        public int Reduces { get; private set; }

        /// <summary>Reduces it by one more fact.</summary>
        public void Go(int fact) => Become(_steps.InTurn(Reduces, fact));

        /// <summary>This fact says everything from the beginning.</summary>
        public void Become(int fact) => (Reduces, Now) = (fact, _steps.After(fact, Term));
    }

    /// <summary>What can be said without any reduction.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareShapes(int left, int right)
    {
        if (left == right) return 0;
        int kind = Kind(left), other = Kind(right);
        if (kind != other)
        {
            if (kind != Kinds.Number && other != Kinds.Number) return Unknown;
            if (!_steps.IsNumber(left, out BigInteger one) || !_steps.IsNumber(right, out BigInteger two)) return Unknown;
            return one == two ? _steps.EqualNumbers(left, right) : None;
        }
        return kind switch
        {
            Kinds.Sort => _steps.AreSameLevels(_steps.Term(left).First, _steps.Term(right).First) ? _steps.EqualSorts(left, right) : None,
            Kinds.Number or Kinds.Text => None,
            Kinds.Lambda or Kinds.ForAll => CompareBinders(left, right, kind),
            _ => Unknown,
        };
    }

    /// <summary>All binders that stand one after the other on both sides.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareBinders(int left, int right, int kind)
    {
        int domains = _steps.Top;
        int answer = CompareBinders(left, right, kind, domains);
        _steps.Top = domains;
        return answer;
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareBinders(int left, int right, int kind, int domains)
    {
        int count = 0;
        for ((int one, int other) = (left, right); Kind(one) == kind && Kind(other) == kind; (one, other) = (_steps.Term(one).Second, _steps.Term(other).Second)) count++;
        _steps.Top += count;
        int firstVariable = Math.Max(_steps.Term(left).Fresh, _steps.Term(right).Fresh), values = _steps.NoValues, leftRest = left, rightRest = right;
        for (int i = 0; i < count; i++)
        {
            Node one = _steps.Term(leftRest), other = _steps.Term(rightRest);
            int leftDomain = _steps.WithValues(one.First, values, i), rightDomain = _steps.WithValues(other.First, values, i);
            int same = Equal(leftDomain, rightDomain);
            if (same == None) return None;
            _steps.Slots[domains + i] = same;
            values = _steps.Values(_steps.Free(firstVariable + i, rightDomain), values);
            (leftRest, rightRest) = (one.Second, other.Second);
        }
        (leftRest, rightRest) = (_steps.WithValues(leftRest, values, count), _steps.WithValues(rightRest, values, count));
        int bodies = Equal(leftRest, rightRest), leftTyped = 0, rightTyped = 0, types = 0;
        if (bodies == None) return None;
        if (kind == Kinds.Lambda && leftRest != rightRest)
        {
            (leftTyped, rightTyped) = (Infer(leftRest, true), Infer(rightRest, true));
            types = Equal(_steps.Right(leftTyped), _steps.Right(rightTyped));
            if (types == None) return None;
        }
        return _steps.EqualBinders(left, right, count, domains, bodies, leftTyped, rightTyped, types);
    }

    /// <summary>Two proofs are equal if they prove the same.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareProofs(int left, int right)
    {
        int leftTyped = Infer(left, false), leftSort = SortOf(_steps.Right(leftTyped), false);
        if (!IsProposition(leftSort)) return Unknown;
        int rightTyped = Infer(right, false);
        if (Equal(_steps.Right(leftTyped), _steps.Right(rightTyped)) == None) return None;
        int rightSort = SortOf(_steps.Right(rightTyped), false);
        return IsProposition(rightSort) ? _steps.EqualProofs(left, leftTyped, leftSort, right, rightTyped, rightSort) : None;
    }

    /// <summary>Unfolds one definition after the other, the one with the larger height first, and compares after each one.</summary>
    /// <returns>The equality of what both sides have become then.</returns>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareUnfolding(ref Side left, ref Side right)
    {
        while (true)
        {
            if (_steps.HasPredecessor(left.Now, out int one) && _steps.HasPredecessor(right.Now, out int other))
            {
                int same = Equal(one, other);
                return same == None ? None : _steps.EqualSuccessors(left.Now, right.Now, same);
            }
            if (Calculate(ref left, ref right)) return Equal(left.Now, right.Now);
            KnownConstant? leftDefinition = Definition(left.Now), rightDefinition = Definition(right.Now);
            if (leftDefinition is null && rightDefinition is null) return CompareStuck(ref left, ref right);
            bool unfoldLeft = leftDefinition is not null, unfoldRight = rightDefinition is not null;
            if (unfoldLeft && unfoldRight)
            {
                long leftHeight = leftDefinition!.Height, rightHeight = rightDefinition!.Height;
                if (leftDefinition == rightDefinition && leftHeight is >= 0 and < long.MaxValue)
                {
                    // Equal arguments are enough, but not needed.
                    int same = CompareApplications(left.Now, right.Now, false);
                    if (same != None) return same;
                }
                (unfoldLeft, unfoldRight) = (leftHeight >= rightHeight, rightHeight >= leftHeight);
            }
            else if (ReduceHeadProjection(ref unfoldLeft ? ref right : ref left))
            {
                (unfoldLeft, unfoldRight) = (false, false);
            }
            if (unfoldLeft) Unfold(ref left);
            if (unfoldRight) Unfold(ref right);
            int answer = CompareShapes(left.Now, right.Now);
            if (answer != Unknown) return answer;
        }
    }

    private void Unfold(ref Side side)
    {
        side.Become(_steps.Unfold(side.Reduces, side.Term));
        side.Go(Reduce(side.Now, true));
    }

    /// <summary>Whether one side was a calculation with numbers, without free variables on both sides. Then it is done.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private bool Calculate(ref Side left, ref Side right)
    {
        if (_steps.Term(left.Now).Fresh != 0 || _steps.Term(right.Now).Fresh != 0) return false;
        int fact = Calculate(left.Reduces, left.Term, left.Now);
        if (fact != 0)
        {
            left.Become(fact);
            return true;
        }
        fact = Calculate(right.Reduces, right.Term, right.Now);
        if (fact == 0) return false;
        right.Become(fact);
        return true;
    }

    /// <summary>Whether the head was a projection that reduces.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private bool ReduceHeadProjection(ref Side side)
    {
        int fact = Kind(_steps.Head(side.Now)) == Kinds.Projection ? Reduce(side.Now, false) : 0;
        if (fact == 0) return false;
        side.Go(fact);
        return true;
    }

    /// <summary>No side has a definition to unfold.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareStuck(ref Side left, ref Side right)
    {
        Node one = _steps.Term(left.Now), other = _steps.Term(right.Now);
        if (one.Kind == Kinds.Projection && other.Kind == Kinds.Projection && one.First == other.First && one.Second == other.Second)
        {
            int same = Equal(one.Third, other.Third);
            if (same != None) return _steps.EqualProjections(left.Now, right.Now, same);
        }
        int leftReduces = Reduce(left.Now, false), rightReduces = Reduce(right.Now, false);
        if (leftReduces != 0 || rightReduces != 0)
        {
            left.Go(leftReduces);
            right.Go(rightReduces);
            return Equal(left.Now, right.Now);
        }
        return CompareNormal(left.Now, right.Now);
    }

    /// <summary>Two applications with equal arguments.</summary>
    /// <param name="allHeads">Whether the heads may be other terms than constants.</param>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareApplications(int left, int right, bool allHeads)
    {
        int count = _steps.ArgumentCount(left);
        if (count != _steps.ArgumentCount(right) || count == 0) return None;
        int leftHead = _steps.Head(left), rightHead = _steps.Head(right), heads = 0;
        if (leftHead != rightHead)
        {
            if (Kind(leftHead) == Kinds.Constant && Kind(rightHead) == Kinds.Constant) heads = CompareConstants(leftHead, rightHead);
            else heads = allHeads ? Equal(leftHead, rightHead) : None;
            if (heads == None) return None;
        }
        int facts = _steps.Top;
        _steps.Top += count;
        for (int i = 0; i < count; i++)
        {
            int same = Equal(_steps.Argument(left, i), _steps.Argument(right, i));
            if (same == None)
            {
                _steps.Top = facts;
                return None;
            }
            _steps.Slots[facts + i] = same;
        }
        int answer = _steps.EqualApplications(left, right, heads, facts);
        _steps.Top = facts;
        return answer;
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareConstants(int left, int right)
    {
        Node one = _steps.Term(left), other = _steps.Term(right);
        return one.First == other.First && _steps.AreSameLists(one.Second, other.Second) ? _steps.EqualConstants(left, right) : None;
    }

    /// <summary>Two terms that do not reduce.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareNormal(int left, int right)
    {
        int kind = Kind(left), other = Kind(right);
        if (kind == Kinds.Constant && other == Kinds.Constant)
        {
            int same = CompareConstants(left, right);
            if (same != None) return same;
        }
        if (kind == Kinds.Apply && other == Kinds.Apply)
        {
            int same = CompareApplications(left, right, true);
            if (same != None) return same;
        }
        if (kind == Kinds.Lambda) return CompareByEta(left, right);
        if (other == Kinds.Lambda) return TurnRound(CompareByEta(right, left));
        int answer = CompareByFields(left, right);
        if (answer != None) return answer;
        answer = CompareByFields(right, left);
        return answer != None ? TurnRound(answer) : CompareUnits(left, right);
    }

    /// <summary>A lambda equals a function that gives the same for a new variable.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareByEta(int lambda, int other)
    {
        int typed = Infer(other, false), reduces = ReduceFully(_steps.Right(typed)), type = _steps.After(reduces, _steps.Right(typed));
        if (Kind(type) != Kinds.ForAll) return None;
        Node node = _steps.Term(lambda), forAll = _steps.Term(type);
        int domains = Equal(forAll.First, node.First);
        if (domains == None) return None;
        int variable = _steps.Free(Math.Max(node.Fresh, _steps.Term(other).Fresh), node.First);
        int body = _steps.WithValue(node.Second, variable), bodyType = _steps.WithValue(forAll.Second, variable);
        int bodies = Equal(body, _steps.Apply(other, variable));
        if (bodies == None) return None;
        int bodyTyped = Infer(body, true), types = Equal(_steps.Right(bodyTyped), bodyType);
        return types == None ? None : _steps.EqualByEta(lambda, other, typed, reduces, domains, bodies, bodyTyped, types);
    }

    /// <summary>A constructor of a structure equals a value that has the same fields.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareByFields(int made, int other)
    {
        if (!IsConstructor(made)) return None;
        KnownConstant constructor = _steps.Constants.Known(_steps.Term(_steps.Head(made)).First);
        if (!_steps.Constants.Known(constructor.Family).HasEta) return None;
        int typed = Infer(other, false), reduces = ReduceFully(_steps.Right(typed)), type = _steps.After(reduces, _steps.Right(typed));
        if (!IsHeadedBy(type, constructor.Family)) return None;
        int facts = _steps.Top, parameters = constructor.LeadingParameters;
        _steps.Top += parameters + constructor.Fields;
        for (int i = 0; i < parameters + constructor.Fields; i++)
        {
            int argument = _steps.Argument(made, i);
            int same = Equal(argument, i < parameters ? _steps.Argument(type, i) : _steps.Projection(constructor.Family, i - parameters, other));
            if (same == None)
            {
                _steps.Top = facts;
                return None;
            }
            _steps.Slots[facts + i] = same;
        }
        int answer = _steps.EqualByFields(made, other, typed, reduces, facts);
        _steps.Top = facts;
        return answer;
    }

    /// <summary>Two values of a structure without fields.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int CompareUnits(int left, int right)
    {
        int leftTyped = Infer(left, false), leftReduces = ReduceFully(_steps.Right(leftTyped)), leftType = _steps.After(leftReduces, _steps.Right(leftTyped));
        Node head = _steps.Term(_steps.Head(leftType));
        if (head.Kind != Kinds.Constant) return None;
        KnownConstant? family = _steps.Constants[head.First];
        if (family is not { Kind: ConstantKind.Family, HasEta: true } || _steps.Constants.Known(family.Constructors[0]).Fields != 0) return None;
        int rightTyped = Infer(right, false), rightReduces = ReduceFully(_steps.Right(rightTyped));
        int types = Equal(leftType, _steps.After(rightReduces, _steps.Right(rightTyped)));
        return types == None ? None : _steps.EqualUnits(left, leftTyped, leftReduces, right, rightTyped, rightReduces, types);
    }
}
