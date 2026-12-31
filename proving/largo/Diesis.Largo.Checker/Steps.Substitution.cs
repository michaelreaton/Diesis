// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Walks through terms that change: values for variables, variables for values, and levels for parameters. The rules check a line for each term on the way.</summary>
public sealed partial class Steps
{
    /// <summary>The terms that this walk has been at, each with its place under binders: the result, and the line that says it.</summary>
    private readonly WalkMemory _walked = new();

    // How deep the walk is.
    private int _depth;

    // The values of this walk, the last one first.
    private int[] _values = new int[64];
    private int _valueCount;

    // For variables in the place of values: the number of the first one.
    private int _firstVariable;

    // For levels: the names of the parameters and the list of what stands for them.
    private int[] _parameters = [];
    private int _levelsForParameters;

    /// <summary>The facts of substitutions that were made before. A place holds the last one that came to it. The fact itself says whether it is the right one, also after the facts of a declaration have been dropped.</summary>
    private readonly int[] _substitutions = new int[1 << 14];
    private readonly PairMemory _withLevels = new();

    private void BeginWalk()
    {
        _walked.Clear();
        _depth = 0;
    }

    /// <summary>One call deeper. There is always room for the next ones, so it is enough to look at the stack now and then.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void GoDeeper()
    {
        if ((++_depth & 15) == 0) RuntimeHelpers.EnsureSufficientExecutionStack();
    }

    /// <summary>A walk with the last so many values of the list.</summary>
    private void BeginValues(int values, int count)
    {
        if (!_rules.BeginValues(values, count)) Must(0);
        if (_values.Length < count) _values = new int[count * 2];
        for (int i = 0; i < count; i++)
        {
            Node node = _rules.Term(values);
            _values[i] = node.Second;
            values = node.First;
        }
        _valueCount = count;
        BeginWalk();
    }

    // ---- values for variables

    /// <summary>The fact that says what the body becomes with the last so many values of the list, or 0 if it stays the same.</summary>
    /// <param name="remember">Whether the same may be asked again.</param>
    internal int Substitute(int body, int values, int count, bool remember = true)
    {
        if (_rules.Term(body).Loose == 0) return 0;
        int place = (int)((uint)((body * 0x9E3779B1) ^ (values * 0x85EBCA77) ^ (count * 0x27D4EB2F)) >> 18);
        if (remember)
        {
            Fact known = _rules.Fact(_substitutions[place]);
            if (known.Left == body && known.Subject == values && known.Number == count && known.Kind == Says.WithValues) return _substitutions[place];
        }
        BeginValues(values, count);
        PutInside(body, 0, out int line);
        int fact = Must(_rules.End(line));
        if (remember) _substitutions[place] = fact;
        return fact;
    }

    /// <summary>What a part under so many binders becomes with the values, and the line that says it. Many parts stay the same or are variables: they need no line, and no call.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int PutValues(int term, int binders, out int line)
    {
        Node node = _rules.Term(term);
        line = 0;
        if (node.Loose <= binders) return term;
        return node.Kind == Kinds.Bound ? ValueFor(node.First - binders) : PutInside(term, binders, out line);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int ValueFor(int number)
    {
        if (number >= _valueCount) Must(0);
        return _values[number];
    }

    /// <summary>The same for a term that has a variable for one of the values.</summary>
    private int PutInside(int term, int binders, out int line)
    {
        Node node = _rules.Term(term);
        int result = _walked.Find(term, binders, out line);
        if (result != 0) return result;
        GoDeeper();
        int one = 0, two = 0, three = 0;
        switch (node.Kind)
        {
            case Kinds.Apply:
                result = Apply(PutValues(node.First, binders, out one), PutValues(node.Second, binders, out two));
                break;
            case Kinds.Lambda or Kinds.ForAll:
                result = Binder(node.Kind, PutValues(node.First, binders, out one), PutValues(node.Second, binders + 1, out two));
                break;
            case Kinds.Let:
                result = Let(PutValues(node.First, binders, out one), PutValues(node.Second, binders, out two), PutValues(node.Third, binders + 1, out three));
                break;
            case Kinds.Projection:
                result = Projection(node.First, node.Second, PutValues(node.Third, binders, out three));
                break;
            case Kinds.Bound:
                result = ValueFor(node.First - binders);
                break;
            default:
                throw new NoAnswerException("no substitution for this term");
        }
        line = Taken(_rules.Row(term, binders, one, two, three, result));
        _walked.Add(term, binders, result, line);
        _depth--;
        return result;
    }

    /// <summary>The body with this one value.</summary>
    public int WithValue(int body, int value) => After(Substitute(body, Values(value, NoValues), 1), body);

    /// <summary>The term with the last so many values of the list.</summary>
    public int WithValues(int term, int values, int count) => count == 0 ? term : After(Substitute(term, values, count), term);

    // ---- variables for values

    /// <summary>A term that becomes this one with the values, which are free variables from the given number on, and the fact that says so, or 0 if both are the same.</summary>
    private (int Term, int Fact) Abstract(int term, int values, int firstVariable, int count)
    {
        if (_rules.Term(term).Fresh <= firstVariable) return (term, 0);
        BeginValues(values, count);
        _firstVariable = firstVariable;
        int result = TakeInside(term, 0, out int line);
        return (result, Must(_rules.End(line)));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int TakeValues(int term, int binders, out int line)
    {
        Node node = _rules.Term(term);
        line = 0;
        if (node.Fresh <= _firstVariable) return term;
        return node.Kind == Kinds.Free ? BoundFor(node.First, binders) : TakeInside(term, binders, out line);
    }

    private int BoundFor(int variable, int binders) => Bound(binders + _firstVariable + _valueCount - 1 - variable);

    private int TakeInside(int term, int binders, out int line)
    {
        Node node = _rules.Term(term);
        int result = _walked.Find(term, binders, out line);
        if (result != 0) return result;
        GoDeeper();
        int one = 0, two = 0, three = 0;
        switch (node.Kind)
        {
            case Kinds.Apply:
                result = Apply(TakeValues(node.First, binders, out one), TakeValues(node.Second, binders, out two));
                break;
            case Kinds.Lambda or Kinds.ForAll:
                result = Binder(node.Kind, TakeValues(node.First, binders, out one), TakeValues(node.Second, binders + 1, out two));
                break;
            case Kinds.Let:
                result = Let(TakeValues(node.First, binders, out one), TakeValues(node.Second, binders, out two), TakeValues(node.Third, binders + 1, out three));
                break;
            case Kinds.Projection:
                result = Projection(node.First, node.Second, TakeValues(node.Third, binders, out three));
                break;
            case Kinds.Free:
                result = BoundFor(node.First, binders);
                break;
            default:
                throw new NoAnswerException("no substitution for this term");
        }
        // The line is about the new term: with the values it becomes the old one.
        line = Taken(_rules.Row(result, binders, one, two, three, term));
        _walked.Add(term, binders, result, line);
        _depth--;
        return result;
    }

    // ---- levels for parameters

    /// <summary>The fact that says what the term becomes with the levels of this constant, or 0 if it stays the same. One that stays for all declarations is negative: see <see cref="AfterLevels"/>.</summary>
    private int SubstituteLevels(int term, int constant)
    {
        if (_rules.Term(term).Parameters == 0) return 0;
        int fact = _withLevels.Find(term, constant, out _);
        if (fact != 0) return fact;
        if (term < _kept && constant < _kept && (fact = LevelFacts.Find(term, constant)) != 0) return fact;
        fact = PutAllLevels(term, constant);
        _withLevels.Set(term, constant, fact);
        // Only now: what cannot be answered here is no question for later either.
        if (term < _kept) LevelFacts.Note(term, constant);
        return fact;
    }

    /// <summary>What the term becomes by this fact about levels, or the term itself without one.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int AfterLevels(int fact, int term) => fact < 0 ? _rules.LevelFact(fact).Right : After(fact, term);

    /// <summary>The fact that says what the term, which has parameters, becomes with the levels of this constant.</summary>
    internal int PutAllLevels(int term, int constant)
    {
        Node node = _rules.Term(constant);
        if (!_rules.BeginLevels(constant)) Must(0);
        (_parameters, _levelsForParameters) = (Constants.Known(node.First).Parameters, node.Second);
        BeginWalk();
        PutLevelsInside(term, out int line);
        return Must(_rules.End(line));
    }

    private int LevelFor(int parameter)
    {
        int levels = _levelsForParameters;
        foreach (int name in _parameters)
        {
            if (name == parameter) return _rules.Term(levels).First;
            levels = _rules.Term(levels).Second;
        }
        return Must(0);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int PutLevels(int term, out int line)
    {
        Node node = _rules.Term(term);
        line = 0;
        if (node.Parameters == 0) return term;
        return node.Kind == Kinds.Parameter ? LevelFor(node.First) : PutLevelsInside(term, out line);
    }

    private int PutLevelsInside(int term, out int line)
    {
        Node node = _rules.Term(term);
        int result = _walked.Find(term, 0, out line);
        if (result != 0) return result;
        GoDeeper();
        int one = 0, two = 0, three = 0;
        switch (node.Kind)
        {
            case Kinds.Sort:
                result = Sort(PutLevels(node.First, out one));
                break;
            case Kinds.Successor:
                result = Successor(PutLevels(node.First, out one));
                break;
            case Kinds.Constant:
                result = Constant(node.First, PutLevels(node.Second, out two));
                break;
            case Kinds.Maximum or Kinds.ImpredicativeMaximum:
                result = Maximum(node.Kind, PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Levels:
                result = Levels(PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Apply:
                result = Apply(PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Lambda or Kinds.ForAll:
                result = Binder(node.Kind, PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Let:
                result = Let(PutLevels(node.First, out one), PutLevels(node.Second, out two), PutLevels(node.Third, out three));
                break;
            case Kinds.Projection:
                result = Projection(node.First, node.Second, PutLevels(node.Third, out three));
                break;
            default:
                throw new NoAnswerException("no substitution for this term");
        }
        line = Taken(_rules.LevelRow(term, one, two, three, result));
        _walked.Add(term, 0, result, line);
        _depth--;
        return result;
    }
}
