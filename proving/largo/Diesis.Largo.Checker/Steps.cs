// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Numerics;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Prepares each step that the search wants to take, and lets the rules check it.</summary>
/// <remarks>
/// Nothing is proved about this class, and nothing needs to be: only <see cref="Rules.Rules"/> makes terms and facts, and it refuses a wrong step.
/// A term and a fact are numbers. The fact 0 says that something is the same as before. A list of values has its last value first.
/// </remarks>
public sealed partial class Steps
{
    /// <summary>A declaration that needs more new terms is for the interpreter alone. These take about 6 GB, so the interpreter has room beside them in 16 GB.</summary>
    /// <remarks>Every term counts that was made since the last <see cref="Keep"/>, also one that was there already. The largest search that was measured has 62.7 million terms (<c>magma-list-pair-n21</c> of the Lean Kernel Arena).</remarks>
    public const int MostTerms = 1 << 26;

    /// <summary>A declaration that needs more facts is for the interpreter alone, too: a search can go on without an end and make no new term.</summary>
    /// <remarks>The largest number that was measured is 47.7 million (<c>magma-list-deep-n36</c> of the Lean Kernel Arena).</remarks>
    public const int MostFacts = 1 << 26;

    private readonly Rules.Rules _rules;
    private readonly int _mostTerms;

    // Finds terms again: those that stay, which are the ones below _kept, and those of this declaration. A large declaration would slow down the next ones if all stood in one table.
    private readonly TermTable _old, _new;
    private int _kept;

    // Numbers that do not fit into a term, in the order in which they came.
    private readonly List<BigInteger> _largeNumbers = [];
    private readonly Dictionary<BigInteger, int> _largeNumberTerms = [];

    public Steps(Rules.Rules rules, int mostTerms = MostTerms)
    {
        // The first three terms are no part of a declaration, and the search needs them whatever the limit is.
        (_rules, _mostTerms) = (rules, int.MaxValue);
        (_old, _new, LevelFacts) = (new TermTable(rules), new TermTable(rules), new LevelFacts(rules));
        Zero = Zeroth();
        NoValues = Must(_rules.AddNoValues());
        NoLevels = Must(_rules.AddNoLevels());
        _mostTerms = mostTerms;
    }

    public int Zero { get; }
    public int NoValues { get; }
    public int NoLevels { get; }
    public KnownConstants Constants { get; } = new();
    internal LevelFacts LevelFacts { get; }

    public int TermCount => _rules.NodeCount;
    /// <summary>How many terms there are that do not stay.</summary>
    public int NewTermCount => _rules.NodeCount - _kept;
    public int LargeNumberCount => _largeNumbers.Count;

    // Names that the rules know. Zero is none.
    public int NatName { get; set; }
    public int ZeroName { get; set; }
    public int SuccessorName { get; set; }
    public int StringName { get; set; }

    /// <summary>The terms for true and false.</summary>
    public int True { get; set; }
    public int False { get; set; }

    /// <summary>Which calculation with numbers the constant with this name is.</summary>
    public Dictionary<int, int> Operations { get; } = [];

    /// <summary>Places for arguments and facts, used like a stack.</summary>
    public int[] Slots { get; } = new int[1 << 24];
    public int Top { get; set; }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Node Term(int term) => _rules.Term(term);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Kind(int term) => _rules.Term(term).Kind;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Fact Fact(int fact) => _rules.Fact(fact);

    /// <summary>The right side of a fact: what something reduces to, or the type of something.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Right(int fact) => _rules.Fact(fact).Right;

    /// <summary>What the term becomes by this fact.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int After(int fact, int term) => fact == 0 ? term : _rules.Fact(fact).Right;

    /// <summary>The rules have taken a step.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Must(int step)
    {
        if (_rules.FactCount >= MostFacts) Refuse("too many facts");
        return Taken(step);
    }

    /// <summary>The same for a term, or for a line of a substitution, which make no fact.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int Taken(int step)
    {
        if (step == 0) Refuse("a step is wrong");
        return step;
    }

    [DoesNotReturn]
    private static void Refuse(string reason) => throw new NoAnswerException(reason);

    /// <summary>The rules keep all terms that there are now.</summary>
    public void Keep()
    {
        _rules.Keep();
        _new.MoveTo(_old);
        _kept = _rules.NodeCount;
    }

    // ---- terms

    /// <summary>The term with these parts, or zero.</summary>
    /// <param name="newest">The largest number of a term in it. A term that stays has no other parts.</param>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Find(uint mark, int newest, int kind, int first, int second, int third = -1)
    {
        // The newest term is in no other one yet.
        if (newest == _rules.NodeCount - 1) return 0;
        int found = _new.Find(mark, kind, first, second, third);
        return found != 0 || newest >= _kept ? found : _old.Find(mark, kind, first, second, third);
    }

    /// <summary>The rules have made a term.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Made(int term)
    {
        if (term - _kept >= _mostTerms) Refuse("too many terms");
        return Taken(term);
    }

    /// <summary>The same, and the term is found from now on.</summary>
    private int Enter(uint mark, int term)
    {
        _new.Add(mark, Made(term));
        return term;
    }

    /// <summary>Forgets what was made for one declaration. This has to come before the rules drop these terms.</summary>
    public void Forget(int largeNumbers)
    {
        _new.Clear();
        while (_largeNumbers.Count > largeNumbers)
        {
            _largeNumberTerms.Remove(_largeNumbers[^1]);
            _largeNumbers.RemoveAt(_largeNumbers.Count - 1);
        }
        _withLevels.Clear();
        ForgetLevels();
        _shapes = Emptied(_shapes);
    }

    /// <summary>An empty dictionary. To clear one that was large once takes as long as if it were still full, so it is not used again.</summary>
    private static Dictionary<TKey, int> Emptied<TKey>(Dictionary<TKey, int> dictionary) where TKey : notnull
    {
        if (dictionary.Count == 0) return dictionary;
        if (dictionary.Capacity > 1000) return [];
        dictionary.Clear();
        return dictionary;
    }

    public int Bound(int index)
    {
        uint mark = TermTable.Mark(Kinds.Bound, index, 0);
        int found = Find(mark, 0, Kinds.Bound, index, 0);
        return found != 0 ? found : Enter(mark, _rules.AddBound(index));
    }

    public int Free(int index, int type)
    {
        uint mark = TermTable.Mark(Kinds.Free, index, type);
        int found = Find(mark, type, Kinds.Free, index, type);
        return found != 0 ? found : Enter(mark, _rules.AddFree(index, type));
    }

    public int Sort(int level)
    {
        uint mark = TermTable.Mark(Kinds.Sort, level, 0);
        int found = Find(mark, level, Kinds.Sort, level, 0);
        return found != 0 ? found : Enter(mark, _rules.AddSort(level));
    }

    public int Constant(int name, int levels)
    {
        uint mark = TermTable.Mark(Kinds.Constant, name, levels);
        int found = Find(mark, levels, Kinds.Constant, name, levels);
        return found != 0 ? found : Enter(mark, _rules.AddConstant(name, levels));
    }

    public int Apply(int function, int argument)
    {
        uint mark = TermTable.Mark(Kinds.Apply, function, argument);
        int found = Find(mark, Math.Max(function, argument), Kinds.Apply, function, argument);
        return found != 0 ? found : Enter(mark, _rules.AddApply(function, argument));
    }

    /// <summary>A lambda or a "for all".</summary>
    public int Binder(int kind, int type, int body)
    {
        uint mark = TermTable.Mark(kind, type, body);
        int found = Find(mark, Math.Max(type, body), kind, type, body);
        return found != 0 ? found : Enter(mark, _rules.AddBinder(kind == Kinds.Lambda, type, body));
    }

    public int Let(int type, int value, int body)
    {
        uint mark = TermTable.Mark(Kinds.Let, type, value, body);
        int found = Find(mark, Math.Max(type, Math.Max(value, body)), Kinds.Let, type, value, body);
        return found != 0 ? found : Enter(mark, _rules.AddLet(type, value, body));
    }

    public int Projection(int family, int number, int of)
    {
        uint mark = TermTable.Mark(Kinds.Projection, family, number, of);
        int found = Find(mark, of, Kinds.Projection, family, number, of);
        return found != 0 ? found : Enter(mark, _rules.AddProjection(family, number, of));
    }

    /// <summary>A text, by the number of a name that has nothing but this text in it.</summary>
    public int Text(int name)
    {
        uint mark = TermTable.Mark(Kinds.Text, name, 0);
        int found = Find(mark, 0, Kinds.Text, name, 0);
        return found != 0 ? found : Enter(mark, _rules.AddText(name));
    }

    public int Number(BigInteger value)
    {
        if (value <= int.MaxValue)
        {
            uint mark = TermTable.Mark(Kinds.Number, (int)value, 0);
            int found = Find(mark, 0, Kinds.Number, (int)value, 0);
            return found != 0 ? found : Enter(mark, _rules.AddNumber(value));
        }
        if (_largeNumberTerms.TryGetValue(value, out int term)) return term;
        term = Made(_rules.AddNumber(value));
        AddLargeNumber(value, term);
        return term;
    }

    private void AddLargeNumber(BigInteger value, int term)
    {
        _largeNumbers.Add(value);
        _largeNumberTerms[value] = term;
    }

    /// <summary>One more value for a list of values.</summary>
    public int Values(int value, int rest)
    {
        uint mark = TermTable.Mark(Kinds.Values, rest, value);
        int found = Find(mark, Math.Max(rest, value), Kinds.Values, rest, value);
        return found != 0 ? found : Enter(mark, _rules.AddValues(rest, value));
    }

    // ---- applications

    public int Head(int term)
    {
        while (true)
        {
            Node node = _rules.Term(term);
            if (node.Kind != Kinds.Apply) return term;
            term = node.First;
        }
    }

    public int ArgumentCount(int term)
    {
        Node node = _rules.Term(term);
        return node.Kind == Kinds.Apply ? node.Third : 0;
    }

    public int Argument(int term, int number) => _rules.Term(WithoutLast(term, ArgumentCount(term) - 1 - number)).Second;

    /// <summary>The application without its last so many arguments.</summary>
    private int WithoutLast(int term, int count)
    {
        while (count-- > 0) term = _rules.Term(term).First;
        return term;
    }

    /// <summary>Puts all arguments of the term into the next free places.</summary>
    /// <returns>The place of the first one.</returns>
    private int PushArguments(int term)
    {
        int count = ArgumentCount(term), start = Top;
        Top += count;
        for (int i = count - 1; i >= 0; i--)
        {
            Node node = _rules.Term(term);
            Slots[start + i] = node.Second;
            term = node.First;
        }
        return start;
    }

    /// <summary>The function with the arguments that stand in these places.</summary>
    private int ApplyAll(int function, int from, int to)
    {
        for (int i = from; i < to; i++) function = Apply(function, Slots[i]);
        return function;
    }

    /// <summary>The function with the last so many arguments of the term.</summary>
    private int WithLastArguments(int function, int term, int count)
    {
        int start = PushArguments(term);
        int result = ApplyAll(function, Top - count, Top);
        Top = start;
        return result;
    }

    /// <summary>The list with so many arguments of the term behind its values.</summary>
    private int AddArguments(int values, int term, int from, int count)
    {
        int start = PushArguments(term);
        for (int i = from; i < from + count; i++) values = Values(Slots[start + i], values);
        Top = start;
        return values;
    }

    /// <summary>The number before this one, for a number above zero and for a successor.</summary>
    public bool HasPredecessor(int term, out int predecessor)
    {
        predecessor = 0;
        Node node = _rules.Term(term);
        if (node.Kind == Kinds.Number)
        {
            if (node.Second == 0 && node.First == 0) return false;
            predecessor = Number(_rules.NumberOf(term) - 1);
            return true;
        }
        if (node.Kind != Kinds.Apply) return false;
        Node function = _rules.Term(node.First);
        if (function.Kind != Kinds.Constant || function.First != SuccessorName) return false;
        predecessor = node.Second;
        return true;
    }

    /// <summary>Whether this is a number, or the constant for zero.</summary>
    public bool IsNumber(int term, out BigInteger value)
    {
        Node node = _rules.Term(term);
        value = node.Kind == Kinds.Number ? _rules.NumberOf(term) : default;
        return node.Kind == Kinds.Number || (node.Kind == Kinds.Constant && node.First == ZeroName);
    }
}
