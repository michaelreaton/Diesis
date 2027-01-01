// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text;
using Diesis.Rules;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo;

/// <summary>Answers the questions of a check about types with the rules, so that the interpreter has little left to do. Nothing is proved about this class. What it says wrongly is refused by <see cref="Core"/>.</summary>
public sealed class Answers
{
    private const int Definition = 1, Theorem = 2, Opaque = 3;

    private readonly Core _core;
    private readonly Trees _trees;
    private readonly Steps _steps;
    private readonly Search _search;

    // Names, by their value.
    private readonly Dictionary<int, int> _names = [];
    private readonly Dictionary<int, int> _nameValues = [];

    // Pairs, by the value, and for levels by the term, too. The new ones go when the terms go.
    private readonly PairTable _expressions = new(), _newExpressions = new();
    private readonly Dictionary<int, int> _levels = [], _levelLists = [], _levelTerms = [];
    private readonly List<(Dictionary<int, int> Table, int Key)> _new = [];
    private int _read;
    private int _keptLargeNumbers;
    private readonly int _successor, _ofBytes;
    private bool _hasTexts;

    /// <summary>How many declarations the rules have answered for, and how many the interpreter has checked alone.</summary>
    public int Answered { get; private set; }
    public Dictionary<string, int> Refused { get; } = [];
    internal int KeptLevelFacts => _steps.LevelFacts.Count;
    internal Core Core => _core;
    internal Steps Steps => _steps;
    /// <summary>The pair of a value that is a term.</summary>
    internal int PairOf(int value) => Expression(value);

    /// <param name="mostTerms">A declaration for which the search needs more new terms is for the interpreter alone.</param>
    public Answers(Core core, Trees trees, int mostTerms = Steps.MostTerms)
    {
        (_core, _trees) = (core, trees);
        _steps = new Steps(core, mostTerms);
        _search = new Search(_steps);
        int nat = trees.Tree(1, trees.Tree(0), trees.Text("Nat"));
        _successor = trees.Tree(1, nat, trees.Text("succ"));
        _ofBytes = trees.Tree(1, trees.Tree(1, trees.Tree(0), trees.Text("String")), trees.Text("ofByteArray"));
        Keep();
    }

    /// <summary>What was made for one declaration is no longer needed. This comes before the rules drop it.</summary>
    private void Drop()
    {
        _search.Forget(_keptLargeNumbers);
        DropPairs();
    }

    private void DropPairs()
    {
        foreach (var (table, key) in _new) table.Remove(key);
        _newExpressions.Clear();
        _new.Clear();
    }

    private void Keep()
    {
        _steps.Keep();
        _keptLargeNumbers = _steps.LargeNumberCount;
        _newExpressions.MoveTo(_expressions);
        _new.Clear();
    }

    /// <summary>What was made since the last <see cref="Keep"/> goes, here and in the rules.</summary>
    private void GiveUp()
    {
        Drop();
        _core.Release();
    }

    /// <summary>What this makes stays. If there is no term for a part of it, or it is too large for the search or too deep for the stack, nothing of it stays, and the answer is zero.</summary>
    /// <remarks>What has been declared is read only through this. What gets any further would stop the search at each declaration from now on.</remarks>
    private T? Stays<T>(Func<T> make) where T : struct
    {
        try
        {
            T made = make();
            Keep();
            return made;
        }
        catch (Exception stop) when (stop is NoAnswerException or InsufficientExecutionStackException)
        {
            GiveUp();
            return null;
        }
    }

    /// <summary>The interpreter has checked the declaration alone.</summary>
    /// <returns>Zero, or the reason why it does not accept it.</returns>
    public int Declare(int declaration)
    {
        Drop();
        return _core.Declare(declaration);
    }

    /// <summary>Whether the declaration is accepted with answers of the rules. If not, nothing has changed.</summary>
    public bool TryDeclare(int declaration)
    {
        _at = declaration;
        int tag = _trees.Tag(declaration);
        if (tag is not (Definition or Theorem or Opaque)) return false;
        string reason, where = "";
        try
        {
            ReadConstants();
            _steps.LevelFacts.KeepAsked(_steps);
            int constant = _trees.Part(declaration, 0);
            // A definition is needed again when it is declared, and a type always.
            int type = Expression(_trees.Part(constant, 2));
            int value = tag == Definition ? Expression(_trees.Part(declaration, 1)) : 0;
            Keep();
            if (tag != Definition) value = Expression(_trees.Part(declaration, 1));
            _steps.Top = 0;
            if (Check(declaration, type, value, out reason))
            {
                Answered++;
                return true;
            }
        }
        catch (NoAnswerException refusal)
        {
            reason = refusal.Message;
            if (Trace != null) where = string.Join(" < ", new System.Diagnostics.StackTrace(refusal).GetFrames().Take(7).Select(x => x.GetMethod()?.Name));
        }
        catch (InsufficientExecutionStackException)
        {
            reason = "too deep";
        }
        Refused[reason] = Refused.GetValueOrDefault(reason) + 1;
        Trace?.WriteLine($"  {NameText(_trees.Part(_trees.Part(declaration, 0), 0))}: {reason}, terms {_steps.NewTermCount} facts {_core.FactCount} {where}");
        GiveUp();
        _steps.LevelFacts.ForgetNotes();
        return false;
    }

    private bool Check(int declaration, int type, int value, out string reason)
    {
        int typeTerm = _core.PairAt(type).Term, valueTerm = _core.PairAt(value).Term;
        int hasType = _search.Infer(typeTerm, true);
        int sort = _core.Fact(hasType).Right;
        int isSort = _search.ReduceFully(sort);
        int reduced = _steps.After(isSort, sort);
        if (_steps.Kind(reduced) != Kinds.Sort) { reason = "the type is no type"; return false; }
        int valueHasType = _search.Infer(valueTerm, true);
        int other = _core.Fact(valueHasType).Right;
        int same = _search.Equal(other, typeTerm);
        if (!Search.IsEqual(same)) { reason = "the value has another type"; return false; }
        if (Trace != null && _steps.NewTermCount + _core.FactCount > 1 << 18) Trace.WriteLine($"  terms {_steps.NewTermCount} facts {_core.FactCount} {NameText(_trees.Part(_trees.Part(declaration, 0), 0))}");
        int level = FromLevel(_core.Term(reduced).First);
        (_walked, _walkedNow) = (0, _walkedNow + 1);
        int typeAt = Walk(typeTerm), valueAt = Walk(valueTerm);
        // This has to come before the rules drop the pairs.
        Drop();
        if (!_core.Adopt(declaration, hasType, isSort, valueHasType, same, type, level, value, _walk, _walked, typeAt, valueAt)) { reason = "the interpreter refuses the declaration with these answers"; return false; }
        reason = "";
        return true;
    }

    // The walk through the type and the value, and for each term where it is in the walk of the last declaration that came to it.
    private Place[] _walk = new Place[1 << 12];
    private (int Walk, int At)[] _places = new (int, int)[1 << 12];
    private int _walked, _walkedNow;

    /// <summary>Goes through this term, its parts first. Says at which step it comes to it.</summary>
    private int Walk(int term)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        if (term >= _places.Length) Array.Resize(ref _places, Math.Max(term + 1, _places.Length * 2));
        if (_places[term].Walk == _walkedNow) return _places[term].At;
        var n = _core.Term(term);
        (int a, int b, int c) = n.Kind switch
        {
            Kinds.Apply or Kinds.Lambda or Kinds.ForAll or Kinds.Maximum or Kinds.ImpredicativeMaximum or Kinds.Levels => (Walk(n.First), Walk(n.Second), 0),
            Kinds.Constant => (0, Walk(n.Second), 0),
            Kinds.Sort or Kinds.Successor => (Walk(n.First), 0, 0),
            Kinds.Let => (Walk(n.First), Walk(n.Second), Walk(n.Third)),
            Kinds.Projection => (0, 0, Walk(n.Third)),
            _ => (0, 0, 0),
        };
        if (_walked == _walk.Length) Array.Resize(ref _walk, _walked * 2);
        _walk[_walked] = new Place(term, a, b, c);
        _places[term] = (_walkedNow, _walked);
        return _walked++;
    }

    private int ValueOf(int pair) => _core.PairAt(pair).Value;

    // ---- what is declared

    /// <summary>The rules get to know what has been declared since the last time.</summary>
    private void ReadConstants()
    {
        if (_core.Unread() < 0) return;
        int first = _trees.Part(_core.Environment(), 0);
        if (first == _read) return;
        List<(int Name, int Levels, int Type, int Body, int Constant, (int RightSide, int Levels)[] Rules)> read = [];
        for (int list = first; list != _read && _trees.Tag(list) == 1; list = _trees.Part(list, 1))
        {
            int constant = _trees.Part(list, 0), declared = _trees.Part(constant, 0), name = Name(_trees.Part(declared, 0));
            // A constant without a type is not known to the search. A definition without a value is only never unfolded.
            (int levels, int type) = Stays(() => (Parameters(_trees.Part(declared, 1)), Expression(_trees.Part(declared, 2)))) ?? default;
            int body = _trees.Tag(constant) == 1 ? StaysAsPair(_trees.Part(constant, 1)) : 0;
            read.Add((name, levels, type, body, constant, _trees.Tag(constant) == 5 ? [.. _trees.Items(_trees.Part(constant, 4)).Select(rule => Stays(() => (Expression(_trees.Part(rule, 3)), RuleLevels(rule))) ?? default)] : []));
        }
        List<(int Name, int Table, int[] Fields)> structures = [];
        int tables = _trees.Part(_core.Environment(), 1);
        for (int list = tables; list != _readTables && _trees.Tag(list) == 1; list = _trees.Part(list, 1))
        {
            int table = _trees.Part(list, 0);
            structures.Add((Name(_trees.Part(table, 0)), table, [.. _trees.Items(_trees.Part(_trees.Part(table, 5), 0)).Select(StaysAsPair)]));
        }
        _readTables = tables;
        _read = first;
        foreach (var (name, levels, type, body, constant, rules) in read)
        {
            int value = _nameValues[name];
            if (type == 0) { _core.Skip(); continue; }
            if (!_core.Learn(name, levels, type, body)) throw new InvalidOperationException("The rules do not take a constant.");
            int number = _core.Constant(name).Operation;
            if (number is > 0 and < 15) _steps.Operations[name] = number - 1;
            _steps.Constants[name] = new KnownConstant
            {
                Name = name,
                Type = _core.PairAt(type).Term,
                Value = body == 0 ? -1 : _core.PairAt(body).Term,
                Parameters = [.. _trees.Items(_trees.Part(_trees.Part(constant, 0), 1)).ConvertAll(Name)],
                Levels = levels,
                Kind = body == 0 ? ConstantKind.Other : ConstantKind.Definition,
                Height = Height(constant),
            };
            Shape(_steps.Constants.Known(name), constant, rules);
        }
        for (int i = 0; i < structures.Count; i++)
        {
            var (name, table, fields) = structures[i];
            if (_steps.Constants[name] is not { } known || !_core.LearnProjections(name, i)) continue;
            (known.HasProjections, known.Projections, known.Constructors) = (true, fields, [Name(_trees.Part(table, 3))]);
        }
        foreach (KnownConstant recursor in _families) recursor.Family = _steps.Constants[recursor.Rules[0].Constructor]?.Family ?? 0;
        _families.Clear();
        foreach (var (name, _, _, _, _, _) in read) _hasTexts |= _nameValues[name] == _ofBytes;
        if (_hasTexts && _steps.StringName == 0)
        {
            int value = _trees.Part(_ofBytes, 0), name = Name(value);
            _core.UseName(name);
            if (_core.Used(20) == name) (_steps.StringName, _steps.BytesOfText) = (name, BytesOfText);
            Keep();
        }
        foreach (var (name, _, _, _, _, _) in read) if (_nameValues[name] == _successor || _steps.SuccessorName != 0) Use();
    }

    /// <summary>The pair of this term, which is the first field of the first field of a text, and the pair of the list of the bytes of the text.</summary>
    private (int Field, int List) BytesOfText(int term)
    {
        Node outer = _core.Term(term), inner = _core.Term(outer.Third);
        int text = _trees.Part(_nameValues[_core.Term(inner.Third).First], 1), first = _trees.Number(0);
        int field = _trees.Tree(9, _nameValues[outer.First], first, _trees.Tree(9, _nameValues[inner.First], first, _trees.Tree(8, _trees.Tree(1, text))));
        int noLevels = _trees.Tree(0), zero = _trees.Tree(1, _trees.Tree(0), noLevels);
        int Constant(int levels, params string[] names) => _trees.Tree(3, names.Aggregate(_trees.Tree(0), (before, name) => _trees.Tree(1, before, _trees.Text(name))), levels);
        int Apply(int function, int argument) => _trees.Tree(4, function, argument);
        int type = Constant(noLevels, "UInt8"), ofNumber = Constant(noLevels, "UInt8", "ofNat"), cons = Apply(Constant(zero, "List", "cons"), type), list = Apply(Constant(zero, "List", "nil"), type);
        byte[] bytes = Encoding.UTF8.GetBytes(_trees.TextOf(text));
        for (int i = bytes.Length - 1; i >= 0; i--) list = Apply(Apply(cons, Apply(ofNumber, _trees.Tree(8, _trees.Tree(0, _trees.Number(bytes[i]))))), list);
        return (Expression(field), Expression(Apply(Apply(Constant(zero, "Array", "mk"), type), list)));
    }

    /// <summary>Where to tell of every declaration that the interpreter has to check alone, and of every large search.</summary>
    internal TextWriter? Trace { get; init; }
    private int _at = -1;
    /// <summary>Where the check has stopped. Only for the trace, and a block has no name of its own.</summary>
    internal string At() => (_trees.Tag(_at) is Definition or Theorem or Opaque ? NameText(_trees.Part(_trees.Part(_at, 0), 0)) : "another declaration") + $", {_steps.NewTermCount} terms";

    private string NameText(int name) => _trees.Tag(name) == 0 ? "" : NameText(_trees.Part(name, 0)) + "." + (_trees.Tag(name) == 1 ? _trees.TextOf(_trees.Part(name, 1)) : _core.GetNumber(_trees.Part(name, 1)).ToString());

    private int _readTables = -1;

    /// <summary>The pair of a value that is a term, or zero.</summary>
    private int StaysAsPair(int value) => Stays(() => Expression(value)) ?? 0;

    /// <summary>The list of these level parameters, as levels.</summary>
    private int Parameters(int names)
    {
        List<int> parameters = _trees.Items(names);
        int levels = _steps.NoLevels;
        for (int i = parameters.Count - 1; i >= 0; i--) levels = _steps.Levels(_steps.Parameter(Name(parameters[i])), levels);
        return levels;
    }

    /// <summary>The levels that a rule of a quotient has for the constructor.</summary>
    private int RuleLevels(int rule) => _trees.Tag(_trees.Part(rule, 2)) == 2 ? LevelList(_trees.Part(_trees.Part(rule, 2), 0)) : 0;

    /// <summary>What the search has to know of a family, a constructor or a recursor.</summary>
    private void Shape(KnownConstant known, int constant, (int RightSide, int Levels)[] right)
    {
        int Small(int part) => (int)_core.GetNumber(_trees.Part(constant, part));
        switch (_trees.Tag(constant))
        {
            case 3:
                known.Kind = ConstantKind.Family;
                int marks = _trees.Part(constant, 1), end = known.Type;
                known.HasEta = _trees.Tag(_trees.Part(marks, 0)) == 1;
                while (_core.Term(end).Kind == Kinds.ForAll) end = _core.Term(end).Second;
                if (_core.Term(end).Kind != Kinds.Sort) break;
                known.EndSort = end;
                known.IsProposition = _core.Term(_core.Term(end).First).Kind == Kinds.Zero;
                break;
            case 4:
                known.Kind = ConstantKind.Constructor;
                (known.LeadingParameters, known.Fields, known.Family) = (Small(1), Small(2), Name(_trees.Part(constant, 3)));
                break;
            case 5:
                known.Kind = ConstantKind.Recursor;
                (known.Major, known.Leading, known.LooksAtNoFields) = (Small(1), Small(2), _trees.Tag(_trees.Part(constant, 3)) == 1);
                List<int> rules = _trees.Items(_trees.Part(constant, 4));
                known.Rules = new KnownRule[rules.Count];
                for (int i = 0; i < rules.Count; i++)
                {
                    int fields = (int)_core.GetNumber(_trees.Part(rules[i], 1)), body = _core.PairAt(right[i].RightSide).Term;
                    for (int j = 0; j < known.Leading + fields; j++) body = _core.Term(body).Second;
                    known.Rules[i] = new KnownRule { Constructor = Name(_trees.Part(rules[i], 0)), Fields = fields, RightSide = right[i].RightSide, Body = body, Levels = right[i].Levels };
                }
                // The constructors may stand behind the recursor in the list.
                if (rules.Count > 0) _families.Add(known);
                break;
        }
    }

    private readonly List<KnownConstant> _families = [];

    private int _used;

    /// <summary>The rules get to know the names of numbers and of true and false.</summary>
    private void Use()
    {
        if (_used == 5) return;
        int nat = _trees.Part(_successor, 0), truth = _trees.Tree(1, _trees.Tree(0), _trees.Text("Bool"));
        _used = 0;
        foreach (int value in (int[])[nat, _trees.Tree(1, nat, _trees.Text("zero")), _successor, _trees.Tree(1, truth, _trees.Text("true")), _trees.Tree(1, truth, _trees.Text("false"))])
        {
            int name = Name(value);
            _core.UseName(name);
            switch (Enumerable.Range(15, 5).FirstOrDefault(i => _core.Used(i) == name))
            {
                case 15: _steps.NatName = name; break;
                case 16: _steps.ZeroName = name; break;
                case 17: _steps.SuccessorName = name; break;
                case 18: _steps.True = _steps.Constant(name, _steps.NoLevels); break;
                case 19: _steps.False = _steps.Constant(name, _steps.NoLevels); break;
                default: continue;
            }
            _used++;
        }
        Keep();
    }

    /// <summary>How late a definition is unfolded, as Lean says it with at most 32 bits. It only says where to look first.</summary>
    private long Height(int constant)
    {
        if (_trees.Tag(constant) != 1) return 0;
        int hint = _trees.Part(constant, 2);
        return _trees.Tag(hint) switch { 0 => -1, 1 => long.MaxValue, _ => (long)BigInteger.Min(_core.GetNumber(_trees.Part(hint, 0)), uint.MaxValue) };
    }

    private int Name(int value)
    {
        if (_names.TryGetValue(value, out int name)) return name;
        name = _core.AddName(value);
        _names[value] = name;
        _nameValues[name] = value;
        return name;
    }

    // ---- terms from values

    private int Pair(int value, int term, int first = 0, int second = 0, int third = 0)
    {
        int pair = NewPair(value, term, first, second, third);
        _newExpressions.Add(value, pair);
        return pair;
    }

    private int Pair(Dictionary<int, int> table, int value, int term, int first = 0, int second = 0)
    {
        int pair = NewPair(value, term, first, second, 0);
        table[value] = pair;
        _new.Add((table, value));
        if (table == _levels && _levelTerms.TryAdd(term, pair)) _new.Add((_levelTerms, term));
        return pair;
    }

    private int NewPair(int value, int term, int first, int second, int third)
    {
        int pair = _core.AddPair(value, term, first, second, third);
        return pair != 0 ? pair : throw new InvalidOperationException("The rules do not take a pair.");
    }

    private int TermOf(int pair) => _core.PairAt(pair).Term;

    private int SmallNumber(int value)
    {
        BigInteger number = _core.GetNumber(value);
        return number < 1 << 24 ? (int)number : throw new NoAnswerException("a number is too large");
    }

    private int Expression(int value)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        int pair = _newExpressions.Find(value);
        if (pair != 0 || (pair = _expressions.Find(value)) != 0) return pair;
        int a, b, c, inner;
        switch (_trees.Tag(value))
        {
            case 0:
                a = _trees.Part(value, 0);
                return Pair(value, _steps.Bound(SmallNumber(a)), a);
            case 2:
                a = Level(_trees.Part(value, 0));
                return Pair(value, _steps.Sort(TermOf(a)), a);
            case 3:
                a = _trees.Part(value, 0);
                b = LevelList(_trees.Part(value, 1));
                return Pair(value, _steps.Constant(Name(a), TermOf(b)), a, b);
            case 4:
                (a, b) = (Expression(_trees.Part(value, 0)), Expression(_trees.Part(value, 1)));
                return Pair(value, _steps.Apply(TermOf(a), TermOf(b)), a, b);
            case 5 or 6:
                (a, b) = (Expression(_trees.Part(value, 0)), Expression(_trees.Part(value, 1)));
                return Pair(value, _steps.Binder(_trees.Tag(value) == 5 ? Kinds.Lambda : Kinds.ForAll, TermOf(a), TermOf(b)), a, b);
            case 7:
                (a, b, c) = (Expression(_trees.Part(value, 0)), Expression(_trees.Part(value, 1)), Expression(_trees.Part(value, 2)));
                return Pair(value, _steps.Let(TermOf(a), TermOf(b), TermOf(c)), a, b, c);
            case 8:
                inner = _trees.Part(value, 0);
                if (_trees.Tag(inner) == 1)
                {
                    b = _trees.Part(inner, 0);
                    a = _trees.Tree(0);
                    return Pair(value, _steps.Text(Name(_trees.Tree(1, a, b))), inner, b, a);
                }
                if (_trees.Tag(inner) != 0) throw new NoAnswerException("no term for these bytes");
                a = _trees.Part(inner, 0);
                return Pair(value, _steps.Number(_core.GetNumber(a)), inner, a);
            case 9:
                (a, b, c) = (_trees.Part(value, 0), _trees.Part(value, 1), Expression(_trees.Part(value, 2)));
                return Pair(value, _steps.Projection(Name(a), SmallNumber(b), TermOf(c)), a, b, c);
            default:
                throw new NoAnswerException("a free variable");
        }
    }

    private int Level(int value)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        if (_levels.TryGetValue(value, out int pair)) return pair;
        int a, b;
        switch (_trees.Tag(value))
        {
            case 0:
                return Pair(_levels, value, _steps.Zero);
            case 1:
                a = Level(_trees.Part(value, 0));
                return Pair(_levels, value, _steps.Successor(TermOf(a)), a);
            case 4:
                a = _trees.Part(value, 0);
                return Pair(_levels, value, _steps.Parameter(Name(a)), a);
            default:
                (a, b) = (Level(_trees.Part(value, 0)), Level(_trees.Part(value, 1)));
                return Pair(_levels, value, _steps.Maximum(_trees.Tag(value) == 2 ? Kinds.Maximum : Kinds.ImpredicativeMaximum, TermOf(a), TermOf(b)), a, b);
        }
    }

    private int LevelList(int value)
    {
        if (_levelLists.TryGetValue(value, out int pair)) return pair;
        if (_trees.Tag(value) == 0) return Pair(_levelLists, value, _steps.NoLevels);
        (int a, int b) = (Level(_trees.Part(value, 0)), LevelList(_trees.Part(value, 1)));
        return Pair(_levelLists, value, _steps.Levels(TermOf(a), TermOf(b)), a, b);
    }

    // ---- values from terms

    private int FromLevel(int term)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        if (_levelTerms.TryGetValue(term, out int pair)) return pair;
        var n = _core.Term(term);
        int a, b;
        switch (n.Kind)
        {
            case Kinds.Zero:
                return Pair(_levels, _trees.Tree(0), term);
            case Kinds.Successor:
                a = FromLevel(n.First);
                return Pair(_levels, _trees.Tree(1, ValueOf(a)), term, a);
            case Kinds.Maximum or Kinds.ImpredicativeMaximum:
                (a, b) = (FromLevel(n.First), FromLevel(n.Second));
                return Pair(_levels, _trees.Tree(n.Kind == Kinds.Maximum ? 2 : 3, ValueOf(a), ValueOf(b)), term, a, b);
            case Kinds.Parameter:
                a = _nameValues[n.First];
                return Pair(_levels, _trees.Tree(4, a), term, a);
            default:
                throw new NoAnswerException("no level");
        }
    }
}
