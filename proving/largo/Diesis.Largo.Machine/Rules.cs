// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis.Rules;

/// <summary>Terms, and facts about them. Every fact comes from a rule that looks at the facts and terms it is given.</summary>
/// <remarks>
/// The methods may be called in any order and with any numbers. One that finds something wrong answers 0 and changes nothing.
/// Which rule to try, which term is the result and where an equal term already stands is for the caller to find out: here it is only checked.
/// </remarks>
public sealed partial class Rules
{
    private const int MostLoose = 1 << 24;

    private Node[] _nodes = new Node[1 << 16];
    private int _nodeCount = 1;
    private int _nodesKept = 1;

    private Fact[] _facts = new Fact[1 << 16];
    private int _factCount = 1;

    // What the levels of a constant make of a term, for terms that stay. These facts stay, too, and have negative numbers.
    private Fact[] _levelFacts = new Fact[1 << 10];
    private int _levelFactCount;

    private BigInteger[] _numbers = new BigInteger[16];
    private int _numberCount;
    private int _numbersKept;

    private Constant[] _constants = new Constant[256];

    // One substitution at a time: 1 with values, 2 with levels.
    private int _session;
    private int _subject;
    private int _valueCount;
    private int[] _values = new int[64];
    private Row[] _rows = new Row[1 << 10];
    private int _rowCount = 1;

    private int _numberType, _zeroName, _successorName, _true, _textType, _false;

    public int NodeCount => _nodeCount;

    public int FactCount => _factCount;

    /// <summary>The term with this number, or one of no kind.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Node Term(int term) => (uint)term < (uint)_nodeCount ? _nodes[term] : default;

    /// <summary>The fact with this number, or one that says nothing.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Fact Fact(int fact) => (uint)fact < (uint)_factCount ? _facts[fact] : default;

    /// <summary>The fact with this negative number, or one that says nothing.</summary>
    public Fact LevelFact(int fact) => (uint)~fact < (uint)_levelFactCount ? _levelFacts[~fact] : default;

    public Constant Constant(int name) => (uint)name < (uint)_constants.Length ? _constants[name] : default;

    // ---- terms

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Add(int kind, int loose, int parameters, int first, int second, int third, int fresh)
    {
        if (loose > MostLoose) return 0;
        if (_nodeCount == _nodes.Length)
        {
            var more = new Node[_nodes.Length * 2];
            Array.Copy(_nodes, more, _nodeCount);
            _nodes = more;
        }
        _nodes[_nodeCount] = new Node(kind | parameters | loose << 6, first, second, third, fresh);
        return _nodeCount++;
    }

    private static int Larger(int first, int second) => first < second ? second : first;

    public int AddBound(int index) => index < 0 || index >= MostLoose ? 0 : Add(Kinds.Bound, index + 1, 0, index, 0, 0, 0);

    public int AddFree(int index, int type)
    {
        Node node = Term(type);
        return index < 0 || index == int.MaxValue || !IsTerm(node.Kind) || node.Loose != 0 || node.Fresh > index ? 0 : Add(Kinds.Free, 0, node.Parameters, index, type, 0, index + 1);
    }

    public int AddSort(int level)
    {
        Node node = Term(level);
        return IsLevel(node.Kind) ? Add(Kinds.Sort, 0, node.Parameters, level, 0, 0, 0) : 0;
    }

    public int AddConstant(int name, int levels)
    {
        Node node = Term(levels);
        return node.Kind is Kinds.Levels or Kinds.NoLevels ? Add(Kinds.Constant, 0, node.Parameters, name, levels, 0, 0) : 0;
    }

    public int AddApply(int function, int argument)
    {
        Node first = Term(function), second = Term(argument);
        if (!IsTerm(first.Kind) || !IsTerm(second.Kind)) return 0;
        int count = first.Kind == Kinds.Apply ? first.Third + 1 : 1;
        if (count < 1) return 0;
        return Add(Kinds.Apply, Larger(first.Loose, second.Loose), first.Parameters | second.Parameters, function, argument, count, Larger(first.Fresh, second.Fresh));
    }

    /// <summary>A lambda, or a type of functions.</summary>
    public int AddBinder(bool lambda, int type, int body)
    {
        Node first = Term(type), second = Term(body);
        if (!IsTerm(first.Kind) || !IsTerm(second.Kind)) return 0;
        return Add(lambda ? Kinds.Lambda : Kinds.ForAll, Larger(first.Loose, second.Loose - 1), first.Parameters | second.Parameters, type, body, 0, Larger(first.Fresh, second.Fresh));
    }

    public int AddLet(int type, int value, int body)
    {
        Node first = Term(type), second = Term(value), third = Term(body);
        if (!IsTerm(first.Kind) || !IsTerm(second.Kind) || !IsTerm(third.Kind)) return 0;
        return Add(Kinds.Let, Larger(Larger(first.Loose, second.Loose), third.Loose - 1), first.Parameters | second.Parameters | third.Parameters, type, value, body, Larger(Larger(first.Fresh, second.Fresh), third.Fresh));
    }

    public int AddProjection(int name, int index, int of)
    {
        Node node = Term(of);
        return index < 0 || !IsTerm(node.Kind) ? 0 : Add(Kinds.Projection, node.Loose, node.Parameters, name, index, of, node.Fresh);
    }

    /// <summary>A number that is not negative. Large ones stand in a list of their own.</summary>
    public int AddNumber(BigInteger value)
    {
        if (value.Sign < 0) return 0;
        if (value <= int.MaxValue) return Add(Kinds.Number, 0, 0, (int)value, 0, 0, 0);
        return HasRoom(value) ? Add(Kinds.Number, 0, 0, Push(value), 1, 0, 0) : 0;
    }

    private int Push(BigInteger value)
    {
        if (_numberCount == _numbers.Length)
        {
            var more = new BigInteger[_numbers.Length * 2];
            Array.Copy(_numbers, more, _numberCount);
            _numbers = more;
        }
        _numbers[_numberCount] = value;
        return _numberCount++;
    }

    public int AddNoValues() => Add(Kinds.NoValues, 0, 0, 0, 0, 0, 0);

    /// <summary>One value more behind a list.</summary>
    public int AddValues(int rest, int value)
    {
        Node first = Term(rest), second = Term(value);
        if (first.Kind is not (Kinds.Values or Kinds.NoValues) || !IsTerm(second.Kind) || second.Loose != 0 || first.Third == int.MaxValue) return 0;
        return Add(Kinds.Values, 0, first.Parameters | second.Parameters, rest, value, first.Third + 1, Larger(first.Fresh, second.Fresh));
    }

    public int AddZero() => Add(Kinds.Zero, 0, 0, 0, 0, 0, 0);

    public int AddParameter(int name) => Add(Kinds.Parameter, 0, 32, name, 0, 0, 0);

    public int AddSuccessor(int level)
    {
        Node node = Term(level);
        return IsLevel(node.Kind) ? Add(Kinds.Successor, 0, node.Parameters, level, 0, 0, 0) : 0;
    }

    public int AddMaximum(bool impredicative, int left, int right)
    {
        Node first = Term(left), second = Term(right);
        return IsLevel(first.Kind) && IsLevel(second.Kind) ? Add(impredicative ? Kinds.ImpredicativeMaximum : Kinds.Maximum, 0, first.Parameters | second.Parameters, left, right, 0, 0) : 0;
    }

    public int AddNoLevels() => Add(Kinds.NoLevels, 0, 0, 0, 0, 0, 0);

    public int AddLevels(int first, int rest)
    {
        Node level = Term(first), others = Term(rest);
        return IsLevel(level.Kind) && others.Kind is Kinds.Levels or Kinds.NoLevels && others.Third != int.MaxValue ? Add(Kinds.Levels, 0, level.Parameters | others.Parameters, first, rest, others.Third + 1, 0) : 0;
    }

    /// <summary>One assumption more: that this parameter is zero, or that it is not.</summary>
    public int AddAssumption(bool zero, int parameter, int others)
    {
        if (Term(parameter).Kind != Kinds.Parameter || !IsAssumptions(Term(others).Kind)) return 0;
        return Add(zero ? Kinds.IsZero : Kinds.IsPositive, 0, 0, parameter, others, 0, 0);
    }

    private static bool IsTerm(int kind) => kind >= Kinds.Bound && kind <= Kinds.Projection;

    private static bool IsLevel(int kind) => kind >= Kinds.Zero && kind <= Kinds.Parameter;

    private static bool IsAssumptions(int kind) => kind is Kinds.NoLevels or Kinds.IsZero or Kinds.IsPositive;

    // ---- a substitution, one line after the other

    /// <summary>Begins to put the last so many values of a list, or arguments of an application, in the place of the innermost variables.</summary>
    public bool BeginValues(int subject, int count)
    {
        _session = 0;
        _rowCount = 1;
        Node node = Term(subject);
        if (node.Kind is not (Kinds.Values or Kinds.Apply) || count < 1 || count > node.Third || count > MostLoose) return false;
        if (count > _values.Length) _values = new int[Larger(count, _values.Length * 2)];
        int at = subject;
        for (int i = 0; i < count; i++)
        {
            Node next = Term(at);
            if (next.Kind is not (Kinds.Values or Kinds.Apply) || Term(next.Second).Loose != 0) return false;
            _values[i] = next.Second;
            at = next.First;
        }
        _subject = subject;
        _valueCount = count;
        _session = 1;
        return true;
    }

    /// <summary>Begins to put the levels of a constant in the place of its parameters.</summary>
    public bool BeginLevels(int constant)
    {
        _session = 0;
        _rowCount = 1;
        Node node = Term(constant);
        if (node.Kind != Kinds.Constant || !HasRightLevels(node)) return false;
        _subject = constant;
        _session = 2;
        return true;
    }

    private bool HasRightLevels(Node constant)
    {
        Constant declared = Constant(constant.First);
        return declared.Kind != Declared.Nothing && Term(declared.Levels).Third == Term(constant.Second).Third;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Value(int index) => (uint)index < (uint)_valueCount ? _values[index] : 0;

    /// <summary>What a part becomes, by the line that says it, or 0.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Part(int term, int offset, int row)
    {
        Node node = Term(term);
        if (node.Loose <= offset) return term;
        if (node.Kind == Kinds.Bound) return Value(node.First - offset);
        if ((uint)row >= (uint)_rowCount) return 0;
        Row line = _rows[row];
        return line.Term == term && line.Offset == offset ? line.Result : 0;
    }

    /// <summary>The line that a term becomes this one, by the lines about its parts. The answer is the number of the line, or 0.</summary>
    public int Row(int term, int offset, int first, int second, int third, int result)
    {
        if (_session != 1 || offset < 0 || offset >= MostLoose) return 0;
        Node from = Term(term), to = Term(result);
        bool right;
        if (from.Kind == Kinds.Bound) right = from.First >= offset && result != 0 && result == Value(from.First - offset);
        else if (from.Kind != to.Kind) right = false;
        else if (from.Kind == Kinds.Apply) right = to.First == Part(from.First, offset, first) && to.Second == Part(from.Second, offset, second);
        else if (from.Kind is Kinds.Lambda or Kinds.ForAll) right = to.First == Part(from.First, offset, first) && to.Second == Part(from.Second, offset + 1, second);
        else if (from.Kind == Kinds.Let) right = to.First == Part(from.First, offset, first) && to.Second == Part(from.Second, offset, second) && to.Third == Part(from.Third, offset + 1, third);
        else if (from.Kind == Kinds.Projection) right = to.First == from.First && to.Second == from.Second && to.Third == Part(from.Third, offset, third);
        else right = false;
        return right ? AddRow(term, offset, result) : 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int AddRow(int term, int offset, int result)
    {
        if (_rowCount == _rows.Length)
        {
            var more = new Row[_rows.Length * 2];
            Array.Copy(_rows, more, _rowCount);
            _rows = more;
        }
        _rows[_rowCount] = new Row(term, offset, result);
        return _rowCount++;
    }

    /// <summary>The level that the constant of this substitution has for a parameter, or 0.</summary>
    private int LevelFor(int name)
    {
        Node constant = Term(_subject);
        int names = Constant(constant.First).Levels;
        int levels = constant.Second;
        int count = Term(names).Third;
        for (int i = 0; i < count; i++)
        {
            Node left = Term(names), right = Term(levels);
            if (Term(left.First).First == name) return right.First;
            names = left.Second;
            levels = right.Second;
        }
        return 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int LevelPart(int term, int row)
    {
        Node node = Term(term);
        if (node.Parameters == 0) return term;
        if (node.Kind == Kinds.Parameter) return LevelFor(node.First);
        if ((uint)row >= (uint)_rowCount) return 0;
        Row line = _rows[row];
        return line.Term == term ? line.Result : 0;
    }

    /// <summary>The line that a term or level becomes this one with the levels of the constant.</summary>
    public int LevelRow(int term, int first, int second, int third, int result)
    {
        if (_session != 2) return 0;
        Node from = Term(term), to = Term(result);
        bool right;
        if (from.Kind != to.Kind) right = false;
        else if (from.Kind is Kinds.Apply or Kinds.Lambda or Kinds.ForAll or Kinds.Maximum or Kinds.ImpredicativeMaximum or Kinds.Levels) right = to.First == LevelPart(from.First, first) && to.Second == LevelPart(from.Second, second);
        else if (from.Kind is Kinds.Sort or Kinds.Successor) right = to.First == LevelPart(from.First, first);
        else if (from.Kind == Kinds.Constant) right = to.First == from.First && to.Second == LevelPart(from.Second, second);
        else if (from.Kind == Kinds.Let) right = to.First == LevelPart(from.First, first) && to.Second == LevelPart(from.Second, second) && to.Third == LevelPart(from.Third, third);
        else if (from.Kind == Kinds.Projection) right = to.First == from.First && to.Second == from.Second && to.Third == LevelPart(from.Third, third);
        else right = false;
        return right ? AddRow(term, 0, result) : 0;
    }

    /// <summary>The fact that this line has shown.</summary>
    public int End(int row)
    {
        if ((uint)row >= (uint)_rowCount || row == 0) return 0;
        Row line = _rows[row];
        if (line.Offset != 0) return 0;
        if (_session == 1) return Say(Says.WithValues | _valueCount << 5, line.Term, line.Result, _subject);
        return _session == 2 ? Say(Says.WithLevels, line.Term, line.Result, _subject) : 0;
    }

    /// <summary>This fact about the levels of a constant stays from now on, if its terms do and the constant is declared.</summary>
    /// <returns>Its number among those that stay, which is negative, or 0.</returns>
    public int KeepLevelFact(int fact)
    {
        Fact with = Fact(fact);
        if (with.Kind != Says.WithLevels || with.Left >= _nodesKept || with.Right >= _nodesKept || with.Subject >= _nodesKept) return 0;
        if (Constant(Term(with.Subject).First).Kind == Declared.Nothing) return 0;
        if (_levelFactCount == _levelFacts.Length)
        {
            var more = new Fact[_levelFacts.Length * 2];
            Array.Copy(_levelFacts, more, _levelFactCount);
            _levelFacts = more;
        }
        _levelFacts[_levelFactCount] = with;
        return ~_levelFactCount++;
    }

    /// <summary>The term with the last so many values of the subject, as this fact says it, or 0.</summary>
    private int WithValues(int fact, int term, int subject, int count)
    {
        if (Term(term).Loose == 0) return term;
        Fact with = Fact(fact);
        return with.Kind == Says.WithValues && with.Number == count && with.Left == term && with.Subject == subject ? with.Right : 0;
    }

    private int WithLevels(int fact, int term, int constant)
    {
        if (Term(term).Parameters == 0) return term;
        Fact with = fact < 0 ? LevelFact(fact) : Fact(fact);
        return with.Kind == Says.WithLevels && with.Left == term && with.Subject == constant ? with.Right : 0;
    }

    // ---- facts

    private int Say(int info, int left, int right, int subject)
    {
        if (_factCount == _facts.Length)
        {
            var more = new Fact[_facts.Length * 2];
            Array.Copy(_facts, more, _factCount);
            _facts = more;
        }
        _facts[_factCount] = new Fact(info, left, right, subject);
        return _factCount++;
    }

    /// <summary>One step more behind a reduction, or a first one.</summary>
    private int Step(int before, int from, int to)
    {
        if (before == 0) return Say(Says.Reduces, from, to, 0);
        Fact fact = Fact(before);
        return fact.Kind == Says.Reduces && fact.Right == from ? Say(Says.Reduces, fact.Left, to, 0) : 0;
    }

    /// <summary>What the term reduces to by this fact. Without a fact that is the term itself.</summary>
    private int Reduced(int fact, int term)
    {
        if (fact == 0) return term;
        Fact reduces = Fact(fact);
        return reduces.Kind == Says.Reduces && reduces.Left == term ? reduces.Right : 0;
    }

    private bool Same(int fact, int left, int right)
    {
        if (left == 0 || right == 0) return false;
        if (fact == 0) return left == right;
        Fact equal = Fact(fact);
        return equal.Kind == Says.Equal && equal.Left == left && equal.Right == right;
    }

    /// <summary>What is applied when the last so many arguments are taken off, or 0.</summary>
    private int Function(int term, int arguments)
    {
        if (arguments < 0 || arguments > Arguments(term)) return 0;
        for (int i = 0; i < arguments; i++) term = Term(term).First;
        return term;
    }

    private int Arguments(int term)
    {
        Node node = Term(term);
        return node.Kind == Kinds.Apply ? node.Third : 0;
    }

    private int Head(int term) => Function(term, Arguments(term));

    /// <summary>What stands under so many binders of this kind, or 0.</summary>
    private int Under(int kind, int term, int binders)
    {
        for (int i = 0; i < binders; i++)
        {
            Node node = Term(term);
            if (node.Kind != kind) return 0;
            term = node.Second;
        }
        return term;
    }

    /// <summary>Whether the last so many arguments of both are the same terms.</summary>
    private bool SameArguments(int left, int right, int count)
    {
        if (count < 0 || count > Arguments(left) || count > Arguments(right)) return false;
        for (int i = 0; i < count; i++)
        {
            Node first = Term(left), second = Term(right);
            if (first.Second != second.Second) return false;
            left = first.First;
            right = second.First;
        }
        return true;
    }

    // ---- reduction

    public int InTurn(int first, int second)
    {
        Fact then = Fact(second);
        return then.Kind == Says.Reduces && first != 0 ? Step(first, then.Left, then.Right) : 0;
    }

    /// <summary>So many lambdas take their arguments. The arguments behind them stay.</summary>
    public int Beta(int before, int from, int lambdas, int with, int to)
    {
        int rest = Arguments(from) - lambdas;
        if (lambdas < 1 || !SameArguments(from, to, rest)) return 0;
        int redex = Function(from, rest);
        int result = WithValues(with, Under(Kinds.Lambda, Function(redex, lambdas), lambdas), redex, lambdas);
        return result != 0 && result == Function(to, rest) ? Step(before, from, to) : 0;
    }

    public int LetValue(int before, int from, int values, int with)
    {
        Node node = Term(from);
        if (node.Kind != Kinds.Let || !IsOneValue(values, node.Second)) return 0;
        int result = WithValues(with, node.Third, values, 1);
        return result == 0 ? 0 : Step(before, from, result);
    }

    private bool IsOneValue(int values, int value)
    {
        Node node = Term(values);
        return node.Kind == Kinds.Values && node.Third == 1 && node.Second == value;
    }

    /// <summary>What is applied reduces, and its last so many arguments stay.</summary>
    public int Applied(int before, int from, int arguments, int reduces, int to)
    {
        if (reduces == 0 || !SameArguments(from, to, arguments)) return 0;
        int result = Reduced(reduces, Function(from, arguments));
        return result != 0 && result == Function(to, arguments) ? Step(before, from, to) : 0;
    }

    public int Unfold(int before, int from, int with, int to)
    {
        int arguments = Arguments(from);
        if (!SameArguments(from, to, arguments)) return 0;
        int head = Function(from, arguments);
        Node node = Term(head);
        Constant constant = Constant(node.First);
        if (node.Kind != Kinds.Constant || constant.Kind != Declared.Definition || !HasRightLevels(node)) return 0;
        int result = WithLevels(with, constant.Value, head);
        return result != 0 && result == Function(to, arguments) ? Step(before, from, to) : 0;
    }

    private bool IsNumber(Node node) => node.Kind == Kinds.Number || (node.Kind == Kinds.Constant && node.First == _zeroName && _zeroName != 0 && Term(node.Second).Kind == Kinds.NoLevels);

    /// <summary>The value of a number, or of the constructor for zero.</summary>
    private BigInteger ValueOf(Node node) => node.Kind != Kinds.Number ? BigInteger.Zero : node.Second == 0 ? node.First : (uint)node.First < (uint)_numberCount ? _numbers[node.First] : BigInteger.Zero;

    /// <summary>The value of a number, or zero.</summary>
    public BigInteger NumberOf(int term) => ValueOf(Term(term));

    private bool IsConstant(int term, int name)
    {
        Node node = Term(term);
        return node.Kind == Kinds.Constant && node.First == name && name != 0 && Term(node.Second).Kind == Kinds.NoLevels;
    }

    /// <summary>A number becomes the constructor that it stands for.</summary>
    public int NumberOpens(int before, int from, int to)
    {
        Node node = Term(from), result = Term(to);
        if (node.Kind != Kinds.Number) return 0;
        BigInteger value = ValueOf(node);
        if (value.IsZero) return IsConstant(to, _zeroName) ? Step(before, from, to) : 0;
        Node less = Term(result.Second);
        return result.Kind == Kinds.Apply && IsConstant(result.First, _successorName) && less.Kind == Kinds.Number && ValueOf(less) + 1 == value ? Step(before, from, to) : 0;
    }

    /// <summary>The first field of the first field of a text becomes the list of its bytes. The interpreter decides which list that is.</summary>
    /// <param name="reduces">What the outer projection looks at reduces to the first field of the text.</param>
    /// <param name="field">The pair of the projection out of that.</param>
    /// <param name="list">The pair of the list.</param>
    public int TextOpens(int before, int from, int reduces, int field, int list)
    {
        Pair opened = PairAt(field), bytes = PairAt(list);
        Node node = Term(from), same = Term(opened.Term);
        if (node.Kind != Kinds.Projection || same.Kind != Kinds.Projection || same.First != node.First || same.Second != node.Second || same.Third != Reduced(reduces, node.Third) || Term(bytes.Term).Kind != Kinds.Apply) return 0;
        return _largo.Opens(opened.Value, bytes.Value) ? Step(before, from, bytes.Term) : 0;
    }

    public int Successor(int before, int from, int reduces, int to)
    {
        Node node = Term(from), result = Term(to);
        if (node.Kind != Kinds.Apply || !IsConstant(node.First, _successorName)) return 0;
        Node argument = Term(Reduced(reduces, node.Second));
        return IsNumber(argument) && result.Kind == Kinds.Number && ValueOf(result) == ValueOf(argument) + 1 ? Step(before, from, to) : 0;
    }

    /// <summary>Which calculation this is, if it is one with two arguments, or 0.</summary>
    private int Operation(int term)
    {
        Node node = Term(term);
        Node inner = Term(node.First);
        Node head = Term(inner.First);
        return node.Kind == Kinds.Apply && inner.Kind == Kinds.Apply && head.Kind == Kinds.Constant && Term(head.Second).Kind == Kinds.NoLevels ? Constant(head.First).Operation : 0;
    }

    /// <summary>A comparison of two numbers.</summary>
    public int Compare(int before, int from, int left, int right, int to)
    {
        Node node = Term(from);
        int operation = Operation(from);
        Node first = Term(Reduced(left, Term(node.First).Second)), second = Term(Reduced(right, node.Second));
        if (operation is not (5 or 6) || !IsNumber(first) || !IsNumber(second)) return 0;
        BigInteger p = ValueOf(first), q = ValueOf(second);
        return IsConstant(to, (operation == 5 ? p == q : p <= q) ? _true : _false) ? Step(before, from, to) : 0;
    }

    /// <summary>A calculation with two numbers. The result becomes a new term, also if there is one with this number.</summary>
    /// <remarks>It looks at the size of a product when it has it, and .NET throws where one needs more than 2,147,483,584 bits. So nobody should ask for a very large one.</remarks>
    public int Calculate(int before, int from, int left, int right)
    {
        Node node = Term(from);
        int operation = Operation(from);
        Node first = Term(Reduced(left, Term(node.First).Second)), second = Term(Reduced(right, node.Second));
        if (operation is 0 or 5 or 6 || !IsNumber(first) || !IsNumber(second)) return 0;
        if (before != 0 && (Fact(before).Kind != Says.Reduces || Fact(before).Right != from)) return 0;
        int result = AddNumber(Result(operation, ValueOf(first), ValueOf(second)));
        return result == 0 ? 0 : Step(before, from, result);
    }

    /// <summary>A reduction to a number ends in another term with this number, too.</summary>
    public int SameNumber(int reduces, int to)
    {
        Fact fact = Fact(reduces);
        Node first = Term(fact.Right), second = Term(to);
        return fact.Kind == Says.Reduces && first.Kind == Kinds.Number && second.Kind == Kinds.Number && ValueOf(first) == ValueOf(second) ? Say(Says.Reduces, fact.Left, to, 0) : 0;
    }

    /// <summary>Whether the number has at most 128 MiB, the largest size that the kernel of Lean takes. It is far below the one of .NET, where not every calculation has a known end.</summary>
    private static bool HasRoom(BigInteger value) => value.GetBitLength() <= 1 << 30;

    /// <summary>The result, or a negative number where none is given. It never gives a power or a shift that the kernel of Lean refuses for its size.</summary>
    private static BigInteger Result(int operation, BigInteger p, BigInteger q)
    {
        switch (operation)
        {
            case 1: return p + q;
            case 2: return p > q ? p - q : BigInteger.Zero;
            case 3: return p * q;
            case 4:
                // The kernel of Lean refuses such an exponent, even for the powers of zero and one.
                if (q > uint.MaxValue) return BigInteger.MinusOne;
                if (p <= BigInteger.One) return q.IsZero ? BigInteger.One : p;
                return q <= 1 << 24 && ((p.GetBitLength() >> 5) + 1) * (int)q <= 1 << 24 ? BigInteger.Pow(p, (int)q) : BigInteger.MinusOne;
            case 7: return q.IsZero ? BigInteger.Zero : p / q;
            case 8: return q.IsZero ? p : p % q;
            case 9: return BigInteger.GreatestCommonDivisor(p, q);
            case 10: return HasRoom(p) && HasRoom(q) ? p & q : BigInteger.MinusOne;
            case 11: return HasRoom(p) && HasRoom(q) ? p | q : BigInteger.MinusOne;
            case 12: return HasRoom(p) && HasRoom(q) ? p ^ q : BigInteger.MinusOne;
            case 13:
                if (p.IsZero) return BigInteger.Zero;
                return q <= 1 << 24 && p.GetBitLength() <= 1 << 29 ? p << (int)q : BigInteger.MinusOne;
            case 14: return q > int.MaxValue ? BigInteger.Zero : p >> (int)q;
            default: return BigInteger.MinusOne;
        }
    }

    // ---- types

    private static int Typed(bool all) => all ? Says.HasType : Says.WouldHaveType;

    /// <summary>The type of a sort, a variable, a constant or a number.</summary>
    public int Leaf(int term, bool all, int with, int type)
    {
        Node node = Term(term), is_ = Term(type);
        bool right;
        if (node.Kind == Kinds.Sort) right = is_.Kind == Kinds.Sort && IsSuccessor(is_.First, node.First);
        else if (node.Kind == Kinds.Free) right = type == node.Second;
        else if (node.Kind == Kinds.Constant) right = HasRightLevels(node) && type != 0 && type == WithLevels(with, Constant(node.First).Type, term);
        else if (node.Kind == Kinds.Number) right = IsConstant(type, _numberType);
        else if (node.Kind == Kinds.Text) right = IsConstant(type, _textType);
        else right = false;
        return right ? Say(Typed(all), term, type, 0) : 0;
    }

    private bool IsSuccessor(int level, int of)
    {
        Node node = Term(level);
        return node.Kind == Kinds.Successor && node.First == of;
    }

    /// <summary>The type of this term reduces to a sort.</summary>
    public int IsType(int typed, int reduces)
    {
        Fact fact = Fact(typed);
        Node sort = Term(Reduced(reduces, fact.Right));
        if (sort.Kind != Kinds.Sort) return 0;
        if (fact.Kind == Says.HasType) return Say(Says.IsType, fact.Left, sort.First, 0);
        return fact.Kind == Says.WouldHaveType ? Say(Says.WouldBeType, fact.Left, sort.First, 0) : 0;
    }

    /// <summary>What has a type would also have it if nobody looked at the parts.</summary>
    public int Weaken(int fact)
    {
        Fact strong = Fact(fact);
        if (strong.Kind == Says.HasType) return Say(Says.WouldHaveType, strong.Left, strong.Right, 0);
        return strong.Kind == Says.IsType ? Say(Says.WouldBeType, strong.Left, strong.Right, 0) : 0;
    }

    /// <summary>A function, before its arguments are looked at. From then on, its type has places for the arguments that it has got.</summary>
    public int BeginSpine(int typed, int reduces)
    {
        Fact fact = Fact(typed);
        int type = Reduced(reduces, fact.Right);
        if (type == 0) return 0;
        if (fact.Kind == Says.HasType) return Say(Says.Spine, fact.Left, type, 0);
        return fact.Kind == Says.WouldHaveType ? Say(Says.WouldBeSpine, fact.Left, type, 0) : 0;
    }

    public int NextArgument(int spine, int applied, int argument, int same, int with)
    {
        Fact fact = Fact(spine), typed = Fact(argument);
        Node type = Term(fact.Right), node = Term(applied);
        if (fact.Kind != Says.Spine || fact.Number >= MostLoose || type.Kind != Kinds.ForAll || node.Kind != Kinds.Apply || node.First != fact.Left || typed.Kind != Says.HasType || typed.Left != node.Second) return 0;
        int domain = WithValues(with, type.First, fact.Left, fact.Number);
        return Same(same, typed.Right, domain) ? Say(Says.Spine | fact.Number + 1 << 5, applied, type.Second, 0) : 0;
    }

    /// <summary>So many arguments at once, without a look at them.</summary>
    public int SkipArguments(int spine, int applied, int count)
    {
        Fact fact = Fact(spine);
        if (fact.Kind != Says.WouldBeSpine || count > MostLoose - fact.Number || Function(applied, count) != fact.Left) return 0;
        int type = Under(Kinds.ForAll, fact.Right, count);
        return type == 0 ? 0 : Say(Says.WouldBeSpine | fact.Number + count << 5, applied, type, 0);
    }

    /// <summary>The type of the function with the arguments that it has got. There has to be one: before that, its type is only reduced.</summary>
    public int EndSpine(int spine, int with)
    {
        Fact fact = Fact(spine);
        int type = WithValues(with, fact.Right, fact.Left, fact.Number);
        if (fact.Number == 0 || type == 0 || fact.Kind is not (Says.Spine or Says.WouldBeSpine)) return 0;
        return Say(Typed(fact.Kind == Says.Spine), fact.Left, type, 0);
    }

    /// <summary>A fact about a term with values, as one about the term under binders. The values are variables, or this is of no use.</summary>
    public int OpenTyped(int typed, int term, int withTerm, int type, int withType, int values)
    {
        Fact fact = Fact(typed);
        int count = Term(values).Third;
        if (Term(values).Kind != Kinds.Values || WithValues(withTerm, term, values, count) != fact.Left || fact.Left == 0 || WithValues(withType, type, values, count) != fact.Right) return 0;
        if (fact.Kind == Says.HasType) return Say(Says.OpenHasType, term, type, values);
        return fact.Kind == Says.WouldHaveType ? Say(Says.OpenWouldHaveType, term, type, values) : 0;
    }

    public int OpenType(int isType, int term, int with, int values)
    {
        Fact fact = Fact(isType);
        if (Term(values).Kind != Kinds.Values || fact.Left == 0 || WithValues(with, term, values, Term(values).Third) != fact.Left) return 0;
        if (fact.Kind == Says.IsType) return Say(Says.OpenIsType, term, fact.Right, values);
        return fact.Kind == Says.WouldBeType ? Say(Says.OpenWouldBeType, term, fact.Right, values) : 0;
    }

    /// <summary>Whether the last value of a list is the next free variable, with the domain of this binder as its type.</summary>
    /// <param name="fresh">A number above all free variables of what stands around it.</param>
    private bool Binds(Node values, int domain, int fresh, int with)
    {
        Node variable = Term(values.Second), others = Term(values.First);
        if (values.Kind != Kinds.Values || variable.Kind != Kinds.Free || others.Kind is not (Kinds.Values or Kinds.NoValues)) return false;
        return variable.First == Larger(fresh, others.Fresh) && WithValues(with, domain, values.First, others.Third) == variable.Second;
    }

    /// <summary>One lambda around a term under binders.</summary>
    public int LambdaTyped(int body, int lambda, int type, int domain, int with)
    {
        Fact fact = Fact(body);
        Node values = Term(fact.Subject), node = Term(lambda), result = Term(type);
        bool all = fact.Kind == Says.OpenHasType;
        if ((!all && fact.Kind != Says.OpenWouldHaveType) || node.Kind != Kinds.Lambda || result.Kind != Kinds.ForAll || node.Second != fact.Left || result.Second != fact.Right || result.First != node.First) return 0;
        if (!Binds(values, node.First, node.Fresh, with) || result.Fresh > Term(values.Second).First) return 0;
        if (all && !IsTypeFact(domain, Says.IsType, Term(values.Second).Second)) return 0;
        Node others = Term(values.First);
        if (result.Loose > others.Third) return 0;
        return others.Kind == Kinds.NoValues ? Say(Typed(all), lambda, type, 0) : Say(fact.Info, lambda, type, values.First);
    }

    private bool IsTypeFact(int fact, int kind, int term)
    {
        Fact isType = Fact(fact);
        return isType.Kind == kind && isType.Left == term;
    }

    /// <summary>One type of functions around a type under binders.</summary>
    public int ForAllTyped(int body, int term, int domain, int with, int level, int sort)
    {
        Fact fact = Fact(body);
        Node values = Term(fact.Subject), node = Term(term), result = Term(level);
        bool all = fact.Kind == Says.OpenIsType;
        if ((!all && fact.Kind != Says.OpenWouldBeType) || node.Kind != Kinds.ForAll || node.Second != fact.Left || !Binds(values, node.First, node.Fresh, with)) return 0;
        if (!IsTypeFact(domain, all ? Says.IsType : Says.WouldBeType, Term(values.Second).Second)) return 0;
        if (result.Kind != Kinds.ImpredicativeMaximum || result.First != Fact(domain).Right || result.Second != fact.Right) return 0;
        if (Term(values.First).Kind != Kinds.NoValues) return Say(fact.Info, term, level, values.First);
        Node type = Term(sort);
        return type.Kind == Kinds.Sort && type.First == level ? Say(Typed(all), term, sort, 0) : 0;
    }

    public int LetTyped(int term, int domain, int value, int same, int values, int with, int body)
    {
        Node node = Term(term);
        Fact fact = Fact(body), typed = Fact(value);
        if (node.Kind != Kinds.Let || !IsOneValue(values, node.Second) || fact.Kind is not (Says.HasType or Says.WouldHaveType) || fact.Left == 0 || WithValues(with, node.Third, values, 1) != fact.Left) return 0;
        if (fact.Kind == Says.HasType && (!IsTypeFact(domain, Says.IsType, node.First) || typed.Kind != Says.HasType || typed.Left != node.Second || !Same(same, typed.Right, node.First))) return 0;
        return Say(fact.Info, term, fact.Right, 0);
    }

    // ---- equalities

    public int TurnRound(int same)
    {
        Fact fact = Fact(same);
        return fact.Kind == Says.Equal ? Say(Says.Equal, fact.Right, fact.Left, 0) : 0;
    }

    /// <summary>Two terms are equal if what they reduce to is.</summary>
    public int EqualReduced(int left, int leftReduces, int right, int rightReduces, int same)
        => IsTerm(Term(left).Kind) && IsTerm(Term(right).Kind) && Same(same, Reduced(leftReduces, left), Reduced(rightReduces, right)) ? Say(Says.Equal, left, right, 0) : 0;

    private bool SameLevel(int left, int right, int atMost, int atLeast)
    {
        if (left == right) return true;
        Fact first = Fact(atMost), second = Fact(atLeast);
        return first.Info == Says.AtMost && first.Left == left && first.Right == right && Term(first.Subject).Kind == Kinds.NoLevels
            && second.Info == Says.AtMost && second.Left == right && second.Right == left && Term(second.Subject).Kind == Kinds.NoLevels;
    }

    public int EqualSorts(int left, int right, int atMost, int atLeast)
    {
        Node first = Term(left), second = Term(right);
        return first.Kind == Kinds.Sort && second.Kind == Kinds.Sort && SameLevel(first.First, second.First, atMost, atLeast) ? Say(Says.Equal, left, right, 0) : 0;
    }

    /// <summary>Two lists of levels are the same if the first ones are and the others are.</summary>
    public int EqualLevels(int left, int right, int atMost, int atLeast, int others)
    {
        Node first = Term(left), second = Term(right);
        return first.Kind == Kinds.Levels && second.Kind == Kinds.Levels && SameLevel(first.First, second.First, atMost, atLeast) && AreSameLevels(others, first.Second, second.Second) ? Say(Says.SameLevels, left, right, 0) : 0;
    }

    private bool AreSameLevels(int fact, int left, int right)
    {
        if (left == right) return true;
        Fact same = Fact(fact);
        return same.Kind == Says.SameLevels && same.Left == left && same.Right == right;
    }

    public int EqualConstants(int left, int right, int levels)
    {
        Node first = Term(left), second = Term(right);
        return first.Kind == Kinds.Constant && second.Kind == Kinds.Constant && first.First == second.First && AreSameLevels(levels, first.Second, second.Second) ? Say(Says.Equal, left, right, 0) : 0;
    }

    public int EqualApplications(int left, int right, int functions, int arguments)
    {
        Node first = Term(left), second = Term(right);
        return first.Kind == Kinds.Apply && second.Kind == Kinds.Apply && Same(functions, first.First, second.First) && Same(arguments, first.Second, second.Second) ? Say(Says.Equal, left, right, 0) : 0;
    }

    public int EqualProjections(int left, int right, int same)
    {
        Node first = Term(left), second = Term(right);
        return first.Kind == Kinds.Projection && second.Kind == Kinds.Projection && first.First == second.First && first.Second == second.Second && Same(same, first.Third, second.Third) ? Say(Says.Equal, left, right, 0) : 0;
    }

    /// <summary>An equality of two terms with values, as one of the terms under binders. For lambdas, both have to have the same type.</summary>
    public int OpenEqual(int same, bool lambdas, int leftTyped, int rightTyped, int sameTypes, int left, int withLeft, int right, int withRight, int values)
    {
        Node list = Term(values);
        if (list.Kind != Kinds.Values || !IsTerm(Term(left).Kind) || !IsTerm(Term(right).Kind)) return 0;
        int first = WithValues(withLeft, left, values, list.Third), second = WithValues(withRight, right, values, list.Third);
        if (!Same(same, first, second)) return 0;
        if (!lambdas) return Say(Says.OpenEqual, left, right, values);
        if (first != second)
        {
            Fact one = Fact(leftTyped), other = Fact(rightTyped);
            if (one.Kind != Says.HasType || other.Kind != Says.HasType || one.Left != first || other.Left != second || !Same(sameTypes, one.Right, other.Right)) return 0;
        }
        return Say(Says.OpenLambdas, left, right, values);
    }

    /// <summary>One binder around both sides. The variable has the type on the right.</summary>
    public int EqualBinders(int bodies, int left, int right, int domains, int withLeft, int withRight)
    {
        Fact fact = Fact(bodies);
        Node values = Term(fact.Subject), first = Term(left), second = Term(right);
        int kind = fact.Kind == Says.OpenEqual ? Kinds.ForAll : fact.Kind == Says.OpenLambdas ? Kinds.Lambda : -1;
        if (first.Kind != kind || second.Kind != kind || first.Second != fact.Left || second.Second != fact.Right || !Binds(values, second.First, Larger(first.Fresh, second.Fresh), withRight)) return 0;
        Node variable = Term(values.Second), others = Term(values.First);
        if (!Same(domains, WithValues(withLeft, first.First, values.First, others.Third), variable.Second)) return 0;
        return others.Kind == Kinds.NoValues ? Say(Says.Equal, left, right, 0) : Say(fact.Info, left, right, values.First);
    }

    /// <summary>A lambda equals a term that gives the same for a new variable.</summary>
    public int EqualByEta(int lambda, int other, int typed, int reduces, int domains, int values, int withBody, int applied, int bodies, int bodyTyped, int withType, int types)
    {
        Node first = Term(lambda), second = Term(other), list = Term(values), node = Term(applied);
        Node variable = Term(list.Second);
        Fact has = Fact(typed), body = Fact(bodyTyped);
        int head = Term(Head(other)).Kind;
        if (first.Kind != Kinds.Lambda || head is Kinds.Bound or Kinds.Lambda or Kinds.Let || !IsTerm(head) || has.Kind is not (Says.HasType or Says.WouldHaveType) || has.Left != other) return 0;
        Node type = Term(Reduced(reduces, has.Right));
        if (type.Kind != Kinds.ForAll || !Same(domains, type.First, first.First) || !IsOneValue(values, list.Second) || variable.Kind != Kinds.Free || variable.Second != first.First) return 0;
        if (variable.First != Larger(first.Fresh, second.Fresh) || type.Fresh > variable.First || node.Kind != Kinds.Apply || node.First != other || node.Second != list.Second) return 0;
        int opened = WithValues(withBody, first.Second, values, 1);
        if (!Same(bodies, opened, applied) || body.Kind != Says.HasType || body.Left != opened) return 0;
        return Same(types, body.Right, WithValues(withType, type.Second, values, 1)) ? Say(Says.Equal, lambda, other, 0) : 0;
    }

    private bool IsProof(int term, int typed, int isProposition, int atMostZero)
    {
        Fact has = Fact(typed), type = Fact(isProposition);
        if (has.Kind is not (Says.HasType or Says.WouldHaveType) || has.Left != term || type.Kind is not (Says.IsType or Says.WouldBeType) || type.Left != has.Right) return false;
        if (Term(type.Right).Kind == Kinds.Zero) return true;
        Fact zero = Fact(atMostZero);
        return zero.Info == Says.AtMost && zero.Left == type.Right && Term(zero.Right).Kind == Kinds.Zero && Term(zero.Subject).Kind == Kinds.NoLevels;
    }

    public int EqualProofs(int left, int leftTyped, int leftProposition, int leftZero, int right, int rightTyped, int rightProposition, int rightZero)
        => IsProof(left, leftTyped, leftProposition, leftZero) && IsProof(right, rightTyped, rightProposition, rightZero) ? Say(Says.Equal, left, right, 0) : 0;

    public int EqualNumbers(int left, int right)
    {
        Node first = Term(left), second = Term(right);
        return IsNumber(first) && IsNumber(second) && ValueOf(first) == ValueOf(second) ? Say(Says.Equal, left, right, 0) : 0;
    }

    /// <summary>A number equals a successor if the number before it equals what the successor is of.</summary>
    public int EqualSuccessors(int number, int before, int successor, int same)
    {
        Node first = Term(number), less = Term(before), second = Term(successor);
        if (first.Kind != Kinds.Number || less.Kind != Kinds.Number || second.Kind != Kinds.Apply || !IsConstant(second.First, _successorName)) return 0;
        return ValueOf(first) == ValueOf(less) + 1 && Same(same, before, second.Second) ? Say(Says.Equal, number, successor, 0) : 0;
    }

    // ---- levels

    private int AtMost(int left, int right, int plus, int assumptions) => plus is < -1000000 or > 1000000 ? 0 : Say(Says.AtMost | plus << 5, left, right, assumptions);

    public int ZeroIsLeast(int zero, int right, int plus, int assumptions)
        => Term(zero).Kind == Kinds.Zero && IsLevel(Term(right).Kind) && plus >= 0 && IsAssumptions(Term(assumptions).Kind) ? AtMost(zero, right, plus, assumptions) : 0;

    public int LevelAtMostItself(int level, int plus, int assumptions)
        => IsLevel(Term(level).Kind) && plus >= 0 && IsAssumptions(Term(assumptions).Kind) ? AtMost(level, level, plus, assumptions) : 0;

    /// <summary>A successor on the left, or on the right.</summary>
    public int SuccessorAtMost(int fact, int successor, bool onTheRight)
    {
        Fact less = Fact(fact);
        Node node = Term(successor);
        if (less.Kind != Says.AtMost || node.Kind != Kinds.Successor || node.First != (onTheRight ? less.Right : less.Left)) return 0;
        return onTheRight ? AtMost(less.Left, successor, less.Number - 1, less.Subject) : AtMost(successor, less.Right, less.Number + 1, less.Subject);
    }

    /// <summary>The larger of two levels is at most what both are. That holds for both kinds of maximum.</summary>
    public int MaximumAtMost(int first, int second, int maximum)
    {
        Fact one = Fact(first), other = Fact(second);
        Node node = Term(maximum);
        if (one.Kind != Says.AtMost || other.Info != one.Info || other.Right != one.Right || other.Subject != one.Subject || node.Kind is not (Kinds.Maximum or Kinds.ImpredicativeMaximum) || node.First != one.Left || node.Second != other.Left) return 0;
        return Say(one.Info, maximum, one.Right, one.Subject);
    }

    /// <summary>What is at most one of two levels is at most the larger one. The left one of the impredicative maximum counts only if the right one is positive.</summary>
    public int AtMostMaximum(int fact, int positive, int maximum)
    {
        Fact one = Fact(fact);
        Node node = Term(maximum);
        if (one.Kind != Says.AtMost || node.Kind is not (Kinds.Maximum or Kinds.ImpredicativeMaximum)) return 0;
        if (node.Second != one.Right && (node.First != one.Right || (node.Kind == Kinds.ImpredicativeMaximum && !IsPositive(positive, node.Second, one.Subject)))) return 0;
        return Say(one.Info, one.Left, maximum, one.Subject);
    }

    private bool IsPositive(int fact, int level, int assumptions)
    {
        Fact one = Fact(fact);
        return one.Kind == Says.AtMost && one.Number == -1 && Term(one.Left).Kind == Kinds.Zero && one.Right == level && one.Subject == assumptions;
    }

    /// <summary>The impredicative maximum is zero where its right side is.</summary>
    public int VanishingMaximum(int vanishes, int zero, int maximum)
    {
        Fact one = Fact(vanishes), rest = Fact(zero);
        Node node = Term(maximum);
        if (one.Info != Says.AtMost || Term(one.Right).Kind != Kinds.Zero || node.Kind != Kinds.ImpredicativeMaximum || node.Second != one.Left || rest.Kind != Says.AtMost || Term(rest.Left).Kind != Kinds.Zero || rest.Subject != one.Subject) return 0;
        return Say(rest.Info, maximum, rest.Right, rest.Subject);
    }

    /// <summary>A parameter that is assumed to be zero, or to be positive: so many assumptions before this one.</summary>
    public int Assumed(int assumptions, int steps, int zero, int plus)
    {
        int at = assumptions;
        for (int i = 0; i < steps; i++)
        {
            Node other = Term(at);
            if (other.Kind is not (Kinds.IsZero or Kinds.IsPositive)) return 0;
            at = other.Second;
        }
        Node node = Term(at);
        if (Term(zero).Kind != Kinds.Zero) return 0;
        if (node.Kind == Kinds.IsZero) return plus >= 0 ? AtMost(node.First, zero, plus, assumptions) : 0;
        return node.Kind == Kinds.IsPositive && plus >= -1 ? AtMost(zero, node.First, plus, assumptions) : 0;
    }

    /// <summary>What is at most zero is at most what zero is.</summary>
    public int AtMostByZero(int vanishes, int zero)
    {
        Fact one = Fact(vanishes), rest = Fact(zero);
        if (one.Info != Says.AtMost || Term(one.Right).Kind != Kinds.Zero || rest.Kind != Says.AtMost || Term(rest.Left).Kind != Kinds.Zero || rest.Subject != one.Subject) return 0;
        return Say(rest.Info, one.Left, rest.Right, rest.Subject);
    }

    /// <summary>What holds whether a parameter is zero or not, holds.</summary>
    public int EitherWay(int ifZero, int ifPositive)
    {
        Fact one = Fact(ifZero), other = Fact(ifPositive);
        Node first = Term(one.Subject), second = Term(other.Subject);
        if (one.Kind != Says.AtMost || other.Info != one.Info || other.Left != one.Left || other.Right != one.Right || first.Kind != Kinds.IsZero || second.Kind != Kinds.IsPositive || first.First != second.First || first.Second != second.Second) return 0;
        return Say(one.Info, one.Left, one.Right, first.Second);
    }
}
