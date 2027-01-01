// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Steps of reduction. Each one goes on from <c>before</c>, a fact that says what <c>term</c> reduces to so far, or 0 if nothing has happened yet.</summary>
public sealed partial class Steps
{
    /// <summary>The numbers of the calculations that compare.</summary>
    private const int AreEqualNumbers = 4, IsAtMostNumber = 5;

    /// <summary>One reduction after the other.</summary>
    public int InTurn(int first, int second)
    {
        if (first == 0) return second;
        return second == 0 ? first : Must(_rules.InTurn(first, second));
    }

    /// <summary>A lambda gets its arguments, as many as it takes.</summary>
    public int Beta(int before, int term)
    {
        int from = After(before, term), arguments = ArgumentCount(from), body = Head(from), count = 0;
        for (; count < arguments; count++)
        {
            Node node = _rules.Term(body);
            if (node.Kind != Kinds.Lambda) break;
            body = node.Second;
        }
        if (count == 0) Must(0);
        // An application reads like a list of values.
        int with = Substitute(body, WithoutLast(from, arguments - count), count, false);
        return Must(_rules.Beta(before, from, count, with, WithLastArguments(After(with, body), from, arguments - count)));
    }

    public int LetValue(int before, int term)
    {
        int from = After(before, term);
        Node node = _rules.Term(from);
        int values = Values(node.Second, NoValues);
        return Must(_rules.LetValue(before, from, values, Substitute(node.Third, values, 1, false)));
    }

    /// <summary>The head of an application reduces.</summary>
    public int Applied(int before, int term, int headReduces)
    {
        int from = After(before, term), arguments = ArgumentCount(from);
        return Must(_rules.Applied(before, from, arguments, headReduces, WithLastArguments(Right(headReduces), from, arguments)));
    }

    /// <summary>The definition at the head gets its value.</summary>
    public int Unfold(int before, int term)
    {
        int from = After(before, term), head = Head(from), value = Constants.Known(_rules.Term(head).First).Value;
        int with = SubstituteLevels(value, head);
        return Must(_rules.Unfold(before, from, with, WithLastArguments(AfterLevels(with, value), from, ArgumentCount(from))));
    }

    // ---- numbers

    /// <summary>A number becomes zero or a successor.</summary>
    public int NumberOpens(int before, int term)
    {
        int from = After(before, term);
        BigInteger value = _rules.NumberOf(from);
        return Must(_rules.NumberOpens(before, from, value.IsZero ? Constant(ZeroName, NoLevels) : Apply(Constant(SuccessorName, NoLevels), Number(value - 1))));
    }

    /// <summary>For the first field of the first field of a text: the pair of this term, and the pair of the list of the bytes.</summary>
    public Func<int, (int Field, int List)>? BytesOfText { get; set; }

    /// <summary>The first field of the first field of a text becomes the list of its bytes. The answer is zero if the rules do not know texts.</summary>
    /// <param name="reduces">What the outer projection looks at reduces to the first field of the text.</param>
    public int TextOpens(int before, int term, int reduces)
    {
        if (BytesOfText is null) return 0;
        int from = After(before, term);
        Node node = _rules.Term(from);
        (int field, int list) = BytesOfText(Projection(node.First, node.Second, After(reduces, node.Third)));
        return _rules.TextOpens(before, from, reduces, field, list);
    }

    /// <summary>The successor of a number becomes a number.</summary>
    /// <param name="reduces">What the argument reduces to.</param>
    public int SuccessorOfNumber(int before, int term, int reduces)
    {
        int from = After(before, term);
        IsNumber(After(reduces, _rules.Term(from).Second), out BigInteger value);
        return Must(_rules.Successor(before, from, reduces, Number(value + 1)));
    }

    /// <summary>A calculation with two numbers.</summary>
    public int Calculate(int before, int term, int leftReduces, int rightReduces)
    {
        int from = After(before, term);
        Node node = _rules.Term(from), function = _rules.Term(node.First);
        int operation = Operations[_rules.Term(function.First).First];
        if (operation is AreEqualNumbers or IsAtMostNumber)
        {
            BigInteger left = _rules.NumberOf(After(leftReduces, function.Second)), right = _rules.NumberOf(After(rightReduces, node.Second));
            bool holds = operation == AreEqualNumbers ? left == right : left <= right;
            return Must(_rules.Compare(before, from, leftReduces, rightReduces, holds ? True : False));
        }
        int fact = Must(_rules.Calculate(before, from, leftReduces, rightReduces)), result = Made(Right(fact));
        // The rules have made a new term for the result. If there is one for this number already, that one is used.
        Node made = _rules.Term(result);
        int same;
        if (made.Second == 0)
        {
            uint mark = TermTable.Mark(Kinds.Number, made.First, 0);
            same = Find(mark, 0, Kinds.Number, made.First, 0);
            if (same == 0)
            {
                Enter(mark, result);
                return fact;
            }
        }
        else
        {
            BigInteger value = _rules.NumberOf(result);
            if (!_largeNumberTerms.TryGetValue(value, out same))
            {
                AddLargeNumber(value, result);
                return fact;
            }
        }
        return Must(_rules.SameNumber(fact, same));
    }

    // ---- what the environment says, once for each declaration

    // No enum: as a part of a key it would be boxed each time, and in a deep search each collection of garbage takes long.
    private const int RecursorShape = 0, ConstructorShape = 1, RuleShape = 2, ProjectionsShape = 3, FieldShape = 4, ProofShape = 5;

    private Dictionary<(int Shape, int Name, int Of), int> _shapes = [];

    private int RecursorFact(int name)
    {
        if (_shapes.TryGetValue((RecursorShape, name, 0), out int fact)) return fact;
        KnownConstant known = Constants.Known(name);
        return _shapes[(RecursorShape, name, 0)] = Must(_rules.RecursorIs(name, known.Major, known.Leading));
    }

    private int ConstructorFact(int name)
    {
        if (_shapes.TryGetValue((ConstructorShape, name, 0), out int fact)) return fact;
        KnownConstant known = Constants.Known(name);
        return _shapes[(ConstructorShape, name, 0)] = Must(_rules.ConstructorIs(name, known.LeadingParameters, known.Fields, known.Family));
    }

    private int RuleFact(int name, int constructor, out KnownRule rule)
    {
        KnownConstant known = Constants.Known(name);
        int place = known.RuleFor(constructor);
        if (place < 0) Must(0);
        rule = known.Rules[place];
        if (_shapes.TryGetValue((RuleShape, name, constructor), out int fact)) return fact;
        return _shapes[(RuleShape, name, constructor)] = Must(_rules.RuleIs(name, place, constructor, known.Leading, rule.Fields, Constants.Known(constructor).Family, rule.RightSide));
    }

    private int ProjectionsFact(int name)
    {
        if (_shapes.TryGetValue((ProjectionsShape, name, 0), out int fact)) return fact;
        KnownConstant known = Constants.Known(name);
        if (known.Projections.Length == 0 && !known.HasProjections) throw NoRule();
        int constructor = known.Constructors[0];
        return _shapes[(ProjectionsShape, name, 0)] = Must(_rules.ProjectionsAre(name, constructor, Constants.Known(constructor).LeadingParameters, known.Projections.Length, known.HasEta));
    }

    private int FieldFact(int name, int number)
    {
        if (_shapes.TryGetValue((FieldShape, name, number), out int fact)) return fact;
        return _shapes[(FieldShape, name, number)] = Must(_rules.FieldIs(name, number, Constants.Known(name).Projections[number]));
    }

    private static NoAnswerException NoRule() => new("no rule for this yet");

    // ---- recursors and projections

    /// <summary>A projection out of something that reduces to a constructor.</summary>
    public int Project(int before, int term, int reduces)
    {
        int from = After(before, term);
        Node node = _rules.Term(from);
        int made = After(reduces, node.Third);
        KnownConstant constructor = Constants.Known(_rules.Term(Head(made)).First);
        int constructorFact = ConstructorFact(constructor.Name), projections = ProjectionsFact(node.First);
        return Must(_rules.Project(before, from, reduces, constructorFact, projections, Argument(made, constructor.LeadingParameters + node.Second)));
    }

    /// <summary>Whether the rule for this constructor needs no proof that the constructor fits to the recursor.</summary>
    public bool FitsAlways(int recursor, int constructor) => (Fact(RuleFact(recursor, constructor, out _)).Number & 2) != 0;

    /// <summary>A recursor meets a constructor.</summary>
    /// <param name="reduces">What the argument that the recursor looks at reduces to.</param>
    /// <param name="fits">The proof that the constructor fits, or zero.</param>
    public int Recurse(int before, int term, int reduces, int fits)
    {
        int from = After(before, term), head = Head(from), arguments = ArgumentCount(from);
        KnownConstant recursor = Constants.Known(_rules.Term(head).First);
        int major = After(reduces, Argument(from, recursor.Major)), constructor = _rules.Term(Head(major)).First;
        int ruleFact = RuleFact(recursor.Name, constructor, out KnownRule rule);
        int values = AddArguments(NoValues, from, 0, recursor.Leading);
        values = AddArguments(values, major, ArgumentCount(major) - rule.Fields, rule.Fields);
        int withLevels = SubstituteLevels(rule.Body, head), body = AfterLevels(withLevels, rule.Body), count = recursor.Leading + rule.Fields;
        int with = count == 0 ? 0 : Substitute(body, values, count, false);
        int recursorFact = RecursorFact(recursor.Name), constructorFact = ConstructorFact(constructor);
        int to = WithLastArguments(After(with, body), from, arguments - recursor.Major - 1);
        return Must(_rules.Recurse(before, from, reduces, recursorFact, ruleFact, constructorFact, fits, withLevels, values, with, to));
    }

    /// <summary>The recursor with its arguments up to the one that it looks at.</summary>
    public int UpToMajor(int term, KnownConstant recursor) => WithoutLast(term, ArgumentCount(term) - recursor.Major - 1);

    /// <summary>The levels of the constructor, as the rule has them.</summary>
    private int LevelsInRule(KnownRule rule, KnownConstant constructor) => rule.Levels == 0 ? constructor.Levels : _rules.PairAt(rule.Levels).Term;

    /// <summary>Whether the constructor has the levels that the recursor has for it.</summary>
    public bool HasLevelsOfRule(int recursor, int made)
    {
        int constructor = _rules.Term(Head(made)).First;
        RuleFact(_rules.Term(Head(recursor)).First, constructor, out KnownRule rule);
        int levels = LevelsInRule(rule, Constants.Known(constructor));
        return AreSameLists(_rules.Term(Head(made)).Second, AfterLevels(SubstituteLevels(levels, Head(recursor)), levels));
    }

    /// <summary>The proof that a constructor fits to a recursor.</summary>
    /// <param name="term">The recursor with its arguments up to the one that it looks at.</param>
    /// <param name="made">The constructor with its arguments.</param>
    /// <param name="typed">The type of <paramref name="made"/>.</param>
    /// <param name="sameParameters">Where the facts stand that the parameters are the same.</param>
    /// <param name="sameIndices">Where the facts stand that the indices are the same.</param>
    public int Fits(int term, int made, int typed, int sameParameters, int sameIndices)
    {
        KnownConstant recursor = Constants.Known(_rules.Term(Head(term)).First), constructor = Constants.Known(_rules.Term(Head(made)).First);
        int ruleFact = RuleFact(recursor.Name, constructor.Name, out KnownRule rule);
        int levels = LevelsInRule(rule, constructor), withLevels = SubstituteLevels(levels, Head(term));
        int recursorFact = RecursorFact(recursor.Name), constructorFact = ConstructorFact(constructor.Name);
        int ruleLevels = rule.Levels == 0 ? 0 : Must(_rules.RuleLevelsAre(recursor.Name, recursor.RuleFor(constructor.Name), constructor.Name, rule.Levels));
        int sameLevels = EqualLists(_rules.Term(Head(made)).Second, AfterLevels(withLevels, levels));
        int parameters = SameArguments(WithoutLast(made, rule.Fields), WithoutLast(term, recursor.Major + 1 - constructor.LeadingParameters), constructor.LeadingParameters, sameParameters);
        int indices = SameArguments(Right(typed), WithoutLast(term, 1), recursor.Major - recursor.Leading, sameIndices);
        return Must(_rules.Fits(term, made, recursorFact, ruleFact, constructorFact, typed, ruleLevels, withLevels, sameLevels, parameters, indices));
    }

    /// <summary>The last so many arguments of both terms are equal by these facts. The first fact is about the first one of them.</summary>
    private int SameArguments(int left, int right, int count, int facts)
    {
        if (left == right || count == 0) return 0;
        int start = PushApplications(left, right, count), fact = 0;
        for (int i = 0; i < count; i++) fact = Must(_rules.EqualLast(fact, Slots[start + i], Slots[start + count + i], Slots[facts + i]));
        Top = start;
        return fact;
    }

    /// <summary>Puts both applications with one argument, with two and so on into the next free places, up to the whole ones: first the left ones, then the right ones.</summary>
    private int PushApplications(int left, int right, int count)
    {
        int start = Top;
        Top += 2 * count;
        for (int i = count - 1; i >= 0; i--)
        {
            (Slots[start + i], Slots[start + count + i]) = (left, right);
            (left, right) = (_rules.Term(left).First, _rules.Term(right).First);
        }
        return start;
    }

    // ---- something that is no constructor becomes one

    /// <summary>The constructor with the parameters that this type has.</summary>
    public int MakeFrom(int type, int constructor)
    {
        int start = PushArguments(type);
        int made = ApplyAll(Constant(constructor, _rules.Term(Head(type)).Second), start, start + Constants.Known(constructor).LeadingParameters);
        Top = start;
        return made;
    }

    /// <summary>The constructor with the projections out of this term.</summary>
    private int MakeFromProjections(int type, int constructor, int family, int term)
    {
        int made = MakeFrom(type, constructor);
        for (int i = 0; i < Constants.Known(constructor).Fields; i++) made = Apply(made, Projection(family, i, term));
        return made;
    }

    /// <summary>A proof becomes the only constructor, which has no fields.</summary>
    public int BecomesConstructor(int term, KnownConstant recursor, int typed, int reduces, int to, int toTyped, int same, int isProposition)
    {
        int constructor = recursor.Rules[0].Constructor;
        int ruleFact = RuleFact(recursor.Name, constructor, out _), constructorFact = ConstructorFact(constructor);
        return Must(_rules.BecomesConstructor(term, ruleFact, constructorFact, typed, reduces, to, toTyped, same, isProposition, SameLevels(Right(isProposition), Zero).AtMost));
    }

    /// <summary>A value of a structure becomes the constructor with its projections.</summary>
    public int BecomesExpanded(int term, KnownConstant recursor, int typed, int reduces)
    {
        int type = After(reduces, Right(typed)), family = _rules.Term(Head(type)).First, constructor = recursor.Rules[0].Constructor;
        int ruleFact = RuleFact(recursor.Name, constructor, out _), constructorFact = ConstructorFact(constructor), projections = ProjectionsFact(family);
        return Must(_rules.BecomesExpanded(term, ruleFact, constructorFact, projections, typed, reduces, MakeFromProjections(type, constructor, family, term)));
    }
}
