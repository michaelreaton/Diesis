// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Types of terms. A fact is either about a term that has been checked completely, or it says which type the term has if it has one.</summary>
public sealed partial class Steps
{
    /// <summary>The type of a term without parts that need a type.</summary>
    public int Leaf(int term, bool all)
    {
        Node node = _rules.Term(term);
        int type, with = 0;
        switch (node.Kind)
        {
            case Kinds.Sort:
                type = Sort(Successor(node.First));
                break;
            case Kinds.Free:
                type = node.Second;
                break;
            case Kinds.Constant:
                int declared = Constants.Known(node.First).Type;
                with = SubstituteLevels(declared, term);
                type = AfterLevels(with, declared);
                break;
            case Kinds.Number:
                type = Constant(NatName, NoLevels);
                break;
            case Kinds.Text:
                if (StringName == 0) throw new NoAnswerException("no type of texts");
                type = Constant(StringName, NoLevels);
                break;
            default:
                throw new NoAnswerException("no type for this term");
        }
        return Must(_rules.Leaf(term, all, with, type));
    }

    /// <summary>The type of a term reduces to a sort.</summary>
    public int IsType(int typed, int reduces) => Must(_rules.IsType(typed, reduces));

    /// <summary>What is known of a term that was checked, for one that was not.</summary>
    public int Weaken(int typed) => _rules.Fact(typed).Kind == Says.HasType ? Must(_rules.Weaken(typed)) : typed;

    // ---- applications. A spine is a function with its first arguments, and a type that still has variables for these

    public int BeginSpine(int typed, int reduces) => Must(_rules.BeginSpine(typed, reduces));

    private int SubstituteSpine(int spine, int body)
    {
        Fact fact = _rules.Fact(spine);
        return fact.Number == 0 ? 0 : Substitute(body, fact.Left, fact.Number);
    }

    /// <summary>The type that the next argument must have.</summary>
    public int NextDomain(int spine)
    {
        int domain = _rules.Term(Right(spine)).First;
        return After(SubstituteSpine(spine, domain), domain);
    }

    public int NextArgument(int spine, int applied, int argument, int same) => Must(_rules.NextArgument(spine, applied, argument, same, SubstituteSpine(spine, _rules.Term(Right(spine)).First)));

    /// <summary>So many arguments at once, without a look at them.</summary>
    public int SkipArguments(int spine, int applied, int count) => Must(_rules.SkipArguments(spine, applied, count));

    public int EndSpine(int spine) => Must(_rules.EndSpine(spine, SubstituteSpine(spine, Right(spine))));

    // ---- binders

    /// <summary>So many binders one after the other, opened with free variables. All its places are above <see cref="Start"/>.</summary>
    private readonly record struct Tower(int Start, int Count, int Values, int Inner);

    /// <summary>The term that begins with this binder.</summary>
    private int BinderAt(Tower tower, int number) => Slots[tower.Start + number];

    /// <summary>The variables of the binders before this one.</summary>
    private int ValuesBefore(Tower tower, int number) => Slots[tower.Start + tower.Count + number];

    /// <summary>What the domain of this binder of the term becomes with the variables of the tower.</summary>
    private int OpenDomain(Tower tower, int binder, int number) => Substitute(_rules.Term(binder).First, ValuesBefore(tower, number), number);

    private Tower Open(int term, int firstVariable, int count)
    {
        int start = Top, values = NoValues;
        Top += 2 * count;
        for (int i = 0; i < count; i++)
        {
            (Slots[start + i], Slots[start + count + i]) = (term, values);
            Node node = _rules.Term(term);
            int domain = After(Substitute(node.First, values, i), node.First);
            values = Values(Free(firstVariable + i, domain), values);
            term = node.Second;
        }
        return new(start, count, values, term);
    }

    /// <param name="domains">Where the facts stand that the domains are types. Without a complete check nobody asks for them.</param>
    /// <param name="body">The type of the body with variables.</param>
    public int LambdasTyped(int term, int count, int domains, int body, bool all)
    {
        int firstVariable = _rules.Term(term).Fresh;
        Tower tower = Open(term, firstVariable, count);
        (int type, int withType) = Abstract(Right(body), tower.Values, firstVariable, count);
        int fact = Must(_rules.OpenTyped(body, tower.Inner, Substitute(tower.Inner, tower.Values, count), type, withType, tower.Values));
        for (int i = count - 1; i >= 0; i--)
        {
            int lambda = BinderAt(tower, i);
            type = Binder(Kinds.ForAll, _rules.Term(lambda).First, type);
            fact = Must(_rules.LambdaTyped(fact, lambda, type, all ? Slots[domains + i] : 0, OpenDomain(tower, lambda, i)));
        }
        Top = tower.Start;
        return fact;
    }

    public int ForAllsTyped(int term, int count, int domains, int body)
    {
        Tower tower = Open(term, _rules.Term(term).Fresh, count);
        int level = Right(body), fact = Must(_rules.OpenType(body, tower.Inner, Substitute(tower.Inner, tower.Values, count), tower.Values));
        for (int i = count - 1; i >= 0; i--)
        {
            int binder = BinderAt(tower, i), domain = Slots[domains + i];
            level = Maximum(Kinds.ImpredicativeMaximum, Right(domain), level);
            fact = Must(_rules.ForAllTyped(fact, binder, domain, OpenDomain(tower, binder, i), level, i == 0 ? Sort(level) : 0));
        }
        Top = tower.Start;
        return fact;
    }

    public int LetTyped(int term, int domain, int value, int same, int body)
    {
        Node node = _rules.Term(term);
        int values = Values(node.Second, NoValues);
        return Must(_rules.LetTyped(term, domain, value, same, values, Substitute(node.Third, values, 1), body));
    }

    // ---- projections

    /// <summary>The type of a projection.</summary>
    /// <param name="isType">Says of a term that it is a type, and in which sort.</param>
    public int ProjectionTyped(int term, int typed, int reduces, Func<int, int> isType)
    {
        Node node = _rules.Term(term);
        int type = After(reduces, Right(typed)), head = Head(type);
        KnownConstant family = Constants.Known(node.First);
        if (node.Second >= family.Projections.Length || family.EndSort == 0) throw NoRule();
        int way = WayToNotZero(_rules.Term(family.EndSort).First, 0);
        int givesProof = way < 0 ? GivesProof(family.Constructors[0], _rules.Term(head).Second, node.Second, isType) : 0;
        int body = _rules.PairAt(family.Projections[node.Second]).Term, count = ArgumentCount(type);
        int values = Values(node.Third, AddArguments(NoValues, type, 0, count));
        int withLevels = SubstituteLevels(body, head), open = AfterLevels(withLevels, body);
        int projections = ProjectionsFact(node.First), field = FieldFact(node.First, node.Second);
        return Must(_rules.ProjectionTyped(term, typed, reduces, projections, field, family.EndSort, way, givesProof, withLevels, values, Substitute(open, values, count + 1)));
    }

    /// <summary>The way through the maxima of a level to a successor or a parameter, so that the level is not always zero. Each maximum has a binary digit, the outermost one the last, and 1 is the second part. It is -1 if there is no way.</summary>
    private int WayToNotZero(int level, int depth)
    {
        Node node = _rules.Term(level);
        if (node.Kind is Kinds.Successor or Kinds.Parameter) return 0;
        if (node.Kind is not (Kinds.Maximum or Kinds.ImpredicativeMaximum) || depth > 30) return -1;
        if (node.Kind == Kinds.Maximum)
        {
            int first = WayToNotZero(node.First, depth + 1);
            if (first >= 0) return first << 1;
        }
        int second = WayToNotZero(node.Second, depth + 1);
        return second < 0 ? -1 : (second << 1) | 1;
    }

    /// <summary>The body of a "for all" with a free variable: the list with this variable, and the substitution.</summary>
    private (int Values, int With) OpenOne(int term, int variable)
    {
        Node node = _rules.Term(term);
        int values = Values(Free(variable, node.First), NoValues);
        return (values, Substitute(node.Second, values, 1));
    }

    /// <summary>The projection with this number out of a proposition gives a proof, and so do the fields that it needs.</summary>
    private int GivesProof(int constructor, int levels, int number, Func<int, int> isType)
    {
        int made = Constant(constructor, levels);
        if (_shapes.TryGetValue((ProofShape, made, number), out int known)) return known;
        KnownConstant declared = Constants.Known(constructor);
        int fact = Must(_rules.OpenConstructor(made, SubstituteLevels(declared.Type, made)));
        for (int i = 0; i < declared.LeadingParameters; i++)
        {
            (int values, int with) = OpenOne(Right(fact), i);
            fact = Must(_rules.OpenParameter(fact, values, with));
        }
        fact = Must(_rules.OpenFields(fact, ConstructorFact(constructor)));
        for (int i = 0; ; i++)
        {
            Fact open = _rules.Fact(fact);
            Node field = _rules.Term(open.Right);
            if (field.Kind != Kinds.ForAll) Must(0);
            bool isUsed = i < number && _rules.Term(field.Second).Loose > 0;
            int proposition = 0, atMostZero = 0;
            if (isUsed || i == number)
            {
                proposition = isType(field.First);
                atMostZero = SameLevels(Right(proposition), Zero).AtMost;
                if (atMostZero < 0) throw new NoAnswerException("a projection of a proof");
            }
            if (i == number) return _shapes[(ProofShape, made, number)] = Must(_rules.GivesProof(fact, ConstructorFact(constructor), proposition, atMostZero));
            (int variable, int with) = isUsed ? OpenOne(open.Right, open.Subject) : (0, 0);
            fact = Must(_rules.PassField(fact, proposition, atMostZero, variable, with));
        }
    }
}
