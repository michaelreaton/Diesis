// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Types. With <c>all</c> the term is checked completely. Without it the answer only says which type the term has if it has one.</summary>
public sealed partial class Search
{
    /// <summary>The fact that says which type the term has.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public int Infer(int term, bool all)
    {
        int known = _known.Get(TermFacts.Checked, term);
        if (known != 0) return known;
        if (!all && (known = _known.Get(TermFacts.Typed, term)) != 0) return known;
        GoDeeper();
        Node node = _steps.Term(term);
        int fact;
        switch (node.Kind)
        {
            case Kinds.Apply:
                fact = InferApplication(term, all);
                break;
            case Kinds.Lambda or Kinds.ForAll:
                fact = InferBinders(term, all, node.Kind);
                break;
            case Kinds.Let:
                fact = InferLet(term, all);
                break;
            case Kinds.Projection:
                int typed = Infer(node.Third, all), reduces = ReduceFully(_steps.Right(typed));
                if (!IsHeadedBy(_steps.After(reduces, _steps.Right(typed)), node.First)) throw new NoAnswerException("projection");
                fact = _steps.ProjectionTyped(term, typed, reduces, type => SortOf(type, false));
                break;
            default:
                fact = _steps.Leaf(term, all);
                break;
        }
        _known.Set(all ? TermFacts.Checked : TermFacts.Typed, term, fact);
        return GoBack(fact);
    }

    /// <summary>The same without a complete check, also if the term has been checked.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int InferWeakly(int term, bool all)
    {
        int typed = Infer(term, all);
        return all ? typed : _steps.Weaken(typed);
    }

    /// <summary>The fact that says that the term is a type, and in which sort.</summary>
    private int SortOf(int term, bool all) => IsType(Infer(term, all));

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int IsType(int typed)
    {
        int reduces = ReduceFully(_steps.Right(typed));
        if (Kind(_steps.After(reduces, _steps.Right(typed))) != Kinds.Sort) throw new NoAnswerException("a type is expected");
        return _steps.IsType(typed, reduces);
    }

    /// <summary>Whether the type of this fact is a proposition.</summary>
    private bool IsProposition(int isType) => _steps.AreSameLevels(_steps.Right(isType), _steps.Zero);

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int InferLet(int term, bool all)
    {
        Node node = _steps.Term(term);
        int domain = 0, value = 0, same = 0;
        if (all)
        {
            domain = SortOf(node.First, true);
            value = Infer(node.Second, true);
            same = Equal(_steps.Right(value), node.First);
            if (same == None) throw new NoAnswerException("let");
        }
        int body = InferWeakly(_steps.WithValue(node.Third, node.Second), all);
        return _steps.LetTyped(term, domain, value, same, body);
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int InferApplication(int term, bool all)
    {
        // The function, and then it with one argument more each time.
        int count = _steps.ArgumentCount(term), start = _steps.Top;
        int[] slots = _steps.Slots;
        _steps.Top += count + 1;
        slots[start + count] = term;
        for (int i = count; i > 0; i--) slots[start + i - 1] = _steps.Term(slots[start + i]).First;

        int function = InferWeakly(slots[start], all), spine = _steps.BeginSpine(function, 0);
        for (int done = 0; done < count;)
        {
            if (Kind(_steps.Right(spine)) != Kinds.ForAll)
            {
                int typed = _steps.Fact(spine).Number == 0 ? function : _steps.EndSpine(spine), reduces = ReduceFully(_steps.Right(typed));
                if (Kind(_steps.After(reduces, _steps.Right(typed))) != Kinds.ForAll) throw new NoAnswerException("a function is expected");
                spine = _steps.BeginSpine(typed, reduces);
            }
            if (!all)
            {
                int first = done;
                for (int type = _steps.Right(spine); done < count && Kind(type) == Kinds.ForAll; done++) type = _steps.Term(type).Second;
                spine = _steps.SkipArguments(spine, slots[start + done], done - first);
                continue;
            }
            int applied = slots[start + ++done], argument = Infer(_steps.Term(applied).Second, true);
            int same = Equal(_steps.Right(argument), _steps.NextDomain(spine));
            if (same == None) throw new NoAnswerException("argument");
            spine = _steps.NextArgument(spine, applied, argument, same);
        }
        _steps.Top = start;
        return _steps.EndSpine(spine);
    }

    /// <summary>All lambdas that stand one after the other, or all "for all".</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int InferBinders(int term, bool all, int kind)
    {
        int count = 0;
        for (int body = term; Kind(body) == kind; body = _steps.Term(body).Second) count++;
        int domains = _steps.Top;
        _steps.Top += count;
        int firstVariable = _steps.Term(term).Fresh, values = _steps.NoValues, rest = term;
        for (int i = 0; i < count; i++)
        {
            Node node = _steps.Term(rest);
            int domain = _steps.WithValues(node.First, values, i);
            if (all || kind == Kinds.ForAll) _steps.Slots[domains + i] = IsType(InferWeakly(domain, all));
            values = _steps.Values(_steps.Free(firstVariable + i, domain), values);
            rest = node.Second;
        }
        rest = _steps.WithValues(rest, values, count);
        int inner = InferWeakly(rest, all);
        int fact = kind == Kinds.ForAll ? _steps.ForAllsTyped(term, count, domains, IsType(inner)) : _steps.LambdasTyped(term, count, domains, inner, all);
        _steps.Top = domains;
        return fact;
    }
}
