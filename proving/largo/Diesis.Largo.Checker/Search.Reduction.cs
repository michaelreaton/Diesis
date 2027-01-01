// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Numerics;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Reduction to weak head normal form. The answer 0 says that there is nothing to do.</summary>
public sealed partial class Search
{
    /// <summary>The calculations that can give a number of any size.</summary>
    private const int Times = 2, Power = 3, ShiftLeft = 12;

    /// <summary>Everything but definitions and numbers.</summary>
    /// <param name="cheaply">Whether what a projection looks at is reduced without definitions, too.</param>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int Reduce(int term, bool cheaply)
    {
        if (Kind(term) is not (Kinds.Apply or Kinds.Let or Kinds.Projection)) return 0;
        int what = cheaply ? TermFacts.ReducedCheaply : TermFacts.Reduced, known = _known.Get(what, term);
        if (known != 0) return known == None ? 0 : known;
        if (cheaply && _known.Get(TermFacts.Reduced, term) == None) return 0;
        GoDeeper();
        int fact = 0;
        for (int now = term, next; (next = Step(fact, term, now, cheaply)) != 0; now = _steps.Right(fact)) fact = next;
        _known.Set(what, term, fact == 0 ? None : fact);
        return GoBack(fact);
    }

    /// <summary>One more step, or zero if there is none.</summary>
    /// <param name="before">What <paramref name="term"/> reduces to so far, by this fact.</param>
    /// <param name="now">That itself.</param>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int Step(int before, int term, int now, bool cheaply)
    {
        switch (Kind(now))
        {
            case Kinds.Let:
                return _steps.LetValue(before, term);
            case Kinds.Projection:
                int of = _steps.Term(now).Third, reduces = cheaply ? Reduce(of, true) : ReduceFully(of);
                int inside = _steps.After(reduces, of);
                if (IsConstructor(inside)) return _steps.Project(before, term, reduces);
                return IsFieldOfText(inside) ? _steps.TextOpens(before, term, reduces) : 0;
            case Kinds.Apply:
                break;
            default:
                return 0;
        }
        int head = _steps.Head(now);
        switch (Kind(head))
        {
            case Kinds.Lambda:
                return _steps.Beta(before, term);
            case Kinds.Let or Kinds.Projection:
                int headReduces = Reduce(head, cheaply);
                return headReduces == 0 ? 0 : _steps.Applied(before, term, headReduces);
            case Kinds.Constant:
                KnownConstant? known = _steps.Constants[_steps.Term(head).First];
                return known?.Kind == ConstantKind.Recursor ? Recurse(before, term, now, known) : 0;
            default:
                return 0;
        }
    }

    /// <summary>Whether this is a constructor with all its arguments.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private bool IsConstructor(int term)
    {
        Node head = _steps.Term(_steps.Head(term));
        if (head.Kind != Kinds.Constant) return false;
        KnownConstant? known = _steps.Constants[head.First];
        return known?.Kind == ConstantKind.Constructor && _steps.ArgumentCount(term) == known.LeadingParameters + known.Fields;
    }

    /// <summary>Whether this is a field of a text. The first one has its bytes, and no term with a type looks into the other one.</summary>
    private bool IsFieldOfText(int term)
    {
        Node node = _steps.Term(term);
        return node.Kind == Kinds.Projection && Kind(node.Third) == Kinds.Text;
    }

    /// <summary>A recursor with its arguments. The answer is zero if it is stuck.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int Recurse(int before, int term, int now, KnownConstant recursor)
    {
        if (_steps.ArgumentCount(now) <= recursor.Major || recursor.Rules.Length == 0 || _steps.Constants[recursor.Family] is not { } family) return 0;
        int major = _steps.Argument(now, recursor.Major);
        if (!FindConstructor(major, recursor, family, out int reduces)) return 0;
        int made = _steps.After(reduces, major);
        if (!IsConstructor(made)) return 0;
        KnownConstant constructor = _steps.Constants.Known(_steps.Term(_steps.Head(made)).First);
        if (recursor.RuleFor(constructor.Name) < 0) return 0;
        if (_steps.FitsAlways(recursor.Name, constructor.Name)) return _steps.Recurse(before, term, reduces, 0);
        int fits = FindFit(_steps.UpToMajor(now, recursor), made, recursor, constructor);
        return fits == 0 ? 0 : _steps.Recurse(before, term, reduces, fits);
    }

    /// <summary>What the argument that a recursor looks at reduces to, as a constructor.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private bool FindConstructor(int major, KnownConstant recursor, KnownConstant family, out int reduces)
    {
        reduces = 0;
        if (recursor.LooksAtNoFields && recursor.Rules.Length == 1 && BecomeConstructor(major, recursor, family, out reduces)) return true;
        if (family.IsProposition && !recursor.LooksAtNoFields)
        {
            if (IsConstructor(major)) return true;
            if (family.HasEta) reduces = Expand(major, recursor, family);
            return reduces != 0;
        }
        reduces = ReduceFully(major);
        int now = _steps.After(reduces, major);
        if (Kind(now) == Kinds.Number)
        {
            reduces = _steps.NumberOpens(reduces, major);
            return true;
        }
        if (IsConstructor(now)) return true;
        // A text is a value of a structure, too.
        int expanded = family.HasEta ? Expand(now, recursor, family) : 0;
        reduces = _steps.InTurn(reduces, expanded);
        return expanded != 0;
    }

    /// <summary>A proof of such a proposition is the only constructor, if the types are equal.</summary>
    /// <param name="reduces">The fact that says so, or zero if the term is this constructor already.</param>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private bool BecomeConstructor(int major, KnownConstant recursor, KnownConstant family, out int reduces)
    {
        reduces = 0;
        int constructor = recursor.Rules[0].Constructor, typed = Infer(major, false), typeReduces = ReduceFully(_steps.Right(typed)), type = _steps.After(typeReduces, _steps.Right(typed));
        if (!IsHeadedBy(type, family.Name) || _steps.ArgumentCount(type) < _steps.Constants.Known(constructor).LeadingParameters) return false;
        int made = _steps.MakeFrom(type, constructor);
        if (made == major) return true;
        int madeTyped = Infer(made, false), same = Equal(type, _steps.Right(madeTyped));
        if (same == None) return false;
        int isProposition = SortOf(_steps.Right(typed), false);
        if (!IsProposition(isProposition)) return false;
        reduces = _steps.BecomesConstructor(major, recursor, typed, typeReduces, made, madeTyped, same, isProposition);
        return true;
    }

    /// <summary>A value of a structure becomes the constructor with its projections. The answer is zero if it has another type.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int Expand(int term, KnownConstant recursor, KnownConstant family)
    {
        if (recursor.Rules.Length != 1) return 0;
        int typed = Infer(term, false), reduces = ReduceFully(_steps.Right(typed));
        return IsHeadedBy(_steps.After(reduces, _steps.Right(typed)), family.Name) ? _steps.BecomesExpanded(term, recursor, typed, reduces) : 0;
    }

    /// <summary>The proof that the constructor fits to the recursor: levels, parameters and indices are the same. The answer is zero if they are not.</summary>
    /// <param name="upToMajor">The recursor with its arguments up to the one that it looks at.</param>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int FindFit(int upToMajor, int made, KnownConstant recursor, KnownConstant constructor)
    {
        if (!_steps.HasLevelsOfRule(upToMajor, made)) return 0;
        int typed = Infer(made, true), type = _steps.Right(typed), parameters = constructor.LeadingParameters, indices = recursor.Major - recursor.Leading;
        if (parameters > recursor.Major || (indices != 0 && _steps.ArgumentCount(type) != parameters + indices)) return 0;
        int facts = _steps.Top;
        _steps.Top += parameters + indices;
        for (int i = 0; i < parameters + indices; i++)
        {
            int same = i < parameters
                ? Equal(_steps.Argument(made, i), _steps.Argument(upToMajor, i))
                : Equal(_steps.Argument(type, i), _steps.Argument(upToMajor, recursor.Leading + i - parameters));
            if (same == None)
            {
                _steps.Top = facts;
                return 0;
            }
            _steps.Slots[facts + i] = same;
        }
        int fits = _steps.Fits(upToMajor, made, typed, facts, facts + parameters);
        _steps.Top = facts;
        return fits;
    }

    /// <summary>The definition at the head of the term, if there is one.</summary>
    private KnownConstant? Definition(int term)
    {
        Node head = _steps.Term(_steps.Head(term));
        if (head.Kind != Kinds.Constant) return null;
        KnownConstant? known = _steps.Constants[head.First];
        return known?.Kind == ConstantKind.Definition ? known : null;
    }

    /// <summary>A calculation with numbers, or zero if this is none.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private int Calculate(int before, int term, int now)
    {
        Node node = _steps.Term(now);
        if (node.Kind != Kinds.Apply || node.Third > 2) return 0;
        Node head = _steps.Term(_steps.Head(now));
        if (head.Kind != Kinds.Constant) return 0;
        if (node.Third == 1)
        {
            if (head.First != _steps.SuccessorName) return 0;
            int reduces = ReduceFully(node.Second);
            return _steps.IsNumber(_steps.After(reduces, node.Second), out _) ? _steps.SuccessorOfNumber(before, term, reduces) : 0;
        }
        if (!_steps.Operations.TryGetValue(head.First, out int operation)) return 0;
        int left = _steps.Term(node.First).Second, leftReduces = ReduceFully(left);
        if (!_steps.IsNumber(_steps.After(leftReduces, left), out BigInteger one)) return 0;
        int rightReduces = ReduceFully(node.Second);
        if (!_steps.IsNumber(_steps.After(rightReduces, node.Second), out BigInteger other)) return 0;
        // The rules do not calculate such a number, and to unfold the definition would never end.
        bool grows = operation switch { Power => one > 1, ShiftLeft => !one.IsZero, _ => false };
        if (grows && other > 1 << 24) throw new NoAnswerException("a power or a shift is too large");
        // A product they make first, and then they look at its size. That can take minutes, and .NET has no number of more than 2,147,483,584 bits.
        // It has as many bits as both factors together, or one less. So they are never asked for one that they refuse, and now and then not for one that would just fit.
        if (operation == Times && one.GetBitLength() + other.GetBitLength() > Trees.MostBits) throw new NoAnswerException("a product is too large");
        return _steps.Calculate(before, term, leftReduces, rightReduces);
    }

    /// <summary>With definitions and numbers.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public int ReduceFully(int term)
    {
        if (Kind(term) is Kinds.Sort or Kinds.ForAll or Kinds.Lambda or Kinds.Number or Kinds.Text or Kinds.Free) return 0;
        int known = _known.Get(TermFacts.ReducedFully, term);
        if (known != 0) return known == None ? 0 : known;
        GoDeeper();
        int fact = 0;
        while (true)
        {
            fact = _steps.InTurn(fact, Reduce(_steps.After(fact, term), false));
            int now = _steps.After(fact, term), calculated = Calculate(fact, term, now);
            if (calculated != 0)
            {
                fact = calculated;
                break;
            }
            if (Definition(now) is null) break;
            fact = _steps.Unfold(fact, term);
        }
        _known.Set(TermFacts.ReducedFully, term, fact == 0 ? None : fact);
        return GoBack(fact);
    }
}
