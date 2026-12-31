// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Load;

/// <summary>
/// Declines an export for which its own version of Lean may run compiled code.
/// </summary>
/// <remarks>
/// <para>
/// Up to Lean 4.34.1 the kernel takes <c>Lean.reduceBool c</c> and <c>Lean.reduceNat c</c>, where
/// <c>c</c> is a constant, for whatever the compiled code of <c>c</c> gives (reduce_native in
/// kernel/type_checker.cpp). The rules here know only the declarations, so such an export can get
/// neither verdict: Lean may accept what looks wrong here, and refuse what looks right.
/// </para>
/// <para>
/// It can happen only where one of the two names stands before a constant. Lean's own library has them
/// in the types of two axioms, <c>Lean.ofReduceBool</c> and <c>Lean.ofReduceNat</c>, before a bound
/// variable. So these two may be there in exactly Lean's form, and nothing else may have any of the
/// four names: then no constant ever takes the place of the variable. An export that breaks this is
/// declined, also where Lean would not run anything.
/// </para>
/// </remarks>
internal static class NativeEvaluation
{
    /// <exception cref="ExportFormatException">The version may run compiled code for a declaration of the file.</exception>
    public static void Decline(ExportFile file, string leanVersion)
    {
        if (!LeanProfile.MayRunCompiledCode(leanVersion)) return;
        NameTable names = file.Names;
        NameId lean = names.Find(NameId.Anonymous, "Lean");
        if (lean == NameId.None) return;
        NameId reduceBool = names.Find(lean, "reduceBool"), reduceNat = names.Find(lean, "reduceNat");
        NameId ofReduceBool = names.Find(lean, "ofReduceBool"), ofReduceNat = names.Find(lean, "ofReduceNat");
        var native = new HashSet<NameId> { reduceBool, reduceNat, ofReduceBool, ofReduceNat };
        native.Remove(NameId.None);
        if (native.Count == 0) return;

        // A term that was looked at and has none of the names is not looked at again.
        var seen = new HashSet<ExprId>();
        foreach (ExportedDeclaration declaration in file.Declarations)
        {
            if (declaration is ExportedAxiom axiom
                && ((axiom.Name == ofReduceBool && IsLeansAxiom(file, axiom, reduceBool, "Bool"))
                    || (axiom.Name == ofReduceNat && IsLeansAxiom(file, axiom, reduceNat, "Nat"))))
                continue;
            foreach (NameId name in NamesOf(declaration))
                if (native.Contains(name) && !(declaration is ExportedOpaque && (name == reduceBool || name == reduceNat)))
                    throw Declined($"'{names.Format(name)}' is not declared as Lean {leanVersion} declares it.");
            foreach (ExprId term in TermsOf(declaration))
                if (FirstOf(native, file.Exprs, term, seen) is { } used)
                    throw Declined($"'{names.Format(declaration.Name)}' uses '{names.Format(used)}'.");
        }

        ExportFormatException Declined(string found) => new(ExportErrorCode.NeedsCompiledCode, 0,
            $"{found} The kernel of Lean {leanVersion} can run compiled code for that.");
    }

    // ∀ (a b : T) (h : reduceT a = b), a = b
    private static bool IsLeansAxiom(ExportFile file, ExportedAxiom axiom, NameId reduce, string type)
    {
        ExprArena a = file.Exprs;
        NameId eq = file.Names.Find(NameId.Anonymous, "Eq"), t = file.Names.Find(NameId.Anonymous, type);
        if (reduce == NameId.None || eq == NameId.None || t == NameId.None) return false;
        return axiom is { IsUnsafe: false, LevelParams.Length: 0 }
            && IsPi(axiom.Type, out ExprId first, out ExprId rest) && IsConstant(first, t)
            && IsPi(rest, out ExprId second, out rest) && IsConstant(second, t)
            && IsPi(rest, out ExprId hypothesis, out ExprId conclusion)
            && IsEquation(hypothesis, out ExprId left, out ExprId right) && IsVariable(right, 0)
            && a.Kind(left) == ExprKind.App && IsConstant(a.AppFn(left), reduce) && IsVariable(a.AppArg(left), 1)
            && IsEquation(conclusion, out left, out right) && IsVariable(left, 2) && IsVariable(right, 1);

        bool IsPi(ExprId e, out ExprId domain, out ExprId body)
        {
            bool isPi = a.Kind(e) == ExprKind.ForallE;
            (domain, body) = isPi ? (a.BindingDomain(e), a.BindingBody(e)) : (e, e);
            return isPi;
        }

        bool IsConstant(ExprId e, NameId name) => a.Kind(e) == ExprKind.Const && a.ConstName(e) == name && a.ConstLevels(e).IsEmpty;

        bool IsVariable(ExprId e, uint index) => a.Kind(e) == ExprKind.BVar && a.BVarIndex(e) == index;

        // @Eq.{1} T left right
        bool IsEquation(ExprId e, out ExprId left, out ExprId right)
        {
            (left, right) = (e, e);
            if (a.Kind(e) != ExprKind.App || a.Kind(a.AppFn(e)) != ExprKind.App || a.Kind(a.AppFn(a.AppFn(e))) != ExprKind.App) return false;
            ExprId typed = a.AppFn(a.AppFn(e)), head = a.AppFn(typed);
            (left, right) = (a.AppArg(a.AppFn(e)), a.AppArg(e));
            return IsConstant(a.AppArg(typed), t) && a.Kind(head) == ExprKind.Const && a.ConstName(head) == eq
                && a.ConstLevels(head) is [var level] && level == file.Levels.Succ(LevelArena.Zero);
        }
    }

    private static IEnumerable<NameId> NamesOf(ExportedDeclaration declaration)
    {
        if (declaration is not ExportedInductive family)
        {
            yield return declaration.Name;
            yield break;
        }
        foreach (InductiveType type in family.Types) yield return type.Name;
        foreach (ConstructorInfo constructor in family.Ctors) yield return constructor.Name;
        foreach (RecursorInfo recursor in family.Recs) yield return recursor.Name;
    }

    private static IEnumerable<ExprId> TermsOf(ExportedDeclaration declaration)
    {
        switch (declaration)
        {
            case ExportedAxiom d:
                yield return d.Type;
                break;
            case ExportedDefinition d:
                yield return d.Type;
                yield return d.Value;
                break;
            case ExportedTheorem d:
                yield return d.Type;
                yield return d.Value;
                break;
            case ExportedOpaque d:
                yield return d.Type;
                yield return d.Value;
                break;
            case ExportedQuot d:
                yield return d.Type;
                break;
            case ExportedInductive family:
                foreach (InductiveType type in family.Types) yield return type.Type;
                foreach (ConstructorInfo constructor in family.Ctors) yield return constructor.Type;
                foreach (RecursorInfo recursor in family.Recs)
                {
                    yield return recursor.Type;
                    foreach (RecursorRule rule in recursor.Rules) yield return rule.Rhs;
                }
                break;
            default:
                throw new InvalidOperationException($"Unknown declaration kind {declaration.GetType().Name}.");
        }
    }

    // The first of the names that the term has, or null.
    private static NameId? FirstOf(HashSet<NameId> names, ExprArena a, ExprId root, HashSet<ExprId> seen)
    {
        var open = new Stack<ExprId>();
        open.Push(root);
        while (open.TryPop(out ExprId e))
        {
            if (!seen.Add(e)) continue;
            switch (a.Kind(e))
            {
                case ExprKind.Const:
                    if (names.Contains(a.ConstName(e))) return a.ConstName(e);
                    break;
                case ExprKind.App:
                    open.Push(a.AppFn(e));
                    open.Push(a.AppArg(e));
                    break;
                case ExprKind.Lam or ExprKind.ForallE:
                    open.Push(a.BindingDomain(e));
                    open.Push(a.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    open.Push(a.LetType(e));
                    open.Push(a.LetValue(e));
                    open.Push(a.LetBody(e));
                    break;
                case ExprKind.Proj:
                    open.Push(a.ProjExpr(e));
                    break;
                case ExprKind.BVar or ExprKind.Sort or ExprKind.Lit:
                    break;
                default:
                    throw new InvalidOperationException($"Unknown kind of term {a.Kind(e)}.");
            }
        }
        return null;
    }
}
