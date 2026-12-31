// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Second;

/// <summary>
/// Makes sure that Lean does not need compiled code for a file (type_checker.cpp of Lean 4.34.1, reduce_native).
/// </summary>
/// <remarks>
/// That function gives <c>Lean.reduceBool</c> or <c>Lean.reduceNat</c>, applied to a constant, the value that the
/// compiled code of the constant returns. Lean 4.35.0 dropped it, and this kernel does not have it. Init/Core.lean has the two
/// names in the types of the axioms <c>Lean.ofReduceBool</c> and <c>Lean.ofReduceNat</c>, applied to a variable. As long as
/// these axioms are what Lean has and no other constant has any of the four names, the variable stays one.
/// </remarks>
internal static class NativeReduction
{
    /// <exception cref="CannotFinishException">It may be needed.</exception>
    public static void CannotBeNeeded(IEnumerable<Constant> constants, Terms terms, string lean, Action pause)
    {
        Name reduceBool = terms.Names.Of("Lean.reduceBool"), reduceNat = terms.Names.Of("Lean.reduceNat");
        Name ofReduceBool = terms.Names.Of("Lean.ofReduceBool"), ofReduceNat = terms.Names.Of("Lean.ofReduceNat");
        HashSet<Expr> clean = [];
        Stack<Expr> open = [];
        foreach (Constant c in constants)
        {
            if ((c.Name == ofReduceBool && IsLeans(c, "Bool", reduceBool)) || (c.Name == ofReduceNat && IsLeans(c, "Nat", reduceNat)))
            {
                continue;
            }

            if (IsOne(c.Name) && !((c.Name == reduceBool || c.Name == reduceNat) && c is Definition { IsOpaque: true }))
            {
                throw new CannotFinishException($"Lean {lean} has another '{c.Name}', and may run compiled code for it");
            }

            open.Push(c.Type);
            if (c is Definition d)
            {
                open.Push(d.Value);
            }
            else if (c is Recursor r)
            {
                Array.ForEach(r.Rules, rule => open.Push(rule.Value));
            }

            while (open.TryPop(out Expr? e))
            {
                pause();
                if (!clean.Add(e))
                {
                    continue;
                }

                if (e.Kind == ExprKind.Const && IsOne(e.Name))
                {
                    throw new CannotFinishException($"'{c.Name}' uses '{e.Name}', for which Lean {lean} may run compiled code");
                }

                Part(e.A);
                Part(e.B);
                Part(e.C);
            }
        }

        bool IsOne(Name n) => n == reduceBool || n == reduceNat || n == ofReduceBool || n == ofReduceNat;

        void Part(Expr? part)
        {
            if (part is not null)
            {
                open.Push(part);
            }
        }

        // axiom ofReduceBool (a b : Bool) (h : reduceBool a = b) : a = b
        bool IsLeans(Constant c, string type, Name reduce)
        {
            Expr t = terms.Const(type), reduced = terms.App(terms.Const(reduce), terms.BVar(1));
            return c is Axiom { Skipped: false, Params.Length: 0 }
                && Is(c.Type, terms.Pi(t, terms.Pi(t, terms.Pi(Equal(reduced, terms.BVar(0)), Equal(terms.BVar(2), terms.BVar(1))))));

            Expr Equal(Expr a, Expr b) => terms.App(terms.Const("Eq", terms.Levels.Succ(terms.Levels.Zero)), [t, a, b]);
        }

        // Annotations mean nothing to the kernel, and the first kernel does not even keep them.
        static bool Is(Expr given, Expr wanted)
        {
            while (given.Kind == ExprKind.MData)
            {
                given = given.A;
            }

            return given == wanted || (given.Kind == wanted.Kind && given.Kind is ExprKind.App or ExprKind.Pi && Is(given.A, wanted.A) && Is(given.B, wanted.B));
        }
    }
}
