// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Return types run as compiled plans. Operand order, arity, sharing and local
/// bindings must survive compilation: the accepted type is the one written out
/// by substitution and any other type is rejected. Both kernels must agree.
/// </summary>
public sealed class Round29Slot225PlanCompileTests
{
    // The telescope (h1 : T → T) (h2 : T → T → T) (h3 : T → T → T → T)
    // (h9 : T^9 → T) (x y z : T). Index 0 is z.
    private const int Z = 0, Y = 1, X = 2, H9 = 3, H3 = 4, H2 = 5, H1 = 6;

    private abstract record Term;
    private sealed record Bound(int Index) : Term;
    private sealed record Atom(string Name) : Term;
    private sealed record Call(string Head, Term[] Args) : Term;
    private sealed record Apply(int Head, Term[] Args) : Term;
    private sealed record Let(Term Value, Term Body) : Term;
    private sealed record Local : Term;

    private sealed class Fixture
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }
        private readonly ExprId _t;
        private int _serial;

        internal Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(_levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = useValueChecker };
            Axiom("T", Arena.Sort(_levels.Literal(1)));
            _t = C("T");
            foreach (string atom in new[] { "a", "b", "c" }) Axiom(atom, _t);
            for (int n = 1; n <= 34; n++) Axiom("g" + n, Arrow(n));
            Axiom("P", Arena.Forall(N("x"), _t, Arena.Sort(_levels.Literal(1))));
        }

        private NameId N(string name) => _names.FromParts(name);
        private ExprId C(string name) => Arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        private void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        private ExprId Arrow(int arity)
        {
            ExprId type = _t;
            for (int i = 0; i < arity; i++) type = Arena.Forall(N("x"), _t, type);
            return type;
        }

        // The return type as written inside the telescope. `lets` counts the
        // local bindings in scope, which shift every outer index.
        private ExprId Written(Term term, int lets) => term switch
        {
            Bound b => Arena.BVar((uint)(b.Index + lets)),
            Local => Arena.BVar(0),
            Atom a => C(a.Name),
            Call c => Spine(C(c.Head), c.Args, lets),
            Apply p => Spine(Arena.BVar((uint)(p.Head + lets)), p.Args, lets),
            Let l => Arena.Let(N("v"), _t, Written(l.Value, lets), Written(l.Body, lets + 1)),
            _ => throw new InvalidOperationException(),
        };

        private ExprId Spine(ExprId head, Term[] args, int lets)
        {
            foreach (Term arg in args) head = Arena.App(head, Written(arg, lets));
            return head;
        }

        // The same term after the actual arguments are substituted and reduced.
        private ExprId Reduced(Term term, ExprId local)
        {
            switch (term)
            {
                case Bound b:
                    return C(b.Index switch { Z => "c", Y => "b", X => "a", _ => throw new InvalidOperationException() });
                case Local:
                    return local;
                case Atom a:
                    return C(a.Name);
                case Let l:
                    return Reduced(l.Body, Reduced(l.Value, local));
                case Call c:
                {
                    ExprId head = C(c.Head);
                    foreach (Term arg in c.Args) head = Arena.App(head, Reduced(arg, local));
                    return head;
                }
                case Apply p:
                {
                    var v = new ExprId[p.Args.Length];
                    for (int i = 0; i < v.Length; i++) v[i] = Reduced(p.Args[i], local);
                    switch (p.Head)
                    {
                        case H1: return Arena.App(Arena.App(C("g2"), v[0]), v[0]);
                        case H2: return Arena.App(Arena.App(C("g2"), v[0]), v[1]);
                        case H3: return Arena.App(Arena.App(C("g2"), v[2]), Arena.App(Arena.App(C("g2"), v[0]), v[1]));
                        default:
                        {
                            ExprId head = C("g9");
                            foreach (ExprId arg in v) head = Arena.App(head, arg);
                            return head;
                        }
                    }
                }
                default:
                    throw new InvalidOperationException();
            }
        }

        private ExprId[] Actuals()
        {
            ExprId V(uint i) => Arena.BVar(i);
            ExprId G2(ExprId a, ExprId b) => Arena.App(Arena.App(C("g2"), a), b);
            ExprId h1 = Arena.Lam(N("x"), _t, G2(V(0), V(0)));
            ExprId h3 = Arena.Lam(N("x"), _t, Arena.Lam(N("y"), _t, Arena.Lam(N("z"), _t, G2(V(0), G2(V(2), V(1))))));
            return [h1, C("g2"), h3, C("g9"), C("a"), C("b"), C("c")];
        }

        internal string Declare(Term ret)
        {
            ExprId type = Arena.App(C("P"), Written(ret, 0));
            ExprId[] domains = [Arrow(1), Arrow(2), Arrow(3), Arrow(9), _t, _t, _t];
            for (int i = domains.Length - 1; i >= 0; i--) type = Arena.Forall(N("x"), domains[i], type);
            string name = "f" + _serial++;
            Axiom(name, type);
            return name;
        }

        private void Check(string function, Term expected)
        {
            ExprId value = C(function);
            foreach (ExprId actual in Actuals()) value = Arena.App(value, actual);
            ExprId want = Arena.App(C("P"), Reduced(expected, default));
            Tc.AddDeclaration(ConstantKind.Definition, N("d" + _serial++), [], want, value);
        }

        internal void Accepts(string function, Term expected) => Check(function, expected);
        internal void Rejects(string function, Term expected)
            => Assert.Throws<TypeCheckException>(() => Check(function, expected));
    }

    private static Bound B(int index) => new(index);
    private static Call G(params Term[] args) => new("g" + args.Length, args);
    private static Term[] Cycle(int count, int shift = 0)
    {
        var args = new Term[count];
        for (int i = 0; i < count; i++) args[i] = B((i + shift) % 3);
        return args;
    }

    private static void Verify(bool useValueChecker, Term ret, params Term[] wrong)
    {
        var f = new Fixture(useValueChecker);
        string name = f.Declare(ret);
        f.Accepts(name, ret);
        foreach (Term other in wrong) f.Rejects(name, other);
        // The stored plan answers a second time.
        f.Accepts(name, ret);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Every_constant_head_arity_keeps_operand_order(bool useValueChecker)
    {
        // Through five operands, six to eight, nine to thirty-two, and past the limit.
        foreach (int arity in new[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 32, 33, 34 })
        {
            Term ret = G(Cycle(arity));
            Verify(useValueChecker, ret, G(Cycle(arity, 1)));

            // One compound operand among variables, at each end and in the middle.
            foreach (int at in new[] { 0, arity / 2, arity - 1 })
            {
                Term[] args = Cycle(arity);
                args[at] = G(B(X), new Atom("b"));
                Term[] other = (Term[])args.Clone();
                other[at] = G(new Atom("b"), B(X));
                Verify(useValueChecker, G(args), G(other), G(Cycle(arity)));
            }
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Variable_heads_keep_operand_order_and_reduce(bool useValueChecker)
    {
        Verify(useValueChecker, new Apply(H1, [B(X)]), new Apply(H1, [B(Y)]));
        Verify(useValueChecker, new Apply(H2, [B(X), B(Y)]), new Apply(H2, [B(Y), B(X)]));
        Verify(useValueChecker, new Apply(H3, [B(X), G(B(Y)), B(Z)]), new Apply(H3, [B(Z), G(B(Y)), B(X)]));
        Verify(useValueChecker, new Apply(H9, Cycle(9)), new Apply(H9, Cycle(9, 1)));
        Term[] mixed = Cycle(9);
        mixed[0] = new Apply(H1, [B(Y)]);
        mixed[8] = new Apply(H2, [B(X), B(X)]);
        Term[] swapped = (Term[])mixed.Clone();
        (swapped[0], swapped[8]) = (swapped[8], swapped[0]);
        Verify(useValueChecker, new Apply(H9, mixed), new Apply(H9, swapped));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Shared_subterms_and_local_bindings_resolve_to_their_own_slots(bool useValueChecker)
    {
        Term shared = G(B(X), B(Y));
        Verify(useValueChecker, G(shared, B(Z), shared), G(shared, B(Z), G(B(Y), B(X))));
        Verify(useValueChecker, new Let(G(B(X)), G(new Local(), B(Y), new Local())),
            new Let(G(B(Y)), G(new Local(), B(Y), new Local())),
            G(B(X), B(Y), B(X)));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Nesting_beyond_the_plan_depth_still_checks(bool useValueChecker)
    {
        foreach (int depth in new[] { 31, 32, 33, 34, 40 })
        {
            Term right = B(X), other = B(Y);
            for (int i = 0; i < depth; i++)
            {
                right = G(B(Z), right);
                other = G(B(Z), other);
            }

            Verify(useValueChecker, right, other);
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Random_mixtures_match_substitution(bool useValueChecker)
    {
        var random = new Random(225);
        Term Make(int depth, List<Term> made)
        {
            if (made.Count > 0 && random.Next(8) == 0) return made[random.Next(made.Count)];
            int kind = depth == 0 ? random.Next(2) : random.Next(9);
            Term[] Many(int count)
            {
                var args = new Term[count];
                for (int i = 0; i < count; i++) args[i] = Make(random.Next(3) == 0 ? depth - 1 : 0, made);
                return args;
            }

            Term term = kind switch
            {
                0 => B(random.Next(3)),
                1 => random.Next(4) == 0 ? new Atom("a") : B(random.Next(3)),
                2 or 3 => G(Many(1 + random.Next(12))),
                4 => new Apply(H1, Many(1)),
                5 => new Apply(H2, Many(2)),
                6 => new Apply(H3, Many(3)),
                7 => new Apply(H9, Many(9)),
                _ => G(new Atom("a"), new Atom("c")),
            };
            if (kind > 1) made.Add(term);
            return term;
        }

        var f = new Fixture(useValueChecker);
        for (int i = 0; i < 120; i++)
        {
            Term left = Make(4, []), right = Make(4, []);
            Term ret = G(left, right, B(random.Next(3)), B(X));
            string name = f.Declare(ret);
            f.Accepts(name, ret);
            f.Rejects(name, G(left, right, B(Y), B(Y)));
        }

#if DIESIS_V5
        if (useValueChecker) Assert.True(f.Tc.ValueCheckerForTesting!.CompiledPlanCountForTesting > 60);
#endif
    }
}
