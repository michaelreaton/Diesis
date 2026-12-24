// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A let whose variable is a proof is checked with a local in place of that proof, and a let in the
/// place of an argument against the domain. Neither may accept anything new, refuse anything that
/// needs the value, or check a shared let once for every path that leads to it.
/// </summary>
public sealed class Round38Slot297Tests
{
    private sealed class World
    {
        private readonly NameTable _names = new();
        private int _serial;
        internal readonly ExprArena A = new(new LevelArena());
        internal readonly TypeChecker Tc;
        internal readonly ExprId T, G, P, Q, Both, Prop, Type;

        internal World(bool value = true)
        {
            Tc = new TypeChecker(new Env(), A) { UseValueChecker = value, MotiveUniverse = _names.FromParts("u") };
            Prop = A.Sort(A.Levels.Literal(0));
            Type = A.Sort(A.Levels.Literal(1));
            T = Axiom("T", Type); G = Axiom("G", Type); P = Axiom("P", Prop); Q = Axiom("Q", Prop);
            Axiom("a", T); Axiom("b", T); Axiom("g", G);
            Axiom("p", P); Axiom("p2", P); Axiom("q", Q);
            Axiom("D", Pi(T, Type)); Axiom("d", Pi(T, App(C("D"), V(0))));
            Axiom("E", Pi(T, Pi(T, Type))); Axiom("r", Pi(T, App(C("E"), V(0), V(0))));
            // use : (x y : T) -> E x y -> G,  at : (x : T) -> D x -> G,  any : (S : Type) -> S -> G
            Axiom("use", Pi(T, Pi(T, Pi(App(C("E"), V(1), V(0)), G))));
            Axiom("at", Pi(T, Pi(App(C("D"), V(0)), G)));
            Axiom("any", Pi(Type, Pi(V(0), G)));
            Axiom("far", Pi(Type, Pi(Type, Pi(V(1), G))));
            Axiom("fn", Pi(Pi(T, T), G));
            Axiom("on", Pi(P, G)); Axiom("c", Pi(T, Pi(P, T)));
            Tc.AddInductive(new InductiveDecl(N("Both"), [], Prop, 0, 0,
                [new ConstructorDecl(_names.Str(N("Both"), "mk"), Pi(P, Pi(Q, C("Both"))))]), _names.Str(N("Both"), "rec"));
            Both = C("Both");
            // At : T -> Prop, mk : P -> Q -> At a. No kernel takes a proof of it apart.
            Tc.AddInductive(new InductiveDecl(N("At"), [], Pi(T, Prop), 0, 1,
                [new ConstructorDecl(_names.Str(N("At"), "mk"), Pi(P, Pi(Q, App(C("At"), C("a")))))]), _names.Str(N("At"), "rec"));
        }

        internal NameId N(string s) => _names.FromParts(s);
        internal ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        internal static ExprId V(ExprArena a, int i) => a.BVar((uint)i);
        internal ExprId V(int i) => V(A, i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId Let(ExprId t, ExprId v, ExprId b) => A.Let(N("h"), t, v, b);
        internal ExprId App(ExprId f, params ExprId[] xs) { foreach (ExprId x in xs) f = A.App(f, x); return f; }
        internal ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        internal ExprId Mk => App(A.Const(_names.Str(N("Both"), "mk"), []), C("p"), C("q"));
        /// <summary>
        /// Takes both proofs apart and answers c x of the first, with x below two binders. On a
        /// variable that is stuck in Lean 4.36, where a proof has no eta.
        /// </summary>
        internal ExprId Seen(ExprId x) => App(C("c"), x, C("p"));
        internal ExprId Open(ExprId x, ExprId proof)
            => App(A.Const(_names.Str(N("Both"), "rec"), [A.Levels.Literal(1)]), Lam(Both, T), Lam(P, Lam(Q, App(C("c"), x, V(1)))), proof);

        internal ExprId AtA => App(C("At"), C("a"));
        internal ExprId MkAt => App(A.Const(_names.Str(N("At"), "mk"), []), C("p"), C("q"));

        /// <summary>The same over At, where it is stuck on a variable in every version.</summary>
        internal ExprId OpenAt(ExprId x, ExprId proof)
            => App(A.Const(_names.Str(N("At"), "rec"), [A.Levels.Literal(1)]), Lam(T, Lam(App(C("At"), V(0)), T)),
                Lam(P, Lam(Q, App(C("c"), x, V(1)))), C("a"), proof);

        /// <summary>Null when it is accepted, else the reason.</summary>
        internal string? Check(ExprId type, ExprId value, params NameId[] levels)
        {
            try
            {
                Tc.AddDeclaration(ConstantKind.Definition, N("t" + _serial++), levels, type, value);
                return null;
            }
            catch (TypeCheckException e) { return e.Message; }
        }
    }

    // Lean from 4.37 on refuses the let over At, since it does not look through the variable of a
    // let for the constructor of a proof. Diesis puts the value in its place. That is sound, and
    // it is the one thing these cases accept that such a Lean does not.
    [Theory]
    [InlineData(true, true)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(false, false)]
    public void A_body_that_computes_with_the_proof_is_accepted(bool value, bool structure)
    {
        var w = new World(value);
        ExprId type = structure ? w.Both : w.AtA, made = structure ? w.Mk : w.MkAt;
        ExprId Open(ExprId x, ExprId proof) => structure ? w.Open(x, proof) : w.OpenAt(x, proof);
        // let h : Both := mk p q; use (Both.rec (fun p _ => c a p) h) (c a p) (r (c a p))
        ExprId Body(string shown) => w.App(w.C("use"), Open(w.C("a"), w.V(0)), w.Seen(w.C("a")), w.App(w.C("r"), w.Seen(w.C(shown))));
        Assert.Null(w.Check(w.G, w.Let(type, made, Body("a"))));
        Assert.NotNull(w.Check(w.G, w.Let(type, made, Body("b"))));
        // The same inside an argument, below a function and behind another proof.
        ExprId inner = w.Let(w.P, w.C("p"), w.Let(type, made, w.App(w.C("use"), Open(w.V(4), w.V(0)), w.Seen(w.V(2)), w.App(w.C("r"), w.Seen(w.V(2))))));
        Assert.Null(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, w.App(w.C("any"), w.G, inner))));
        // As a function the body has no value to compute with. It is refused, unless the kernel
        // takes a proof of a structure apart, as Lean does from 4.37 on.
        string? function = w.Check(w.G, w.App(w.Lam(type, Body("a")), made));
        if (structure && LeanProfile.Version != "4.36.0") Assert.Null(function); else Assert.NotNull(function);
        Assert.NotNull(w.Check(w.G, w.App(w.Lam(type, Body("b")), made)));
        // A refusal and a second attempt leave nothing behind.
        Assert.Null(w.Check(w.G, w.Let(type, made, w.C("g"))));
        Assert.NotNull(w.Check(w.G, w.Let(type, made, Body("b"))));
        Assert.Null(w.Check(w.G, w.Let(type, made, Body("a"))));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_wrong_proof_is_refused_used_or_not(bool value)
    {
        const string LetValue = "A let binding's value does not match its declared type.";
        foreach (string wrong in new[] { "q", "a", "P" })
        {
            var w = new World(value);
            foreach (ExprId body in new[] { w.C("g"), w.App(w.C("on"), w.V(0)) })
            {
                string? reason = w.Check(w.G, w.Let(w.P, w.C(wrong), body));
                if (value) Assert.Equal(LetValue, reason); else Assert.NotNull(reason);
                Assert.Null(w.Check(w.G, w.Let(w.P, w.C("p"), body)));
                // Below a function and as an argument, with a value that is an open application.
                ExprId bad = w.App(w.Lam(w.T, w.C(wrong)), w.V(0)), good = w.App(w.Lam(w.T, w.C("p")), w.V(0));
                Assert.NotNull(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, w.Let(w.P, bad, body))));
                Assert.Null(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, w.Let(w.P, good, body))));
                Assert.NotNull(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, w.App(w.C("any"), w.G, w.Let(w.P, bad, body)))));
                Assert.Null(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, w.App(w.C("any"), w.G, w.Let(w.P, good, body)))));
            }
            // A let of a let.
            Assert.NotNull(w.Check(w.G, w.Let(w.P, w.Let(w.P, w.C(wrong), w.V(0)), w.C("g"))));
            Assert.NotNull(w.Check(w.G, w.Let(w.P, w.Let(w.P, w.C("p"), w.C(wrong)), w.C("g"))));
            Assert.Null(w.Check(w.G, w.Let(w.P, w.Let(w.P, w.C("p"), w.V(0)), w.C("g"))));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_local_has_only_the_type_of_the_proof(bool value)
    {
        var w = new World(value);
        Assert.NotNull(w.Check(w.G, w.Let(w.P, w.C("p"), w.V(0))));
        Assert.NotNull(w.Check(w.Q, w.Let(w.P, w.C("p"), w.V(0))));
        Assert.Null(w.Check(w.P, w.Let(w.P, w.C("p"), w.V(0))));
        // A declared type that names a proof of the same proposition is not about the local.
        ExprId about = w.Axiom("About", w.Pi(w.P, w.Type)), some = w.Axiom("some", w.Pi(w.P, w.App(about, w.V(0))));
        Assert.Null(w.Check(w.App(about, w.C("p2")), w.Let(w.P, w.C("p"), w.App(some, w.V(0)))));
        // Data stays a value: h is a, and is not b.
        ExprId Data(string shown) => w.Let(w.T, w.C("a"), w.App(w.C("use"), w.V(0), w.C("a"), w.App(w.C("r"), w.C(shown))));
        Assert.Null(w.Check(w.G, Data("a")));
        Assert.NotNull(w.Check(w.G, Data("b")));
        // So does data that an open application computes.
        ExprId Computed(int shown) => w.Lam(w.T, w.Lam(w.T, w.Let(w.T, w.App(w.Lam(w.T, w.V(0)), w.V(1)),
            w.App(w.C("use"), w.V(0), w.V(2), w.App(w.C("r"), w.V(shown))))));
        Assert.Null(w.Check(w.Pi(w.T, w.Pi(w.T, w.G)), Computed(2)));
        Assert.NotNull(w.Check(w.Pi(w.T, w.Pi(w.T, w.G)), Computed(1)));
        string? wrong = w.Check(w.Pi(w.T, w.Pi(w.T, w.G)), w.Lam(w.T, w.Lam(w.T, w.Let(w.G, w.App(w.Lam(w.T, w.V(0)), w.V(1)), w.V(0)))));
        if (value) Assert.Equal("A let binding's value does not match its declared type.", wrong); else Assert.NotNull(wrong);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_argument_that_is_a_let_is_checked_against_its_domain(bool value)
    {
        var w = new World(value);
        ExprId type = w.Pi(w.T, w.Pi(w.T, w.G));
        string? Of(ExprId body) => w.Check(type, w.Lam(w.T, w.Lam(w.T, body)));
        ExprId Under(ExprId body) => w.Let(w.P, w.C("p"), body);
        // The value of the let decides the later domain. Variables: 1 is x, 0 is y, one more below the let.
        Assert.Null(Of(w.App(w.C("at"), Under(w.V(2)), w.App(w.C("d"), w.V(1)))));
        Assert.NotNull(Of(w.App(w.C("at"), Under(w.V(2)), w.App(w.C("d"), w.V(0)))));
        // The domain is a constant, an earlier argument, a function type.
        foreach ((ExprId wrong, string at) in new[] { (Under(w.V(0)), "0"), (Under(w.App(w.C("d"), w.V(2))), "0") })
        {
            string? reason = Of(w.App(w.C("at"), wrong, w.App(w.C("d"), w.V(1))));
            if (value) Assert.Equal($"Argument {at} has the wrong type.", reason); else Assert.NotNull(reason);
        }
        Assert.Null(Of(w.App(w.C("any"), w.T, Under(w.V(2)))));
        Assert.NotNull(Of(w.App(w.C("any"), w.G, Under(w.V(2)))));
        Assert.Null(Of(w.App(w.C("far"), w.T, w.G, Under(w.V(2)))));
        Assert.NotNull(Of(w.App(w.C("far"), w.G, w.T, Under(w.V(2)))));
        Assert.Null(Of(w.App(w.C("fn"), Under(w.Lam(w.T, w.V(3))))));
        Assert.NotNull(Of(w.App(w.C("fn"), Under(w.Lam(w.T, w.V(1))))));
        Assert.NotNull(Of(w.App(w.C("fn"), Under(w.Lam(w.G, w.V(3))))));
    }

    [Fact]
    public void A_kept_let_does_not_vouch_for_undeclared_levels()
    {
        var w = new World();
        NameId u = w.N("v");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("L"), [u], w.Prop, null);
        LevelId level = w.A.Levels.Param(u);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("l"), [u], w.C("L", level), null);
        ExprId value = w.Let(w.C("L", level), w.C("l", level), w.C("p"));
        ExprId term = w.Let(w.P, value, w.C("g"));
        Assert.Null(w.Check(w.G, term, u));
        Assert.NotNull(w.Check(w.G, term));
        Assert.NotNull(w.Check(w.G, term, w.N("other")));
        Assert.Null(w.Check(w.G, term, w.N("other"), u));
    }

    [Fact]
    public void A_kept_let_answers_only_for_its_own_type_and_environment()
    {
        var w = new World();
        // The same open let as a value of two types, and below two variables of different types.
        ExprId same = w.Let(w.P, w.C("p"), w.V(1));
        ExprId Two(ExprId first, ExprId second) => w.Let(first, same, w.Let(second, w.A.Let(w.N("h"), w.P, w.C("p"), w.V(2)), w.C("g")));
        Assert.Null(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, Two(w.T, w.T))));
        Assert.NotNull(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, Two(w.T, w.G))));
        Assert.NotNull(w.Check(w.Pi(w.T, w.G), w.Lam(w.T, Two(w.G, w.T))));
        Assert.NotNull(w.Check(w.Pi(w.G, w.G), w.Lam(w.G, Two(w.T, w.T))));
        Assert.Null(w.Check(w.Pi(w.G, w.G), w.Lam(w.G, Two(w.G, w.G))));
        // The very same term and type twice, where its variable is z : T first and y second.
        ExprId Again(ExprId type, ExprId y) => w.Lam(w.T, w.Let(w.T, same, w.Let(type, y, w.Let(w.T, same, w.C("g")))));
        Assert.Null(w.Check(w.Pi(w.T, w.G), Again(w.T, w.C("a"))));
        Assert.NotNull(w.Check(w.Pi(w.T, w.G), Again(w.G, w.C("g"))));
    }

    [Fact]
    public void Limits_give_the_same_answers()
    {
        foreach (long limit in new[] { TypeChecker.NoLimit, 1_000_000 })
        {
            var w = new World();
            w.Tc.FuelPerDeclaration = limit;
            ExprId Body(ExprId open, string shown) => w.App(w.C("use"), open, w.Seen(w.C("a")), w.App(w.C("r"), w.Seen(w.C(shown))));
            ExprId both = w.Open(w.C("a"), w.V(0)), at = w.OpenAt(w.C("a"), w.V(0));
            Assert.Null(w.Check(w.G, w.Let(w.Both, w.Mk, Body(both, "a"))));
            Assert.NotNull(w.Check(w.G, w.Let(w.Both, w.Mk, Body(both, "b"))));
            Assert.Null(w.Check(w.G, w.Let(w.AtA, w.MkAt, Body(at, "a"))));
            Assert.NotNull(w.Check(w.G, w.Let(w.AtA, w.MkAt, Body(at, "b"))));
            Assert.Null(w.Check(w.G, w.Let(w.P, w.C("p"), w.App(w.C("on"), w.V(0)))));
        }
    }

#if DIESIS_V5
    // v(n) := let x := v(n-1); let y := v(n-1); z has 2^n paths and n^2 terms at most.
    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(false, false)]
    public void A_shared_let_is_checked_once(bool proof, bool open)
    {
        var w = new World();
        ExprId type = proof ? w.P : w.T;
        var made = new Dictionary<(int, int), ExprId>();
        ExprId Chain(int n, int depth)
        {
            if (made.TryGetValue((n, depth), out ExprId e)) return e;
            ExprId end = open ? w.V(depth + (n == 0 ? 0 : 2)) : w.C(proof ? "p" : "a");
            return made[(n, depth)] = n == 0 ? end
                : w.Let(type, Chain(n - 1, depth), w.Let(type, Chain(n - 1, depth + 1), end));
        }
        long before = w.Tc.FuelBurned;
        Assert.Null(open ? w.Check(w.Pi(type, type), w.Lam(type, Chain(20, 0))) : w.Check(type, Chain(20, 0)));
        Assert.InRange(w.Tc.FuelBurned - before, 1, 40_000);
    }
#endif

    // Every generated term gets the answer of the classic checker, right or wrong.
    [Fact]
    public void Random_lets_get_the_answer_of_the_other_checker()
    {
        int accepted = 0, refused = 0;
        for (int seed = 0; seed < 600; seed++)
        {
            string? fast = Build(seed, true), slow = Build(seed, false);
            Assert.True(fast is null == slow is null, $"seed {seed}: {fast ?? "accepted"} against {slow ?? "accepted"}");
            if (fast is null) accepted++; else refused++;
        }
        Assert.InRange(accepted, 100, 550);
        Assert.InRange(refused, 50, 500);

        static string? Build(int seed, bool value)
        {
            var w = new World(value); var rng = new Random(seed);
            var scope = new List<char>();   // t, g, p, b: the types T, G, P, Both of the variables, outermost first
            ExprId Of(char c) => c switch { 't' => w.T, 'g' => w.G, 'p' => w.P, _ => w.Both };
            ExprId Term(char want, int fuel)
            {
                if (rng.Next(60) == 0) want = "tgpb"[rng.Next(4)];
                if (fuel > 0 && rng.Next(3) != 0)
                {
                    if (rng.Next(2) == 0)
                    {
                        char kind = "ttpbbg"[rng.Next(6)];
                        ExprId v = Term(kind, fuel - 1);
                        scope.Add(kind); ExprId b = Term(want, fuel - 1); scope.RemoveAt(scope.Count - 1);
                        return w.Let(Of(kind), v, b);
                    }
                    if (want == 't' && rng.Next(4) == 0) return w.Seen(Term('t', 0));
                    if (want == 't') return w.Open(Term('t', 0) is var c && w.A.IsClosed(c) ? c : w.C("a"), Term('b', fuel - 1));
                    if (want == 'g')
                    {
                        ExprId x = Term('t', fuel - 1), y = rng.Next(4) == 0 ? w.Seen(w.C("a")) : rng.Next(3) == 0 ? Term('t', 0) : x, z = rng.Next(3) == 0 ? Term('t', 0) : rng.Next(2) == 0 ? x : y;
                        return rng.Next(3) switch
                        {
                            0 => w.App(w.C("use"), x, y, w.App(w.C("r"), z)),
                            1 => w.App(w.C("at"), x, w.App(w.C("d"), z)),
                            _ => w.App(w.C("any"), w.G, Term('g', fuel - 1)),
                        };
                    }
                }
                for (int tries = 0; tries < 3 && scope.Count > 0; tries++)
                {
                    int i = rng.Next(scope.Count);
                    if (scope[i] == want) return w.V(scope.Count - 1 - i);
                }
                return want switch { 't' => w.C(rng.Next(2) == 0 ? "a" : "b"), 'g' => w.C("g"), 'p' => w.C("p"), _ => w.Mk };
            }
            scope.Add('t'); scope.Add('b');
            return w.Check(w.Pi(w.T, w.Pi(w.Both, w.G)), w.Lam(w.T, w.Lam(w.Both, Term('g', 6))));
        }
    }
}
