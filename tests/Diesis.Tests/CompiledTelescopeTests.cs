// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Exercises compiled constant telescopes, closed-prefix telescope caching,
/// direct inductive-family argument conversion, compiled arrow domains,
/// and domain evaluation fast paths, including malformed and invalid inputs.
/// </summary>
public abstract class CompiledTelescopeTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    protected Fixture NewFixture() => new(UseValueChecker);

    protected sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }

        public ExprId Prop { get; }
        public ExprId Type { get; }
        public ExprId Type1 { get; }
        public ExprId D { get; }
        public ExprId E { get; }
        public ExprId D1 { get; }
        public ExprId D2 { get; }
        public ExprId E1 { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("motive_u");

            Prop = Arena.Sort(LevelArena.Zero);
            Type = Arena.Sort(Levels.Literal(1));
            Type1 = Arena.Sort(Levels.Literal(2));

            D = Ax("D", Type);
            E = Ax("E", Type);
            D1 = Ax("d1", D);
            D2 = Ax("d2", D);
            E1 = Ax("e1", E);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Ax(string name, ExprId type, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), lparams, type, null);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public ExprId Def(string name, ExprId type, ExprId value, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, type, value);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public void Accepts(ExprId type, ExprId value, params NameId[] lparams)
            => Tc.AddDeclaration(ConstantKind.Definition, N("ok" + Names.Count), lparams, type, value);

        public void Rejects(ExprId type, ExprId value, params NameId[] lparams)
            => Assert.Throws<TypeCheckException>(() =>
                Tc.AddDeclaration(ConstantKind.Definition, N("bad" + Names.Count), lparams, type, value));
    }

    [Fact]
    public void Closed_prefix_cache_distinguishes_demanded_erased_prefix_arguments()
    {
        var f = NewFixture();
        // g (p : D) (T : Type) (x : T) : D — first argument p is erased in g's type!
        ExprId g = f.Ax("g", f.Pi(f.D, f.Pi(f.Type, f.Pi(f.V(0), f.D))));
        ExprId tag = f.Ax("tag", f.Pi(f.D, f.Type));
        ExprId mkTag = f.Ax("mkTag", f.Pi(f.D, f.App(tag, f.V(0))));
        ExprId use = f.Ax("use", f.Pi(f.Type, f.Pi(f.V(0), f.D)));

        // Closed prefix (g d1 D) used first in non-demanded position, then in demanded position.
        ExprId pref1 = f.App(g, f.D1, f.D);
        ExprId pref2 = f.App(g, f.D2, f.D);

        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(pref1, f.V(0))));
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(use, f.App(tag, f.App(pref1, f.V(0))), f.App(mkTag, f.App(pref1, f.V(0))))));
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(use, f.App(tag, f.App(pref1, f.V(0))), f.App(mkTag, f.App(pref2, f.V(0))))));
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(pref1, f.E1)));
    }

    [Fact]
    public void Closed_prefix_cache_respects_universe_parameter_declarations()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));
        // poly.{u} (A : Sort u) (x : A) : A
        f.Ax("poly", f.Pi(sortU, f.Pi(f.V(0), f.V(1))), u);

        ExprId polyU = f.C("poly", f.Levels.Param(u));
        ExprId poly1 = f.C("poly", f.Levels.Literal(1));
        ExprId closedPrefixU = f.App(polyU, f.Prop);

        // Admit a declaration with [u] that caches the closed prefix `poly.{u} Prop` (Wait: Prop : Sort 1, so use Sort u).
        ExprId sortU0 = f.Arena.Sort(f.Levels.Param(u));
        ExprId polySuccU = f.C("poly", f.Levels.Succ(f.Levels.Param(u)));
        ExprId closedPrefixSuccU = f.App(polySuccU, sortU0);

        // Valid when u is declared.
        f.Accepts(f.Pi(sortU0, sortU0), f.Lam(sortU0, f.App(closedPrefixSuccU, f.V(0))), u);
        // Must reject when u is NOT declared, even immediately after caching in the same session.
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(closedPrefixSuccU, f.V(0))));
        // Sanity check closed prefix with literal level still works.
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(f.App(poly1, f.D), f.V(0))));
        _ = closedPrefixU;
    }

    [Fact]
    public void Closed_prefix_over_unfolded_alias_and_over_applied_telescope()
    {
        var f = NewFixture();
        ExprId alias = f.Def("TwoArg", f.Type, f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId k = f.Ax("k", alias);
        ExprId pref = f.App(k, f.D1);

        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(pref, f.V(0))));
        f.Rejects(f.Pi(f.E, f.D), f.Lam(f.E, f.App(pref, f.V(0))));

        // Over-application past the syntactic telescope (id (D -> D -> D) k d1 x).
        ExprId idFn = f.Ax("idFn", f.Pi(f.Type, f.Pi(f.V(0), f.V(1))));
        ExprId overPref = f.App(idFn, f.Pi(f.D, f.Pi(f.D, f.D)), k, f.D1);
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(overPref, f.V(0))));
        f.Rejects(f.Pi(f.E, f.D), f.Lam(f.E, f.App(overPref, f.V(0))));
    }

    [Fact]
    public void Telescope_with_more_than_32_binders_checks_partial_boundary_and_large_calls()
    {
        var f = NewFixture();
        // Build a 35-binder function: D -> D -> ... -> E -> D (arg 33 is E, all others D).
        ExprId ty = f.D;
        for (int idx = 34; idx >= 0; idx--)
            ty = f.Pi(idx == 33 ? f.E : f.D, ty);
        ExprId big = f.Ax("big35", ty);

        // Partial application to 32 args (exact compiled telescope boundary).
        ExprId partial32 = big;
        for (int i = 0; i < 32; i++) partial32 = f.App(partial32, f.D1);
        f.Accepts(f.Pi(f.D, f.Pi(f.E, f.Pi(f.D, f.D))), partial32);

        // Full 35-arg application (InferAppLarge path).
        ExprId fullGood = f.App(partial32, f.D1, f.E1, f.D1);
        f.Accepts(f.D, fullGood);

        // Wrong type at position 33 (past the 32-binder compiled boundary).
        ExprId fullBad33 = f.App(partial32, f.D1, f.D1, f.D1);
        f.Rejects(f.D, fullBad33);

        // Wrong type at position 31 (last compiled binder).
        ExprId bad31 = big;
        for (int i = 0; i < 31; i++) bad31 = f.App(bad31, f.D1);
        f.Rejects(f.Pi(f.D, f.Pi(f.E, f.Pi(f.D, f.D))), f.App(bad31, f.E1));
    }

    [Fact]
    public void Direct_inductive_family_argument_conversion_accepts_convertible_and_rejects_mismatched()
    {
        var f = NewFixture();
        // Declare inductive Box (A B : Type) : Type | mk : A -> B -> Box A B
        NameId boxName = f.N("Box");
        NameId mkName = f.N("Box.mk");
        ExprId boxType = f.Pi(f.Type, f.Pi(f.Type, f.Type));
        ExprId boxConst = f.Arena.Const(boxName, ReadOnlySpan<LevelId>.Empty);
        ExprId mkType = f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.V(1), f.Pi(f.V(1), f.App(boxConst, f.V(3), f.V(2))))));
        f.Tc.AddInductive(
            new InductiveDecl(boxName, [], boxType, 2, 0, [new ConstructorDecl(mkName, mkType)]),
            f.N("Box.rec"));

        ExprId aliasD = f.Def("AliasD", f.Type, f.D);
        ExprId consumer = f.Ax("useBox", f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.App(boxConst, f.V(1), f.V(0)), f.D))));
        ExprId bDD = f.Ax("bDD", f.App(boxConst, f.D, f.D));
        ExprId bAliasD = f.Ax("bAliasD", f.App(boxConst, aliasD, f.D));
        ExprId bED = f.Ax("bED", f.App(boxConst, f.E, f.D));

        // Exact match and convertible argument (AliasD ≡ D) both succeed.
        f.Accepts(f.D, f.App(consumer, f.D, f.D, bDD));
        f.Accepts(f.D, f.App(consumer, f.D, f.D, bAliasD));
        f.Accepts(f.D, f.App(consumer, aliasD, f.D, bDD));

        // Mismatched inductive argument must be rejected.
        f.Rejects(f.D, f.App(consumer, f.D, f.D, bED));
        f.Rejects(f.D, f.App(consumer, f.D, f.E, bDD));
    }

    [Fact]
    public void Direct_inductive_family_conversion_checks_universe_levels_and_proof_irrelevance()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));

        // Universe-polymorphic inductive Wrap.{u} (A : Sort u) : Sort u | mk : A -> Wrap.{u} A
        NameId wrapName = f.N("Wrap");
        NameId wrapMk = f.N("Wrap.mk");
        ExprId wrapConstU = f.C("Wrap", f.Levels.Param(u));
        f.Tc.AddInductive(
            new InductiveDecl(wrapName, [u], f.Pi(sortU, sortU), 1, 0,
                [new ConstructorDecl(wrapMk, f.Pi(sortU, f.Pi(f.V(0), f.App(wrapConstU, f.V(1)))))]),
            f.N("Wrap.rec"));

        ExprId wrap1 = f.C("Wrap", f.Levels.Literal(1));
        ExprId wrap2 = f.C("Wrap", f.Levels.Literal(2));
        ExprId consume1 = f.Ax("consumeWrap1", f.Pi(f.Type, f.Pi(f.App(wrap1, f.V(0)), f.D)));
        ExprId wType = f.Ax("wType", f.App(wrap2, f.Type));
        ExprId wD = f.Ax("wD", f.App(wrap1, f.D));

        f.Accepts(f.D, f.App(consume1, f.D, wD));
        // Different universe level (Wrap.{2} vs Wrap.{1}) must be rejected even with same name.
        f.Rejects(f.D, f.App(consume1, f.D, wType));

        // Inductive with a proof parameter: Refined (A : Type) (P : Prop) (h : P) : Type
        NameId refName = f.N("Refined");
        NameId refMk = f.N("Refined.mk");
        ExprId refConst = f.C("Refined");
        ExprId refType = f.Pi(f.Type, f.Pi(f.Prop, f.Pi(f.V(0), f.Type)));
        ExprId refMkType = f.Pi(f.Type, f.Pi(f.Prop, f.Pi(f.V(0), f.App(refConst, f.V(2), f.V(1), f.V(0)))));
        f.Tc.AddInductive(
            new InductiveDecl(refName, [], refType, 3, 0, [new ConstructorDecl(refMk, refMkType)]),
            f.N("Refined.rec"));

        ExprId P = f.Ax("P", f.Prop);
        ExprId p1 = f.Ax("p1", P);
        ExprId p2 = f.Ax("p2", P);
        ExprId useRef = f.Ax("useRef", f.Pi(f.Type, f.Pi(f.Prop, f.Pi(f.V(0), f.Pi(f.App(refConst, f.V(2), f.V(1), f.V(0)), f.D)))));
        ExprId rD1 = f.Ax("rD1", f.App(refConst, f.D, P, p1));
        ExprId rE1 = f.Ax("rE1", f.App(refConst, f.E, P, p1));

        // Different proofs of P are definitionally equal by proof irrelevance.
        f.Accepts(f.D, f.App(useRef, f.D, P, p2, rD1));
        // Non-proof parameter mismatch (E vs D) must still be rejected.
        f.Rejects(f.D, f.App(useRef, f.D, P, p2, rE1));
    }

    [Fact]
    public void Compiled_arrow_domains_accept_matching_and_reject_swapped_or_wrong_sort()
    {
        var f = NewFixture();
        // takeArrow (A B : Type) (f : A -> B) : D
        ExprId takeArrow = f.Ax("takeArrow", f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.Pi(f.V(1), f.V(1)), f.D))));
        // takePred (A : Type) (P : A -> Prop) : D
        ExprId takePred = f.Ax("takePred", f.Pi(f.Type, f.Pi(f.Pi(f.V(0), f.Prop), f.D)));

        ExprId fDE = f.Ax("fDE", f.Pi(f.D, f.E));
        ExprId fED = f.Ax("fED", f.Pi(f.E, f.D));
        ExprId pD = f.Ax("pD", f.Pi(f.D, f.Prop));
        ExprId pE = f.Ax("pE", f.Pi(f.E, f.Prop));
        ExprId tD = f.Ax("tD", f.Pi(f.D, f.Type));

        f.Accepts(f.D, f.App(takeArrow, f.D, f.E, fDE));
        f.Rejects(f.D, f.App(takeArrow, f.D, f.E, fED));
        f.Rejects(f.D, f.App(takeArrow, f.D, f.D, fDE));

        f.Accepts(f.D, f.App(takePred, f.D, pD));
        f.Rejects(f.D, f.App(takePred, f.D, pE));
        f.Rejects(f.D, f.App(takePred, f.D, tD));
    }

    [Fact]
    public void A_domain_two_levels_deep_reads_the_argument_it_names()
    {
        var f = NewFixture();
        ExprId family = f.Ax("family", f.Pi(f.D, f.Type));
        ExprId pair = f.Ax("pair", f.Pi(f.Type, f.Pi(f.Type, f.Type)));
        ExprId Wrapped(ExprId of) => f.App(pair, f.E, f.App(family, of));
        ExprId h1 = f.Ax("h1", Wrapped(f.D1));
        ExprId h2 = f.Ax("h2", Wrapped(f.D2));
        ExprId f1 = f.Ax("f1", f.App(family, f.D1));
        ExprId f2 = f.Ax("f2", f.App(family, f.D2));
        ExprId d3 = f.Ax("d3", f.D);
        ExprId f3 = f.Ax("f3", f.App(family, d3));
        ExprId h3 = f.Ax("h3", Wrapped(d3));
        // A later domain names the other argument, or that one would not be kept at all.
        ExprId second = f.Ax("second", f.Pi(f.D, f.Pi(f.D, f.Pi(Wrapped(f.V(0)), f.Pi(f.App(family, f.V(2)), f.D)))));
        ExprId first = f.Ax("first", f.Pi(f.D, f.Pi(f.D, f.Pi(Wrapped(f.V(1)), f.Pi(f.App(family, f.V(1)), f.D)))));

        // A domain gets a pattern of its own when it is asked for a second time.
        for (int i = 0; i < 2; i++)
        {
            f.Accepts(f.D, f.App(second, f.D1, f.D1, h1, f1));
            f.Accepts(f.D, f.App(second, f.D2, f.D2, h2, f2));
            f.Accepts(f.D, f.App(first, f.D1, f.D1, h1, f1));
            f.Accepts(f.D, f.App(first, f.D2, f.D2, h2, f2));
        }

        // Other first arguments than above, whose telescope is not at hand with them written in.
        f.Rejects(f.D, f.App(second, f.D1, f.D2, h1, f1));
        f.Rejects(f.D, f.App(second, f.D2, d3, h2, f2));
        f.Rejects(f.D, f.App(first, f.D1, d3, h3, f3));
        f.Rejects(f.D, f.App(first, f.D2, f.D1, h1, f1));
        f.Accepts(f.D, f.App(second, d3, f.D1, h1, f3));
        f.Accepts(f.D, f.App(first, f.D1, f.D2, h1, f2));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void An_argument_of_three_variables_depends_on_each_of_them(int other)
    {
        var f = NewFixture();
        ExprId three = f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId g = f.Ax("g", three);
        ExprId h = f.Ax("h", f.Pi(f.D, f.D));
        ExprId family = f.Ax("family", f.Pi(f.D, f.Type));
        ExprId body = f.App(h, f.App(g, f.V(2), f.V(1), f.V(0)));
        ExprId wrapped = f.Def("wrapped", three, f.Lam(f.D, f.Lam(f.D, f.Lam(f.D, body))));
        ExprId[] arguments = [f.D1, f.D1, f.D1];
        ExprId here = f.App(family, f.App(wrapped, arguments));
        ExprId proof = f.Ax("proof", here);
        arguments[other] = f.D2;
        ExprId there = f.App(family, f.App(wrapped, arguments));

        f.Accepts(here, proof);
        f.Rejects(there, proof);

        // The same under binders, where the type of an application is compared with the domain.
        ExprId takes = f.Ax("takes", f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.Pi(f.App(family, body), f.D)))));
        f.Accepts(f.D, f.App(takes, f.D1, f.D1, f.D1, proof));
        f.Rejects(f.D, f.App(f.App(takes, arguments), proof));
    }

    [Fact]
    public void Domain_evaluation_fast_paths_reject_malformed_domains_and_accept_type_aliases()
    {
        var f = NewFixture();

        // Malformed BVar domain: `n : D` is data, not a Sort.
        f.Rejects(f.Pi(f.D, f.Type), f.Lam(f.D, f.Pi(f.V(0), f.D)));
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.Lam(f.V(0), f.V(0))));

        // Reducible alias for Type: `MyType := Type`, `fun (T : MyType) (x : T) => x` must succeed.
        ExprId myType = f.Def("MyType", f.Type1, f.Type);
        f.Accepts(f.Pi(myType, f.Pi(f.V(0), f.V(1))), f.Lam(myType, f.Lam(f.V(0), f.V(0))));

        // Undeclared universe parameter in Sort domain must be rejected.
        NameId u = f.N("undeclared_u");
        ExprId badSort = f.Arena.Sort(f.Levels.Param(u));
        f.Rejects(f.Pi(badSort, f.D), f.Lam(badSort, f.D1));
        f.Rejects(f.Type1, f.Pi(badSort, f.D));

        // Universe metavariable in Sort domain must be rejected.
        ExprId mvarSort = f.Arena.Sort(f.Levels.MVar(1));
        f.Rejects(f.Pi(mvarSort, f.D), f.Lam(mvarSort, f.D1));

        // Loose BVar in domain must be rejected.
        f.Rejects(f.Type, f.Pi(f.V(3), f.D));

        // Lambda checked against a non-function expected type must be rejected.
        f.Rejects(f.D, f.Lam(f.D, f.V(0)));
    }

    [Fact]
    public void InferRemaining_checks_open_lambdas_against_ForallConst_and_dependent_domains()
    {
        var f = NewFixture();
        // Local function head: h : (D -> D) -> D
        ExprId hTy = f.Pi(f.Pi(f.D, f.D), f.D);
        f.Accepts(f.Pi(hTy, f.D), f.Lam(hTy, f.App(f.V(0), f.Lam(f.D, f.V(0)))));
        f.Rejects(f.Pi(hTy, f.D), f.Lam(hTy, f.App(f.V(0), f.Lam(f.E, f.V(0)))));
        f.Rejects(f.Pi(hTy, f.D), f.Lam(hTy, f.App(f.V(0), f.Lam(f.D, f.E1))));

        // Local dependent function head: h : (A : Type) -> (A -> D) -> D
        ExprId depH = f.Pi(f.Type, f.Pi(f.Pi(f.V(0), f.D), f.D));
        f.Accepts(f.Pi(depH, f.Pi(f.Type, f.D)), f.Lam(depH, f.Lam(f.Type, f.App(f.V(1), f.V(0), f.Lam(f.V(0), f.D1)))));
        f.Rejects(f.Pi(depH, f.Pi(f.Type, f.D)), f.Lam(depH, f.Lam(f.Type, f.App(f.V(1), f.V(0), f.Lam(f.E, f.D1)))));
    }
}

public sealed class CompiledTelescopeTests(ValueKernelClassGuard guard) : CompiledTelescopeTestsBase(guard)
{
    protected override bool UseValueChecker => true;

    [Fact]
    public void Closed_prefix_cache_and_call_link_invalidate_after_withdrawal()
    {
        var f = NewFixture();
        ExprId c = f.Ax("temp", f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId pref = f.App(c, f.D1);

        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(pref, f.V(0))));

        // Admit and cache a second constant, then withdraw it from the environment.
        ExprId c2 = f.Ax("ephemeral", f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId pref2 = f.App(c2, f.D1);
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(pref2, f.V(0))));

        f.Env.Withdraw(f.N("ephemeral"));
        // `ephemeral` is no longer in the environment; neither CallLink nor ClosedPrefixSlot may admit it.
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(pref2, f.V(0))));
        f.Rejects(f.D, f.App(c2, f.D1, f.D2));
    }
}

public sealed class CompiledTelescopeTests_TermKernel(ValueKernelClassGuard guard) : CompiledTelescopeTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
