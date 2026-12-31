// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Conditions under which <c>FirstOtherConstants</c> and <c>FamiliesClash</c> reject an early
/// argument comparison for bare and applied inductive types, and where unfolding still decides.
/// </summary>
public sealed class BareFamilyClashTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        private readonly NameTable _names = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public TypeChecker Tc { get; }
        public ExprId T { get; }
        public ExprId Type0 { get; }

        public World()
        {
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("w"), UseValueChecker = true };
            Type0 = A.Sort(Levels.Literal(1));
            T = Axiom("T", Type0);
            Axiom("a", T);
            Axiom("b", T);
        }

        public ValueChecker Checker
        {
            get
            {
                Assert.False(Tc.IsDefEq(C("a"), C("b")));
                ValueChecker checker = Tc.ValueCheckerForTesting!;
                checker.SetVisibilityForTesting(int.MaxValue);
                return checker;
            }
        }

        public NameId N(string s) => _names.FromParts(s);
        public ExprId C(string s, params LevelId[] ls) => A.Const(N(s), ls);
        public ExprId V(int i) => A.BVar((uint)i);
        public ConstantInfo Info(string s) => Tc.Environment.Find(N(s))!;
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        public ExprId Define(string name, ExprId type, ExprId value)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
            return C(name);
        }

        public void AddBareInductive(string name, params NameId[] levelParams)
        {
            LevelId sort = levelParams.Length == 0
                ? Levels.Literal(1)
                : Levels.Succ(Levels.Param(levelParams[0]));
            LevelId[] selfLevels = levelParams.Select(p => Levels.Param(p)).ToArray();
            Tc.AddInductive(
                new InductiveDecl(
                    N(name),
                    levelParams,
                    A.Sort(sort),
                    0,
                    0,
                    [new ConstructorDecl(N("mk" + name), C(name, selfLevels))]),
                N("rec" + name));
        }

        public void AddUnaryInductive(string name, params NameId[] levelParams)
        {
            LevelId sort = levelParams.Length == 0
                ? Levels.Literal(1)
                : Levels.Succ(Levels.Param(levelParams[0]));
            LevelId[] selfLevels = levelParams.Select(p => Levels.Param(p)).ToArray();
            Tc.AddInductive(
                new InductiveDecl(
                    N(name),
                    levelParams,
                    Pi(T, A.Sort(sort)),
                    1,
                    0,
                    [new ConstructorDecl(N("mk" + name), Pi(T, App(C(name, selfLevels), V(0))))]),
                N("rec" + name));
        }
    }

    private static object? Run(ValueChecker checker, string name, Type[] types, params object?[] args)
    {
        MethodInfo m = typeof(ValueChecker).GetMethod(name, Hidden, binder: null, types, modifiers: null)!;
        return m.Invoke(checker, args);
    }

    private static CheckerMember Field(string name) => new(name);

    private static int FirstOther(ValueChecker checker, uint t, uint s, int start = 0)
        => (int)Run(checker, "FirstOtherConstants", [typeof(uint), typeof(uint), typeof(int)], t, s, start)!;

    private static bool Clash(ValueChecker checker, uint t, uint s, int start = 0)
        => (bool)Run(checker, "FamiliesClash", [typeof(uint), typeof(uint), typeof(int)], t, s, start)!;

    private static bool ArgsEqual(ValueChecker checker, uint t, uint s, ConstantInfo info, int start = 0)
        => (bool)Run(checker, "ArgumentsEqualWithinSteps", [typeof(uint), typeof(uint), typeof(ConstantInfo), typeof(int)], t, s, info, start)!;

    private static bool DefEq(ValueChecker checker, uint t, uint s)
        => (bool)Run(checker, "IsDefEq", [typeof(uint), typeof(uint)], t, s)!;

    // Bare against bare, bare against applied, and applied against bare all clash before the last position,
    // while a head that ignores the clashing argument still compares equal by unfolding.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Bare_and_applied_inductives_clash_without_comparing_and_unfolding_still_decides(bool insideTrial)
    {
        var w = new World();
        w.AddBareInductive("B1");
        w.AddBareInductive("B2");
        w.AddUnaryInductive("I");
        w.Define("id", w.Pi(w.T, w.T), w.Lam(w.T, w.V(0)));
        // Head that ignores its first (Type) argument and returns its second argument.
        w.Define("ign", w.Pi(w.Type0, w.Pi(w.T, w.T)), w.Lam(w.Type0, w.Lam(w.T, w.V(0))));

        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a"));
        uint later = store.MkApp1(store.MkConstMono(w.N("id")), a);
        uint b1 = store.MkConstMono(w.N("B1"));
        uint b2 = store.MkConstMono(w.N("B2"));
        uint ia = store.MkApp1(store.MkConstMono(w.N("I")), a);
        uint head = store.MkConstMono(w.N("ign"));

        uint Call(uint ty, uint x) => store.MkApp(head, [ty, x]);
        if (insideTrial) typeof(ValueChecker).GetProperty("_earlyDeadline", Hidden)!.SetValue(checker, 1L << 40);
        PropertyInfo checks = typeof(ValueChecker).GetProperties(Hidden | BindingFlags.Public).Single(p => p.Name == "SameHeadArgumentChecks");

        foreach ((uint leftTy, uint rightTy) in new[] { (b1, b2), (b1, ia), (ia, b1) })
        {
            uint left = Call(leftTy, a), right = Call(rightTy, later);
            Assert.Equal(0, FirstOther(checker, left, right));
            Assert.True(Clash(checker, left, right));

            object fuelBefore = Field("_fuelBurned").GetValue(checker)!;
            long checksBefore = (long)checks.GetValue(checker)!;
            Assert.False(store.HasArgFail(left, right));
            Assert.False(ArgsEqual(checker, left, right, w.Info("ign")));
            // No fuel spent comparing `a` vs `id a`, and failure is recorded.
            Assert.Equal(fuelBefore, Field("_fuelBurned").GetValue(checker));
            Assert.Equal(1, (long)checks.GetValue(checker)! - checksBefore);
            Assert.True(store.HasArgFail(left, right));

            // Full comparison still unfolds `ign` and returns true!
            Assert.True(DefEq(checker, left, right));
        }

        // Same bare inductive does not clash and succeeds by comparing arguments.
        Assert.Equal(-1, FirstOther(checker, Call(b1, a), Call(b1, later)));
        Assert.False(Clash(checker, Call(b1, a), Call(b1, later)));
        Assert.True(ArgsEqual(checker, Call(b1, a), Call(b1, later), w.Info("ign")));
    }

    // One inductive type at two universe lists must not clash, whether bare or applied.
    [Fact]
    public void One_inductive_at_two_universe_lists_does_not_clash()
    {
        var w = new World();
        NameId u = w.N("u");
        w.AddBareInductive("PolyBare", u);
        w.AddUnaryInductive("PolyApp", u);
        w.Axiom("g", w.Pi(w.A.Sort(w.Levels.Literal(3)), w.Pi(w.T, w.T)));

        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint g = store.MkConstMono(w.N("g"));
        uint a = store.MkConstMono(w.N("a"));
        uint l0 = store.InternLevelList([w.Levels.Literal(0)]);
        uint l1 = store.InternLevelList([w.Levels.Literal(1)]);

        uint pb0 = store.MkConst(w.N("PolyBare"), l0);
        uint pb1 = store.MkConst(w.N("PolyBare"), l1);
        Assert.NotEqual(pb0, pb1);
        Assert.Equal(-1, FirstOther(checker, store.MkApp(g, [pb0, a]), store.MkApp(g, [pb1, a])));
        Assert.False(Clash(checker, store.MkApp(g, [pb0, a]), store.MkApp(g, [pb1, a])));

        uint pa0 = store.MkApp1(store.MkConst(w.N("PolyApp"), l0), a);
        uint pa1 = store.MkApp1(store.MkConst(w.N("PolyApp"), l1), a);
        Assert.NotEqual(pa0, pa1);
        Assert.Equal(0, FirstOther(checker, store.MkApp(g, [pa0, a]), store.MkApp(g, [pa1, a])));
        Assert.False(Clash(checker, store.MkApp(g, [pa0, a]), store.MkApp(g, [pa1, a])));
    }

    // A definition, axiom, or local variable in place of an inductive constant must not clash,
    // on either side and whether bare or applied.
    [Fact]
    public void Definition_axiom_and_variable_do_not_clash_with_inductives()
    {
        var w = new World();
        w.AddBareInductive("B1");
        w.AddBareInductive("B2");
        w.AddUnaryInductive("I");
        w.Define("DefB1", w.Type0, w.C("B1"));
        w.Define("DefI", w.Pi(w.T, w.Type0), w.Lam(w.T, w.App(w.C("I"), w.V(0))));
        w.Axiom("AxBare", w.Type0);
        w.Axiom("AxApp", w.Pi(w.T, w.Type0));
        w.Define("d", w.Pi(w.Type0, w.Pi(w.T, w.T)), w.Lam(w.Type0, w.Lam(w.T, w.V(0))));

        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint d = store.MkConstMono(w.N("d"));
        uint a = store.MkConstMono(w.N("a"));
        uint b1 = store.MkConstMono(w.N("B1"));
        uint ia = store.MkApp1(store.MkConstMono(w.N("I")), a);

        uint defB1 = store.MkConstMono(w.N("DefB1"));
        uint defIa = store.MkApp1(store.MkConstMono(w.N("DefI")), a);
        uint axBare = store.MkConstMono(w.N("AxBare"));
        uint axApp = store.MkApp1(store.MkConstMono(w.N("AxApp")), a);
        // Ensure a local's raw A (localId) equals an inductive's NameId so omitting a
        // Kind guard would misread the variable's raw A field as an inductive constant.
        uint sort1 = store.MkSort(w.Levels.Literal(1));
        uint locBare = store.GetOrCreateCanonicalLocal(0, sort1);
        uint localId = store.Nodes[locBare].A;
        uint nextName = (uint)w.N("Probe").Value;
        if (localId <= nextName)
        {
            w.AddBareInductive("IndForLocal");
            uint targetId = (uint)w.N("IndForLocal").Value;
            for (uint k = 1; store.Nodes[locBare].A < targetId; k++)
                locBare = store.GetOrCreateCanonicalLocal(k, sort1);
            Assert.Equal(targetId, store.Nodes[locBare].A);
        }
        else
        {
            string? matchInd = null;
            for (int k = 0; k < 500; k++)
            {
                string nm = "IndPad" + k;
                if ((uint)w.N(nm).Value == localId) { w.AddBareInductive(nm); matchInd = nm; break; }
            }
            Assert.NotNull(matchInd);
        }
        uint locApp = store.MkApp1(locBare, a);

        uint[] nonInductives = [defB1, defIa, axBare, axApp, locBare, locApp];
        foreach (uint ind in new[] { b1, ia })
        {
            foreach (uint other in nonInductives)
            {
                uint t1 = store.MkApp(d, [ind, a]), s1 = store.MkApp(d, [other, a]);
                uint t2 = store.MkApp(d, [other, a]), s2 = store.MkApp(d, [ind, a]);
                Assert.False(Clash(checker, t1, s1));
                Assert.False(Clash(checker, t2, s2));
            }
        }

        // Definition equal to B1 still succeeds by comparing arguments (not falsely rejected by Clash).
        Assert.True(ArgsEqual(checker, store.MkApp(d, [defB1, a]), store.MkApp(d, [b1, a]), w.Info("d")));
        Assert.True(ArgsEqual(checker, store.MkApp(d, [b1, a]), store.MkApp(d, [defB1, a]), w.Info("d")));
        Assert.True(ArgsEqual(checker, store.MkApp(d, [defIa, a]), store.MkApp(d, [ia, a]), w.Info("d")));
    }

    // A clashing pair in the last position has nothing after it to save: neither FirstOtherConstants
    // nor FamiliesClash reports it, and ArgumentsEqualWithinSteps does not short-circuit.
    [Fact]
    public void Clash_in_last_position_is_not_reported()
    {
        var w = new World();
        w.AddBareInductive("B1");
        w.AddBareInductive("B2");
        w.AddUnaryInductive("I");
        w.Define("d1", w.Pi(w.Type0, w.T), w.Lam(w.Type0, w.C("a")));
        w.Define("d2", w.Pi(w.T, w.Pi(w.Type0, w.T)), w.Lam(w.T, w.Lam(w.Type0, w.V(1))));

        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a"));
        uint b1 = store.MkConstMono(w.N("B1"));
        uint b2 = store.MkConstMono(w.N("B2"));
        uint ia = store.MkApp1(store.MkConstMono(w.N("I")), a);

        foreach ((uint l, uint r) in new[] { (b1, b2), (b1, ia), (ia, b1) })
        {
            uint t1 = store.MkApp1(store.MkConstMono(w.N("d1")), l);
            uint s1 = store.MkApp1(store.MkConstMono(w.N("d1")), r);
            Assert.Equal(-1, FirstOther(checker, t1, s1));
            Assert.False(Clash(checker, t1, s1));

            uint t2 = store.MkApp(store.MkConstMono(w.N("d2")), [a, l]);
            uint s2 = store.MkApp(store.MkConstMono(w.N("d2")), [a, r]);
            Assert.Equal(-1, FirstOther(checker, t2, s2));
            Assert.False(Clash(checker, t2, s2));
        }
    }

    // Bare NeuConst whose NameId happens to equal an applied NeuApp's head ValId must still be
    // found by FirstOtherConstants (na.Kind != nb.Kind must not be omitted).
    [Fact]
    public void Bare_and_applied_with_matching_raw_A_field_still_clash()
    {
        var w = new World();
        w.AddBareInductive("B1");
        w.AddUnaryInductive("I");
        w.Axiom("g", w.Pi(w.Type0, w.Pi(w.T, w.T)));

        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a"));
        uint g = store.MkConstMono(w.N("g"));

        // Ensure an applied inductive head ValId equals a bare inductive's NameId,
        // so na.A == nb.A numerically while na.Kind != nb.Kind.
        uint nextName = (uint)w.N("Probe").Value;
        uint sort1 = store.MkSort(w.Levels.Literal(1));
        for (uint k = 0; store.GetOrCreateCanonicalLocal(1000 + k, sort1) <= nextName; k++) { }
        w.AddUnaryInductive("IPad");
        uint iHead = store.MkConstMono(w.N("IPad"));
        string? matchName = null;
        for (int k = 0; k < 500; k++)
        {
            string nm = "Pad" + k;
            NameId nid = w.N(nm);
            if ((uint)nid.Value == iHead)
            {
                w.AddBareInductive(nm);
                matchName = nm;
                break;
            }
            if ((uint)nid.Value > iHead) break;
        }
        Assert.NotNull(matchName);
        uint bare = store.MkConstMono(w.N(matchName!));
        uint app = store.MkApp1(iHead, a);
        Assert.Equal(store.Nodes[bare].A, store.Nodes[app].A);
        Assert.NotEqual(store.Nodes[bare].Kind, store.Nodes[app].Kind);

        uint t1 = store.MkApp(g, [bare, a]), s1 = store.MkApp(g, [app, a]);
        uint t2 = store.MkApp(g, [app, a]), s2 = store.MkApp(g, [bare, a]);
        Assert.Equal(0, FirstOther(checker, t1, s1));
        Assert.True(Clash(checker, t1, s1));
        Assert.Equal(0, FirstOther(checker, t2, s2));
        Assert.True(Clash(checker, t2, s2));
    }

    // Randomized check across bare and applied inductives, definitions, axioms, locals, and
    // universe-polymorphic inductives: FirstOtherConstants + FamiliesClash matches the spec everywhere.
    [Fact]
    public void Randomized_bare_and_applied_families_match_specification()
    {
        var w = new World();
        NameId u = w.N("u");
        w.AddBareInductive("B1");
        w.AddBareInductive("B2");
        w.AddUnaryInductive("I");
        w.AddUnaryInductive("J");
        w.AddBareInductive("PB", u);
        w.Define("D1", w.Type0, w.C("B1"));
        w.Define("DA", w.Pi(w.T, w.Type0), w.Lam(w.T, w.App(w.C("I"), w.V(0))));
        w.Axiom("Ax1", w.Type0);
        w.Axiom("AxA", w.Pi(w.T, w.Type0));
        w.Axiom("g", w.Pi(w.Type0, w.T));

        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a"));
        uint b = store.MkConstMono(w.N("b"));
        uint g = store.MkConstMono(w.N("g"));
        uint l0 = store.InternLevelList([w.Levels.Literal(0)]);
        uint l1 = store.InternLevelList([w.Levels.Literal(1)]);

        (uint Val, string? Ind)[] pool =
        [
            (store.MkConstMono(w.N("B1")), "B1"),
            (store.MkConstMono(w.N("B2")), "B2"),
            (store.MkApp1(store.MkConstMono(w.N("I")), a), "I"),
            (store.MkApp1(store.MkConstMono(w.N("I")), b), "I"),
            (store.MkApp1(store.MkConstMono(w.N("J")), a), "J"),
            (store.MkConst(w.N("PB"), l0), "PB"),
            (store.MkConst(w.N("PB"), l1), "PB"),
            (store.MkConstMono(w.N("D1")), null),
            (store.MkApp1(store.MkConstMono(w.N("DA")), a), null),
            (store.MkConstMono(w.N("Ax1")), null),
            (store.MkApp1(store.MkConstMono(w.N("AxA")), a), null),
            (store.GetOrCreateCanonicalLocal(0, store.MkSort(w.Levels.Literal(1))), null),
            (store.MkApp1(store.GetOrCreateCanonicalLocal(1, store.MkSort(w.Levels.Literal(1))), a), null),
        ];

        var rng = new Random(350);
        int yes = 0, no = 0;
        for (int iter = 0; iter < 5000; iter++)
        {
            int count = rng.Next(1, 6), start = rng.Next(count);
            int[] xi = Enumerable.Range(0, count).Select(_ => rng.Next(pool.Length)).ToArray();
            int[] yi = xi.Select(idx => rng.Next(2) == 0 ? idx : rng.Next(pool.Length)).ToArray();
            uint t = store.MkApp(g, xi.Select(k => pool[k].Val).ToArray());
            uint s = store.MkApp(g, yi.Select(k => pool[k].Val).ToArray());
            bool expected = Enumerable.Range(start, count - start).Any(at =>
                at < count - 1
                && pool[xi[at]].Ind is { } il
                && pool[yi[at]].Ind is { } ir
                && il != ir);
            int from = FirstOther(checker, t, s, start);
            bool found = from >= 0 && Clash(checker, t, s, from);
            Assert.Equal(expected, found);
            Assert.Equal(expected, Clash(checker, t, s, start));
            if (expected) yes++; else no++;
        }
        Assert.True(yes > 400 && no > 400, $"{yes}, {no}");
    }
}
