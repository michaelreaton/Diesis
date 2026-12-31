// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Verifies that wrapper domain unwrapping (autoParam/optParam/outParam shape) only happens
/// when Lean's own comparison unfolds the wrapper first: the wrapper is an Abbrev returning
/// one of its arguments, applied with exact arity and level count, visible, and the actual
/// type is already in whnf_core and not headed by an Abbrev or the same wrapper.
/// </summary>
public sealed class WrapperExactTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;

    private sealed class World
    {
        private readonly NameTable _names = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Type0 { get; }
        public ExprId T { get; }

        public World()
        {
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, A) { UseValueChecker = true, MotiveUniverse = N("u_m") };
            Type0 = A.Sort(Levels.Literal(1));
            T = Axiom("T", Type0);
        }

        public NameId N(string s) => _names.FromParts(s);
        public NameId[] Ns(string words) => [.. words.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(N)];
        public LevelId L(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);

        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type, string parameters = "")
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), Ns(parameters), type, null);
            return parameters.Length == 0 ? C(name) : default;
        }

        public void Define(string name, ExprId type, ExprId value, ReducibilityKind red, string parameters = "")
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), Ns(parameters), type, value, red);

        public ValueChecker Another()
        {
            var checker = new ValueChecker(Tc, Env, A, Levels);
            checker.SetVisibilityForTesting(int.MaxValue);
            return checker;
        }
    }

    private static object? Run(object target, string method, params object[] arguments)
    {
        try { return target.GetType().GetMethod(method, Hidden, [.. arguments.Select(x => x.GetType())])!.Invoke(target, arguments); }
        catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
    }

    [Fact]
    public void Wrapper_unwraps_only_in_Lean_abbrev_order_and_for_whnf_core_actuals()
    {
        var w = new World();
        ExprId type = w.Type0, one = w.Pi(type, type), two = w.Pi(type, one);
        ExprId other = w.Axiom("Other", type);
        w.Axiom("sealed", one);
        w.Axiom("sealedBare", type);
        w.Define("wrap", one, w.Lam(type, w.A.BVar(0)), ReducibilityKind.Abbrev);
        w.Define("copy", one, w.Lam(type, w.A.BVar(0)), ReducibilityKind.Abbrev);
        w.Define("first", two, w.Lam(type, w.Lam(type, w.A.BVar(1))), ReducibilityKind.Abbrev);
        w.Define("always", one, w.Lam(type, other), ReducibilityKind.Abbrev);
        w.Define("regWrap", one, w.Lam(type, w.A.BVar(0)), ReducibilityKind.Regular);
        w.Define("opqWrap", one, w.Lam(type, w.A.BVar(0)), ReducibilityKind.Opaque);
        w.Define("actReg", one, w.Lam(type, w.A.BVar(0)), ReducibilityKind.Regular);
        w.Define("actRegBare", type, w.T, ReducibilityKind.Regular);
        w.Define("actAbbrev", one, w.Lam(type, w.A.BVar(0)), ReducibilityKind.Abbrev);
        w.Define("actAbbrevBare", type, w.T, ReducibilityKind.Abbrev);

        // Add a simple structure so we have a real Inductive, Constructor, Recursor, and NeuProj.
        NameId boxName = w.N("Box");
        NameId mkBox = w.N("Box.mk");
        ExprId boxType = w.Pi(type, type);
        ExprId mkBoxType = w.Pi(type, w.Pi(w.A.BVar(0), w.App(w.C("Box"), w.A.BVar(1))));
        w.Tc.AddInductive(
            new InductiveDecl(
                boxName,
                [],
                boxType,
                1,
                0,
                [new ConstructorDecl(mkBox, mkBoxType)]),
            w.N("Box.rec"));
        ExprId boxVal = w.Axiom("b", w.App(w.C("Box"), w.T));

        int wrapOrder = w.Env.Find(w.N("wrap"))!.Order;
        Type wrapperType = typeof(ValueChecker).GetNestedType("TeleWrapper", Hidden)!;
        ExprId domain = w.App(w.C("wrap"), w.T), inner = w.T;

        ExprId Taken(ValueChecker checker, string name, int arity, int pick, uint actualVal, params LevelId[] levels)
        {
            var table = (Array)typeof(ValueChecker).GetField("_teleWrappers", Hidden)!.GetValue(checker)!;
            table.SetValue(Activator.CreateInstance(wrapperType, Hidden, null, [w.N(name).Value, arity, pick, 0u, w.C(name, levels), inner], null), 0);
            return (ExprId)Run(checker, "WrappedDomain", 0, actualVal, domain)!;
        }

        ValueChecker checker = w.Another();
        uint EvalVal(ExprId e) => (uint)Run(checker, "Eval", e, ValueStore.EmptyEnv, ValueStore.EmptySub)!;

        uint vAxiomApp = EvalVal(w.App(w.C("sealed"), w.T));
        uint vAxiomBare = EvalVal(w.C("sealedBare"));
        uint vRegApp = EvalVal(w.App(w.C("actReg"), w.T));
        uint vRegBare = EvalVal(w.C("actRegBare"));
        uint vAbbrevApp = EvalVal(w.App(w.C("actAbbrev"), w.T));
        uint vAbbrevBare = EvalVal(w.C("actAbbrevBare"));
        uint vSameWrap = EvalVal(w.App(w.C("wrap"), w.T));
        uint vSameWrapBare = EvalVal(w.C("wrap"));
        uint vIndApp = EvalVal(w.App(w.C("Box"), w.T));
        uint vIndBare = EvalVal(w.C("Box"));
        uint vSort = EvalVal(w.Type0);
        uint vArrow = EvalVal(w.Pi(w.T, w.T));
        uint vProj = checker.StoreForTesting.MkProj(boxName, 0, EvalVal(boxVal));
        uint vProjApp = checker.StoreForTesting.MkApp1(vProj, EvalVal(w.T));
        uint vLocal = checker.StoreForTesting.GetOrCreateCanonicalLocal(0, vSort);
        uint vLocalApp = checker.StoreForTesting.MkApp1(vLocal, EvalVal(w.T));
        uint vRecApp = EvalVal(w.App(w.C("Box.rec", w.Levels.Literal(1)), w.Lam(w.App(w.C("Box"), w.T), w.Type0)));
        uint vUnknownConst = checker.StoreForTesting.MkConstMono(w.N("neverDeclared"));
        uint vUnknownApp = checker.StoreForTesting.MkApp1(vUnknownConst, EvalVal(w.T));

        for (int turn = 0; turn < 2; turn++)
        {
            // Abbrev wrapper unwraps for whnf_core non-Abbrev actuals.
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vAxiomApp));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vAxiomBare));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vRegApp));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vRegBare));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vIndApp));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vIndBare));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vSort));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vArrow));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vLocal));
            Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vLocalApp));
            Assert.Equal(inner, Taken(checker, "first", 2, 0, vAxiomApp));

            // Does NOT unwrap when actual is Abbrev, same wrapper, NeuProj, NeuApp(NeuProj), Recursor, or unknown constant.
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vAbbrevApp));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vAbbrevBare));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vSameWrap));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vSameWrapBare));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vProj));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vProjApp));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vRecApp));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vUnknownConst));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vUnknownApp));

            // Does NOT unwrap non-Abbrev wrappers (Regular, Opaque, Axiom), wrong shape/arity/pick/levels, or missing.
            Assert.Equal(domain, Taken(checker, "regWrap", 1, 0, vAxiomApp));
            Assert.Equal(domain, Taken(checker, "opqWrap", 1, 0, vAxiomApp));
            Assert.Equal(domain, Taken(checker, "sealed", 1, 0, vAxiomApp));
            Assert.Equal(domain, Taken(checker, "always", 1, 0, vAxiomApp));
            Assert.Equal(domain, Taken(checker, "first", 2, 1, vAxiomApp));
            Assert.Equal(domain, Taken(checker, "first", 1, 0, vAxiomApp));
            // Too many arguments (2 args to a 1-arg wrapper) must not unwrap.
            Assert.Equal(domain, Taken(checker, "wrap", 2, 0, vAxiomApp));
            Assert.Equal(domain, Taken(checker, "missing", 1, 0, vAxiomApp));
            Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vAxiomApp, LevelArena.Zero));
        }

        // Visibility guard: wrapper declared at or after visibleBelow must not unwrap.
        ValueChecker early = w.Another();
        early.SetVisibilityForTesting(wrapOrder);
        Assert.Equal(domain, Taken(early, "wrap", 1, 0, EvalVal(w.App(w.C("sealed"), w.T))));

        // Cache-slot aliasing guard: another definition of identical shape in the slot must not match.
        var slots = (Array)typeof(ValueChecker).GetField("_wrapperSlots", Hidden)!.GetValue(checker)!;
        int place = w.N("wrap").Value & (slots.Length - 1);
        Assert.Equal(inner, Taken(checker, "wrap", 1, 0, vAxiomApp));
        object slot = slots.GetValue(place)!;
        slot.GetType().GetField("Definition")!.SetValue(slot, w.Env.Find(w.N("copy")));
        slots.SetValue(slot, place);
        Assert.Equal(domain, Taken(checker, "wrap", 1, 0, vAxiomApp));
    }

    [Fact]
    public void End_to_end_wrapper_conversion_accepts_valid_and_rejects_invalid_and_partial_calls()
    {
        var w = new World();
        ExprId type = w.Type0;
        ExprId prop = w.A.Sort(LevelArena.Zero);
        ExprId u = w.A.Sort(w.Levels.Literal(1));
        ExprId uName = w.Axiom("U", type);
        ExprId vName = w.Axiom("V", type);
        ExprId tag = w.Axiom("tag", type);
        w.Define("myOpt", w.Pi(type, w.Pi(type, type)),
            w.Lam(type, w.Lam(type, w.A.BVar(1))), ReducibilityKind.Abbrev);
        w.Define("myReg", w.Pi(type, w.Pi(type, type)),
            w.Lam(type, w.Lam(type, w.A.BVar(1))), ReducibilityKind.Regular);
        w.Define("aliasU", type, uName, ReducibilityKind.Regular);
        w.Define("abbrevU", type, uName, ReducibilityKind.Abbrev);

        ExprId fOpt = w.Axiom("fOpt", w.Pi(w.App(w.C("myOpt"), uName, tag), uName));
        ExprId fReg = w.Axiom("fReg", w.Pi(w.App(w.C("myReg"), uName, tag), uName));
        ExprId xAlias = w.Axiom("xAlias", w.C("aliasU"));
        ExprId xAbbrev = w.Axiom("xAbbrev", w.C("abbrevU"));
        ExprId xBad = w.Axiom("xBad", vName);

        // Valid calls: Regular alias and Abbrev alias both typecheck cleanly.
        w.Define("ok1", uName, w.App(fOpt, xAlias), ReducibilityKind.Regular);
        w.Define("ok2", uName, w.App(fOpt, xAbbrev), ReducibilityKind.Regular);
        w.Define("ok3", uName, w.App(fReg, xAlias), ReducibilityKind.Regular);

        // Invalid calls must still be rejected.
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad1", uName, w.App(fOpt, xBad), ReducibilityKind.Regular));
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad2", uName, w.App(fReg, xBad), ReducibilityKind.Regular));

        // Partial wrapper application (`myOpt U` has type `Type -> Type`, NOT `Type`) must not unwrap.
        ExprId fPartial = w.Axiom("fPartial", w.Pi(w.Pi(type, type), prop));
        w.Define("okPartial", prop, w.App(fPartial, w.App(w.C("myOpt"), uName)), ReducibilityKind.Regular);
        Assert.Throws<TypeCheckException>(() =>
            w.Define("badPartial", prop, w.App(fPartial, uName), ReducibilityKind.Regular));
    }

    [Fact]
    public void InternLevelList_crc32_handles_single_and_multi_lists_without_aliasing()
    {
        var w = new World();
        ValueStore store = w.Another().StoreForTesting;
        LevelId l0 = LevelArena.Zero;
        LevelId l1 = w.Levels.Literal(1);
        LevelId l2 = w.Levels.Literal(2);
        LevelId lu = w.L("u");
        LevelId lv = w.L("v");

        uint e0 = store.InternLevelList([]);
        uint s0 = store.InternLevelList([l0]);
        uint s1 = store.InternLevelList([l1]);
        uint s1b = store.InternLevelList1(l1);
        uint m1 = store.InternLevelList([l0, l1]);
        uint m2 = store.InternLevelList([l1, l0]);
        uint m3 = store.InternLevelList([l0, l1, l2, lu, lv]);
        uint m3b = store.InternLevelList([l0, l1, l2, lu, lv]);

        Assert.Equal(s1, s1b);
        Assert.Equal(m3, m3b);
        Assert.NotEqual(e0, s0);
        Assert.NotEqual(s0, s1);
        Assert.NotEqual(m1, m2);
        Assert.NotEqual(m1, m3);
        Assert.Equal(new[] { l0, l1, l2, lu, lv }, store.LevelListSpan(m3).ToArray());
    }
}
