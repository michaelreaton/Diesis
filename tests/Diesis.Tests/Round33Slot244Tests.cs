// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A universe list is validated again only for a parameter set that lacks a name all earlier sets
/// shared, and the compiler of plans tests the stack once. Neither may change an answer.
/// </summary>
public sealed class Round33Slot244Tests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private delegate uint Evaluator(ExprId term, in Node node, ReadOnlySpan<uint> registers, uint sub, uint epoch, int slot);
    private delegate uint Closed(ExprId term, uint env, uint sub);
    private delegate int Compile(ExprId root);
    private delegate int Arity(in Node node, bool check);
    private delegate uint Return(int telescope, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    private sealed class Bench
    {
        private int _serial;
        internal NameTable Names { get; } = new();
        internal ExprArena Arena { get; }
        internal LevelArena Levels { get; }
        internal TypeChecker Tc { get; }
        internal ValueChecker Checker { get; }
        internal ValueStore Store => (ValueStore)typeof(ValueChecker).GetField("_store", Hidden)!.GetValue(Checker)!;
        internal ExprId T { get; }
        internal ExprId Type { get; }
        internal NameId U { get; }
        internal NameId V2 { get; }
        internal Evaluator EvalRevMiss { get; }
        internal Arity UniverseArity { get; }
        internal Closed Eval { get; }
        internal Compile Telescope { get; }
        internal Return EvalReturn { get; }
        private readonly FieldInfo _epoch = typeof(ValueChecker).GetField("_revEpoch", Hidden)!;

        internal Bench()
        {
            Levels = new LevelArena();
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            Type = Arena.Sort(Levels.Literal(1));
            Axiom("T", Type);
            T = C("T");
            for (int i = 0; i < 6; i++) Axiom("a" + i, T);
            for (int n = 1; n <= 9; n++) Axiom("g" + n, Arrow(n, T));
            Axiom("P", Pi(T, Type));
            Axiom("Q", Pi(Arrow(1, T), Type));
            Axiom("S", Pi(Type, Type));
            U = Names.FromParts("u");
            V2 = Names.FromParts("v");
            Axiom("N", Arrow(2, T), U, V2);
            Axiom("M", T, U);
            Define(T, C("a0"));
            Checker = Tc.ValueCheckerForTesting!;
            T2 Bind<T2>(string name) where T2 : Delegate => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<T2>(Checker);
            UniverseArity = Bind<Arity>("UniverseArity");
            EvalRevMiss = Bind<Evaluator>("EvalRevMiss");
            Eval = Bind<Closed>("Eval");
            Telescope = Bind<Compile>("GetOrCompileTelescope");
            EvalReturn = Bind<Return>("EvalTelescopeReturnCompound");
        }

        internal uint NextEpoch()
        {
            uint next = (uint)_epoch.GetValue(Checker)! + 1;
            _epoch.SetValue(Checker, next);
            return next;
        }
        internal ExprId V(int index) => Arena.BVar((uint)index);
        internal ExprId C(string name, params ReadOnlySpan<LevelId> levels) => Arena.Const(Names.FromParts(name), levels);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        internal ExprId Lam(ExprId body) => Arena.Lam(Names.FromParts("x"), T, body);
        internal ExprId Let(ExprId value, ExprId body) => Arena.Let(Names.FromParts("v"), T, value, body);
        internal ExprId Arrow(int arity, ExprId type)
        {
            for (int i = 0; i < arity; i++) type = Pi(T, type);
            return type;
        }
        internal ExprId G(params ReadOnlySpan<ExprId> args) => Apps(C("g" + args.Length), args);
        internal ExprId P(ExprId x) => Apps(C("P"), x);
        internal ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }
        internal void Axiom(string name, ExprId type, params NameId[] levels)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), levels, type, null);
        internal void Define(ExprId type, ExprId value, params NameId[] levels)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("d" + _serial++), levels, type, value);
        internal uint Sub(int first, int second)
            => Store.InternSub([U, V2], Store.InternLevelList([Levels.Literal(first), Levels.Literal(second)]));
        internal uint Atom(int i) => Eval(C("a" + i), ValueStore.EmptyEnv, ValueStore.EmptySub);
    }

    // Terms over #0 and #1 of type T and the function #2, one or more for every kind of operation.
    private static ExprId[] Terms(Bench b)
    {
        LevelId u = b.Levels.Param(b.U), v = b.Levels.Param(b.V2), one = b.Levels.Literal(1);
        ExprId x = b.V(0), y = b.V(1), f = b.V(2), a = b.C("a2");
        ExprId shared = b.G(x, b.G(y));
        NameId record = b.Names.FromParts("R");
        return
        [
            // Every length, with a nested operand first and last.
            b.G(b.G(x)), b.G(b.G(y), x), b.G(x, b.G(y)), b.G(b.G(x), y, b.G(y)), b.G(x, y, b.G(x), a),
            b.G(b.G(x), y, x, a, b.G(y, x)), b.G(x, y, b.G(x), a, x, b.G(y)), b.G(b.G(x), y, x, a, x, y, b.G(y)),
            b.G(x, y, b.G(x), a, x, y, y, b.G(y)), b.G(b.G(x), y, x, a, x, y, x, a, b.G(y)),
            // One temporary read twice by one operation and by two.
            b.G(shared, shared), b.G(shared, b.G(shared)), b.G(b.G(shared, x), b.G(y, shared), shared),
            // Universe levels in heads, in constants and in sorts.
            b.Apps(b.C("N", u, v), b.G(x), y), b.Apps(b.C("N", v, u), b.G(x), y), b.G(b.Apps(b.C("N", u, one), x, y), b.C("M", v)),
            b.Apps(b.C("N", b.Levels.Succ(u), b.Levels.Max(u, v)), x, b.G(b.C("M", one))),
            b.Pi(b.Arena.Sort(u), b.P(b.V(1))), b.Pi(b.P(x), b.Arena.Sort(b.Levels.Succ(v))), b.Pi(b.P(x), b.Arena.Sort(LevelArena.Zero)),
            // Arrows, dependent types and functions, each capturing different variables.
            b.Pi(b.P(x), b.P(b.G(b.V(2)))), b.Pi(b.P(y), b.P(b.G(b.V(0), b.V(1)))), b.Pi(b.P(y), b.P(b.G(b.V(0), b.V(2)))),
            b.Apps(b.C("Q"), b.Lam(b.G(b.V(0), b.V(1)))), b.Apps(b.C("Q"), b.Lam(b.G(b.V(0), b.V(2)))),
            b.G(x, b.G(b.Apps(b.Lam(b.V(0)), y))),
            // Projections, closed parts and literals.
            b.G(b.Arena.Proj(record, 0, x), y), b.G(b.Arena.Proj(record, 1, x), y), b.G(b.Arena.Proj(record, 0, b.G(x)), y),
            b.G(b.G(a), x, b.G(b.G(a), a)), b.G(x, b.Arena.NatLit(7)), b.G(x, b.Arena.NatLit(8)),
            // A variable in the head, with one and two arguments, bound and computed.
            b.G(b.Apps(f, x)), b.G(b.Apps(f, x, y)), b.G(b.Apps(f, b.G(x))), b.G(b.Apps(f, y, b.G(x))), b.G(b.Apps(f, x), b.Apps(f, y, x)),
            b.G(b.Apps(f, x, y, x)),
            // A binding that names a part, one that nothing reads and one that is the result.
            b.Let(b.G(x, y), b.G(b.V(0), b.V(1), b.V(0))), b.Let(b.G(x), b.G(b.V(2), b.G(b.V(1)))), b.Let(b.G(x, y), b.V(0)),
        ];
    }

    private static uint[] Functions(Bench b)
    {
        uint Closed(ExprId e) => b.Eval(e, ValueStore.EmptyEnv, ValueStore.EmptySub);
        ExprId a = b.C("a3"), c = b.C("a4");
        return
        [
            Closed(b.C("g3")), Closed(b.Apps(b.C("g4"), a)), Closed(b.Apps(b.C("g4"), c)), Closed(b.Apps(b.C("g5"), a, c)),
            Closed(b.Lam(b.Lam(b.Lam(b.G(b.V(0), b.V(1)))))), Closed(b.Lam(b.C("g2"))), Closed(b.Lam(b.Apps(b.C("g3"), b.V(0)))),
        ];
    }

    private static uint Value(Bench b, ExprId term, uint[] registers, uint sub)
        => b.Arena[term].Tag == ExprKind.App && b.Arena[term].LooseBVars != 0
            ? b.EvalRevMiss(term, in b.Arena[term], registers, sub, b.NextEpoch(), 0)
            : throw new InvalidOperationException("Only open applications are used here.");

    private static uint[] Registers(Bench b, uint[] functions, int f, int pair) => [functions[f], b.Atom(pair >> 1), b.Atom(pair & 1)];

    [Fact]
    public void A_telescope_returns_what_its_result_evaluates_to()
    {
        var b = new Bench();
        LevelId u = b.Levels.Param(b.U), v = b.Levels.Param(b.V2);
        List<ExprId> results = [.. Terms(b), b.G(b.V(0)), b.G(b.V(1), b.V(0)), b.G(b.V(0), b.V(1), b.V(0)), b.G(b.V(0), b.V(1), b.V(0), b.V(0)),
            b.G(b.V(0), b.V(1), b.V(0), b.V(0), b.V(1)), b.G(b.V(0), b.V(1), b.V(0), b.V(0), b.V(1), b.V(1), b.V(1), b.V(0)),
            b.Apps(b.C("N", u, v), b.V(0), b.V(1)), b.Apps(b.C("N", v, v), b.V(0), b.V(1)), b.Apps(b.C("N", b.Levels.Literal(1), b.Levels.Literal(2)), b.V(0), b.V(1)),
            b.Apps(b.V(2), b.V(0)), b.Apps(b.V(2), b.V(1), b.V(0))];
        uint[] functions = Functions(b);
        uint[] subs = [b.Sub(1, 2), b.Sub(2, 1), b.Sub(1, 1)];
        foreach (ExprId result in results)
        {
            if (b.Arena[result].Tag != ExprKind.App) continue;
            int telescope = b.Telescope(b.Arrow(3, result));
            for (int round = 0; round < 3; round++)
                for (int f = 0; f < functions.Length; f++)
                    for (int pair = 0; pair < 4; pair++)
                    {
                        uint[] registers = Registers(b, functions, f, pair);
                        uint sub = subs[(f + pair + round) % 3];
                        Assert.Equal(Value(b, result, registers, sub), b.EvalReturn(telescope, registers, sub, 0));
                    }
            // Without the registers it reads, a result is an error and never a value.
            if (b.Arena[result].LooseBVars == 3)
            {
                Assert.Throws<TypeCheckException>(() => b.EvalReturn(telescope, [b.Atom(0), b.Atom(1)], subs[0], 0));
                Assert.Throws<TypeCheckException>(() => b.EvalReturn(telescope, [], subs[0], 0));
            }
        }
    }

    // One list is asked for under many parameter sets, in every order of three. Only the sets that
    // declare all of its parameters may pass.
    [Fact]
    public void A_universe_list_passes_only_where_all_its_parameters_are_declared()
    {
        foreach (int extra in new[] { 0, 70 })
        {
            var b = new Bench();
            FieldInfo names = typeof(ValueChecker).GetField("_currentLevelParams", Hidden)!, set = typeof(ValueChecker).GetField("_currentUParamSetId", Hidden)!;
            typeof(ValueChecker).GetField("_checkDeclaredLevels", Hidden)!.SetValue(b.Checker, true);
            MethodInfo intern = typeof(ValueChecker).GetMethod("InternUParamSet", Hidden)!;
            NameId[] pool = [b.U, b.V2, b.Names.FromParts("w")];
            // Names past the 63rd have no bit of their own.
            for (int i = 0; i < extra; i++) intern.Invoke(b.Checker, [new[] { b.Names.FromParts("x" + i) }]);
            uint[] ids = new uint[8];
            NameId[][] sets = new NameId[8][];
            for (int s = 0; s < 8; s++)
            {
                sets[s] = [.. pool.Where((_, i) => (s >> i & 1) != 0)];
                ids[s] = (uint)intern.Invoke(b.Checker, [sets[s]])!;
            }
            int serial = 0;
            for (int needs = 1; needs < 8; needs++)
                for (int order = 0; order < 512; order++)
                {
                    // A fresh list for each order. Its last level is closed and only tells the lists apart.
                    LevelId[] list = [.. pool.Where((_, i) => (needs >> i & 1) != 0).Select(b.Levels.Param), b.Levels.Literal(serial++ % 512)];
                    ExprId head = b.C("n" + needs, list);
                    foreach (int s in new[] { order & 7, order >> 3 & 7, order >> 6 & 7, order & 7 })
                    {
                        names.SetValue(b.Checker, sets[s]);
                        set.SetValue(b.Checker, ids[s]);
                        if ((needs & ~s) == 0) Assert.Equal(list.Length, b.UniverseArity(in b.Arena[head], true));
                        else Assert.Throws<TypeCheckException>(() => b.UniverseArity(in b.Arena[head], true));
                    }
                }
        }
    }

    // The compiler of plans tests the stack once and counts its own depth.
    [Fact]
    public void A_term_is_compiled_down_to_the_depth_limit_and_no_further()
    {
        var b = new Bench();
        Compile plan = typeof(ValueChecker).GetMethod("CompileExprPlan", Hidden)!.CreateDelegate<Compile>(b.Checker);
        for (int depth = 1; depth < 60; depth++)
        {
            ExprId term = b.V(0), wide = b.V(0);
            for (int i = 0; i < depth; i++)
            {
                term = b.G(term);
                wide = b.G(b.V(1), b.V(0), b.V(1), b.V(0), b.V(1), b.V(0), b.V(1), b.V(1), wide);
            }
            Assert.Equal(depth <= 32, plan(term) > 0);
            Assert.Equal(depth <= 32, plan(wide) > 0);
        }
    }
}
#endif
