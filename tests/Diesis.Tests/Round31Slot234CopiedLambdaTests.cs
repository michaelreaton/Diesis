// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 31, slot 234: a function whose term is a renamed copy of another one is made from
/// that representative without a trimmed frame of its own. It has to be the function that
/// the longer way gives, and it has to compute what the copy says.
/// </summary>
public abstract class Round31CopiedLambdaTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    // F : (a b d : B) -> E (fun x => g (g x a) (g b d)) -> B and r : (f : B -> B) -> E f.
    // F a b d (r (fun x => g (g x p) (g q s))) has a type exactly for p q s = a b d.
    [Fact]
    public void A_dependent_domain_accepts_only_the_same_function()
    {
        var t = new Round30CapturedClosureTestsBase.Terms();
        foreach (string s in new[] { "B", "g", "E", "F", "r" }) t.Name(s);
        int type = t.Sort(1), b = t.Const("B"), g = t.Const("g"), e = t.Const("E"), f = t.Const("F"), r = t.Const("r");
        int Function(int p, int q, int s) => t.Lam("x", b,
            t.App(g, t.App(g, t.Var(0), t.Var(p + 1)), t.App(g, t.Var(q + 1), t.Var(s + 1))));
        int arrow = t.Pi("x", b, b);
        int fType = t.Pis(3, b, t.Pi("p", t.App(e, Function(2, 1, 0)), b));
        int rType = t.Pi("f", arrow, t.App(e, t.Var(0)));
        var cases = new List<(int Type, int Value, bool Good, string What)>();
        // Unused binders in between move the variables, so the terms are copies at other distances.
        for (int gap = 0; gap < 4; gap++)
            for (int code = 0; code < 27; code++)
            {
                int x = code / 9, y = code / 3 % 3, z = code % 3;
                int body = t.App(f, t.Var(gap + 2), t.Var(gap + 1), t.Var(gap), t.App(r, Function(gap + x, gap + y, gap + z)));
                cases.Add((t.Pis(3 + gap, b, b), t.Lams(3 + gap, b, body), (x, y, z) == (2, 1, 0), $"{x} {y} {z}, gap {gap}"));
            }
        int gType = t.Pis(2, b, b), eType = t.Pi("f", arrow, type);
        ExportFile file = t.Load();
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = UseValueChecker };
        NameId N(string s) => file.Names.FromParts(s);
        void Axiom(string s, int ty) => tc.AddDeclaration(ConstantKind.Axiom, N(s), [], new ExprId((uint)ty), null);
        Axiom("B", type);
        Axiom("g", gType);
        Axiom("E", eType);
        Axiom("r", rType);
        Axiom("F", fType);
        for (int round = 0; round < 3; round++)
            for (int k = 0; k < cases.Count; k++)
            {
                var (ty, value, good, what) = cases[(k * 7 + round) % cases.Count];
                Exception? thrown = Record.Exception(() => tc.AddDeclaration(
                    ConstantKind.Definition, N($"d{round}_{k}"), [], new ExprId((uint)ty), new ExprId((uint)value)));
                Assert.True(good ? thrown is null : thrown is TypeCheckException, $"{what}, good={good}: {thrown}");
            }
    }
}

public sealed class Round31CopiedLambdaTests(ValueKernelClassGuard guard) : Round31CopiedLambdaTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round31CopiedLambdaTests_TermKernel(ValueKernelClassGuard guard) : Round31CopiedLambdaTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

#if DIESIS_V5
public sealed class Round31CopiedLambdaStoreTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private delegate uint Evaluate(ExprId expr, ReadOnlySpan<uint> registers, uint sub, uint epoch);
    private delegate uint Bind(ExprId body, uint env, uint sub, uint arg);

    private sealed class Rig
    {
        public readonly Round30CapturedClosureTestsBase.Terms T = new();
        public readonly int B, G;
        public ExportFile File = null!;
        public ValueStore Store = null!;
        public Evaluate EvalRev = null!;
        public Func<uint> Next = null!;
        public Action Reset = null!;
        private ValueChecker _checker = null!;
        private Func<ExprId, uint, uint, uint> _eval = null!;
        private Func<uint, ExprId, uint> _trim = null!;
        private Bind _bind = null!;

        public Rig()
        {
            foreach (string s in new[] { "g", "B" }) T.Name(s);
            B = T.Const("B");
            G = T.Const("g");
        }

        public void Start(ExportFile? file = null)
        {
            File = file ?? T.Load();
            Store = new ValueStore();
            _checker = new ValueChecker(new TypeChecker(new Env(), File.Exprs), new Env(), File.Exprs, File.Levels, Store);
            Type type = typeof(ValueChecker);
            TDelegate Method<TDelegate>(string name) where TDelegate : Delegate
                => type.GetMethod(name, Hidden)!.CreateDelegate<TDelegate>(_checker);
            Next = Method<Func<uint>>("NextRevEpoch");
            Reset = Method<Action>("ResetSessionStore");
            EvalRev = Method<Evaluate>("EvalRev");
            _eval = Method<Func<ExprId, uint, uint, uint>>("Eval");
            _trim = Method<Func<uint, ExprId, uint>>("TrimEnv");
            _bind = Method<Bind>("EvalSingleBind");
            Method<Action>("SyncShapeLoaded")();
        }

        // fun x => g (g x v0) v1 ..., over the given variables of the context.
        public int Function(params int[] variables)
        {
            int body = T.Var(0);
            foreach (int v in variables) body = T.App(G, body, T.Var(v + 1));
            return T.Lam("x", B, body);
        }

        public uint Written(int[] variables, uint arg, ReadOnlySpan<uint> registers)
        {
            uint g = Store.MkConstMono(File.Names.FromParts("g"));
            foreach (int v in variables) arg = Store.MkApp(g, [arg, registers[registers.Length - 1 - v]]);
            return arg;
        }

        public uint Pushes(ReadOnlySpan<uint> registers)
        {
            uint env = ValueStore.EmptyEnv;
            foreach (uint value in registers) env = Store.EnvPush(env, value);
            return env;
        }

        public uint Frame(ReadOnlySpan<uint> registers)
        {
            uint[] slots = registers.ToArray();
            Array.Reverse(slots);
            return Store.EnvFrame(slots);
        }

        public uint Eval(int id, uint env, uint sub = ValueStore.EmptySub) => _eval(new ExprId((uint)id), env, sub);

        public uint Longer(int id, uint env, uint sub)
            => Store.MkLam(new ExprId((uint)id), _trim(env, new ExprId((uint)id)), sub, false);

        public uint Apply(uint function, uint arg)
        {
            ValNode node = Store.Nodes[function];
            return _bind(File.Exprs.BindingBody(new ExprId(node.A)), node.B, node.C, arg);
        }

        // Every route, each compared with the longer way and with the body worked out by hand.
        public void Check(int id, int[] variables, uint[] registers, string what)
        {
            var expr = new ExprId((uint)id);
            uint pushed = Pushes(registers);
            uint left = Eval(id, pushed);
            uint right = EvalRev(expr, registers, ValueStore.EmptySub, Next());
            uint framed = Eval(id, Frame(registers));
            uint longer = Store.MkLam(expr, _trim(pushed, expr), ValueStore.EmptySub, false);
            Assert.True(left == longer && right == longer && framed == longer, $"{what}: {left} {right} {framed}, not {longer}");
            ValNode node = Store.Nodes[left];
            Assert.Equal(ValKind.Lam, node.Kind);
            uint arg = Store.MkNatSmall(99);
            Assert.Equal(Written(variables, arg, registers),
                _bind(File.Exprs.BindingBody(new ExprId(node.A)), node.B, node.C, arg));
        }
    }

    // Copies whose variables lie close together, far apart, beyond one word of flags and
    // beyond the variables that a representative may read.
    [Fact]
    public void Every_route_gives_the_same_function()
    {
        var rig = new Rig();
        var random = new Random(2341);
        var terms = new List<(int Id, int[] Variables)>();
        int[][] orders = [[0], [0, 1], [1, 0], [0, 0], [0, 1, 2], [2, 0, 1], [0, 1, 0], [0, 1, 2, 3], [3, 1, 2, 0]];
        foreach (int[] order in orders)
            for (int copy = 0; copy < 24; copy++)
            {
                int width = (copy % 6) switch { 0 => 4, 1 => 9, 2 => 24, 3 => 31, 4 => 45, _ => 70 };
                var places = new SortedSet<int>();
                while (places.Count < 4) places.Add(random.Next(width));
                int[] at = [.. places];
                int[] variables = Array.ConvertAll(order, k => at[k]);
                terms.Add((rig.Function(variables), variables));
            }
        rig.Start();
        for (int i = 0; i < 6_000; i++)
        {
            if (i % 1_499 == 1_498) rig.Reset();
            var (id, variables) = terms[random.Next(terms.Count)];
            var registers = new uint[random.Next(71, 80)];
            for (int k = 0; k < registers.Length; k++) registers[k] = rig.Store.MkNatSmall((ulong)random.Next(3));
            rig.Check(id, variables, registers, $"step {i}");
        }
    }

    // The two copies are one value when their variables agree, and two when any differs.
    [Fact]
    public void Copies_are_one_value_exactly_when_their_variables_agree()
    {
        var rig = new Rig();
        int near = rig.Function(0, 1, 2), far = rig.Function(5, 12, 20), turned = rig.Function(12, 5, 20);
        rig.Start();
        uint V(int k) => rig.Store.MkNatSmall((ulong)k);
        var further = new uint[21];
        for (int code = 0; code < 64; code++)
        {
            uint a = V(code & 3), b = V(code >> 2 & 3), c = V(code >> 4 & 3);
            Array.Fill(further, V(9));
            (further[20 - 5], further[20 - 12], further[20 - 20]) = (a, b, c);
            uint one = rig.Eval(near, rig.Pushes([c, b, a]));
            Assert.Equal(one, rig.Eval(far, rig.Pushes(further)));
            Assert.Equal(one, rig.EvalRev(new ExprId((uint)far), further, ValueStore.EmptySub, rig.Next()));
            // Read in another order this is no renamed copy, so equal values need not give one id.
            if (a != b) Assert.NotEqual(one, rig.Eval(turned, rig.Pushes(further)));
            (further[20 - 5], further[20 - 12]) = (b, a);
            Assert.Equal(a == b, one == rig.Eval(far, rig.Pushes(further)));
        }
    }

    // fun x => u.{l} x #0 and its copies over #2 and #11, under twenty levels.
    [Fact]
    public void Substitutions_stay_apart()
    {
        var text = new System.Text.StringBuilder(ProfileFixtures.Header).Append('\n');
        foreach (string line in new[]
        {
            """{"in":1,"str":{"pre":0,"str":"l"}}""", """{"in":2,"str":{"pre":0,"str":"u"}}""", """{"in":3,"str":{"pre":0,"str":"B"}}""",
            """{"il":1,"param":1}""", """{"const":{"name":2,"us":[1]},"ie":0}""", """{"const":{"name":3,"us":[]},"ie":1}""",
            """{"bvar":0,"ie":2}""", """{"app":{"arg":2,"fn":0},"ie":3}""",
            """{"bvar":1,"ie":4}""", """{"app":{"arg":4,"fn":3},"ie":5}""",
            """{"ie":6,"lam":{"binderInfo":"default","body":5,"name":1,"type":1}}""",
            """{"bvar":3,"ie":7}""", """{"app":{"arg":7,"fn":3},"ie":8}""",
            """{"ie":9,"lam":{"binderInfo":"default","body":8,"name":1,"type":1}}""",
            """{"bvar":12,"ie":10}""", """{"app":{"arg":10,"fn":3},"ie":11}""",
            """{"ie":12,"lam":{"binderInfo":"default","body":11,"name":1,"type":1}}""",
        }) text.Append(line).Append('\n');
        for (int i = 0; i < 1 << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(13 + i).Append("}\n");
        ExportFile file = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new System.IO.MemoryStream(System.Text.Encoding.UTF8.GetBytes(text.ToString())));
        var rig = new Rig();
        rig.Start(file);
        LevelArena levels = file.Levels;
        NameId l = file.Names.FromParts("l"), name = file.Names.FromParts("u");
        uint x = rig.Store.MkNatSmall(1), y = rig.Store.MkNatSmall(2), other = rig.Store.MkNatSmall(3);
        var seen = new HashSet<uint>();
        LevelId level = LevelArena.Zero;
        for (int i = 0; i < 20; i++, level = levels.Succ(level))
        {
            uint list = rig.Store.InternLevelList([level]);
            uint sub = rig.Store.InternSub([l], list);
            uint head = rig.Store.MkConst(name, list);
            foreach (var (id, at) in new[] { (6, 0), (9, 2), (12, 11), (9, 2), (6, 0) })
            {
                var registers = new uint[14];
                Array.Fill(registers, other);
                registers[^(at + 1)] = y;
                uint env = rig.Pushes(registers), function = rig.Eval(id, env, sub);
                Assert.Equal(rig.Longer(id, env, sub), function);
                Assert.Equal(function, rig.EvalRev(new ExprId((uint)id), registers, sub, rig.Next()));
                Assert.Equal(rig.Store.MkApp(head, [x, y]), rig.Apply(function, x));
                seen.Add(function);
            }
        }
        // One function for each level, whichever copy made it.
        Assert.Equal(20, seen.Count);
    }

    // A variable without a value is an error on every route, before and after the same
    // copy had its values.
    [Fact]
    public void A_missing_variable_is_an_error_every_time()
    {
        var rig = new Rig();
        int near = rig.Function(0, 1, 2), far = rig.Function(2, 5, 7), wide = rig.Function(1, 14, 28);
        rig.Start();
        uint a = rig.Store.MkNatSmall(1);
        uint[] few = [a, a, a], enough = new uint[40];
        Array.Fill(enough, a);
        for (int i = 0; i < 4; i++)
        {
            rig.Check(near, [0, 1, 2], few, "the representative");
            foreach (int id in new[] { far, wide })
            {
                Assert.Throws<TypeCheckException>(() => rig.Eval(id, rig.Pushes(few)));
                Assert.Throws<TypeCheckException>(() => rig.Eval(id, rig.Frame(few)));
                Assert.Throws<TypeCheckException>(() => rig.EvalRev(new ExprId((uint)id), few, ValueStore.EmptySub, rig.Next()));
            }
            rig.Check(far, [2, 5, 7], enough, "far");
            rig.Check(wide, [1, 14, 28], enough, "wide");
        }
    }
}
#endif
