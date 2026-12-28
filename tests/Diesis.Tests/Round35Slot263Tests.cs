// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A flat domain goes on from the first argument that differs, with the head, the levels and the
/// arguments before it known to be the same. It may accept no other type.
/// </summary>
public sealed class Round35Slot263Tests
{
    private const int Atoms = 24;

    private sealed class World
    {
        private int _serial;
        internal NameTable Names { get; } = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }

        internal World(bool useValueChecker)
        {
            Arena = new ExprArena(new LevelArena());
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = useValueChecker };
            ExprId type = Arena.Sort(Arena.Levels.Literal(1));
            Axiom("T", type);
            T = C("T");
            for (int i = 0; i < Atoms; i++) Axiom("a" + i, T);
            for (int n = 1; n <= 8; n++)
            {
                Axiom("g" + n, Arrow(n, T));
                Axiom("F" + n, Arrow(n, type));
            }
            // e0 unfolds to a0 and so on.
            for (int i = 0; i < 4; i++) Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("e" + i), [], T, Atom(i));
        }

        internal ExprId V(int index) => Arena.BVar((uint)index);
        internal ExprId C(string name, params ReadOnlySpan<LevelId> levels) => Arena.Const(Names.FromParts(name), levels);
        internal ExprId Atom(int i) => C("a" + i);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        internal ExprId Arrow(int arity, ExprId type)
        {
            for (int i = 0; i < arity; i++) type = Pi(T, type);
            return type;
        }
        internal ExprId G(params ReadOnlySpan<ExprId> args) => Apps(C("g" + args.Length), args);
        internal ExprId F(params ReadOnlySpan<ExprId> args) => Apps(C("F" + args.Length), args);
        internal ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }
        internal void Axiom(string name, ExprId type, params NameId[] levels)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), levels, type, null);
        internal void Define(ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("d" + _serial++), [], T, value);
        internal void Reject(ExprId value) => Assert.Throws<TypeCheckException>(() => Define(value));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_flat_domain_tests_the_argument_at_every_position(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        for (int n = 1; n <= 8; n++)
        {
            // h : (x1 .. xn : T) -> Fn x1 .. xn -> T
            w.Axiom("h" + n, w.Arrow(n, w.Pi(w.F([.. Enumerable.Range(0, n).Select(i => w.V(n - 1 - i))]), w.T)));
            ExprId[] right = [.. Enumerable.Range(0, n).Select(w.Atom)];
            int serial = 0;
            ExprId Call(ExprId[] actual)
            {
                string name = $"p{n}_{serial++}";
                w.Axiom(name, w.F(actual));
                return w.Apps(w.C("h" + n), [.. right, w.C(name)]);
            }
            w.Define(Call(right));
            for (int at = 0; at < n; at++)
            {
                ExprId[] wrong = [.. right];
                wrong[at] = w.Atom(at + 10);
                w.Reject(Call(wrong));
                if (at < 4)
                {
                    // Equal only after unfolding, with everything behind it still to be tested.
                    ExprId[] unfolds = [.. right];
                    unfolds[at] = w.C("e" + at);
                    w.Define(Call(unfolds));
                    for (int later = at + 1; later < n; later++)
                    {
                        ExprId[] both = [.. unfolds];
                        both[later] = w.Atom(later + 10);
                        w.Reject(Call(both));
                    }
                }
            }
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_compiled_domain_accepts_the_same_types_however_often_it_is_read(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        Func<ExprId, ExprId, ExprId>[] shapes =
        [
            (x, y) => w.F(w.G(x), y),
            (x, y) => w.F(w.G(w.G(y), x)),
            (x, y) => w.F(w.G(x, y), w.G(y, x), x),
        ];
        for (int s = 0; s < shapes.Length; s++)
        {
            w.Axiom("k" + s, w.Arrow(2, w.Pi(shapes[s](w.V(1), w.V(0)), w.T)));
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++) w.Axiom($"q{s}_{i}_{j}", shapes[s](w.Atom(i), w.Atom(j)));
            for (int round = 0; round < 3; round++)
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++)
                    {
                        ExprId Call(int a, int b) => w.Apps(w.C("k" + s), w.Atom(i), w.Atom(j), w.C($"q{s}_{a}_{b}"));
                        w.Define(w.G(Call(i, j), Call(i, j)));
                        w.Reject(w.G(Call(i, j), Call((i + 1) % 4, j)));
                        w.Reject(w.G(Call(i, j), Call(i, (j + 1) % 4)));
                    }
        }
    }
}

#if DIESIS_V5
/// <summary>
/// The function that a loaded term gives under some registers is remembered by the name of the
/// term's shape and the values it captures. It has to be the function the long way makes.
/// </summary>
public sealed class Round35RevLambdaTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // Only a large file comes with the names of its shapes. Give this one what the reader would.
    private static ExportFile Numbered(ExportFile file)
    {
        WideWords.Give(file.Exprs);
        return file;
    }

    // F : (a b d : B) -> E (fun x => g (g x a) (g b d)) -> B and r : (f : B -> B) -> E f.
    // F a b d (r (fun x => g (g x p) (g q s))) has a type exactly for p q s = a b d.
    [Fact]
    public void A_domain_with_a_function_accepts_only_the_same_function()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var t = new Round30CapturedClosureTestsBase.Terms();
        foreach (string s in new[] { "B", "g", "E", "F", "r" }) t.Name(s);
        int type = t.Sort(1), b = t.Const("B"), g = t.Const("g"), e = t.Const("E"), f = t.Const("F"), r = t.Const("r");
        int Lambda(int p, int q, int s) => t.Lam("x", b,
            t.App(g, t.App(g, t.Var(0), t.Var(p + 1)), t.App(g, t.Var(q + 1), t.Var(s + 1))));
        int arrow = t.Pi("x", b, b);
        int fType = t.Pis(3, b, t.Pi("p", t.App(e, Lambda(2, 1, 0)), b)), rType = t.Pi("f", arrow, t.App(e, t.Var(0)));
        int gType = t.Pis(2, b, b), eType = t.Pi("f", arrow, type);
        var cases = new List<(int Type, int Value, bool Good)>();
        // Unused binders in between move the variables, so the functions are copies at other distances.
        for (int gap = 0; gap < 3; gap++)
            for (int code = 0; code < 27; code++)
            {
                int x = code / 9, y = code / 3 % 3, z = code % 3;
                int body = t.App(f, t.Var(gap + 2), t.Var(gap + 1), t.Var(gap), t.App(r, Lambda(gap + x, gap + y, gap + z)));
                cases.Add((t.Pis(3 + gap, b, b), t.Lams(3 + gap, b, body), (x, y, z) == (2, 1, 0)));
            }
        ExportFile file = Numbered(t.Load());
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        NameId N(string s) => file.Names.FromParts(s);
        foreach (var (name, ty) in new[] { ("B", type), ("g", gType), ("E", eType), ("r", rType), ("F", fType) })
            tc.AddDeclaration(ConstantKind.Axiom, N(name), [], Nth(ty), null);
        for (int round = 0; round < 3; round++)
            for (int k = 0; k < cases.Count; k++)
            {
                var (ty, value, good) = cases[(k * 7 + round) % cases.Count];
                Exception? thrown = Record.Exception(() => tc.AddDeclaration(
                    ConstantKind.Definition, N($"d{round}_{k}"), [], Nth(ty), Nth(value)));
                Assert.True(good ? thrown is null : thrown is TypeCheckException, $"case {k}, good={good}: {thrown}");
            }
        // The functions came from the table, or this test shows nothing.
        var table = (Array)typeof(ValueChecker).GetField("_revLambdas", Hidden)!.GetValue(tc.ValueCheckerForTesting!)!;
        Assert.Contains(table.Cast<object>(), slot => (ulong)slot.GetType().GetField("Function", Hidden)!.GetValue(slot)! != 0);
    }

    private delegate uint Function(ExprId expr, ReadOnlySpan<uint> registers, uint sub, bool namesVariable);
    private delegate uint Bind(ExprId body, uint env, uint sub, uint arg);

    private sealed class Rig
    {
        private readonly Round30CapturedClosureTestsBase.Terms _t = new();
        private readonly int _b, _g;
        private readonly Bind _bind;
        internal ExportFile File { get; }
        internal ValueStore Store { get; }
        internal ValueChecker Checker { get; }
        internal Function Eval { get; }
        internal Function Slow { get; }
        internal List<(ExprId Term, int[] Variables)> Terms { get; } = [];
        internal Array Table => (Array)Get("_revLambdas")!;

        internal Rig()
        {
            foreach (string s in new[] { "g", "B" }) _t.Name(s);
            _b = _t.Const("B");
            _g = _t.Const("g");
            var made = new List<(int, int[])>();
            // Copies of one another at other distances, other orders, repeats, and none to six captures.
            foreach (int[] v in new int[][] { [], [0], [1], [4], [0, 1], [1, 0], [1, 2], [2, 4], [4, 2], [3, 3], [0, 1, 2], [1, 3, 5],
                [2, 1, 0], [0, 2, 3, 5], [1, 2, 3, 4], [0, 0, 1, 1], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5] })
            {
                int body = _t.Var(0);
                foreach (int x in v) body = _t.App(_g, body, _t.Var(x + 1));
                made.Add((_t.Lam("x", _b, body), v));
            }
            File = Numbered(_t.Load());
            foreach (var (term, v) in made) Terms.Add((Nth(term), v));
            Store = new ValueStore();
            Checker = new ValueChecker(new TypeChecker(new Env(), File.Exprs), new Env(), File.Exprs, File.Levels, Store);
            Store = Checker; // It has taken over what the store held.
            Method<Action>("SyncShapeLoaded")();
            Eval = Method<Function>("EvalRevLambda");
            Slow = Method<Function>("EvalRevLambdaSlow");
            _bind = Method<Bind>("EvalSingleBind");
        }

        private TDelegate Method<TDelegate>(string name) where TDelegate : Delegate
            => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<TDelegate>(Checker);
        internal void Reset() => Method<Action>("ResetSessionStore")();
        internal object? Get(string name) => typeof(ValueChecker).GetField(name, Hidden)!.GetValue(Checker);
        internal void Set(string name, object value) => typeof(ValueChecker).GetField(name, Hidden)!.SetValue(Checker, value);

        internal uint[] Registers(int seed)
            => [.. Enumerable.Range(0, 6).Select(i => Store.MkConstMono(new NameId(1000 + ((seed * (i + 1) + i) % 11))))];
        // g (g arg v0) v1 ..., made by hand.
        internal uint Written(int[] variables, uint arg, uint[] registers)
        {
            uint g = Store.MkConstMono(File.Names.FromParts("g"));
            foreach (int v in variables) arg = Store.MkApp(g, [arg, registers[registers.Length - 1 - v]]);
            return arg;
        }
        internal uint Apply(uint function, uint arg)
        {
            ValNode lambda = Store.Nodes[function];
            Assert.Equal(ValKind.Lam, lambda.Kind);
            return _bind(File.Exprs.BindingBody(new ExprId(lambda.A)), lambda.B, lambda.C, arg);
        }
        // Entries of this generation, by place.
        internal IEnumerable<int> Kept()
        {
            Array table = Table;
            uint generation = (uint)Get("_generation")!;
            for (int i = 0; i < table.Length; i++) if ((uint)Word(i, "Function") == generation) yield return i;
        }
        internal ulong Word(int place, string field)
        {
            object slot = Table.GetValue(place)!;
            return Convert.ToUInt64(slot.GetType().GetField(field, Hidden)!.GetValue(slot));
        }
        internal void Plant(int place, string field, ulong word)
        {
            object slot = Table.GetValue(place)!;
            FieldInfo part = slot.GetType().GetField(field, Hidden)!;
            part.SetValue(slot, Convert.ChangeType(word, part.FieldType));
            Table.SetValue(slot, place);
        }
    }

    [Fact]
    public void A_remembered_function_is_the_one_the_long_way_makes()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        for (int session = 0; session < 3; session++)
        {
            // The numbers of the store move, so an old entry would name another function.
            for (int i = 0; i < 5 * session; i++) r.Store.MkConstMono(new NameId(2000 + i));
            for (int round = 0; round < 3; round++)
                for (int seed = 0; seed < 11; seed++)
                {
                    uint[] registers = r.Registers(seed);
                    uint arg = r.Store.MkConstMono(new NameId(1500));
                    foreach (var (term, variables) in r.Terms)
                    {
                        uint function = r.Eval(term, registers, ValueStore.EmptySub, false);
                        Assert.Equal(r.Slow(term, registers, ValueStore.EmptySub, false), function);
                        Assert.Equal(r.Written(variables, arg, registers), r.Apply(function, arg));
                    }
                }
            Assert.NotEmpty(r.Kept());
            r.Reset();
            Assert.Empty(r.Kept());
        }
    }

    [Fact]
    public void Functions_that_share_a_place_keep_apart()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        // 10,000 keys for 8,192 places.
        uint[] atoms = [.. Enumerable.Range(0, 100).Select(i => r.Store.MkConstMono(new NameId(3000 + i)))];
        uint arg = atoms[^1];
        var (term, variables) = r.Terms.First(x => x.Variables.Length == 2 && x.Variables[0] == 0 && x.Variables[1] == 1);
        var functions = new uint[100, 100];
        for (int round = 0; round < 3; round++)
            for (int i = 0; i < 100; i++)
                for (int j = 0; j < 100; j++)
                {
                    uint[] registers = [atoms[i], atoms[j]];
                    uint function = r.Eval(term, registers, ValueStore.EmptySub, false);
                    if (round == 0)
                    {
                        functions[i, j] = function;
                        Assert.Equal(r.Written(variables, arg, registers), r.Apply(function, arg));
                    }
                    Assert.Equal(functions[i, j], function);
                }
        Assert.Equal(10_000, functions.Cast<uint>().Distinct().Count());
        Assert.True(r.Kept().Count() < 10_000);
    }

    // The generation, the name of the shape, the four captured values and the substitution.
    [Theory]
    [InlineData("Function", 0)]
    [InlineData("Function", 32)]
    [InlineData("First", 0)]
    [InlineData("First", 32)]
    [InlineData("Second", 0)]
    [InlineData("Second", 32)]
    [InlineData("Sub", 0)]
    [InlineData("", 0)]
    public void An_entry_that_differs_in_one_part_gives_no_answer(string differs, int shift)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        uint[] registers = r.Registers(3);
        foreach (var (term, variables) in r.Terms)
        {
            r.Reset();
            registers = r.Registers(3);
            uint function = r.Eval(term, registers, ValueStore.EmptySub, false);
            int[] kept = [.. r.Kept()];
            if (variables.Distinct().Count() > 4)
            {
                Assert.Empty(kept);
                continue;
            }
            int place = Assert.Single(kept);
            r.Plant(place, "Lambda", function + 1);
            Assert.Equal(function + 1, r.Eval(term, registers, ValueStore.EmptySub, false));
            if (differs.Length == 0)
            {
                // A scratch store has numbers of its own, and a term may name a variable of the scope.
                CheckerWays.EnterScratch(r.Checker, 1);
                Assert.Equal(function, r.Eval(term, registers, ValueStore.EmptySub, false));
                CheckerWays.EnterScratch(r.Checker, -1);
                Assert.NotEqual(function + 1, r.Eval(term, registers, ValueStore.EmptySub, true));
                continue;
            }
            r.Plant(place, differs, r.Word(place, differs) + (1UL << shift));
            Assert.Equal(function, r.Eval(term, registers, ValueStore.EmptySub, false));
        }
    }

    private delegate uint FunctionInPlan(ExprId expr, byte flags, ref uint origin, uint sub);

    // A plan takes a remembered function by a way of its own. A scratch store has numbers of its own,
    // and the generation goes on, so there the table may neither answer nor be written.
    [Fact]
    public void A_plan_takes_and_leaves_no_remembered_function_on_a_scratch_store()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        var inPlan = typeof(ValueChecker).GetMethod("ExecPlanLam", Hidden)!.CreateDelegate<FunctionInPlan>(r.Checker);
        var readsFew = (byte)typeof(ValueChecker).GetField("ReadsFew", Hidden | BindingFlags.Static)!.GetRawConstantValue()!;
        int tried = 0;
        foreach (var (term, variables) in r.Terms)
        {
            if (variables.Distinct().Count() is < 1 or > 4) continue;
            tried++;
            r.Reset();
            uint[] registers = r.Registers(3);
            uint Run() => inPlan(term, readsFew, ref MemoryMarshal.GetReference(registers.AsSpan(registers.Length)), ValueStore.EmptySub);
            uint function = r.Slow(term, registers, ValueStore.EmptySub, false);

            CheckerWays.EnterScratch(r.Checker, 1);
            Assert.Equal(function, Run());
            Assert.Empty(r.Kept());
            CheckerWays.EnterScratch(r.Checker, -1);

            Assert.Equal(function, Run());
            int place = Assert.Single(r.Kept());
            r.Plant(place, "Lambda", function + 1);
            Assert.Equal(function + 1, Run());
            CheckerWays.EnterScratch(r.Checker, 1);
            Assert.Equal(function, Run());
            CheckerWays.EnterScratch(r.Checker, -1);
            Assert.Equal(function + 1, r.Word(place, "Lambda"));
        }
        Assert.True(tried > 10);
    }

    [Fact]
    public void A_substitution_is_part_of_the_key()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        uint[] registers = r.Registers(5);
        uint sub = r.Store.InternSub([new NameId(7)], r.Store.InternLevelList([r.File.Levels.Literal(1)]));
        Assert.NotEqual(ValueStore.EmptySub, sub);
        foreach (var (term, _) in r.Terms)
            for (int round = 0; round < 2; round++)
            {
                Assert.Equal(ValueStore.EmptySub, r.Store.Nodes[r.Eval(term, registers, ValueStore.EmptySub, false)].C);
                Assert.Equal(sub, r.Store.Nodes[r.Eval(term, registers, sub, false)].C);
            }
    }

    [Fact]
    public void A_generation_that_wraps_empties_the_table()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        r.Plant(9, "Function", (5UL << 32) | 1);
        r.Set("_generation", uint.MaxValue);
        typeof(ValueChecker).GetMethod("ResetPrograms", Hidden)!.Invoke(r.Checker, null);
        Assert.Equal(1u, (uint)r.Get("_generation")!);
        Assert.Empty(r.Kept());
        Assert.Equal(0UL, r.Word(9, "Function"));
    }

    [Fact]
    public void A_register_too_few_is_refused_as_before()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        uint[] registers = r.Registers(2);
        foreach (var (term, variables) in r.Terms)
        {
            if (variables.Length == 0) continue;
            r.Eval(term, registers, ValueStore.EmptySub, false);
            // The values that are missing lie right in front of the ones given.
            int given = variables.Max();
            (uint Function, Type? Thrown) Outcome(Function f)
            {
                uint function = 0;
                Exception? thrown = Record.Exception(() =>
                    { function = f(term, registers.AsSpan(registers.Length - given), ValueStore.EmptySub, false); });
                return (function, thrown?.GetType());
            }
            Assert.Equal(Outcome(r.Slow), Outcome(r.Eval));
            if (given != 0) Assert.Equal(typeof(TypeCheckException), Outcome(r.Eval).Thrown);
        }
    }
}
#endif
