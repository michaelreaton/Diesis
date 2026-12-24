// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A hash in the value table names the kind and the length of its value, and a few memos find their
/// place from ids alone. Two keys may then meet in one place or have one hash. Each must still get
/// its own value.
/// </summary>
public sealed class Round39Slot317Tests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    /// <summary>The tag of a slot as the table promises it, from the value the slot holds.</summary>
    private static uint Tag(in ValNode n)
        => n.Kind != ValKind.NeuApp ? 16 + (uint)n.Kind : Math.Min(n.C, 9);

    /// <summary>Compares the tag of every used slot with its value and returns how many there are of each tag.</summary>
    private static int[] CheckTags(ValueStore store)
    {
        var slots = (Array)typeof(ValueStore).GetField("_valSlots", Hidden)!.GetValue(store)!;
        Type slot = slots.GetType().GetElementType()!;
        FieldInfo hashOf = slot.GetField("Hash")!, idOf = slot.GetField("Id")!;
        var seen = new int[32];
        foreach (object s in slots)
        {
            uint hash = (uint)hashOf.GetValue(s)!, id = (uint)idOf.GetValue(s)!;
            if (id == 0) { Assert.Equal(0u, hash); continue; }
            Assert.Equal(Tag(in store.Nodes[id]), hash >> 27);
            seen[hash >> 27]++;
        }
        return seen;
    }

    private static List<uint> OneOfEach(ValueStore store, ExprArena arena, NameTable names, int from, int count)
    {
        var made = new List<uint>();
        NameId x = names.FromParts("x");
        for (int i = from; i < from + count; i++)
        {
            uint a = store.MkNatSmall((ulong)i + 1000), b = store.MkNatSmall((ulong)i + 1001);
            uint head = store.MkConstMono(names.FromParts("h" + (i % 7)));
            ExprId body = arena.App(arena.Const(names.FromParts("b" + i), []), arena.BVar(0));
            uint env = store.EnvPush(ValueStore.EmptyEnv, a);
            made.Add(a);
            made.Add(store.MkMVar((uint)i + 1));
            made.Add(store.MkProj(x, (uint)i, a));
            made.Add(store.MkLam(arena.Lam(x, arena.BVar(0), body), env, ValueStore.EmptySub, true));
            made.Add(store.MkForall(a, body, env, ValueStore.EmptySub, true));
            made.Add(store.MkForallConst(a, b));
            made.Add(store.MkSort(arena.Levels.Literal(i % 50)));
            made.Add(store.MkApp1(head, a));
            made.Add(store.MkApp2(head, a, b));
            for (int length = 3; length <= 12; length++)
            {
                var args = new uint[length];
                for (int k = 0; k < length; k++) args[k] = k % 2 == 0 ? a : b;
                made.Add(store.MkApp(head, args));
            }
        }
        return made;
    }

    [Fact]
    public void Every_slot_names_the_kind_and_the_length_of_its_value()
    {
        var names = new NameTable();
        var arena = new ExprArena(new LevelArena());
        var store = new ValueStore(initialCapacity: 2_048);
        List<uint> small = OneOfEach(store, arena, names, 0, 20);
        CheckTags(store);
        List<uint> large = OneOfEach(store, arena, names, 0, 600);   // The table grows on the way.
        int[] seen = CheckTags(store);
        for (int tag = 1; tag <= 9; tag++) Assert.True(seen[tag] >= 600, $"length {tag}: {seen[tag]}");
        foreach (ValKind kind in new[] { ValKind.Lam, ValKind.Forall, ValKind.ForallConst, ValKind.NeuMVar, ValKind.NeuProj })
            Assert.True(seen[16 + (int)kind] >= 600, $"{kind}: {seen[16 + (int)kind]}");
        Assert.Equal(small, large.GetRange(0, small.Count));
        Assert.Equal(large, OneOfEach(store, arena, names, 0, 600));

        store.ResetSession();
        Assert.Equal(0, CheckTags(store)[2]);
        OneOfEach(store, arena, names, 300, 40);
        CheckTags(store);
    }

    private static uint HashOf(uint head, ReadOnlySpan<uint> args)
    {
        var key = new ValueStore.SpineHash(head, args.Length);
        foreach (uint arg in args) key.Add(arg);
        return key.Finish();
    }

    // Applications of equal length with one hash, and of nine and ten arguments with one hash.
    [Theory]
    [InlineData(2, 2)]
    [InlineData(3, 3)]
    [InlineData(5, 5)]
    [InlineData(8, 8)]
    [InlineData(9, 9)]
    [InlineData(9, 10)]
    public void Applications_with_one_hash_stay_apart(int first, int second)
    {
        var store = new ValueStore(initialCapacity: 2_048);
        // The hash is linear in the bits of the ids, so that few and close ids never meet.
        var atom = new uint[30_000];
        for (int i = 0; i < atom.Length; i++) atom[i] = store.MkNatSmall((ulong)i + 100);
        uint head = store.MkMVar(7);
        uint[] Args(int length, int i, int k)
        {
            var args = new uint[length];
            Array.Fill(args, atom[0]);
            args[^2] = atom[i];
            args[^1] = atom[k];
            return args;
        }

        var random = new Random(317);
        var known = new Dictionary<uint, (int I, int K)>();
        var pairs = new List<(uint[], uint[])>();
        for (int n = 0; n < 300_000; n++)
        {
            (int I, int K) at = (random.Next(atom.Length), random.Next(atom.Length));
            known.TryAdd(HashOf(head, Args(first, at.I, at.K)), at);
        }
        for (int n = 0; n < 300_000 && pairs.Count < 20; n++)
        {
            (int I, int K) at = (random.Next(atom.Length), random.Next(atom.Length));
            if (known.TryGetValue(HashOf(head, Args(second, at.I, at.K)), out (int I, int K) old) && (first != second || old != at))
                pairs.Add((Args(first, old.I, old.K), Args(second, at.I, at.K)));
        }

        Assert.True(pairs.Count >= 10, $"{pairs.Count} pairs with one hash");
        foreach ((uint[] left, uint[] right) in pairs.GetRange(0, 10))
        {
            Assert.Equal(HashOf(head, left), HashOf(head, right));
            uint a = store.MkApp(head, left), b = store.MkApp(head, right);
            Assert.NotEqual(a, b);
            Assert.Equal(a, store.MkApp(head, left));
            Assert.Equal(b, store.MkApp(head, right));
            Assert.Equal(left, store.SpinePool.AsSpan((int)store.Nodes[a].B, (int)store.Nodes[a].C).ToArray());
            Assert.Equal(right, store.SpinePool.AsSpan((int)store.Nodes[b].B, (int)store.Nodes[b].C).ToArray());
        }
        CheckTags(store);
    }

    // Nine arguments, and ten that start with those nine and have the same hash. In the pool the
    // tenth lies right behind the nine, so that only the length tells the two apart.
    [Fact]
    public void A_longer_application_with_the_same_start_and_hash_stays_apart()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        var atom = new uint[30_000];
        for (int i = 0; i < atom.Length; i++) atom[i] = store.MkNatSmall((ulong)i + 100);
        uint head = store.MkMVar(7);
        var random = new Random(317);
        var args = new uint[10];
        bool found = false;
        for (int n = 0; n < 60_000 && !found; n++)
        {
            for (int i = 0; i < 9; i++) args[i] = atom[random.Next(atom.Length)];
            uint nine = HashOf(head, args.AsSpan(0, 9));
            var key = new ValueStore.SpineHash(head, 10);
            for (int i = 0; i < 9; i++) key.Add(args[i]);
            foreach (uint last in atom)
            {
                ValueStore.SpineHash ten = key;
                ten.Add(last);
                if (ten.Finish() != nine) continue;
                args[9] = last;
                found = true;
                break;
            }
        }
        Assert.True(found);
        uint shorter = store.MkApp(head, args.AsSpan(0, 9));
        store.MkApp(head, [args[9], atom[1], atom[2]]);
        Assert.Equal(args[9], store.SpinePool[(int)store.Nodes[shorter].B + 9]);
        uint longer = store.MkApp(head, args);
        Assert.NotEqual(shorter, longer);
        Assert.Equal((9u, 10u), (store.Nodes[shorter].C, store.Nodes[longer].C));
        Assert.Equal(shorter, store.MkApp(head, args.AsSpan(0, 9)));
    }

    // expr and sub share a place with expr + 8 and sub - 1.
    [Fact]
    public void Heads_that_share_a_place_keep_their_own_value()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        store.PutEvalConst(new ExprId(100), 5, 41);
        Assert.True(store.TryGetEvalConst(new ExprId(100), 5, out uint value));
        Assert.Equal(41u, value);
        Assert.False(store.TryGetEvalConst(new ExprId(108), 4, out _));
        Assert.False(store.TryGetEvalConst(new ExprId(92), 6, out _));
        Assert.False(store.TryGetEvalConst(new ExprId(140), 0, out _));
        // The same place again with only the term, and with only the substitution, another one.
        uint places = (uint)((Array)typeof(ValueStore).GetField("_evalConstSlots", Hidden)!.GetValue(store)!).Length;
        Assert.False(store.TryGetEvalConst(new ExprId(100 + places), 5, out _));
        Assert.False(store.TryGetEvalConst(new ExprId(100), 5 + (places / 8), out _));
        store.PutEvalConst(new ExprId(108), 4, 42);
        Assert.False(store.TryGetEvalConst(new ExprId(100), 5, out _));
        Assert.True(store.TryGetEvalConst(new ExprId(108), 4, out value));
        Assert.Equal(42u, value);
        store.ResetSession();
        Assert.False(store.TryGetEvalConst(new ExprId(108), 4, out _));
    }

    private delegate uint Evaluate(ExprId expr, uint env, uint sub);

    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal ExprArena Arena { get; } = new(new LevelArena());
        internal ValueChecker Checker { get; }
        internal ValueStore Store => Checker.StoreForTesting;
        internal Evaluate Eval { get; }

        internal World()
        {
            var env = new Env();
            Checker = new ValueChecker(new TypeChecker(env, Arena) { UseValueChecker = true }, env, Arena, Arena.Levels);
            Eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!.CreateDelegate<Evaluate>(Checker);
            typeof(ValueChecker).GetField("_burnLimit", Hidden)!.SetValue(Checker, long.MaxValue);
        }

        internal ExprId C(string name) => Arena.Const(Names.FromParts(name), []);
        internal ExprId V(uint index) => Arena.BVar(index);
        internal ExprId Lam(ExprId body) => Arena.Lam(Names.FromParts("x"), C("T"), body);
        internal ExprId App(ExprId head, params ExprId[] args)
        {
            foreach (ExprId arg in args) head = Arena.App(head, arg);
            return head;
        }
    }

    // A body applied with one argument, with several, and with a variable from outside the
    // function. The plan of the body is used from the third time on, and only where the
    // arguments at hand are all that the body can name.
    [Fact]
    public void A_function_applied_often_gives_the_value_written_out()
    {
        var w = new World();
        ExprId Fresh(string name, int i) => w.C(name + i);
        ExprId one = w.Lam(w.App(w.C("g"), w.V(0), w.App(w.C("f"), w.V(0), w.C("k"))));
        ExprId two = w.Lam(w.Lam(w.App(w.C("g"), w.V(1), w.App(w.C("f"), w.V(0), w.V(1)))));
        ExprId outer = w.Lam(w.App(w.C("g"), w.V(0), w.App(w.C("f"), w.V(1), w.V(0))));
        ExprId outer2 = w.Lam(w.Lam(w.App(w.C("g"), w.V(2), w.App(w.C("f"), w.V(0), w.V(1)))));
        for (int i = 0; i < 40; i++)
        {
            ExprId a = Fresh("a", i), b = Fresh("b", i), c = Fresh("c", i), d = Fresh("d", i);
            uint env = w.Store.EnvPush(ValueStore.EmptyEnv, w.Eval(d, ValueStore.EmptyEnv, ValueStore.EmptySub));
            uint At(ExprId e) => w.Eval(e, env, ValueStore.EmptySub);
            Assert.Equal(At(w.App(w.C("g"), a, w.App(w.C("f"), a, w.C("k")))), At(w.App(one, a)));
            Assert.Equal(At(w.App(w.C("g"), a, w.App(w.C("f"), b, a))), At(w.App(two, a, b)));
            Assert.Equal(At(w.App(w.C("g"), a, w.App(w.C("f"), b, a), c)), At(w.App(two, a, b, c)));
            Assert.Equal(At(w.App(w.C("g"), a, w.App(w.C("f"), d, a))), At(w.App(outer, a)));
            Assert.Equal(At(w.App(w.C("g"), d, w.App(w.C("f"), b, a))), At(w.App(outer2, a, b)));
            Assert.NotEqual(At(w.App(two, a, b)), At(w.App(two, b, a)));
        }
        CheckTags(w.Store);
    }

    private delegate uint One(ExprId body, uint env, uint sub, uint arg);
    private delegate uint Many(uint function, ReadOnlySpan<uint> args);

    // The two places that apply a function compile its body themselves. Its levels come from the
    // function, all arguments that it does not take stay, and a body that names more variables
    // than there are arguments is refused every time.
    [Fact]
    public void A_body_compiled_where_it_is_applied_gives_the_value_written_out()
    {
        var w = new World();
        var one = typeof(ValueChecker).GetMethod("EvalSingleBind", Hidden)!.CreateDelegate<One>(w.Checker);
        var many = typeof(ValueChecker).GetMethod("ApplyMany", Hidden)!.CreateDelegate<Many>(w.Checker);
        NameId u = w.Names.FromParts("u");
        ExprId H(LevelId level) => w.Arena.Const(w.Names.FromParts("H"), [level]);
        ExprId Body(ExprId head, ExprId x, ExprId y) => w.App(w.C("g"), w.App(head, x, y), w.App(w.C("f"), y, x));
        ExprId single = Body(H(w.Arena.Levels.Param(u)), w.V(0), w.C("k"));
        ExprId body = Body(H(w.Arena.Levels.Param(u)), w.V(1), w.V(0));
        ExprId pair = w.Lam(w.Lam(body));
        ExprId loose = w.Lam(w.Lam(Body(w.C("H0"), w.V(2), w.V(0))));
        ExprId looseSingle = Body(w.C("H1"), w.V(1), w.V(0));
        uint At(ExprId e) => w.Eval(e, ValueStore.EmptyEnv, ValueStore.EmptySub);
        int before = w.Checker.CompiledPlanCountForTesting;
        for (int i = 0; i < 12; i++)
        {
            LevelId level = w.Arena.Levels.Literal(1 + (i % 3));
            uint sub = w.Store.InternSub([u], w.Store.InternLevelList([level]));
            ExprId a = w.C("a" + i), b = w.C("b" + i), c = w.C("c" + i);
            Assert.Equal(At(Body(H(level), a, w.C("k"))), one(single, ValueStore.EmptyEnv, sub, At(a)));
            uint function = w.Eval(pair, ValueStore.EmptyEnv, sub);
            Assert.Equal(ValKind.Lam, w.Store.Nodes[function].Kind);
            ExprId whole = Body(H(level), a, b);
            Assert.Equal(At(whole), many(function, [At(a), At(b)]));
            Assert.Equal(At(w.App(whole, c)), many(function, [At(a), At(b), At(c)]));
            Assert.Equal(At(w.App(whole, c, a)), many(function, [At(a), At(b), At(c), At(a)]));

            uint[] args = [At(a), At(b)];
            Assert.ThrowsAny<Exception>(() => one(looseSingle, ValueStore.EmptyEnv, ValueStore.EmptySub, args[0]));
            Assert.ThrowsAny<Exception>(() => many(At(loose), args));
        }
        Assert.True(w.Checker.CompiledPlanCountForTesting >= before + 2);
        CheckTags(w.Store);
    }

    // The same function under many environments, and functions whose terms share a place among
    // the closures found last: the terms are eight apart in number for each substitution.
    [Fact]
    public void Functions_that_share_a_recent_place_keep_their_own_closure()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        var env = new uint[4];
        for (int i = 0; i < env.Length; i++) env[i] = store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall((ulong)i + 90));
        var ids = new Dictionary<(uint, uint, uint), int>();
        for (int round = 0; round < 3; round++)
            for (uint sub = 0; sub < 6; sub++)
                foreach (uint e in env)
                {
                    uint expr = 400 - (sub * 8);
                    int id = store.FindOrAddClosureNoRecent(new ExprId(expr), e, sub);
                    ref int recent = ref store.RecentClosure(new ExprId(expr), sub);
                    recent = id;
                    if (!ids.TryAdd((expr, e, sub), id)) Assert.Equal(ids[(expr, e, sub)], id);
                    Assert.Equal((expr, e, sub), (store.Graph[id].Expr, store.Graph[id].Env, store.Graph[id].Sub));
                    Assert.Equal(id, store.RecentClosure(new ExprId(400), 0));
                }
        Assert.Equal(24, new HashSet<int>(ids.Values).Count);
    }

    // The groups of first arguments are chosen by a hash, so two applications may meet in one. Here
    // every group holds the fact of an accepted application under x : D, moved to the context where
    // x : E and the application is wrong. Moved whole it is taken, which shows that it is met. With
    // one field of its key left as it was, or changed, it must be refused.
    [Theory]
    [InlineData("")]
    [InlineData("Env")]
    [InlineData("Sub")]
    [InlineData("Parameters")]
    [InlineData("Epoch")]
    public void First_arguments_of_another_context_are_not_taken(string field)
    {
        var names = new NameTable();
        var arena = new ExprArena(new LevelArena());
        var tc = new TypeChecker(new Env(), arena) { UseValueChecker = true };
        ExprId Pi(ExprId domain, ExprId body) => arena.Forall(names.FromParts("x"), domain, body);
        ExprId Ax(string name, ExprId of)
        {
            tc.AddDeclaration(ConstantKind.Axiom, names.FromParts(name), [], of, null);
            return arena.Const(names.FromParts(name), []);
        }

        ExprId Call(string name, ExprId domain, ExprId to)
        {
            for (int i = 0; i < 6; i++) to = Pi(domain, to);
            ExprId call = Ax(name, to);
            for (int i = 0; i < 6; i++) call = arena.App(call, arena.BVar(0));
            return call;
        }

        ExprId sort = arena.Sort(arena.Levels.Literal(1)), d = Ax("D", sort), e = Ax("E", sort);
        ExprId onD = Call("g", d, d), onE = Call("h", e, d);
        void Check(string name, ExprId domain, ExprId call) => tc.AddDeclaration(ConstantKind.Definition, names.FromParts(name), [],
            Pi(domain, d), arena.Lam(names.FromParts("x"), domain, call));
        FieldInfo Of(string name) => typeof(ValueChecker).GetField("_facts", Hidden)!.FieldType.GetElementType()!.GetField(name, Hidden)!;
        Array Facts() => (Array)typeof(ValueChecker).GetField("_facts", Hidden)!.GetValue(tc.ValueCheckerForTesting!)!;
        object Known()
        {
            object? known = null;
            foreach (object fact in Facts())
                if ((uint)Of("Epoch").GetValue(fact)! != 0 && (int)Of("Len").GetValue(fact)! == 6) known = fact;
            Assert.NotNull(known);
            Array.Clear(Facts());
            return known;
        }

        Check("right", d, onD);
        object kept = Known();
        Check("other", e, onE);
        object other = Known();
        Assert.NotEqual(Of("Env").GetValue(kept), Of("Env").GetValue(other));
        Assert.Equal(Of("Epoch").GetValue(kept), Of("Epoch").GetValue(other));
        if (field != "Env") Of("Env").SetValue(kept, Of("Env").GetValue(other));
        if (field is not ("" or "Env")) Of(field).SetValue(kept, (uint)Of(field).GetValue(kept)! + 1);
        Array facts = Facts();
        for (int i = 0; i < facts.Length; i++) facts.SetValue(kept, i);
        if (field.Length == 0) Check("wrong", e, onD);
        else Assert.Throws<TypeCheckException>(() => Check("wrong", e, onD));
    }

    // The step of the hash of functions under registers has 32 bits, with nothing above them.
    [Fact]
    public void A_wide_step_is_the_narrow_one()
    {
        MethodInfo step = typeof(ValueChecker).GetMethod("ShapeHash", BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public)!;
        var random = new Random(317);
        for (int i = 0; i < 200; i++)
        {
            uint a = (uint)random.NextInt64(1L << 32), b = (uint)random.NextInt64(1L << 32);
            object[] args = [Convert.ChangeType(a, step.GetParameters()[0].ParameterType), Convert.ChangeType(b, step.GetParameters()[1].ParameterType)];
            Assert.Equal((ulong)BitOperations.Crc32C(a, (ulong)b), Convert.ToUInt64(step.Invoke(null, args)));
        }
    }
}
#endif
