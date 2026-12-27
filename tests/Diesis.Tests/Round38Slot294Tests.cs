// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The value that a loaded application gives under some registers is remembered by the name of the
/// term's shape, the values it captures and the substitution. It has to be the value made by hand.
/// </summary>
public sealed class Round38Slot294Tests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private const int Width = 16;

    private static ExportFile Numbered(ExportFile file)
    {
        WideWords.Give(file.Exprs);
        return file;
    }

    private delegate uint Evaluate(ExprId expr, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    // A term: the variables in the order of reading, and whether its innermost head names a universe parameter.
    private sealed record Term(ExprId Id, int[] Variables, bool Levels);

    private sealed class Rig
    {
        private readonly List<string> _lines =
            [ProfileFixtures.Header, """{"il":1,"succ":0}""", """{"il":2,"succ":1}"""];
        private readonly Dictionary<string, int> _ids = [];
        private readonly Evaluate _eval;
        private readonly Func<uint> _epoch;
        internal ExportFile File { get; }
        internal ValueStore Store { get; }
        internal ValueChecker Checker { get; }
        internal List<Term> Terms { get; } = [];
        // Sixty applications that each name the one before twice, over variable zero.
        internal ExprId Doubled { get; }

        internal Rig()
        {
            string[] names = ["g", "a", "h", "u"];
            for (int i = 0; i < names.Length; i++)
                _lines.Add($$$"""{"in":{{{i + 1}}},"str":{"pre":0,"str":"{{{names[i]}}}"}}""");
            _lines.Add("""{"il":3,"param":4}""");
            int g = Expr("""{"const":{"name":1,"us":[]},"ie":@}"""), a = Expr("""{"const":{"name":2,"us":[]},"ie":@}""");
            int h = Expr("""{"const":{"name":3,"us":[3]},"ie":@}""");
            var made = new List<(int, int[], bool)>();
            foreach (bool levels in new[] { false, true })
                foreach (int[] v in Lists())
                {
                    int body = levels ? App(h, a) : a;
                    foreach (int x in v) body = App(App(g, body), Expr($$$"""{"bvar":{{{x}}},"ie":@}"""));
                    made.Add((body, v, levels));
                }
            int doubled = Expr("""{"bvar":0,"ie":@}""");
            for (int i = 0; i < 60; i++) doubled = App(App(g, doubled), doubled);
            Doubled = Nth(doubled);
            var text = new StringBuilder();
            foreach (string line in _lines) text.Append(line).Append('\n');
            // Only a file of some size keeps its terms in the loaded array.
            for (int i = 0, next = _ids.Count; i < 1 << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(next++).Append("}\n");
            File = Numbered(new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString()))));
            foreach (var (term, v, levels) in made) Terms.Add(new Term(Nth(term), v, levels));
            Store = new ValueStore();
            Checker = new ValueChecker(new TypeChecker(new Env(), File.Exprs), new Env(), File.Exprs, File.Levels, Store);
            Store = Checker; // It has taken over what the store held.
            Method<Action>("SyncShapeLoaded")();
            // A short session has no numbers. These tests are about the ones of a large file.
            Set("_shapeNumbers", ShapeNumbers.Number(File.Exprs.LoadedNodes, ShapeNumbers.SlotsFor(File.Exprs.LoadedCount), out _));
            Set("_wideNames", File.Exprs.LoadedWideShapes);
            // Steps are granted by a check, and there is none here.
            Set("_fuelGranted", long.MaxValue / 2);
            Call("RefreshBurnLimit");
            _eval = Method<Evaluate>("EvalRev");
            _epoch = Method<Func<uint>>("NextRevEpoch");
        }

        // One to fourteen captures, in other orders, at other distances, and with repeats.
        private static IEnumerable<int[]> Lists()
        {
            yield return [0]; yield return [4]; yield return [3, 3]; yield return [0, 1]; yield return [1, 0];
            yield return [2, 4]; yield return [4, 2]; yield return [0, 1, 2]; yield return [1, 3, 5]; yield return [2, 1, 0];
            yield return [0, 2, 3, 5]; yield return [1, 2, 3, 4]; yield return [4, 3, 2, 1]; yield return [0, 0, 1, 1];
            for (int n = 5; n <= 14; n++)
            {
                yield return [.. Enumerable.Range(0, n)];
                yield return [.. Enumerable.Range(Width - n, n)];
                yield return [.. Enumerable.Range(0, n).Reverse()];
            }
        }

        private int App(int f, int x) => Expr($$$"""{"app":{"arg":{{{x}}},"fn":{{{f}}}},"ie":@}""");
        private int Expr(string body)
        {
            if (_ids.TryGetValue(body, out int id)) return id;
            id = _ids.Count;
            _ids[body] = id;
            _lines.Add(body.Replace("@", id.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal));
            return id;
        }

        private TDelegate Method<TDelegate>(string name) where TDelegate : Delegate
            => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<TDelegate>(Checker);
        internal object Get(string name) => typeof(ValueChecker).GetField(name, Hidden)!.GetValue(Checker)!;
        internal void Set(string name, object value) => typeof(ValueChecker).GetField(name, Hidden)!.SetValue(Checker, value);
        internal void Call(string name) => Method<Action>(name)();
        internal uint Epoch() => _epoch();
        internal uint EvalAt(Term term, ReadOnlySpan<uint> registers, uint epoch) => _eval(term.Id, registers, ValueStore.EmptySub, epoch);
        internal uint Eval(Term term, ReadOnlySpan<uint> registers, uint sub = ValueStore.EmptySub)
            => _eval(term.Id, registers, sub, _epoch());
        internal uint Atom(int i) => Store.MkConstMono(new NameId(1000 + i));
        internal uint[] Registers(int seed) => [.. Enumerable.Range(0, Width).Select(i => Atom((seed * (i + 1) + i) % 23))];
        internal uint Substitution(int level)
            => Store.InternSub([File.Names.FromParts("u")], Store.InternLevelList([File.Levels.Literal(level)]));

        internal uint Written(Term term, ReadOnlySpan<uint> registers, int level = -1)
        {
            uint value = Store.MkConstMono(File.Names.FromParts("a"));
            if (term.Levels)
            {
                LevelId at = level < 0 ? File.Levels.Param(File.Names.FromParts("u")) : File.Levels.Literal(level);
                value = Store.MkApp(Store.MkConst(File.Names.FromParts("h"), Store.InternLevelList([at])), [value]);
            }
            uint g = Store.MkConstMono(File.Names.FromParts("g"));
            foreach (int v in term.Variables) value = Store.MkApp(g, [value, registers[registers.Length - 1 - v]]);
            return value;
        }

        // The tables as words. An entry of up to four values has eight, with the generation first
        // and the value last. A wider one has sixteen, with the generation in the thirteenth.
        internal static int Words(bool wide) => wide ? 16 : 8;
        internal Span<uint> Table(bool wide)
        {
            var table = (Array)Get(wide ? "_wideRevApps" : "_revApps");
            return MemoryMarshal.CreateSpan(
                ref System.Runtime.CompilerServices.Unsafe.As<byte, uint>(ref MemoryMarshal.GetArrayDataReference(table)),
                table.Length * Words(wide));
        }
        internal Span<uint> Entry(bool wide, int place) => Table(wide).Slice(place * Words(wide), Words(wide));
        internal List<int> Kept(bool wide)
        {
            var kept = new List<int>();
            uint generation = (uint)Get("_generation");
            Span<uint> table = Table(wide);
            for (int i = 0; i < table.Length / Words(wide); i++)
                if (table[i * Words(wide) + (wide ? 12 : 0)] == generation) kept.Add(i);
            return kept;
        }
        internal int PlaceOf(bool wide, uint value)
        {
            int found = -1;
            foreach (int i in Kept(wide)) if (Entry(wide, i)[^1] == value) found = i;
            return found;
        }

        // The place of a term without parameters, worked out again from its key.
        internal int Place(Term term, uint[] registers)
        {
            var words = (ushort[])Get("_shapeNumbers");
            uint number = MemoryMarshal.Read<uint>(MemoryMarshal.AsBytes(words.AsSpan((int)term.Id.Value, 2)));
            uint rep = number & ShapeNumbers.Name;
            uint[] values = [.. term.Variables.Distinct().Order().Select(v => registers[registers.Length - 1 - v])];
            if (values.Length <= 4)
            {
                Array.Resize(ref values, 4);
                uint hash = BitOperations.Crc32C(rep, values[0] | ((ulong)values[1] << 32));
                uint mask = (uint)(((Array)Get("_revApps")).Length - 1);
                return (int)(BitOperations.Crc32C(hash, values[2] | ((ulong)values[3] << 32)) & mask);
            }
            uint[] key = new uint[16];
            values.CopyTo(key, 0);
            key[12] = (uint)Get("_generation");
            key[13] = rep;
            uint wide = 0;
            for (int i = 0; i < 16; i += 2) wide = BitOperations.Crc32C(wide, key[i] | ((ulong)key[i + 1] << 32));
            return (int)(wide & (uint)(((Array)Get("_wideRevApps")).Length - 1));
        }
    }

    private static bool Wide(Term term) => term.Variables.Distinct().Count() > 4;
    private static bool Remembered(Term term) => term.Variables.Distinct().Count() <= 12;

    [Fact]
    public void A_remembered_value_is_the_one_made_by_hand()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        for (int session = 0; session < 3; session++)
        {
            // The numbers of the store move, so an old entry would name another value.
            for (int i = 0; i < 7 * session; i++) r.Store.MkConstMono(new NameId(2000 + i));
            for (int round = 0; round < 3; round++)
                for (int seed = 0; seed < 23; seed++)
                {
                    uint[] registers = r.Registers(seed);
                    foreach (Term term in r.Terms) Assert.Equal(r.Written(term, registers), r.Eval(term, registers));
                }
            Assert.NotEmpty(r.Kept(false));
            Assert.NotEmpty(r.Kept(true));
            r.Call("ResetSessionStore");
            Assert.Empty(r.Kept(false));
            Assert.Empty(r.Kept(true));
        }
    }

    // After its last entry a declaration remembers its terms for the call, so a shared part is
    // still evaluated once. Without either the doubled term would take 2^60 steps.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(5)]
    [InlineData(40)]
    public void After_the_last_entry_the_values_and_the_sharing_stay(int entries)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        for (int seed = 0; seed < 5; seed++)
        {
            r.Call("ResetSessionStore");
            uint[] registers = r.Registers(seed);
            r.Set("_lastRevAppMark", (uint)r.Get("_revAppMark") + (uint)entries);
            uint written = registers[^1], g = r.Store.MkConstMono(r.File.Names.FromParts("g"));
            for (int i = 0; i < 60; i++) written = r.Store.MkApp(g, [written, written]);
            Assert.Equal(written, r.Eval(new Term(r.Doubled, [0], false), registers));
            foreach (Term term in r.Terms) Assert.Equal(r.Written(term, registers), r.Eval(term, registers));
            Assert.InRange(r.Kept(false).Count + r.Kept(true).Count, entries == 0 ? 0 : 1, entries);
        }
    }

    [Theory]
    [InlineData(false, 370)]
    [InlineData(true, 190)]
    public void Values_that_share_a_place_keep_apart(bool wide, int atoms)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        Term term = r.Terms.First(x => !x.Levels && x.Variables.SequenceEqual(Enumerable.Range(0, wide ? 5 : 2)));
        uint[] registers = r.Registers(1);
        // More keys than places.
        Assert.True(atoms * atoms > r.Table(wide).Length / Rig.Words(wide));
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < atoms; i++)
                for (int j = 0; j < atoms; j++)
                {
                    registers[^1] = r.Atom(i);
                    registers[^2] = r.Atom(j);
                    Assert.Equal(r.Written(term, registers), r.Eval(term, registers));
                }
    }

    // Every word of the key: the shape, the generation, each value, also an unused one, and the substitution.
    [Fact]
    public void An_entry_that_differs_in_one_word_gives_no_answer()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        uint[] registers = r.Registers(3);
        foreach (Term term in r.Terms)
        {
            bool wide = Wide(term);
            uint value = r.Written(term, registers), other = r.Atom(500);
            r.Call("ResetSessionStore");
            registers = r.Registers(3);
            value = r.Written(term, registers);
            other = r.Atom(500);
            Assert.Equal(value, r.Eval(term, registers));
            int place = r.PlaceOf(wide, value);
            if (!Remembered(term))
            {
                Assert.Equal(-1, place);
                continue;
            }
            Assert.True(place >= 0);
            // The entry is what answers.
            r.Entry(wide, place)[^1] = other;
            Assert.Equal(other, r.Eval(term, registers));
            // A scratch store has numbers of its own.
            CheckerWays.EnterScratch(r.Checker, 1);
            Assert.Equal(value, r.Eval(term, registers));
            CheckerWays.EnterScratch(r.Checker, -1);
            uint[] entry = r.Entry(wide, place).ToArray();
            Assert.Equal(other, entry[^1]);
            for (int word = 0; word < entry.Length - 1; word++)
                foreach (int bit in new[] { 0, 31 })
                {
                    entry.CopyTo(r.Entry(wide, place));
                    r.Entry(wide, place)[word] ^= 1u << bit;
                    Assert.Equal(value, r.Eval(term, registers));
                }
        }
    }

    [Fact]
    public void A_mark_is_no_answer_and_is_replaced()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        uint[] registers = r.Registers(4);
        foreach (Term term in r.Terms.Where(Remembered))
        {
            uint value = r.Eval(term, registers);
            Assert.Equal(r.Written(term, registers), value);
            int place = r.PlaceOf(Wide(term), value);
            if (place < 0) continue;            // a later part of another term took it
            foreach (uint mark in new[] { 1u << 31, (1u << 31) | value, uint.MaxValue })
            {
                r.Entry(Wide(term), place)[^1] = mark;
                Assert.Equal(value, r.Eval(term, registers));
                Assert.Equal(value, r.Entry(Wide(term), place)[^1]);
            }
        }
        // The counter of the marks wraps without ever giving a value.
        r.Set("_revAppMark", uint.MaxValue - 3);
        for (int seed = 5; seed < 9; seed++)
        {
            uint[] fresh = r.Registers(seed);
            foreach (Term term in r.Terms) Assert.Equal(r.Written(term, fresh), r.Eval(term, fresh));
        }
    }

    [Fact]
    public void An_evaluation_that_throws_leaves_no_answer()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        int marks = 0;
        long none = (long)r.Get("_maxTraverseSteps");
        var fuel = new CheckerMember("_fuel");
        for (int steps = 0; steps < 120; steps++)
        {
            uint[] registers = r.Registers(steps);
            foreach (Term term in r.Terms)
            {
                // Half of the time the ceiling of nodes ends it, half of the time the allowance of steps.
                bool nodes = steps % 2 == 0;
                if (nodes) r.Set("_maxTraverseSteps", (long)r.Get("_traverseSteps") + steps / 2);
                fuel.SetValue(r.Checker, nodes ? TypeChecker.NoLimit : (long)(steps / 2));
                uint value = 0;
                Exception? thrown = Record.Exception(() => { value = r.Eval(term, registers); });
                r.Set("_maxTraverseSteps", none);
                fuel.SetValue(r.Checker, TypeChecker.NoLimit);
                Assert.True(thrown is null or BudgetExceededException, $"{thrown}");
                if (thrown is null) Assert.Equal(r.Written(term, registers), value);
                else foreach (bool wide in new[] { false, true })
                    if (steps < 6) marks += r.Kept(wide).Count(i => (int)r.Entry(wide, i)[^1] < 0);
                Assert.Equal(r.Written(term, registers), r.Eval(term, registers));
            }
        }
        Assert.True(marks > 0);
    }

    // The outer application asks first, then a part of it takes the same place. The value of the
    // whole must not go into the entry of the part.
    [Theory]
    [InlineData(false, 2)]
    [InlineData(true, 6)]
    public void A_part_that_takes_the_place_keeps_its_own_value(bool wide, int captures)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        Term outer = r.Terms.First(x => !x.Levels && x.Variables.SequenceEqual(Enumerable.Range(0, captures)));
        Term part = new(r.File.Exprs.AppArg(r.File.Exprs.AppFn(outer.Id)), outer.Variables[..^1], false);
        uint[] registers = r.Registers(1);
        // The hash is linear, so the last value alone decides whether the two places meet.
        ref uint last = ref registers[registers.Length - captures];
        int j = 0;
        do last = r.Atom(j);
        while (r.Place(outer, registers) != r.Place(part, registers) && ++j < 1 << 20);
        int met = 0, after = 0;
        for (int i = 0; i < 20; i++)
        {
            registers[^1] = r.Atom(i);
            if (r.Place(outer, registers) != r.Place(part, registers)) continue;
            met++;
            uint whole = r.Eval(outer, registers);
            Assert.Equal(r.Written(outer, registers), whole);
            if (r.Entry(wide, r.Place(part, registers))[^1] == r.Written(part, registers)) after++;
            Assert.Equal(r.Written(part, registers), r.Eval(part, registers));
            Assert.Equal(whole, r.Eval(outer, registers));
        }
        Assert.Equal(20, met);
        // The part has to be there last at some time. A term that comes back is run as a whole.
        Assert.True(after > 0);
    }

    [Fact]
    public void A_substitution_counts_where_the_term_reads_it()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        uint[] registers = r.Registers(6);
        uint one = r.Substitution(1), two = r.Substitution(2);
        Assert.NotEqual(one, two);
        for (int round = 0; round < 3; round++)
            foreach (Term term in r.Terms)
            {
                Assert.Equal(r.Written(term, registers), r.Eval(term, registers));
                Assert.Equal(r.Written(term, registers, 1), r.Eval(term, registers, one));
                Assert.Equal(r.Written(term, registers, 2), r.Eval(term, registers, two));
            }
    }

    [Fact]
    public void A_generation_that_wraps_empties_both_tables()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        r.Table(false).Fill(1);
        r.Table(true).Fill(1);
        r.Set("_generation", uint.MaxValue);
        r.Call("ResetPrograms");
        Assert.Equal(1u, (uint)r.Get("_generation"));
        Assert.False(r.Table(false).ContainsAnyExcept(0u));
        Assert.False(r.Table(true).ContainsAnyExcept(0u));
    }

    [Fact]
    public void A_value_stored_after_the_epochs_wrapped_does_not_outlive_the_session()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        foreach (Term term in r.Terms.Where(t => !t.Levels))
        {
            r.Set("_revEpoch", uint.MaxValue - 1);
            uint outer = r.Epoch(), inner = r.Epoch();
            Assert.Equal((uint.MaxValue, 1u), (outer, inner));
            // The outer call returns after an inner one has started the epochs again.
            r.EvalAt(term, r.Registers(1), outer);
            r.Call("ResetSessionStore");
            // Four billion calls later its epoch comes back, over other registers.
            for (int i = 0; i < 40; i++) r.Atom(100 + i);
            r.Set("_revEpoch", uint.MaxValue - 1);
            uint[] registers = r.Registers(5);
            Assert.Equal(r.Written(term, registers), r.Eval(term, registers));
        }
    }

    // The hash is the term plus a word of the values, so a term exists for each key that gives one hash.
    [Fact]
    public void Closures_of_one_hash_keep_apart()
    {
        var store = new ValueStore();
        var hash = Hash<Func<uint, uint, uint, uint>>("ClosureHash");
        var keys = new List<(ExprId, uint, uint)>();
        for (uint i = 1; i <= 60; i++)
            foreach (uint sub in new[] { i, i + 1, 0u })
                foreach (uint env in new[] { i | ValueStore.CaptureTag, i })
                    keys.Add((new ExprId(unchecked(77u - hash(0, env, sub))), env, sub));
        Assert.All(keys, k => Assert.Equal(77u, hash(k.Item1.Value, k.Item2, k.Item3)));
        int[] made = [.. keys.Select(k => store.FindOrAddClosureNoRecent(k.Item1, k.Item2, k.Item3))];
        Assert.Equal(made.Length, made.Distinct().Count());
        for (int i = 0; i < made.Length; i++)
        {
            Assert.Equal(made[i], store.FindOrAddClosureNoRecent(keys[i].Item1, keys[i].Item2, keys[i].Item3));
            Assert.Equal(made[i], store.FindClosure(keys[i].Item1, keys[i].Item2, keys[i].Item3, out _));
        }
    }

    [Fact]
    public void Exact_closures_of_one_place_keep_apart()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        var hash = Hash<Func<uint, uint, uint>>("ExactClosureHash");
        for (uint env = 1; env < 200; env++)
        {
            // The place of the next environment is reached again from a term this much earlier.
            ExprId one = new(4096), two = new(4096 - 2 * (hash(4096, env + 1) - hash(4096, env)));
            Assert.NotEqual(one, two);
            Assert.Equal(hash(one.Value, env), hash(two.Value, env + 1));
            r.Store.RememberExactClosure(one, env, 5);
            Assert.Equal(5, r.Store.ExactClosureFor(one, env));
            Assert.Equal(0, r.Store.ExactClosureFor(two, env + 1));
            Assert.Equal(0, r.Store.ExactClosureFor(one, env + 1));
            r.Store.RememberExactClosure(two, env + 1, 6);
            Assert.Equal(0, r.Store.ExactClosureFor(one, env));
            Assert.Equal(6, r.Store.ExactClosureFor(two, env + 1));
        }
    }

    // A function of one value has it in both words of the key. Neither they nor pairs may fall together.
    [Fact]
    public void Closures_of_related_keys_spread()
    {
        var hash = Hash<Func<uint, uint, uint, uint>>("ClosureHash");
        const int Count = 4096;
        int Places(Func<uint, uint> key) => Enumerable.Range(1, Count).Select(i => key((uint)i) & (Count - 1)).Distinct().Count();
        Assert.True(Places(i => hash(500, i | ValueStore.CaptureTag, i)) >= Count / 2);
        Assert.True(Places(i => hash(500, i | ValueStore.CaptureTag, 7)) >= Count / 2);
        Assert.True(Places(i => hash(500, 7 | ValueStore.CaptureTag, i)) >= Count / 2);
        Assert.True(Places(i => hash(500, i | ValueStore.CaptureTag, i + 1)) >= Count / 2);
        Assert.True(Places(i => hash(500, i, 0)) >= Count / 2);
        Assert.Equal(Count, Places(i => hash(i, 7 | ValueStore.CaptureTag, 9)));
    }

    private static TDelegate Hash<TDelegate>(string name) where TDelegate : Delegate
        => typeof(ValueStore).GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!.CreateDelegate<TDelegate>();

    [Fact]
    public void A_register_too_few_is_refused_also_after_an_answer()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var r = new Rig();
        uint[] registers = r.Registers(2);
        foreach (Term term in r.Terms)
        {
            r.Eval(term, registers);
            // The value that is missing lies right in front of the ones given.
            int given = term.Variables.Max();
            Assert.IsType<TypeCheckException>(Record.Exception(() => { r.Eval(term, registers.AsSpan(registers.Length - given)); }));
            Assert.Equal(r.Written(term, registers), r.Eval(term, registers.AsSpan(registers.Length - given - 1)));
        }
    }

    // F : (x1 .. xn : B) -> E (g .. (g (g x1 x2) x3) .. xn) -> B, r : (x : B) -> E x and K x1 .. xn, which unfolds to
    // the same application. F x1 .. xn (r (K y1 .. yn)) has a type exactly where y = x.
    [Theory]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(6)]
    [InlineData(13)]
    public void A_domain_accepts_only_its_own_values(int n)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var t = new Round30CapturedClosureTestsBase.Terms();
        foreach (string s in new[] { "B", "g", "E", "F", "K", "r" }) t.Name(s);
        int type = t.Sort(1), b = t.Const("B"), g = t.Const("g"), e = t.Const("E"), f = t.Const("F"), k = t.Const("K"), r = t.Const("r");
        int Chain(int[] of)
        {
            int body = t.Var(of[0]);
            for (int i = 1; i < of.Length; i++) body = t.App(g, body, t.Var(of[i]));
            return body;
        }
        int[] own = [.. Enumerable.Range(0, n).Select(i => n - 1 - i)];
        int gType = t.Pis(2, b, b), eType = t.Pi("x", b, type), kType = t.Pis(n, b, b), kValue = t.Lams(n, b, Chain(own));
        int rType = t.Pi("x", b, t.App(e, t.Var(0))), fType = t.Pis(n, b, t.Pi("p", t.App(e, Chain(own)), b));
        var cases = new List<(int Type, int Value, bool Good)>();
        for (int gap = 0; gap < 3; gap++)
        {
            int Case(int[] of) => t.Lams(n + gap, b, t.App(
                t.App(f, [.. own.Select(v => t.Var(v + gap))]), t.App(r, t.App(k, [.. of.Select(v => t.Var(v + gap))]))));
            cases.Add((t.Pis(n + gap, b, b), Case(own), true));
            for (int at = 0; at < n; at++)
            {
                int[] wrong = [.. own];
                wrong[at] = own[(at + 1) % n];
                cases.Add((t.Pis(n + gap, b, b), Case(wrong), false));
                (wrong[at], wrong[(at + 1) % n]) = (own[(at + 1) % n], own[at]);
                cases.Add((t.Pis(n + gap, b, b), Case(wrong), false));
            }
        }
        ExportFile file = Numbered(t.Load());
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        NameId N(string s) => file.Names.FromParts(s);
        foreach (var (name, ty) in new[] { ("B", type), ("g", gType), ("E", eType), ("r", rType), ("F", fType) })
            tc.AddDeclaration(ConstantKind.Axiom, N(name), [], Nth(ty), null);
        tc.AddDeclaration(ConstantKind.Definition, N("K"), [], Nth(kType), Nth(kValue));
        for (int round = 0; round < 3; round++)
            for (int i = 0; i < cases.Count; i++)
            {
                var (ty, value, good) = cases[(i * 5 + round) % cases.Count];
                Exception? thrown = Record.Exception(() => tc.AddDeclaration(
                    ConstantKind.Definition, N($"d{round}_{i}"), [], Nth(ty), Nth(value)));
                Assert.True(good ? thrown is null : thrown is TypeCheckException, $"case {i}, good={good}: {thrown}");
            }
    }
}
#endif
