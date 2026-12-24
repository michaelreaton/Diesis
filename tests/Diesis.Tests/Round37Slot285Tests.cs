// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>The last round in an order that keeps related names together, and checks put off in it.</summary>
public sealed class Round37Slot285Tests
{
    private sealed class Kernel
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Kernel()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true, RunTerms = 1 << 20, ForkRunTerms = 1 << 20 };
        }

        public ExprId Type => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(Names.FromParts(s.Split('.')), ReadOnlySpan<LevelId>.Empty);
        public ConstantInfo Add(string name, ExprId type, ExprId? value = null)
            => Tc.Register(value is null ? ConstantKind.Axiom : ConstantKind.Definition, Names.FromParts(name.Split('.')), [], type, value);

        public TypeChecker Fork(CheckCancellation? stop)
        {
            if (!Arena.IsFrozen) Arena.Freeze();
            if (!Env.IsFrozen) Env.Freeze();
            return Tc.Fork(Arena.Fork(Levels.Fork()), stop);
        }
    }

    // ---- the order ----

    private static List<ConstantInfo> RandomRound(Random random, NameTable names, int count)
    {
        var known = new List<NameId> { NameId.Anonymous };
        var free = new List<NameId>();
        while (free.Count < count)
        {
            NameId prefix = known[random.Next(known.Count)];
            NameId name = random.Next(5) == 0 ? names.Num(prefix, random.Next(50)) : names.Str(prefix, "n" + random.Next(60));
            if (known.Contains(name)) continue;
            known.Add(name);
            if (random.Next(3) != 0) free.Add(name);
        }
        NameId[] declared = [.. free];
        random.Shuffle(declared);
        var env = new Env();
        var round = new List<ConstantInfo>();
        uint term = 0;
        foreach (NameId name in declared)
        {
            term += (uint)random.Next(12);
            // Now and then only old terms, and no value.
            var type = new ExprId(random.Next(6) == 0 ? term / 2 : term);
            var c = new ConstantInfo(ConstantKind.Theorem, name, [], type, random.Next(4) == 0 ? null : new ExprId(term), ReducibilityKind.Regular, 0);
            env.Add(c);
            round.Add(c);
        }
        return round;
    }

    // The tree of names written out: below each name what extends it, by id, and then the name itself.
    private static void Walk(ILookup<NameId, NameId> below, NameId at, HashSet<NameId> declared, List<NameId> found)
    {
        foreach (NameId child in below[at].OrderBy(n => n.Value)) Walk(below, child, declared, found);
        if (declared.Contains(at)) found.Add(at);
    }

    [Fact]
    public void The_order_is_the_tree_of_names_in_chunks_that_each_keep_file_order()
    {
        var random = new Random(37);
        int cut = 0;
        for (int n = 0; n < 200; n++)
        {
            var names = new NameTable();
            List<ConstantInfo> file = RandomRound(random, names, random.Next(1, 300));
            int from = random.Next(3) == 0 ? 0 : random.Next(file.Count + 1);
            long chunk = random.Next(1, 60);
            var round = new List<ConstantInfo>(file);
            bool back = random.Next(2) == 0, asked = false;
            uint[]? work = RelatedOrder.Apply(round, names, from, chunk, () => { asked = true; return back; }, out bool goesBack);
            Assert.Equal(work is not null, asked);
            Assert.Equal(work is not null && back, goesBack);

            var own = new Dictionary<ConstantInfo, uint>();
            uint reached = 0;
            foreach (ConstantInfo c in file)
            {
                uint to = Math.Max(reached, Math.Max(c.Type.Value, c.Value?.Value ?? 0));
                own[c] = to - reached;
                reached = to;
            }
            if (work is null)
            {
                Assert.True(file.Skip(from).Sum(c => own[c]) < RelatedOrder.FewestChunks * chunk);
                Assert.Equal(file, round);
                continue;
            }

            cut++;
            var below = Enumerable.Range(1, names.Count - 1).Select(i => new NameId(i)).ToLookup(names.PrefixOf);
            var order = new List<NameId>();
            Walk(below, NameId.Anonymous, [.. file.Skip(from).Select(c => c.Name)], order);
            if (back) chunk = 0; // each declaration a chunk
            var byName = file.ToDictionary(c => c.Name);
            var expected = new List<ConstantInfo>(file.Take(from));
            var open = new List<ConstantInfo>();
            long terms = 0;
            foreach (NameId name in order)
            {
                open.Add(byName[name]);
                terms += own[byName[name]];
                if (terms < chunk) continue;
                expected.AddRange(open.OrderBy(c => c.Order));
                open.Clear();
                terms = 0;
            }
            expected.AddRange(open.OrderBy(c => c.Order));
            Assert.Equal(expected, round);
            uint sum = 0;
            Assert.Equal(round.Select(c => sum += own[c]), work);
        }
        Assert.InRange(cut, 100, 199);
    }

    [Fact]
    public void A_name_that_is_declared_twice_or_is_not_in_the_table_leaves_file_order()
    {
        var names = new NameTable();
        NameId a = names.FromParts("a"), b = names.FromParts("b");
        ConstantInfo Info(NameId name, uint term) => new(ConstantKind.Axiom, name, [], new ExprId(term), null, ReducibilityKind.Regular, 0);
        foreach (NameId second in new[] { a, new NameId(names.Count), new NameId(-1) })
        {
            List<ConstantInfo> round = [Info(a, 10), Info(b, 200), Info(second, 300)];
            ConstantInfo[] before = [.. round];
            Assert.Null(RelatedOrder.Apply(round, names, -1, 5, () => true, out _));
            Assert.Equal(before, round);
        }
        List<ConstantInfo> two = [Info(a, 10), Info(b, 200)];
        Assert.Null(RelatedOrder.Apply(two, names, -1, 0, () => true, out _));
        Assert.NotNull(RelatedOrder.Apply(two, names, -1, 5, () => true, out _));
        Assert.Null(RelatedOrder.Apply([], names, 0, 1, () => true, out _));
    }

    // ---- sessions that go back ----

    [Fact]
    public void Terms_that_name_a_later_constant_are_found_wherever_they_lie()
    {
        var k = new Kernel();
        ConstantInfo[] known = [.. Enumerable.Range(0, 40).Select(i => k.Add("c" + i, k.Type))];
        ExprKind[] others = [.. Enum.GetValues<ExprKind>().Where(e => e is not (ExprKind.Const or ExprKind.Proj))];
        var random = new Random(285);
        for (int n = 0; n < 3_000; n++)
        {
            var terms = new Node[random.Next(0, 40)];
            int expected = random.Next(-1, 20), latest = expected;
            for (int i = 0; i < terms.Length; i++)
            {
                bool names = random.Next(6) == 0;
                ConstantInfo c = known[random.Next(known.Length)];
                // A term of another kind may hold any number there, also that of no name.
                terms[i] = new Node(names ? (random.Next(2) == 0 ? ExprKind.Const : ExprKind.Proj) : others[random.Next(others.Length)],
                    BinderInfo.Default, default, (uint)random.Next(), names ? (uint)c.Name.Value : (uint)random.Next(), 4, 10);
                if (names) expected = Math.Max(expected, c.Order);
            }
            Assert.True(k.Tc.LatestNamed(terms, ref latest));
            Assert.Equal(expected, latest);
            if (terms.Length == 0) continue;
            int unknown = random.Next(terms.Length);
            terms[unknown] = new Node(ExprKind.Proj, BinderInfo.Default, default, 0, (uint)k.Names.FromParts("undeclared").Value, 0, 0);
            Assert.False(k.Tc.LatestNamed(terms, ref latest));
        }
    }

    [Fact]
    public void A_declaration_that_leads_to_itself_or_a_later_one_rules_going_back_out()
    {
        static bool Allowed(Action<Kernel> declare)
        {
            var k = new Kernel();
            k.Add("a", k.Type);
            k.Add("x", k.C("a"));
            declare(k);
            return k.Tc.NamesOnlyEarlierConstants();
        }
        Assert.True(Allowed(k => k.Add("y", k.C("a"), k.C("x"))));
        Assert.False(Allowed(k => k.Add("y", k.C("a"), k.C("y"))));
        Assert.False(Allowed(k => k.Add("y", k.C("y"))));
        Assert.False(Allowed(k => k.Add("y", k.C("a"), k.C("nowhere"))));
        Assert.False(Allowed(k => { k.Add("y", k.C("a"), k.C("z")); k.Add("z", k.C("a"), k.C("y")); }));
        Assert.False(Allowed(k => { k.Add("y", k.Arena.Forall(NameId.Anonymous, k.C("z"), k.C("a"), BinderInfo.Default)); k.Add("z", k.Type); }));
        Assert.False(Allowed(k => { k.Add("y", k.C("a"), k.Arena.Proj(k.Names.FromParts("z"), 0, k.C("x"))); k.Add("z", k.Type); }));
        Assert.Throws<InvalidOperationException>(() => { var k = new Kernel(); k.Fork(null).NamesOnlyEarlierConstants(); });
    }

    [Fact]
    public void A_session_that_goes_back_answers_as_one_in_file_order()
    {
        var random = new Random(12);
        for (int n = 0; n < 40; n++)
        {
            var k = new Kernel();
            ConstantInfo[] types = [k.Add("a", k.Type), k.Add("b", k.Type)];
            var all = new List<ConstantInfo>(types);
            var ofType = new List<ExprId>[] { [], [] };
            var wrong = new HashSet<ConstantInfo>();
            for (int i = 0; i < 2; i++) { all.Add(k.Add("x" + i, k.C(i == 0 ? "a" : "b"))); ofType[i].Add(k.C("x" + i)); }
            for (int i = 0; i < 60; i++)
            {
                int t = random.Next(2);
                bool bad = random.Next(10) == 0;
                List<ExprId> from = ofType[bad ? 1 - t : t];
                ExprId type = k.C(t == 0 ? "a" : "b"), value = from[random.Next(from.Count)];
                // Now and then under a binder, whose domain all of these share.
                if (random.Next(2) == 0)
                {
                    type = k.Arena.Forall(NameId.Anonymous, k.C("a"), type, BinderInfo.Default);
                    value = k.Arena.Lam(NameId.Anonymous, k.C("a"), value, BinderInfo.Default);
                    ConstantInfo f = k.Add("d" + i, type, value);
                    all.Add(f);
                    if (bad) wrong.Add(f); else ofType[t].Add(k.Arena.App(k.C("d" + i), k.C("x0")));
                    continue;
                }
                ConstantInfo d = k.Add("d" + i, type, value);
                all.Add(d);
                if (bad) wrong.Add(d); else ofType[t].Add(k.C("d" + i));
            }
            Assert.True(k.Tc.NamesOnlyEarlierConstants());
            k.Tc.ScheduleRest();
            TypeChecker fork = k.Fork(new CheckCancellation());
            ConstantInfo[] order = [.. all];
            random.Shuffle(order);
            foreach (ConstantInfo c in order)
            {
                if (wrong.Contains(c)) Assert.Throws<TypeCheckException>(() => fork.TryCheckRegistered(c, 1 << 20, anyPlace: true));
                else Assert.True(fork.TryCheckRegistered(c, 1 << 20, anyPlace: true));
            }
            // And one that may not go back again does not use what it knows of later places.
            foreach (ConstantInfo c in order.Take(20))
            {
                if (wrong.Contains(c)) Assert.Throws<TypeCheckException>(() => fork.TryCheckRegistered(c, 1 << 20));
                else Assert.True(fork.TryCheckRegistered(c, 1 << 20));
            }
        }
    }

    // ---- a check that is put off ----

    [Fact]
    public void A_check_against_an_invalid_declaration_is_put_off_and_says_nothing()
    {
        var k = new Kernel();
        ConstantInfo loop = k.Add("loop", k.Type, k.C("loop"));
        ConstantInfo a = k.Add("a", k.Type), x = k.Add("x", k.C("a"));
        ConstantInfo endless = k.Add("endless", k.C("loop"), k.C("x"));
        ConstantInfo good = k.Add("good", k.C("a"), k.C("x")), wrong = k.Add("wrong", k.C("a"), k.C("a"));
        k.Tc.ScheduleRest();
        TypeChecker fork = k.Fork(new CheckCancellation());

        Assert.False(fork.TryCheckRegistered(endless, 1_000));
        // The fork goes on, forwards and back, and answers as before.
        Assert.True(fork.TryCheckRegistered(good, 1_000));
        Assert.True(fork.TryCheckRegistered(a, 1_000));
        Assert.False(fork.TryCheckRegistered(endless, 1_000));
        Assert.Throws<TypeCheckException>(() => fork.TryCheckRegistered(wrong, 1_000));
        Assert.Throws<TypeCheckException>(() => fork.TryCheckRegistered(loop, 1_000));
        Assert.True(fork.TryCheckRegistered(x, 1_000));
    }

    [Fact]
    public void The_limit_is_of_one_check_only()
    {
        var k = new Kernel();
        ConstantInfo a = k.Add("a", k.Type), x = k.Add("x", k.C("a"));
        ConstantInfo good = k.Add("good", k.C("a"), k.C("x"));
        k.Tc.ScheduleRest();
        TypeChecker fork = k.Fork(new CheckCancellation());
        foreach (ConstantInfo c in new[] { a, x, good })
        {
            Assert.False(fork.TryCheckRegistered(c, 0));
            fork.CheckRegistered(c);
            Assert.True(fork.TryCheckRegistered(c, long.MaxValue));
        }
    }

    [Fact]
    public void Only_a_fork_that_can_be_stopped_puts_a_check_off()
    {
        var k = new Kernel();
        ConstantInfo a = k.Add("a", k.Type);
        k.Tc.ScheduleRest();
        Assert.Throws<InvalidOperationException>(() => k.Tc.TryCheckRegistered(a, 10));
        Assert.Throws<InvalidOperationException>(() => k.Fork(null).TryCheckRegistered(a, 10));
        Assert.Throws<ArgumentOutOfRangeException>(() => k.Fork(new CheckCancellation()).TryCheckRegistered(a, -1));
    }

    [Fact]
    public void A_stop_request_comes_before_the_limit()
    {
        var k = new Kernel();
        ConstantInfo a = k.Add("a", k.Type);
        k.Tc.ScheduleRest();
        var stop = new CheckCancellation();
        TypeChecker fork = k.Fork(stop);
        stop.Request();
        Assert.Throws<OperationCanceledException>(() => fork.TryCheckRegistered(a, 0));
    }
}

/// <summary>Whole files in the Arena's mode, with chunks and limits small enough to meet.</summary>
public sealed class Round37Slot285DriverTests(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    protected override bool UseValueChecker => true;

    private const string Again = "Checking again on one thread.";
    private const string Steps = "DIESIS_FIRST_THREAD_STEPS", Session = "DIESIS_FORK_RUN_TERMS";
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-related-").FullName;

    protected override void DisposeCore()
    {
        Environment.SetEnvironmentVariable(Steps, null);
        Environment.SetEnvironmentVariable(Session, null);
        CheckExport.StepsBeforePostponed = CheckExport.DefaultStepsBeforePostponed;
        Directory.Delete(_dir, recursive: true);
    }

    // T : Type, t : T, then definitions "g<i mod groups>.d<i>", each the one before it and d0 := t.
    // The one at `bad` is `loop : Type := loop`, and from there on every type is `loop`, which
    // no check of theirs can finish comparing with T. Or it states a type that is not its value's.
    private string Write(int count, int groups, int bad = -1, bool endless = false)
    {
        var lines = new List<string> { ProfileFixtures.Header };
        int name = 0, term = 0;
        int Name(int prefix, string s) { lines.Add($$$"""{"in":{{{++name}}},"str":{"pre":{{{prefix}}},"str":"{{{s}}}"}}"""); return name; }
        int Const(int of) { lines.Add($$$"""{"ie":{{{term}}},"const":{"name":{{{of}}},"us":[]}}"""); return term++; }
        void Def(int of, int type, int value)
            => lines.Add($$$"""{"def":{"all":[{{{of}}}],"hints":{"regular":1},"levelParams":[],"name":{{{of}}},"safety":"safe","type":{{{type}}},"value":{{{value}}}}}""");
        void Axiom(int of, int type) => lines.Add($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{of}}},"type":{{{type}}}}}""");

        int big = Name(0, "T"), small = Name(0, "t");
        int[] group = [.. Enumerable.Range(0, groups).Select(i => Name(0, "g" + i))];
        lines.Add("""{"il":1,"succ":0}""");
        lines.Add($$$"""{"ie":{{{term}}},"sort":1}""");
        int sort = term++;
        Axiom(big, sort);
        int type = Const(big);
        Axiom(small, type);
        int last = small;
        for (int i = 0; i < count; i++)
        {
            int own = Name(group[i % groups], "d" + i);
            if (i == bad && endless)
            {
                int self = Const(own);
                Def(own, sort, self);
                type = self;
                continue;
            }
            // A term of its own for each, as the length of the file is counted by those in use.
            Def(own, type, i == bad ? type : Const(last));
            // Every one after `loop` compares T with it, and none has the type of the one before.
            if (!endless || i < bad) last = own;
        }
        string path = Path.Combine(_dir, "file.ndjson");
        File.WriteAllText(path, string.Join('\n', lines) + "\n");
        return path;
    }

    private static (int Exit, string Out, string Err) Arena(string path, int jobs, long steps)
    {
        Environment.SetEnvironmentVariable(Steps, "1");
        Environment.SetEnvironmentVariable(Session, "64"); // chunks of 14 terms
        CheckExport.StepsBeforePostponed = steps;
        try { return Cli.RunWithKernel(true, "--arena-export", path, "--jobs", jobs.ToString()); }
        finally
        {
            Environment.SetEnvironmentVariable(Steps, null);
            Environment.SetEnvironmentVariable(Session, null);
            CheckExport.StepsBeforePostponed = CheckExport.DefaultStepsBeforePostponed;
        }
    }

    private static List<string> Counts(string output)
        => [.. Regex.Matches(output, @"^(?:(?:Checked|Assumed|Failed|Budget) +[\d,]+|VERDICT .*)", RegexOptions.Multiline).Select(m => m.Value)];

    [Theory]
    [InlineData(2, CheckExport.DefaultStepsBeforePostponed)]
    [InlineData(8, CheckExport.DefaultStepsBeforePostponed)]
    [InlineData(8, 0)] // every check is put off, and made in the second pass
    [InlineData(3, 1)]
    public void A_valid_file_is_accepted_in_the_new_order(int jobs, long steps)
    {
        string path = Write(400, 7);
        (int single, string reference, _) = Cli.RunWithKernel(true, "--check-export", path);
        (int exit, string output, _) = Arena(path, jobs, steps);
        Assert.Equal((0, 0), (single, exit));
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        Assert.Equal(Counts(reference), Counts(output));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(8)]
    public void Two_that_prove_each_other_are_refused(int jobs)
    {
        // The value of g3.d150 is made to be g1.d300, which comes to it by those between.
        string path = Write(400, 7);
        string[] lines = File.ReadAllLines(path);
        int NameAt(string last) => Array.FindIndex(lines, l => l.EndsWith("\"str\":\"" + last + "\"}}", StringComparison.Ordinal));
        string Id(string last) => Regex.Match(lines[NameAt(last)], "[0-9]+").Value;
        string late = Id("d300"), before = Id("d149"), name = lines[NameAt("d300")];
        int at = Array.FindIndex(lines, l => l.Contains("\"const\":{\"name\":" + before + ",", StringComparison.Ordinal));
        lines[at] = lines[at].Replace("\"name\":" + before + ",", "\"name\":" + late + ",", StringComparison.Ordinal);
        // A name comes before the terms that use it.
        File.WriteAllLines(path, [.. lines.Take(at), name, .. lines.Skip(at).Where(l => l != name)]);
        (int single, _, _) = Cli.RunWithKernel(true, "--check-export", path);
        (int exit, _, _) = Arena(path, jobs, CheckExport.DefaultStepsBeforePostponed);
        Assert.NotEqual(0, single);
        Assert.NotEqual(0, exit);
    }

    [Theory]
    [InlineData(390, false, 8, 0)]
    [InlineData(200, false, 2, 1_000)]
    [InlineData(5, false, 8, 1_000)]
    [InlineData(100, true, 2, 1_000)]
    [InlineData(100, true, 8, 1_000)]
    [InlineData(399, true, 8, 1_000)]
    [InlineData(396, true, 8, CheckExport.DefaultStepsBeforePostponed)]
    public void An_invalid_file_ends_and_is_refused_as_on_one_thread(int bad, bool endless, int jobs, long steps)
    {
        string path = Write(400, 7, bad, endless);
        (int single, string reference, _) = Cli.RunWithKernel(true, "--check-export", path);
        (int exit, string output, _) = Arena(path, jobs, steps);
        Assert.Equal((1, 1), (single, exit));
        int at = output.IndexOf(Again, StringComparison.Ordinal);
        Assert.True(at >= 0);
        Assert.DoesNotContain("VERDICT", output[..at], StringComparison.Ordinal);
        Assert.Equal(Counts(reference), Counts(output[at..]));
    }
}
#endif
