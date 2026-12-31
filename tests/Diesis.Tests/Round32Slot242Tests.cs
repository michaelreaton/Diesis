// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A recursor is derived from its declaration alone. What a file states about it can spare the
/// kernel a second copy of a term, and never changes which term is derived or what is refused.
/// </summary>
public sealed class Round32Slot242Tests
{
    /// <summary>What the caller hands the kernel as the recursor it will compare with.</summary>
    public enum Stated { Nothing, AsExported, OfAnotherFamily, RulesReversed, TypeAsRules, Random, OneTooFew }

    // Loaded terms are kept as they come, as the driver has them, and are not interned.
    private static readonly ExportReaderOptions AsTheDriver = new() { InternLoadedNodes = false, RequireSequentialIndices = false };

    private sealed class Loaded
    {
        public ExportFile File { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public List<(ExprId Type, ExprId[] Rules)> Families { get; } = [];
        public List<string> Derived { get; } = [];
        public int SameType, SameRules;

        public Loaded()
        {
            using var stream = new MemoryStream(Encoding.UTF8.GetBytes(LeanCorePrelude.Text()));
            File = new ExportReader(AsTheDriver).Read(stream);
            Tc = new TypeChecker(Env, File.Exprs) { UseValueChecker = true };
            Tc.ReserveBuiltins(CheckExport.BuiltinNamesOf(File.Names));
            Tc.EagerReduce = File.Names.FromParts("eagerReduce");
        }
    }

    // A term written out without the names of its binders, each shared part once.
    private static string Written(ExprArena a, ExprId root)
    {
        var numbers = new Dictionary<string, int>();
        var known = new Dictionary<uint, int>();
        int Number(ExprId e)
        {
            if (known.TryGetValue(e.Value, out int n)) return n;
            string key = a.Kind(e) switch
            {
                ExprKind.BVar => "v" + a.BVarIndex(e),
                ExprKind.Sort => "s" + a.SortLevel(e).Value,
                ExprKind.Const => "c" + a.ConstName(e).Value + "." + string.Join(',', a.ConstLevels(e).ToArray().Select(l => l.Value)),
                ExprKind.App => $"@{Number(a.AppFn(e))} {Number(a.AppArg(e))}",
                ExprKind.Lam or ExprKind.ForallE
                    => $"{a.Kind(e)}{a.Binder(e)} {Number(a.BindingDomain(e))} {Number(a.BindingBody(e))}",
                ExprKind.LetE => $"let {Number(a.LetType(e))} {Number(a.LetValue(e))} {Number(a.LetBody(e))}",
                ExprKind.Proj => $"p{a.ProjStruct(e).Value}.{a.ProjIndex(e)} {Number(a.ProjExpr(e))}",
                _ => a.Kind(e) + ":" + e.Value,
            };
            if (!numbers.TryGetValue(key, out n)) numbers.Add(key, n = numbers.Count);
            known.Add(e.Value, n);
            return n;
        }
        int top = Number(root);
        return top + "|" + string.Join(';', numbers.OrderBy(p => p.Value).Select(p => p.Key));
    }

    private static Loaded Check(Stated how, int seed = 0)
    {
        var l = new Loaded();
        ExprArena a = l.File.Exprs;
        var random = new Random(seed);
        int loaded = a.Count;
        ExprId Any() => Nth(random.Next(loaded));
        foreach (ExportedDeclaration decl in l.File.Declarations)
        {
            switch (decl)
            {
                case ExportedAxiom ax: l.Tc.AddDeclaration(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null); break;
                case ExportedTheorem t: l.Tc.AddDeclaration(ConstantKind.Theorem, t.Name, t.LevelParams, t.Type, t.Value); break;
                case ExportedOpaque o:
                    l.Tc.AddDeclaration(ConstantKind.Opaque, o.Name, o.LevelParams, o.Type, o.Value, ReducibilityKind.Opaque);
                    break;
                case ExportedDefinition d: l.Tc.AddDeclaration(ConstantKind.Definition, d.Name, d.LevelParams, d.Type, d.Value); break;
                case ExportedInductive ind:
                {
                    CheckExport.GeneratedFamilyPlan plan = CheckExport.BuildFamilyPlan(ind, l.File.Names);
                    l.Tc.MotiveUniverse = plan.Recursors[0]!.LevelParams.Length > plan.Declarations[0].LevelParams.Length
                        ? plan.Recursors[0]!.LevelParams[0] : l.File.Names.FromParts("u");
                    RecursorInfo own = plan.Recursors[0]!;
                    ExprId[] rules = [.. own.Rules.Select(r => r.Rhs)];
                    (ExprId Type, ExprId[] Rules) other = l.Families.Count == 0 ? (own.Type, []) : l.Families[^1];
                    StatedRecursor? stated = how switch
                    {
                        Stated.AsExported => new StatedRecursor(own.Type, rules),
                        Stated.OfAnotherFamily => new StatedRecursor(other.Type, [.. rules.Select((_, i) => other.Rules.ElementAtOrDefault(i))]),
                        Stated.RulesReversed => new StatedRecursor(own.Type, [.. rules.Reverse()]),
                        Stated.TypeAsRules => new StatedRecursor(rules.Length == 0 ? Any() : rules[0], [.. rules.Select(_ => own.Type)]),
                        Stated.Random => new StatedRecursor(Any(), [.. rules.Select(_ => Any())]),
                        Stated.OneTooFew => new StatedRecursor(own.Type, [.. rules.Skip(1)]),
                        _ => null,
                    };
                    l.Families.Add((own.Type, rules));
                    RecursorMeta[] made = l.Tc.AddInductiveFamily(plan.Declarations, plan.RecursorNames,
                        k => l.File.Names.Str(plan.Declarations[0].Name, "rec_" + k), stated);
                    ExprId type = l.Env.Get(plan.RecursorNames[0]).Type;
                    l.Derived.Add(Written(a, type));
                    foreach (ExprId rule in made[0].RuleRightHandSides) l.Derived.Add(Written(a, rule));
                    if (type == own.Type) l.SameType++;
                    for (int i = 0; i < rules.Length; i++)
                    {
                        if (made[0].RuleRightHandSides[i] == rules[i]) l.SameRules++;
                        Assert.True(l.Tc.RuleMatches(made[0], i, rules[i]));
                        // A rule of another constructor, or no rule at all, is not this one.
                        for (int j = 0; j < rules.Length; j++)
                            if (j != i) Assert.False(l.Tc.RuleMatches(made[0], i, rules[j]));
                        Assert.False(l.Tc.RuleMatches(made[0], i, own.Type));
                    }
                    break;
                }
            }
        }
        return l;
    }

    private static readonly Lazy<Loaded> Alone = new(() => Check(Stated.Nothing));

    [Theory]
    [InlineData(Stated.AsExported)]
    [InlineData(Stated.OfAnotherFamily)]
    [InlineData(Stated.RulesReversed)]
    [InlineData(Stated.TypeAsRules)]
    [InlineData(Stated.OneTooFew)]
    [InlineData(Stated.Random)]
    [InlineData(Stated.Random, 1)]
    [InlineData(Stated.Random, 2)]
    public void What_is_stated_never_changes_what_is_derived(Stated how, int seed = 0)
    {
        Loaded beside = Check(how, seed);
        Assert.True(Alone.Value.Derived.Count > 20);
        Assert.Equal(Alone.Value.Derived, beside.Derived);
    }

    [Fact]
    public void A_recursor_stated_rightly_is_not_made_twice()
    {
        if (LeanProfile.Renovated && Alone.Value.Families.Count == 0) return;
        Loaded beside = Check(Stated.AsExported);
        Assert.Equal(0, Alone.Value.SameType);
        Assert.True(beside.SameType > beside.Families.Count / 2, $"{beside.SameType} of {beside.Families.Count}");
        Assert.True(beside.SameRules > beside.Families.Sum(f => f.Rules.Length) / 2);
        Assert.True(beside.File.Exprs.Count < Alone.Value.File.Exprs.Count);
    }

    // ---- the driver, on files whose record states something else ----

    private static (int Exit, string Out) Run(string text)
    {
        string dir = Directory.CreateTempSubdirectory("diesis-242-").FullName;
        try
        {
            string path = Path.Combine(dir, "export.ndjson");
            File.WriteAllText(path, text);
            (int exit, string output, _) = Cli.RunWithKernel(true, "--check-export", path);
            return (exit, output);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    /// <summary>
    /// The first families with two or more rules, each with one rule, or the type, replaced by a
    /// term of the same family that is not it.
    /// </summary>
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void A_record_that_states_another_rule_or_type_is_rejected(int family)
    {
        string text = LeanCorePrelude.Text();
        string[] lines = text.Split('\n');
        int[] records = [.. Enumerable.Range(0, lines.Length).Where(i => lines[i].Contains("\"inductive\":", StringComparison.Ordinal)
            && Regex.Count(lines[i], "\"rhs\":") == 2 && Regex.Count(lines[i], "\"rules\":") == 1)];
        Assert.True(records.Length > family);
        string record = lines[records[family]];
        MatchCollection rhs = Regex.Matches(record, "\"rhs\":(\\d+)");
        string first = rhs[0].Groups[1].Value, second = rhs[1].Groups[1].Value;
        Match type = Regex.Match(record, "\"rules\":\\[.*?\\],\"type\":(\\d+)");
        Assert.True(type.Success);

        void Refused(string changed)
        {
            Assert.NotEqual(record, changed);
            string[] edited = [.. lines];
            edited[records[family]] = changed;
            (int exit, string output) = Run(string.Join('\n', edited));
            Assert.Equal(CheckExport.ExitRejected, exit);
            Assert.Contains("RecursorMismatch", output, StringComparison.Ordinal);
        }

        string Rule(int i, string to) => record[..rhs[i].Groups[1].Index] + to + record[(rhs[i].Groups[1].Index + rhs[i].Groups[1].Length)..];
        Refused(Rule(0, second));
        Refused(Rule(1, first));
        Refused(Rule(1, type.Groups[1].Value));
        Refused(record[..type.Groups[1].Index] + first + record[(type.Groups[1].Index + type.Groups[1].Length)..]);
    }

    // ---- a term made beside another ----

    private static List<ExprId> Pool(ExprArena a, NameTable names, Random random, int count)
    {
        var pool = new List<ExprId>
        {
            a.Const(names.FromParts("c"), []), a.Const(names.FromParts("d"), []), a.Sort(LevelArena.Zero), a.FVar(3),
        };
        for (uint i = 0; i < 9; i++) pool.Add(a.BVar(i));
        for (int i = 0; i < count; i++)
        {
            ExprId Pick() => pool[random.Next(Math.Max(0, pool.Count - 40), pool.Count)];
            ExprId x = random.Next(3) == 0 ? pool[random.Next(pool.Count)] : Pick(), y = Pick(), z = Pick();
            var info = (BinderInfo)random.Next(4);
            pool.Add(random.Next(7) switch
            {
                0 => a.Lam(names.FromParts("x"), x, y, info),
                1 => a.Forall(names.FromParts("y"), x, y, info),
                2 => a.Let(names.FromParts("z"), x, y, z),
                3 => a.Proj(names.FromParts("S"), (uint)random.Next(2), x),
                _ => a.App(x, y),
            });
        }
        return pool;
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_term_made_beside_any_other_is_the_term_asked_for(int seed)
    {
        // Every term here is interned, so one term has one id and the ids must agree.
        var random = new Random(seed);
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        List<ExprId> pool = Pool(a, names, random, 1_200);
        NameId n = names.FromParts("n");
        foreach (ExprId like in pool)
        {
            ExprId x = pool[random.Next(pool.Count)], y = pool[random.Next(pool.Count)];
            Assert.Equal(a.App(x, y), a.AppLike(like, x, y));
            Assert.Equal(a.BVar(like.Value % 9), a.BVarLike(like, like.Value % 9));
            foreach (ExprKind kind in new[] { ExprKind.Lam, ExprKind.ForallE })
                foreach (BinderInfo info in Enum.GetValues<BinderInfo>())
                {
                    ExprId Plain(ExprId d, ExprId b) => kind == ExprKind.Lam ? a.Lam(n, d, b, info) : a.Forall(n, d, b, info);
                    Assert.Equal(Plain(x, y), a.BinderLike(like, kind, n, x, y, info));
                    // Its own children, with every kind and annotation in turn.
                    if (a.Kind(like) is ExprKind.Lam or ExprKind.ForallE)
                        Assert.Equal(Plain(a.BindingDomain(like), a.BindingBody(like)),
                            a.BinderLike(like, kind, n, a.BindingDomain(like), a.BindingBody(like), info));
                }
            int count = random.Next(4);
            uint last = (uint)random.Next(3);
            ExprId spine = x, off = x;
            for (int k = count - 1; k >= 0; k--)
            {
                spine = a.App(spine, a.BVar(last + (uint)k));
                off = a.App(off, a.BVar(last + (uint)k + 1));
            }
            Assert.Equal(spine, a.AppVarsLike(like, x, count, last));
            Assert.Equal(spine, a.AppVarsLike(spine, x, count, last));
            Assert.Equal(spine, a.AppVarsLike(off, x, count, last));
            Assert.Equal(a.App(spine, a.BVar(0)), a.AppVarsLike(spine, spine, 1, 0));
        }
    }

    [Fact]
    public void A_copy_that_was_not_interned_is_taken_only_when_it_is_the_same_term()
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        NameId f = names.FromParts("f"), n = names.FromParts("n");
        a.BeginBulkLoad();
        ExprId c = a.Const(f, []), v0 = a.BVar(0), v1 = a.BVar(1), again = a.BVar(1);
        ExprId app = a.App(c, v1), other = a.App(c, again), pi = a.Forall(n, c, app, BinderInfo.Implicit);
        a.EndBulkLoad();
        int before = a.Count;
        Assert.Equal(app, a.AppLike(app, c, v1));
        Assert.Equal(other, a.AppLike(other, c, again));
        Assert.Equal(again, a.BVarLike(again, 1));
        Assert.Equal(pi, a.BinderLike(pi, ExprKind.ForallE, n, c, app, BinderInfo.Implicit));
        Assert.Equal(app, a.AppVarsLike(app, c, 1, 1));
        Assert.Equal(before, a.Count);

        ExprId annotated = a.BinderLike(pi, ExprKind.ForallE, n, c, app, BinderInfo.Default);
        ExprId lam = a.BinderLike(pi, ExprKind.Lam, n, c, app, BinderInfo.Implicit);
        ExprId moved = a.AppVarsLike(app, c, 1, 0);
        ExprId longer = a.AppVarsLike(app, c, 2, 1);
        Assert.Equal(BinderInfo.Default, a.Binder(annotated));
        Assert.Equal(ExprKind.Lam, a.Kind(lam));
        Assert.Equal(0u, a.BVarIndex(a.AppArg(moved)));
        Assert.Equal(2u, a.BVarIndex(a.AppArg(a.AppFn(longer))));
        Assert.Equal(1u, a.BVarIndex(a.AppArg(longer)));
        Assert.Equal(v0.Value, a.BVarLike(v0, 0).Value);
        Assert.NotEqual(v0, a.BVarLike(v0, 1));
    }

    [Theory]
    [InlineData(3)]
    [InlineData(4)]
    public void A_double_lift_beside_any_terms_is_the_two_lifts(int seed)
    {
        var random = new Random(seed);
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true };
        List<ExprId> pool = Pool(a, names, random, 1_500);
        foreach (ExprId e in pool)
        {
            int cutoff = random.Next(5), first = 1 + random.Next(4), second = 1 + random.Next(8);
            ExprId one = Subst.LiftAt(a, e, cutoff, first), two = Subst.LiftAt(a, e, cutoff, second);
            ExprId stray = pool[random.Next(pool.Count)];
            // The right answers, each other's, one lifted too far, and anything at all.
            foreach ((ExprId l1, ExprId l2) in new[] { (one, two), (two, one), (Subst.LiftAt(a, one, cutoff, 1), e), (stray, one) })
            {
                ulong known = 0;
                Assert.Equal((one, two), tc.LiftTwice(e, cutoff, first, second, ref known, l1, l2));
            }
        }
    }

    // ---- where a constant is first mentioned ----

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void No_term_below_the_first_mention_of_a_name_is_that_constant(bool spaced)
    {
        // The reader has a quick way for lines written as the exporter writes them. Spaces send
        // every line the general way.
        string text = LeanCorePrelude.Text();
        if (spaced) text = text.Replace("\":", "\": ", StringComparison.Ordinal);
        using var stream = new MemoryStream(Encoding.UTF8.GetBytes(text));
        ExportFile file = new ExportReader(AsTheDriver).Read(stream);
        ExprArena a = file.Exprs;
        var first = new Dictionary<int, uint>();
        int highest = 0;
        for (uint id = 0; id < (uint)a.Count; id++)
            if (a.Kind(Nth(id)) == ExprKind.Const)
            {
                int name = a.ConstName(Nth(id)).Value;
                first.TryAdd(name, Nth(id).Value);
                highest = Math.Max(highest, name);
            }
        Assert.True(first.Count > 50);
        for (int name = 0; name <= highest + 5_000; name++)
            Assert.Equal(first.GetValueOrDefault(name, (uint)a.End), a.MentionFloor(new NameId(name)));
    }

    [Fact]
    public void A_name_is_not_said_to_be_absent_from_terms_that_were_not_loaded()
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        NameId f = names.FromParts("f"), g = names.FromParts("g");
        Assert.Equal(0u, a.MentionFloor(f));
        a.BeginBulkLoad();
        a.BVar(0);
        a.Const(g, []);
        Assert.Equal(0u, a.MentionFloor(f));
        a.EndBulkLoad();
        Assert.Equal(Nth(1).Value, a.MentionFloor(g));
        Assert.Equal((uint)a.End, a.MentionFloor(f));
        ExprId later = a.Const(f, []);
        Assert.True(a.MentionFloor(f) <= later.Value);
        Assert.Equal(Nth(1).Value, a.MentionFloor(g));
    }

    [Fact]
    public void Taking_back_a_loaded_term_ends_every_claim()
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        NameId f = names.FromParts("f"), g = names.FromParts("g");
        a.BeginBulkLoad();
        a.BVar(0);
        a.Const(g, []);
        a.EndBulkLoad();
        ExprArena.ArenaMark loaded = a.Mark();
        a.App(Nth(1), Nth(0));
        a.RollbackTo(loaded);
        Assert.Equal(Nth(1).Value, a.MentionFloor(g));
        Assert.Equal(Nth(2).Value, a.MentionFloor(f));

        // Now the constant itself goes, and another takes its place. The arena hands out no mark
        // from inside a load, so this one is made by hand.
        a.RollbackTo(loaded with { Nodes = 1 });
        Assert.Equal(0u, a.MentionFloor(f));
        a.Const(f, []);
        Assert.Equal(0u, a.MentionFloor(f));
        Assert.Equal(0u, a.MentionFloor(g));
    }

    private sealed class CountingBudget : IResourceBudget
    {
        public void Check(string phase, long progress) { }
    }

    [Fact]
    public void Under_a_memory_budget_no_table_is_kept_and_nothing_is_claimed()
    {
        var names = new NameTable();
        NameId f = names.FromParts("f"), g = names.FromParts("g");
        long Side(bool budgeted, out uint first, out uint absent)
        {
            var a = new ExprArena(new LevelArena(), resourceBudget: budgeted ? new CountingBudget() : null);
            a.BeginBulkLoad();
            a.BVar(0);
            a.Const(g, []);
            a.EndBulkLoad();
            (first, absent) = (a.MentionFloor(g), a.MentionFloor(f));
            return a.RetainedBytes.LevelSideTableBytes;
        }
        long plain = Side(false, out uint first, out uint absent);
        Assert.Equal((Nth(1).Value, Nth(2).Value), (first, absent));
        // The table is part of what the arena says it holds.
        Assert.True(plain > Side(true, out first, out absent));
        Assert.Equal((0u, 0u), (first, absent));
    }

    // ---- one answer for a declaration, however its terms were made ----

    private sealed class Made(bool loaded, bool valueKernel)
    {
        public readonly NameTable Names = new();
        public readonly ExprArena A = new(new LevelArena());
        public NameId N(string s) => Names.FromParts(s.Split('.'));

        public string Answer(Func<Made, InductiveDecl[]> make)
        {
            if (loaded) A.BeginBulkLoad();
            InductiveDecl[] decls = make(this);
            if (loaded) A.EndBulkLoad();
            var tc = new TypeChecker(new Env(), A) { UseValueChecker = valueKernel, MotiveUniverse = N("motive") };
            string answer = "";
            foreach (InductiveDecl decl in decls)
                try
                {
                    tc.AddInductive(decl, N(Names.Format(decl.Name) + ".rec"));
                    answer += "taken;";
                }
                catch (Exception e) when (e is TypeCheckException or InductiveException)
                {
                    answer += e.Message.Replace(';', ',') + ";";
                }
            return answer;
        }
    }

    private static InductiveDecl[] Family(Made m, string shape)
    {
        ExprArena a = m.A;
        LevelArena lv = a.Levels;
        NameId u = m.N("u"), v = m.N("v"), x = m.N("x");
        LevelId pu = lv.Param(u), pv = lv.Param(v);
        ExprId type1 = a.Sort(lv.Succ(LevelArena.Zero)), typeU = a.Sort(lv.Succ(pu));
        ExprId Pi(ExprId d, ExprId b) => a.Forall(x, d, b, BinderInfo.Default);
        InductiveDecl Nat() => new(m.N("N"), [], type1, 0, 0,
            [new(m.N("N.zero"), a.Const(m.N("N"), [])), new(m.N("N.succ"), Pi(a.Const(m.N("N"), []), a.Const(m.N("N"), [])))]);
        // `Box.{u} (A : Type u) : Type u`, and a second family T with the constructors given.
        InductiveDecl Box()
        {
            ExprId box = a.Const(m.N("Box"), [pu]);
            return new(m.N("Box"), [u], Pi(typeU, typeU), 1, 0,
                [new(m.N("Box.mk"), Pi(typeU, Pi(a.BVar(0), a.App(box, a.BVar(1)))))]);
        }
        ExprId t = a.Const(m.N("T"), []), tu = a.Const(m.N("T"), [pu]);
        InductiveDecl T(params ExprId[] ctors)
            => new(m.N("T"), [], type1, 0, 0, [.. ctors.Select((c, i) => new ConstructorDecl(m.N("T.c" + i), c))]);
        InductiveDecl Param(params ExprId[] ctors)
            => new(m.N("T"), [u], Pi(typeU, typeU), 1, 0, [.. ctors.Select((c, i) => new ConstructorDecl(m.N("T.c" + i), c))]);
        ExprId Of(ExprId head, uint i) => a.App(head, a.BVar(i));
        return shape switch
        {
            "recursive" => [Nat(), T(t, Pi(t, Pi(a.Const(m.N("N"), []), Pi(t, t))))],
            "function field" => [Nat(), T(t, Pi(Pi(a.Const(m.N("N"), []), t), t))],
            "negative" => [T(t, Pi(Pi(t, t), t))],
            "negative deeper" => [Nat(), T(Pi(Pi(a.Const(m.N("N"), []), Pi(Pi(t, a.Const(m.N("N"), [])), t)), t))],
            "nested" => [Box(), T(t, Pi(a.App(a.Const(m.N("Box"), [LevelArena.Zero]), t), t))],
            "in a let" => [Nat(), T(Pi(a.Let(x, type1, a.Const(m.N("N"), []), t), t))],
            "uniform" => [Param(Pi(typeU, Of(tu, 0)), Pi(typeU, Pi(Of(tu, 0), Of(tu, 1))))],
            "not uniform" => [Param(Pi(typeU, Pi(a.App(tu, Pi(a.BVar(0), a.BVar(1))), Of(tu, 1))))],
            "other universe" => [Param(Pi(typeU, Pi(Of(a.Const(m.N("T"), [LevelArena.Zero]), 0), Of(tu, 1))))],
            "wrong result" => [Nat(), T(a.Const(m.N("N"), []))],
            "undeclared in the type" => [new(m.N("T"), [u], Pi(a.Sort(pv), typeU), 0, 1, [])],
            "undeclared in a field" => [Param(Pi(typeU, Pi(a.Sort(pv), Of(tu, 1))))],
            "undeclared under max" => [Param(Pi(typeU, Pi(a.Sort(lv.Max(pu, lv.Succ(lv.IMax(pv, pu)))), Of(tu, 1))))],
            "undeclared in a constant" => [Box(), Param(Pi(typeU, Pi(Pi(a.App(a.Const(m.N("Box"), [pv]), a.Sort(pv)), a.BVar(1)), Of(tu, 1))))],
            "undeclared in an unused let" => [Param(Pi(typeU, Pi(a.Let(x, a.Sort(lv.Succ(pv)), a.Sort(pv), a.BVar(1)), Of(tu, 1))))],
            "undeclared after an ill typed field" => [Param(Pi(typeU, Pi(a.App(a.BVar(0), a.BVar(0)), Of(tu, 1))), Pi(typeU, Pi(a.Sort(pv), Of(tu, 1))))],
            "undeclared after an ill typed type" => [new(m.N("T"), [u], a.App(typeU, typeU), 0, 0, [new(m.N("T.c0"), a.Sort(pv))])],
            "undeclared and a name twice" => [Nat(), new(m.N("N"), [u], typeU, 0, 0, [new(m.N("N.zero"), a.Sort(pv))])],
            "undeclared and a wrong count" => [new(m.N("T"), [u], typeU, 3, 0, [new(m.N("T.c0"), a.Sort(pv))])],
            "a free variable" => [new(m.N("T"), [u], typeU, 0, 0, [new(m.N("T.c0"), Pi(a.FVar(7), a.Sort(pv)))])],
            "taken after a refusal" => [T(t, Pi(Pi(t, t), t)), Nat(), T(t, Pi(t, t))],
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };
    }

    [Theory]
    [InlineData("recursive", "taken;taken;")]
    [InlineData("function field", "taken;taken;")]
    [InlineData("negative", null)]
    [InlineData("negative deeper", null)]
    [InlineData("nested", "")]
    [InlineData("in a let", "")]
    [InlineData("uniform", "taken;")]
    [InlineData("not uniform", null)]
    [InlineData("other universe", null)]
    [InlineData("wrong result", null)]
    [InlineData("undeclared in the type", "universe")]
    [InlineData("undeclared in a field", "universe")]
    [InlineData("undeclared under max", "universe")]
    [InlineData("undeclared in a constant", "universe")]
    [InlineData("undeclared in an unused let", "universe")]
    [InlineData("undeclared after an ill typed field", "universe")]
    [InlineData("undeclared after an ill typed type", "universe")]
    [InlineData("undeclared and a name twice", "universe")]
    [InlineData("undeclared and a wrong count", "universe")]
    [InlineData("a free variable", null)]
    [InlineData("taken after a refusal", "")]
    public void A_family_has_one_answer_however_its_terms_were_made(string shape, string? expected)
    {
        // Terms made one by one carry no claim about where a name is mentioned, and without the
        // value kernel the universes are walked first. Both are the plain way of asking.
        string plain = new Made(false, false).Answer(m => Family(m, shape));
        string last = plain.Split(';')[^2];
        if (expected == "universe") Assert.Contains("undeclared universe parameter", last, StringComparison.Ordinal);
        else if (expected is null) Assert.NotEqual("taken", last);
        else if (expected.Length > 0) Assert.Equal(expected, plain);
        foreach ((bool loaded, bool valueKernel) in new[] { (true, false), (false, true), (true, true) })
            Assert.Equal(plain, new Made(loaded, valueKernel).Answer(m => Family(m, shape)));
    }
}
