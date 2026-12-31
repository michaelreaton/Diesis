// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Text;
using System.Threading;
using Diesis.Cli;
using Diesis.Second;
using Diesis.Tests.Rulebook;
using Xunit;
using Second = Diesis.Second;

namespace Diesis.Tests;

/// <summary>
/// The second kernel by itself. Its rules follow the version that a file names, so these tests are the
/// same in every build. The answers they are held against are Lean's own.
/// </summary>
public sealed class SecondKernelTests
{
    private static string Unpacked(string folder, string name)
    {
        FileStream file = File.OpenRead(Path.Combine(AppContext.BaseDirectory, "fixtures", folder, name));
        using Stream packed = name.EndsWith(".br", StringComparison.Ordinal)
            ? new BrotliStream(file, CompressionMode.Decompress)
            : new GZipStream(file, CompressionMode.Decompress);
        return new StreamReader(packed).ReadToEnd();
    }

    private static SecondAnswer Check(string export, bool termsToo = true)
        => SecondKernel.Check(new MemoryStream(Encoding.UTF8.GetBytes(export)), termsToo);

    /// <summary>Lean stops at a variable that is bound too far outside, even in a term that nothing uses.</summary>
    [Theory]
    [InlineData("1048574", SecondVerdict.Accepted)]
    [InlineData("1048575", SecondVerdict.Rejected)]
    [InlineData("4294967295", SecondVerdict.Rejected)]
    public void It_refuses_a_variable_number_as_Lean_does(string index, SecondVerdict expected)
    {
        string text = File.ReadAllText(ExportText.FixturePath("gate-a.ndjson"));
        int end = text.LastIndexOf("{\"thm\"", StringComparison.Ordinal);
        int terms = text.Split('\n').Count(l => l.Contains("\"ie\":", StringComparison.Ordinal));
        Assert.Equal(expected, Check(text[..end] + $"{{\"bvar\":{index},\"ie\":{terms}}}\n" + text[end..]).Verdict);
    }

    [Fact]
    public void It_uses_nothing_of_the_first_kernel()
        => Assert.DoesNotContain(typeof(SecondKernel).Assembly.GetReferencedAssemblies(), a => a.Name!.StartsWith("Diesis", StringComparison.Ordinal));

    [Theory]
    [InlineData("gate-a.ndjson")]
    [InlineData("gate-b.ndjson")]
    public void It_accepts_what_Lean_exports(string fixture)
    {
        string export = File.ReadAllText(ExportText.FixturePath(fixture));
        SecondAnswer answer = Check(export);
        Assert.Equal((SecondVerdict.Accepted, null, ""), (answer.Verdict, answer.Declaration, answer.Reason));
        Assert.Contains($"\"version\":\"{answer.Rules}.", export, StringComparison.Ordinal);
        Assert.Empty(answer.Unfolded);
        Assert.Equal((0, 0), (answer.Taken, answer.Skipped));
    }

    [Fact]
    public void It_names_the_declaration_that_is_wrong()
    {
        ExportModel model = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));
        model.Break("t_propext");
        SecondAnswer answer = Check(model.Write());
        Assert.Equal((SecondVerdict.Rejected, "t_propext"), (answer.Verdict, answer.Declaration));

        // Without the terms of definitions and theorems nobody sees this, and the answer says how many were taken.
        SecondAnswer part = Check(model.Write(), termsToo: false);
        Assert.Equal(SecondVerdict.Accepted, part.Verdict);
        Assert.InRange(part.Taken, 1, part.Declarations - 1);
    }

    /// <summary>
    /// One file that breaks a rule and one that just keeps it, for every rule of Lean about what a file states
    /// (tests/fixtures/second/README.md). Those called <c>found</c> were accepted by Diesis 1.7.2.
    /// </summary>
    [Theory]
    [InlineData("4.36.0")]
    [InlineData("4.37.1")]
    [InlineData("4.38.0-rc1")]
    public void It_judges_every_file_about_a_rule_as_Lean_does(string version)
    {
        var wrong = new List<string>();
        int files = 0;
        foreach (string entry in Unpacked("second", "rules.br")["== ".Length..].Split("\n== "))
        {
            int end = entry.IndexOf('\n', StringComparison.Ordinal);
            string[] title = entry[..end].Split('/');
            if (title[1] != version) continue;
            files++;
            SecondAnswer answer = Check(entry[(end + 1)..]);
            if (answer.Verdict != (title[0] == "accepted" ? SecondVerdict.Accepted : SecondVerdict.Rejected))
                wrong.Add($"{title[2]}: Lean {title[0]}, here {answer.Verdict} {answer.Declaration} {answer.Reason}");
        }
        Assert.Empty(wrong);
        Assert.InRange(files, 670, int.MaxValue);
    }

    private static SecondAnswer Check(string version, Action<Book> build)
    {
        var book = new Book(version);
        build(book);
        return Check(book.Text);
    }

    /// <summary>The rule book has Lean's answer to every file in it. A new row there is a new row here.</summary>
    [Fact]
    public void It_answers_the_rule_book_as_Lean_does()
    {
        var wrong = new List<string>();
        int files = 0;
        foreach (Row row in new[] { InductiveRows.All(), QuotientRows.All(), WrittenRows.All(), KernelRows.All(), BuiltinRows.All(), BuiltinRows.Limits(), BuiltinRows.Texts() }.SelectMany(r => r))
        {
            // Two minutes for the largest product. Everything else takes seconds.
            if (row.Id == "limit-mul-size") continue;
            if (!row.Versions.Contains(LeanProfile.Version)) continue;
            Ask(row.Breaks, row.LeanAcceptsIn(LeanProfile.Version));
            Ask(row.Satisfies, true);

            void Ask(Action<Book>? build, bool accepts)
            {
                if (build is null) return;
                files++;
                SecondAnswer answer = Check(LeanProfile.Version, build);
                if (answer.Verdict != (accepts ? SecondVerdict.Accepted : SecondVerdict.Rejected))
                    wrong.Add($"{row.Id}: Lean {(accepts ? "accepts" : "refuses")}, here {answer.Verdict} {answer.Declaration} {answer.Reason}");
            }
        }
        Assert.Empty(wrong);
        Assert.InRange(files, 600, int.MaxValue);
    }

    /// <summary>The same texts as for the first reader. Whatever this one refuses it says with the line.</summary>
    [Fact]
    public void It_takes_the_texts_that_Lean_takes()
    {
        var wrong = new List<string>();
        foreach ((string what, string text, bool old, bool renovated) in ReaderTextAsLeanTests.Texts)
        {
            SecondAnswer answer = Check(ReaderTextAsLeanTests.Own + "\n" + text);
            bool taken = !(answer.Verdict == SecondVerdict.Rejected && answer.Reason.StartsWith("line ", StringComparison.Ordinal));
            if (taken != (LeanProfile.Renovated ? renovated : old) || answer.Verdict == SecondVerdict.CannotFinish)
                wrong.Add($"{what}: {answer.Verdict} {answer.Declaration} {answer.Reason}");
        }
        Assert.Empty(wrong);
    }

    /// <summary>A file that only Diesis refuses is no contradiction, if the second kernel says which rule it breaks.</summary>
    [Theory]
    [InlineData("say-type-order")]
    [InlineData("say-type-two-families")]
    public void It_accepts_what_only_Diesis_refuses_and_says_which_rule_it_breaks(string id)
    {
        Row row = InductiveRows.All().Single(r => r.Id == id);
        SecondAnswer broken = Check(LeanProfile.Version, row.Breaks!), kept = Check(LeanProfile.Version, row.Satisfies!);
        Assert.Equal((SecondVerdict.Accepted, SecondVerdict.Accepted), (broken.Verdict, kept.Verdict));
        Assert.Contains("does not hold the types of one family in the order", broken.Stricter, StringComparison.Ordinal);
        Assert.Null(kept.Stricter);
    }

    /// <summary>
    /// Lean adds each constant after those it uses, wherever they stand in the file, and begins with what strings need. Diesis
    /// wants a file in the order of use, and the second kernel has to say so whenever it is not. Else a file that the first
    /// one refuses for this looks like a disagreement.
    /// </summary>
    [Theory]
    [InlineData("4.36.0", "String.ofList")]
    [InlineData("4.37.1", "String.ofList")]
    [InlineData("4.38.0-rc1", "String")]
    public void It_names_what_is_used_before_its_declaration_in_every_order(string version, string beginsWith)
    {
        T p = T.C("P"), q = T.C("Q");
        var book = new Book(version);
        book.Axiom("P", T.Prop);
        book.Axiom("Q", T.Prop);
        book.Axiom("f", T.Arrow(p, q));
        book.Axiom("g", T.Arrow(p, q));
        book.Axiom(beginsWith, T.Arrow(T.Arrow(p, q), p));
        book.Axiom("h", T.Arrow(q, q));
        InEveryOrder(book.Text, [(2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1), (5, 1)], (order, text, breaks) =>
        {
            SecondAnswer answer = Check(text);
            Assert.True(answer.Verdict == SecondVerdict.Accepted, $"{order}: {answer.Declaration} {answer.Reason}");
            Assert.True(breaks == (answer.Stricter ?? "").EndsWith("which is declared after it", StringComparison.Ordinal), $"{order}: {answer.Stricter}");
        });
    }

    /// <summary>The same for the quotient constants, which Lean adds all four at once. Here the first kernel is asked, too.</summary>
    [Fact]
    public void Both_kernels_want_the_quotient_constants_in_the_same_orders()
    {
        var book = new Book(LeanProfile.Version);
        QuotientRows.Good(book);
        string path = Path.GetTempFileName();
        InEveryOrder(book.Text, [(2, 1), (3, 1), (3, 0), (4, 1), (4, 2)], (order, text, breaks) =>
        {
            File.WriteAllText(path, text);
            (int exit, string output, _) = Cli.Run("--check-export", path, "--second", "all");
            Assert.True(exit == (breaks ? CheckExport.ExitRejected : CheckExport.ExitAccepted), $"{order}: {output}");
            Assert.True(breaks == output.Contains("which is declared after it", StringComparison.Ordinal), $"{order}: {output}");
        });
        File.Delete(path);
    }

    // Asks about the declarations of a file in every order. A use names two of them by their places in the file as it is.
    private static void InEveryOrder(string export, (int User, int Used)[] uses, Action<string, string, bool> ask)
    {
        ExportModel model = ExportModel.Parse(export);
        ExportModel.Node[] all = [.. model.Declarations];
        int asked = 0, broken = 0;
        void Next(int[] order)
        {
            if (order.Length < all.Length)
            {
                for (int i = 0; i < all.Length; i++)
                    if (!order.Contains(i)) Next([.. order, i]);
                return;
            }
            model.Declarations.Clear();
            model.Declarations.AddRange(order.Select(i => all[i]));
            bool breaks = uses.Any(u => Array.IndexOf(order, u.User) < Array.IndexOf(order, u.Used));
            asked++;
            if (breaks) broken++;
            ask(string.Join(' ', model.Declarations.Select(model.NameOf)), model.Write(), breaks);
        }
        Next([]);
        Assert.True(broken > 0 && broken < asked, $"{broken} of {asked}");
    }

    /// <summary>
    /// Lean trusts that a string literal is one, whatever the file's <c>String</c> asks for. Here the file has to have the value.
    /// </summary>
    [Fact]
    public void A_string_is_accepted_only_where_the_file_has_its_value()
    {
        const string version = "4.38.0-rc1";
        T text = T.C("String"), literal = T.Str("a"), written = BuiltinRows.WrittenText;
        // String.ofList that gives the string of code 98 for everything.
        T other = T.Lam(T.Local("l", T.C("List", Rulebook.Lv.Zero)[T.C("Char")]), T.Str("b"));

        Assert.Equal(SecondVerdict.Accepted, Check(version, BuiltinRows.LiteralFile(text, written, literal)).Verdict);

        SecondAnswer unknown = Check(version, BuiltinRows.LiteralFile(text, literal, literal, ofList: other));
        Assert.Equal(SecondVerdict.CannotFinish, unknown.Verdict);
        Assert.Contains("does not show that its bytes are what its 'String' asks for", unknown.Reason, StringComparison.Ordinal);

        // What Lean refuses all the same stays refused.
        SecondAnswer wrong = Check(version, BuiltinRows.LiteralFile(text, literal, T.Str("ab"), ofList: other));
        Assert.Equal((SecondVerdict.Rejected, "x"), (wrong.Verdict, wrong.Declaration));

        // Lean accepts this one. The first kernel does not, which is a rule of its own.
        SecondAnswer late = Check(version, BuiltinRows.LiteralFile(text, written, literal, bytesLast: true));
        Assert.Equal(SecondVerdict.Accepted, late.Verdict);
        Assert.Contains("'UInt8.ofNat'", late.Stricter, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("calls", "4.36.0")]
    [InlineData("calls", "4.37.1")]
    [InlineData("calls", "4.38.0-rc1")]
    [InlineData("domains", "4.36.0")]
    [InlineData("domains", "4.37.1")]
    [InlineData("domains", "4.38.0-rc1")]
    public void It_judges_every_declaration_as_Lean_does(string file, string version)
    {
        OnADeepStack(() =>
        {
            (string name, _) = Edges(file, version, out _, out _, out _, out List<string> refused);
            string[] stated = File.ReadAllLines(name + ".txt");
            Assert.StartsWith("refused ", stated[1], StringComparison.Ordinal);
            Assert.Equal(stated[1].Split(' ').Skip(1).Select(n => "ask." + n), refused);
        });
    }

    /// <summary>Every pair of the terms, of one type or of two, in both orders.</summary>
    [Theory]
    [InlineData("4.36.0")]
    [InlineData("4.37.1")]
    [InlineData("4.38.0-rc1")]
    public void It_finds_equal_what_Lean_finds_equal(string version)
    {
        OnADeepStack(() =>
        {
            (_, string answers) = Edges("pairs", version, out Second.Run run, out Dictionary<Second.Name, Second.Constant> constants,
                out Second.Environment environment, out List<string> refused);
            Assert.Empty(refused);
            string[] rows = File.ReadAllLines(answers);
            Second.Names names = run.Terms.Names;
            Second.Expr[] terms = [.. rows.Select((_, i) => ((Second.Definition)constants[names.Num(names.Of("t"), i)]).Value)];
            var checker = new Second.Checker(run, environment);
            var wrong = new List<string>();
            for (int i = 0; i < terms.Length; i++)
            {
                HashSet<int> equal = [.. rows[i].Split(' ', StringSplitOptions.RemoveEmptyEntries).Skip(1)
                    .Select(s => int.Parse(s, CultureInfo.InvariantCulture))];
                for (int j = 0; j < terms.Length; j++)
                    if (IsEqual(checker, terms[i], terms[j]) != equal.Contains(j)) wrong.Add($"{i} {j}");
            }
            Assert.Empty(wrong);
        });
    }

    // Two terms of different types may lead to a term that has no type. Lean counts that as not equal.
    private static bool IsEqual(Second.Checker checker, Second.Expr a, Second.Expr b)
    {
        try { return checker.Equal(a, b); }
        catch (RefusedException) { return false; }
    }

    /// <summary>A limit on the time is worth nothing where nobody looks at it.</summary>
    [Fact]
    public void It_can_be_stopped_while_it_rewrites_a_large_term()
    {
        int looked = 0;
        var terms = new Second.Terms(new Second.Names(), new Second.Levels(complete: true, () => { }), () => looked++);
        terms.Keeping = false;
        Second.Expr type = terms.Sort(terms.Levels.One), x = terms.FVar(type), term = x;
        for (int i = 0; i < 1000; i++) term = terms.Pi(i == 999 ? type : terms.App(x, terms.BVar(0)), term);
        looked = 0;
        Second.Expr closed = terms.Abstract(term, [x], 1);
        Assert.InRange(looked, 1000, int.MaxValue);
        looked = 0;
        Assert.Same(term, terms.Instantiate(closed, x));
        Assert.InRange(looked, 1000, int.MaxValue);
    }

    /// <summary>
    /// One definition with many binders, each type depending on the binder before it. A copy of all variables for each
    /// binder made 65,534 of them endless. Twice as many may not need four times the memory.
    /// </summary>
    [Fact]
    public void The_work_grows_with_the_binders_and_not_with_their_square()
    {
        long few = Allocated(4000), many = Allocated(8000);
        Assert.InRange(many, few, 3 * few);

        static long Allocated(int binders)
        {
            long bytes = 0;
            OnADeepStack(() =>
            {
                var run = new Second.Run(38, () => { });
                Second.Terms t = run.Terms;
                Second.Expr sort = t.Sort(t.Levels.One), term = t.BVar(0);
                for (int i = 0; i < binders; i++) term = t.Lambda(i % 2 == 0 ? t.BVar(0) : sort, term);
                term = t.Lambda(sort, term);
                var checker = new Second.Checker(run, new Second.Environment());
                long before = GC.GetAllocatedBytesForCurrentThread();
                Assert.Equal(Second.ExprKind.Pi, checker.Check(term).Kind);
                bytes = GC.GetAllocatedBytesForCurrentThread() - before;
            });
            return bytes;
        }
    }

    /// <summary>
    /// Lean takes <c>x + n</c> and <c>x * n</c> apart in n steps to see that they are no numerals. Nothing here may be
    /// nested n deep for that, or the collector walks through n open calls each time: a proof with 197,913 took four
    /// times the instructions of Lean. The stack is enough for the rest of each proof, and not for one call in another for each number.
    /// </summary>
    [Theory]
    [InlineData("4.36.0")]
    [InlineData("4.37.1")]
    [InlineData("4.38.0-rc1")]
    public void A_sum_with_a_variable_is_taken_apart_without_nested_calls(string version)
    {
        long steps = 0;
        Dictionary<Second.Name, Second.Constant> constants = Walk(version, () => AtMost(ref steps, 10_000), out Second.Run run);
        OnAStack(SmallStack, () =>
        {
            var replay = new Second.Replay(run, constants);
            foreach (Second.Name name in constants.Keys.Where(n => !Asked.Contains(n.ToString()))) replay.One(name);
            long[] needed = Array.ConvertAll(Asked, name =>
            {
                steps = 0;
                replay.One(run.Terms.Names.Of(name));
                return steps;
            });
            Assert.All(Asked, name => Assert.NotNull(replay.Env.Find(run.Terms.Names.Of(name))));

            // Twenty times the number takes at most twenty times the steps, and at least one for each.
            Assert.InRange(needed[1], 2000 / PauseEvery, 20 * (needed[0] + 1));
            Assert.InRange(needed[3], 2000 / PauseEvery, 20 * (needed[2] + 1));
        });
    }

    // The runtime wants 128 KB of it to stay free, so 128 KB are for the calls.
    private const int SmallStack = 256 * 1024, PauseEvery = 1024;
    private static readonly string[] Asked = ["sum100", "sum2000", "product100", "product2000"];

    // A fault that makes it go round without end fails here, and does not hang the tests.
    private static void AtMost(ref long steps, long limit)
    {
        if (++steps > limit) throw new InvalidOperationException("more steps than this can need");
    }

    /// <summary>An operand that waits for its own operands gives the number that Lean's nested calls give.</summary>
    [Theory]
    [InlineData("4.36.0")]
    [InlineData("4.37.1")]
    [InlineData("4.38.0-rc1")]
    public void Nested_arithmetic_is_computed_from_the_inside(string version)
    {
        long steps = 0;
        Dictionary<Second.Name, Second.Constant> constants = Walk(version, () => AtMost(ref steps, 10_000), out Second.Run run);
        var environment = new Second.Environment();
        foreach (Second.Constant c in constants.Values) environment.Add(c);
        Second.Terms t = run.Terms;
        Second.Expr x = t.FVar(t.Const("Nat")), closed = t.Nat(1), open = x;
        System.Numerics.BigInteger expected = 1;
        for (int i = 0; i < 3000; i++)
        {
            (closed, open, expected) = (i % 3) switch
            {
                0 => (Of("Nat.mul", t.MData(closed), t.Nat(3)), Of("Nat.add", t.MData(open), t.Nat(2)), expected * 3),
                1 => (Of("Nat.add", closed, t.Nat(7)), Of("Nat.add", open, t.Nat(0)), expected + 7),
                _ => (Of("Nat.succ", closed), Of("Nat.succ", open), expected + 1),
            };
        }

        OnAStack(SmallStack, () =>
        {
            var checker = new Second.Checker(run, environment);
            Assert.Same(t.Nat(expected), checker.Whnf(closed));
            Assert.Same(t.Nat(expected), checker.Whnf(closed));
            Assert.Same(t.Nat(expected + 1), checker.Whnf(Of("Nat.succ", closed)));
            Assert.True(checker.Equal(Of("Nat.succ", closed), t.Nat(expected + 1)));
            Assert.False(checker.Equal(closed, t.Nat(expected + 1)));

            // With a variable inside there is no number, only a successor.
            Second.Expr normal = checker.Whnf(open);
            Assert.Equal((Second.ExprKind.App, "Nat.succ"), (normal.Kind, Second.Terms.Head(normal).Name?.ToString()));

            // A variable that stands for a number is one, as an operand on either side too.
            Second.Expr five = t.FVar(t.Const("Nat"), t.Nat(5));
            Assert.Same(t.Nat(5), checker.Whnf(five));
            Assert.Same(t.Nat(15), checker.Whnf(Of("Nat.mul", t.FVar(t.Const("Nat"), t.Nat(5)), t.Nat(3))));
            Assert.Same(t.Nat(8), checker.Whnf(Of("Nat.add", t.Nat(3), t.FVar(t.Const("Nat"), t.Nat(5)))));

            // Only the constant of Lean with its own number of arguments is computed.
            foreach (Second.Expr other in new[] { t.App(t.Const("Nat.succ", t.Levels.One), t.Nat(1)), Of("Nat.succ", t.Nat(1), t.Nat(2)), Of("Nat.add", t.Nat(1), t.Nat(2), t.Nat(3)) })
                Assert.NotEqual(Second.ExprKind.Nat, checker.Whnf(other).Kind);
        });

        // In a comparison closed sums are computed before anything is unfolded, or this takes a million steps.
        OnAStack(SmallStack, () =>
        {
            Second.Expr million = t.Nat(1000000), sum = Of("Nat.add", Of("Nat.mul", t.Nat(1000), t.Nat(1000)), million);
            long before = steps;
            Assert.True(new Second.Checker(run, environment).Equal(sum, t.Nat(2000000)));
            Assert.True(new Second.Checker(run, environment).Equal(t.Nat(2000000), sum));
            Assert.False(new Second.Checker(run, environment).Equal(sum, t.Nat(2000001)));
            Assert.InRange(steps - before, 0, 3);
        });

        Second.Expr Of(string f, params Second.Expr[] operands) => t.App(t.Const(f), operands);
    }

    /// <summary>
    /// <c>x + 3</c> is x with three successors and nothing else, whichever side is written out, and so is <c>x * 3</c> a sum of three.
    /// </summary>
    [Theory]
    [InlineData("4.36.0")]
    [InlineData("4.37.1")]
    [InlineData("4.38.0-rc1")]
    public void A_sum_with_a_variable_equals_what_its_definition_gives(string version)
    {
        long steps = 0;
        Dictionary<Second.Name, Second.Constant> constants = Walk(version, () => AtMost(ref steps, 10_000), out Second.Run run);
        var environment = new Second.Environment();
        foreach (Second.Constant c in constants.Values) environment.Add(c);
        Second.Terms t = run.Terms;
        Second.Expr nat = t.Const("Nat"), x = t.FVar(nat), y = t.FVar(nat), add = t.Const("Nat.add"), mul = t.Const("Nat.mul"), succ = t.Const("Nat.succ");
        Second.Expr sum = t.App(add, x, t.Nat(30)), written = x, product = t.App(mul, x, t.Nat(30)), sums = t.Nat(0);
        for (int i = 0; i < 30; i++) (written, sums) = (t.App(succ, written), t.App(add, sums, x));
        (Second.Expr, Second.Expr, bool)[] all =
        [
            (sum, written, true), (sum, t.App(succ, written), false), (sum, written.B, false), (sum, t.App(add, y, t.Nat(30)), false),
            (product, sums, true), (product, sums.A.B, false), (product, t.App(add, sums, x), false), (product, t.App(mul, y, t.Nat(30)), false),
            (t.App(add, t.Nat(30), x), sum, false), (sum, t.Nat(30), false), (product, t.Nat(0), false),
            (t.App(add, product, sum), t.App(add, sums, written), true), (t.App(add, sum, product), t.App(add, written, t.App(add, sums, x)), false),
        ];
        OnADeepStack(() =>
        {
            foreach ((Second.Expr a, Second.Expr b, bool equal) in all)
            {
                Assert.Equal(equal, new Second.Checker(run, environment).Equal(a, b));
                Assert.Equal(equal, new Second.Checker(run, environment).Equal(b, a));
            }
        });
    }

    /// <summary>Two different terms are never taken for one, whichever part of them differs.</summary>
    [Fact]
    public void Terms_that_differ_in_one_part_are_two_terms()
    {
        var run = new Second.Run(38, () => { });
        Second.Terms t = run.Terms;
        Second.Expr a = t.Const("a"), b = t.Const("b");
        Second.Level one = t.Levels.One, zero = t.Levels.Zero;
        Func<Second.Expr>[] all =
        [
            () => t.Const("a"), () => t.Const("b"), () => t.Const("a", zero), () => t.Const("a", one), () => t.Const("a", one, zero),
            () => t.Sort(zero), () => t.Sort(one), () => t.BVar(0), () => t.BVar(1),
            () => t.App(a, b), () => t.App(b, a), () => t.Lambda(a, b), () => t.Pi(a, b), () => t.Pi(b, a),
            () => t.Let(a, b, a, 0), () => t.Let(a, b, b, 0), () => t.Let(a, a, b, 0), () => t.Let(b, b, b, 0), () => t.Let(a, b, a, 1),
            () => t.Nat(0), () => t.Nat(1), () => t.String("a"), () => t.String("b"), () => t.String(""), () => t.Bytes([]),
            () => t.Bytes([1]), () => t.Bytes([2]), () => t.MData(a), () => t.MData(b),
            () => t.Proj(t.Names.Of("a"), 0, a), () => t.Proj(t.Names.Of("b"), 0, a), () => t.Proj(t.Names.Of("a"), 1, a), () => t.Proj(t.Names.Of("a"), 0, b),
        ];
        Second.Expr[] first = Array.ConvertAll(all, make => make()), again = Array.ConvertAll(all, make => make());
        var same = new Second.SameParts();
        for (int i = 0; i < all.Length; i++)
            for (int j = 0; j < all.Length; j++)
            {
                Assert.Equal(i == j, ReferenceEquals(first[i], again[j]));
                Assert.Equal(i == j, same.Equals(first[i], first[j]));
                if (first[i].Kind == first[j].Kind)
                    Assert.Equal(Rest(first[i]).Equals(Rest(first[j])), first[i].SameRest(first[j]));
            }

        // What a term has besides its two parts, its number and its levels, written out.
        static (Second.Expr, Second.Name, Second.Level, string) Rest(Second.Expr e) => (e.C, e.Name, e.Level,
            e.Data is byte[] bytes ? Convert.ToHexString(bytes) : Convert.ToString(e.Data, CultureInfo.InvariantCulture) ?? "");

        // Terms are looked up by a hash of 32 bits. Among half a million some have the same one, and only their parts tell them apart.
        const int Many = 500_000;
        var random = new Random(1);
        Second.Name[] names = [.. Enumerable.Range(0, 700).Select(i => t.Names.Num(t.Names.Of("n"), i))];
        Second.Level[] levels = Array.ConvertAll(names, t.Levels.Param);
        Second.Expr[][] many = [.. Enumerable.Range(0, 4).Select(_ => new Second.Expr[Many])];
        for (int i = 0; i < Many; i++)
        {
            (Second.Name name, int field, long number) = (names[random.Next(names.Length)], random.Next(), random.NextInt64());
            Second.Level[] at = random.GetItems(levels, 4);
            (many[0][i], many[1][i]) = (t.Proj(name, field, a), t.Const(names[0], at));
            (many[2][i], many[3][i]) = (t.Nat(number), t.Bytes(BitConverter.GetBytes(number)));
            Assert.True(many[0][i].Name == name && many[0][i].Index == field && many[1][i].Levels.AsSpan().SequenceEqual(at));
            Assert.True(many[2][i].Number == number && BitConverter.ToInt64(many[3][i].Bytes) == number);
        }

        Assert.All(many, terms => Assert.InRange(terms.Select(e => e.Hash).Distinct().Count(), 1, terms.Distinct().Count() - 1));

        // Two numbers with one hash give all that is built from them the same hash, wherever they stand.
        Second.Expr[] pair = [.. many[2].Distinct().GroupBy(e => e.Hash).First(g => g.Count() > 1).Take(2)];
        Func<Second.Expr, Second.Expr>[] around =
        [
            e => t.App(e, a), e => t.App(a, e), e => t.Lambda(e, a), e => t.Pi(a, e), e => t.MData(e), e => t.Proj(names[0], 0, e),
            e => t.Let(e, a, b, 0), e => t.Let(a, e, b, 0), e => t.Let(a, b, e, 0),
        ];
        Assert.All(around, build => Assert.True(build(pair[0]).Hash == build(pair[1]).Hash && build(pair[0]) != build(pair[1])));

        // A copy that lasts has every part of the first.
        t.Keeping = false;
        Second.Expr passing = t.Let(t.Sort(one), t.Nat(5), t.Proj(t.Names.Of("s"), 2, t.App(t.Const("c", one), t.String("x"))), 1);
        Second.Expr kept = t.Keep(passing);
        t.Forget();
        t.Keeping = true;
        Assert.Same(kept, t.Let(t.Sort(one), t.Nat(5), t.Proj(t.Names.Of("s"), 2, t.App(t.Const("c", one), t.String("x"))), 1));
        Assert.Equal((5, "s", "x"), ((int)kept.B.Number, kept.C.Name.ToString(), kept.C.A.B.Text));
    }

    /// <summary>Four theorems about sums and products with a variable (tests/fixtures/second/README.md).</summary>
    private static Dictionary<Second.Name, Second.Constant> Walk(string version, Action pause, out Second.Run run)
    {
        string export = Unpacked("second", "walk.br").Split("{\"meta\"", StringSplitOptions.RemoveEmptyEntries)
            .Select(e => "{\"meta\"" + e).Single(e => e.Split('\n')[0].Contains($"\"version\":\"{version}\"", StringComparison.Ordinal));
        byte[][] lines = [.. Second.Reader.Lines(new MemoryStream(Encoding.UTF8.GetBytes(export)))];
        Second.Reader.Header header = Second.Reader.ReadHeader(lines[0]);
        run = new Second.Run(header.Rules, pause);
        Dictionary<Second.Name, Second.Constant> constants = Second.Reader.Read(lines.Skip(1), run.Terms, header, run.Pause).Constants;
        run.Terms.Keeping = false;
        return constants;
    }

    private static void OnADeepStack(Action test) => OnAStack(1 << 28, test);

    private static void OnAStack(int bytes, Action test)
    {
        Exception? failure = null;
        var thread = new Thread(() =>
        {
            try { test(); }
            catch (Exception e) { failure = e; }
        }, bytes);
        thread.Start();
        thread.Join();
        if (failure is not null) System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw(failure);
    }

    // The terms for 4.36 and 4.37 are the same, but 4.37 finds more of the pairs equal.
    private static (string Name, string Answers) Edges(string file, string version, out Second.Run run,
        out Dictionary<Second.Name, Second.Constant> constants, out Second.Environment environment, out List<string> refused)
    {
        string set = version.StartsWith("4.38", StringComparison.Ordinal) ? "438" : "436";
        string path = Path.Combine(AppContext.BaseDirectory, "fixtures", "edges", file + "-" + set);
        string export = Unpacked("edges", $"{file}-{set}.ndjson.gz").Replace("\"4.36.0\"", $"\"{version}\"", StringComparison.Ordinal);
        byte[][] lines = [.. Second.Reader.Lines(new MemoryStream(Encoding.UTF8.GetBytes(export)))];
        Second.Reader.Header header = Second.Reader.ReadHeader(lines[0]);
        Assert.Equal(version, header.Lean);
        run = new Second.Run(header.Rules, () => { });
        constants = Second.Reader.Read(lines.Skip(1), run.Terms, header, run.Pause).Constants;
        run.Terms.Keeping = false;
        var replay = new Second.Replay(run, constants);
        refused = [];
        foreach (Second.Name name in constants.Keys)
        {
            try { replay.One(name); }
            catch (RefusedException) { refused.Add(name.ToString()); }
        }
        environment = replay.Env;
        return (path, version.StartsWith("4.37", StringComparison.Ordinal) ? path[..^3] + "437.txt" : path + ".txt");
    }

    /// <summary>
    /// What Lean ships as arithmetic is recognized, or the second kernel would count in steps of one. For a new
    /// version of Lean the message has the lines that the table in Fingerprint.cs needs.
    /// </summary>
    [Fact]
    public void It_knows_the_arithmetic_of_every_version_it_covers()
    {
        using var packed = new BrotliStream(File.OpenRead(Path.Combine(AppContext.BaseDirectory, "fixtures", "second", "arithmetic.br")), CompressionMode.Decompress);
        string[] exports = new StreamReader(packed).ReadToEnd().Split("{\"meta\"", StringSplitOptions.RemoveEmptyEntries);
        var missing = new List<string>();
        foreach (string export in exports)
        {
            using IEnumerator<byte[]> lines = Second.Reader.Lines(new MemoryStream(Encoding.UTF8.GetBytes("{\"meta\"" + export))).GetEnumerator();
            Assert.True(lines.MoveNext());
            Second.Reader.Header header = Second.Reader.ReadHeader(lines.Current);
            var run = new Second.Run(header.Rules, () => { });
            var environment = new Second.Environment();
            foreach (Second.Constant c in Second.Reader.Read(Rest(lines), run.Terms, header, run.Pause).Constants.Values) environment.Add(c);
            string[] known = ["Nat.gcd", "Nat.div", "Nat.mod", "Nat.land", "Nat.lor", "Nat.xor",
                .. header.Rules < 38 ? [] : new[] { "ByteArray.size", "ByteArray.getAsNat!", "ByteArray.IsValidUTF8" }];
            foreach (string name in known)
                if (!Second.Fingerprint.IsLeans(environment, name, run.Terms.Names))
                    missing.Add($"// {header.Lean}\n\"{name} {Second.Fingerprint.Of(environment, run.Terms.Names.Of(name))}\",");
        }
        Assert.True(missing.Count == 0, string.Join('\n', missing));
        Assert.Equal(5, exports.Length);

        static IEnumerable<byte[]> Rest(IEnumerator<byte[]> lines)
        {
            while (lines.MoveNext()) yield return lines.Current;
        }
    }

    [Fact]
    public void It_has_no_answer_when_it_is_stopped()
    {
        using var stop = new CancellationTokenSource();
        stop.Cancel();
        SecondAnswer answer = SecondKernel.Check(File.OpenRead(ExportText.FixturePath("gate-a.ndjson")), cancel: stop.Token);
        Assert.Equal(SecondVerdict.CannotFinish, answer.Verdict);
    }

    [Theory]
    [InlineData("")]
    [InlineData("{}")]
    [InlineData("{\"meta\":{\"format\":{\"version\":\"9.0.0\"},\"lean\":{\"version\":\"4.36.0\"}}}")]
    public void It_accepts_nothing_without_a_header_it_knows(string first)
        => Assert.NotEqual(SecondVerdict.Accepted, Check(first + "\n").Verdict);
}
