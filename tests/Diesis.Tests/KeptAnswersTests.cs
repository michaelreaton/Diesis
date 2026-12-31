// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What one check found is given again to the next, and nothing says which constants it came from. So a
/// check has to get the verdict it gets from a checker that knows nothing, whatever was checked, refused,
/// asked, taken back or added before, and wherever in the file. The declarations here name themselves,
/// each other, later ones and ones that do not exist.
/// </summary>
public class KeptAnswersTests
{
    private const int Asked = 3;

    // How many files each case makes; more for a longer search.
    private static readonly int Files = int.TryParse(Environment.GetEnvironmentVariable("DIESIS_KEPT_FILES"), out int files) ? files : 12;

    private sealed class World
    {
        private readonly Random _random;
        private readonly LevelArena _levels = new();
        private readonly NameTable _names = new();
        // What a name stands for, if it is declared as intended: a term of T, a function, a tree or a proof.
        private readonly char[] _sorts;
        private readonly int[] _allowed;
        private int _naming;
        private readonly ExprId[] _types;
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }
        public List<ConstantInfo> Round { get; } = [];
        public ExprId[] Questions { get; }

        public World(int seed, int count, bool earlierOnly, bool sessions = true)
        {
            _random = new Random(seed);
            Arena = new ExprArena(_levels);
            Tc = new TypeChecker(new Env(), Arena)
            {
                MotiveUniverse = N("u"), UseValueChecker = true, RunTerms = 1 << 20, ForkRunTerms = 1 << 20,
            };
            if (!sessions) Tc.ValueSessionBudget = 0;
            ExprId type = Arena.Sort(_levels.Literal(1)), prop = Arena.Sort(LevelArena.Zero), t = C("T"), tree = C("Tree");
            Axiom("T", type);
            Axiom("a", t);
            Axiom("b", t);
            Axiom("P", Pi(t, prop));
            Axiom("pa", App(C("P"), C("a")));
            Axiom("pb", App(C("P"), C("b")));
            Tc.AddInductive(new InductiveDecl(N("Tree"), [], type, 0, 0,
                [new ConstructorDecl(N("leaf"), tree), new ConstructorDecl(N("tip"), Pi(t, tree)), new ConstructorDecl(N("node"), Pi(tree, Pi(t, tree)))]),
                N("Tree.rec"));
            // pick s := match s with | leaf => a | tip x => x | node _ x => x
            Tc.AddDeclaration(ConstantKind.Definition, N("pick"), [], Pi(tree, t), Lam(tree, App(
                Arena.Const(N("Tree.rec"), [_levels.Literal(1)]), Lam(tree, t), C("a"), Lam(t, Arena.BVar(0)),
                Lam(tree, Lam(t, Lam(t, Arena.BVar(1)))), Arena.BVar(0))));

            _sorts = [.. Enumerable.Range(0, count).Select(_ => "ttfsp"[_random.Next(5)])];
            // Nobody checks a declaration before those it is read by here, and against ones that name each other
            // in a circle a check need not end. So each names only what comes before it in some order.
            _allowed = [.. Enumerable.Range(0, count)];
            if (!earlierOnly) _random.Shuffle(_allowed);
            _types = new ExprId[count];
            Values = new ExprId?[count];
            for (int i = 0; i < count; i++)
            {
                _naming = i;
                _types[i] = _sorts[i] switch
                {
                    't' => t,
                    'f' => Pi(t, t),
                    's' => tree,
                    _ => App(C("P"), Term('t', 2)),
                };
                if (_random.Next(9) != 0) Values[i] = Term(_random.Next(12) == 0 ? 't' : _sorts[i], 3);
            }

            _naming = -1;
            Questions = [.. Enumerable.Range(0, Asked * count).Select(_ => Term(_random.Next(3) == 0 ? 's' : 't', 2))];
        }

        public ExprId?[] Values { get; }

        private NameId N(string s) => _names.FromParts(s.Split('.'));
        private ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        private ExprId Pi(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        private ExprId Lam(ExprId a, ExprId b) => Arena.Lam(N("x"), a, b);
        private void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        private ExprId App(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }

        // A term of this sort, for the declaration that is being made or for a question, which may name all
        // of them. The one after all is never declared.
        private ExprId Term(char sort, int depth)
        {
            int count = _sorts.Length, i = _random.Next(count + 1);
            bool earlierOnly = _allowed.SequenceEqual(Enumerable.Range(0, count));
            if (_random.Next(3) != 0 && (_naming < 0 || (i == count ? !earlierOnly : _allowed[i] < _allowed[_naming])))
            {
                char named = i < _sorts.Length ? _sorts[i] : sort;
                if (named == sort) return C("d" + i);
                if (named == 'f' && sort == 't') return App(C("d" + i), Term('t', depth - 1));
                if (named == 's' && sort == 't') return App(C("pick"), C("d" + i));
            }

            int pick = depth <= 0 ? _random.Next(2) : _random.Next(6);
            return sort switch
            {
                't' => pick switch
                {
                    0 => C("a"),
                    1 => C("b"),
                    2 or 3 => App(C("pick"), Term('s', depth - 1)),
                    _ => App(Lam(C("T"), pick == 4 ? Arena.BVar(0) : Term('t', depth - 1)), Term('t', depth - 1)),
                },
                'f' => Lam(C("T"), pick < 3 ? Arena.BVar(0) : Term('t', depth - 1)),
                's' => pick switch
                {
                    0 => C("leaf"),
                    1 or 2 => App(C("tip"), Term('t', depth - 1)),
                    _ => App(C("node"), Term('s', depth - 1), Term('t', depth - 1)),
                },
                _ => C(pick % 2 == 0 ? "pa" : "pb"),
            };
        }

        public void Register(int from, int to)
        {
            for (int i = from; i < to; i++)
                Round.Add(Tc.Register(Values[i] is null ? ConstantKind.Axiom : _sorts[i] == 'p' ? ConstantKind.Theorem : ConstantKind.Definition,
                    N("d" + i), [], _types[i], Values[i]));
        }

        public TypeChecker Fork(CheckCancellation? stop = null) => Tc.Fork(Arena.Fork(_levels.Fork()), stop);

        public void Freeze()
        {
            Tc.ScheduleRest();
            Arena.Freeze();
            Tc.Environment.Freeze();
        }

        // Declares it now, under the name of any of them, or a type whose second constructor may be refused,
        // so that the names of the first and of the type itself are taken back.
        public bool Declare(int i, int name, int kind) => Passes(() =>
        {
            if (kind == 0)
                Tc.AddInductive(new InductiveDecl(N("d" + name), [], Arena.Sort(_levels.Literal(1)), 0, 0,
                    [new ConstructorDecl(N("c" + name), Pi(C("T"), C("d" + name))),
                        new ConstructorDecl(N("e" + name), Pi(App(C("P"), App(C("d" + ((name + 1) % Values.Length)))), C("d" + name)))]),
                    N($"d{name}.rec"));
            else
                Tc.AddDeclaration(Values[i] is null ? ConstantKind.Axiom : ConstantKind.Definition, N("d" + name), [], _types[i], Values[i]);
        });
    }

    private static bool Passes(Action check)
    {
        try
        {
            check();
            return true;
        }
        catch (Exception e) when (e is TypeCheckException or InductiveException) { return false; }
    }

    // The answers, written out by one arena, since each fork has terms of its own.
    private static string Ask(World w, TypeChecker fork, int i)
    {
        ExprId question = w.Questions[Asked * i], one = w.Questions[Asked * i + 1], other = w.Questions[Asked * i + 2];
        string Answer(Func<string> ask)
        {
            try { return ask(); }
            catch (TypeCheckException) { return "refused"; }
        }
        return Answer(() => Text(fork, fork.Whnf(question))) + " " + Answer(() => Text(fork, fork.Infer(one))) + " "
            + Answer(() => fork.IsDefEq(one, other).ToString()) + " " + Answer(() => Text(fork, fork.Whnf(one)));
    }

    private static string Text(TypeChecker fork, ExprId e)
    {
        Node n = fork.Arena[e];
        return n.Tag switch
        {
            ExprKind.Const => $"#{n.A}",
            ExprKind.App => $"({Text(fork, fork.Arena.AppFn(e))} {Text(fork, fork.Arena.AppArg(e))})",
            ExprKind.Lam or ExprKind.ForallE => $"[{n.Tag} {Text(fork, fork.Arena.BindingDomain(e))} {Text(fork, fork.Arena.BindingBody(e))}]",
            _ => $"{n.Tag}{n.A}",
        };
    }

    /// <summary>On forks: in file order, in any order, at any place of a session, and with questions between.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void A_fork_gives_the_verdicts_of_one_that_knows_nothing(int part)
    {
        int passed = 0, refused = 0, wentOn = 0, answers = 0;
        for (int n = 0; n < Files; n++)
        {
            int seed = 1000 * part + n;
            var random = new Random(seed);
            bool earlierOnly = n % 2 == 0;
            var w = new World(seed, 24, earlierOnly);
            w.Register(0, 24);
            // The questions name declarations they do not see, so they stand behind all terms of the file.
            Assert.True(!earlierOnly || w.Tc.NamesOnlyEarlierConstants(), $"seed {seed}");
            w.Freeze();
            var expected = new (bool Passes, string Answers)[24];
            for (int i = 0; i < 24; i++)
            {
                TypeChecker alone = w.Fork();
                expected[i] = (Passes(() => alone.CheckRegistered(w.Round[i])), Ask(w, alone, i));
                if (expected[i].Passes) passed++;
                else refused++;
            }

            int[] inFile = [.. Enumerable.Range(0, 24)];
            foreach (bool shuffled in new[] { false, true })
                foreach (bool anyPlace in new[] { false, true })
                    foreach (int ask in new[] { 0, 3, 1 })
                    {
                        int[] order = [.. inFile, .. inFile];
                        if (shuffled) random.Shuffle(order);
                        TypeChecker fork = w.Fork(new CheckCancellation());
                        foreach (int i in order)
                        {
                            long repeats = fork.RepeatedDeclarations;
                            bool got = Passes(() =>
                            {
                                // The caller's word that it may go on at any place is not true in every second file.
                                Assert.True(fork.TryCheckRegistered(w.Round[i], long.MaxValue, anyPlace));
                            });
                            Assert.True(expected[i].Passes == got, $"seed {seed}, d{i}, shuffled {shuffled}, any place {anyPlace}, questions {ask}: {got}");
                            // One whose terms were checked before is not checked again, and leaves the fork
                            // at the place where it was.
                            if (ask == 0 || random.Next(ask) != 0) continue;
                            if (fork.RepeatedDeclarations != repeats) continue;
                            answers++;
                            Assert.Equal(expected[i].Answers, Ask(w, fork, i));
                        }
                        wentOn += (int)fork.DeclarationsContinuingARun;
                    }
        }
        Assert.True(passed > 5 * Files && refused > 3 * Files && wentOn > 25 * Files && answers > 25 * Files, $"{passed} pass, {refused} refused, {wentOn} went on, {answers} answers");
    }

    /// <summary>
    /// On the checker that admits: refused ones leave no name, families are taken back in the middle, a
    /// name that was absent is declared later and one that was taken back stands for something else.
    /// </summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void The_checker_that_admits_gives_the_verdicts_of_one_without_sessions(int part)
    {
        int passed = 0, refused = 0, wentOn = 0;
        for (int n = 0; n < 5 * Files; n++)
        {
            int seed = 100_000 + 1000 * part + n;
            var random = new Random(seed);
            var keeps = new World(seed, 16, earlierOnly: false);
            var alone = new World(seed, 16, earlierOnly: false, sessions: false);
            for (int step = 0; step < 60; step++)
            {
                int i = random.Next(16), name = random.Next(3) == 0 ? random.Next(16) : i, kind = random.Next(8);
                bool expected = alone.Declare(i, name, kind), got = keeps.Declare(i, name, kind);
                Assert.True(expected == got, $"seed {seed}, step {step}, d{i} as d{name}, kind {kind}: {got}");
                if (expected) passed++;
                else refused++;
                if (random.Next(6) != 0) continue;
                Assert.Equal(Ask(alone, alone.Tc, i), Ask(keeps, keeps.Tc, i));
            }
            Assert.Equal(0, alone.Tc.DeclarationsContinuingARun);
            wentOn += (int)keeps.Tc.DeclarationsContinuingARun;
        }
        Assert.True(passed > 25 * Files && refused > 25 * Files && wentOn > 9 * Files, $"{passed} pass, {refused} refused, {wentOn} went on");
    }
}
