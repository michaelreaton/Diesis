// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Three fields of the value checker each answer several questions with one comparison: whether a link of
/// a call may be read or written, whether a check may go in stages, and whether the place of a constant
/// needs a closer look. Each has to say what its questions say, whatever kind of session came before.
/// </summary>
public sealed class JoinedQuestionsTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private static T Read<T>(ValueChecker checker, string field)
        => (T)typeof(ValueChecker).GetField(field, Hidden)!.GetValue(checker)!;

    private static void Call(ValueChecker checker, string method, params object[] arguments)
        => typeof(ValueChecker).GetMethod(method, Hidden)!.Invoke(checker, arguments);

    // The questions as they are, asked one by one.
    private static void AssertJoined(ValueChecker checker)
    {
        uint generation = Read<uint>(checker, "_generation");
        Assert.NotEqual(0u, generation);
        bool ordinary = Read<bool>(checker, "_checkDeclaredLevels") && Read<int>(checker, "_scratchDepth") == 0;
        Assert.Equal(ordinary ? generation : 0u, Read<uint>(checker, "_linkGeneration"));
        Assert.Equal(ordinary ? TypeChecker.NoLimit : -1, Read<long>(checker, "_stageLimit"));
        Assert.Equal(Read<int>(checker, "_scratchDepth") == 0 ? generation : 0u, Read<uint>(checker, "_mainGeneration"));
        // Where levels need not be declared, their number is still to be counted.
        bool plain = Read<byte[]?>(checker, "_checkState") is null && Read<bool>(checker, "_checkDeclaredLevels");
        Assert.Equal(plain ? Read<int>(checker, "_visibleBelow") : int.MinValue, Read<int>(checker, "_plainBelow"));
    }

    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), []);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId Identity => Lam(C("A"), Arena.BVar(0));
        public ValueChecker Checker => Tc.ValueCheckerForTesting!;
        public ValueChecker Direct => (ValueChecker)typeof(TypeChecker).GetField("_directChecker", Hidden)!.GetValue(Tc)!;

        public void Start()
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N("A"), [], Type0, null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("a"), [], C("A"), null);
        }

        public void Define(string name)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], C("A"), Arena.App(Identity, C("a")));
    }

    [Fact]
    public void They_say_the_same_after_checks_and_after_questions_from_outside()
    {
        var w = new World();
        w.Start();
        AssertJoined(w.Checker);
        w.Define("b");
        AssertJoined(w.Checker);

        Assert.True(w.Tc.IsDefEq(w.C("b"), w.C("a")));
        AssertJoined(w.Direct);

        w.Define("c");
        AssertJoined(w.Checker);
        Assert.NotEqual(0u, Read<uint>(w.Checker, "_linkGeneration"));
        Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(ConstantKind.Definition, w.N("bad"), [], w.Type0, w.C("a")));
        AssertJoined(w.Checker);
        w.Define("d");
        AssertJoined(w.Checker);
    }

    [Fact]
    public void They_say_the_same_with_one_checker_for_both()
    {
        // Without room for a session, checks and questions from outside take turns in one checker.
        var w = new World();
        w.Tc.ValueSessionBudget = 0;
        w.Start();
        for (int turn = 0; turn < 3; turn++)
        {
            w.Define($"b{turn}");
            AssertJoined(w.Checker);
            Assert.NotEqual(0u, Read<uint>(w.Checker, "_linkGeneration"));
            Assert.True(w.Tc.IsDefEq(w.C($"b{turn}"), w.C("a")));
            AssertJoined(w.Checker);
        }
    }

    [Fact]
    public void They_say_the_same_in_a_family_and_after_it()
    {
        var w = new World();
        w.Start();
        w.Tc.AddInductive(new InductiveDecl(w.N("T"), [], w.Type0, 0, 0,
        [
            new ConstructorDecl(w.Names.Str(w.N("T"), "leaf"), w.C("T")),
            new ConstructorDecl(w.Names.Str(w.N("T"), "node"), w.Pi(w.C("A"), w.Pi(w.C("T"), w.C("T")))),
        ]), w.Names.Str(w.N("T"), "rec"));
        AssertJoined(w.Checker);
        w.Define("b");
        AssertJoined(w.Checker);
    }

    [Fact]
    public void They_say_the_same_in_scratch_in_questions_and_after_each_change_of_generation()
    {
        var w = new World();
        w.Start();
        ValueChecker checker = w.Checker;
        foreach (int step in new[] { 1, 1, -1, -1 })
        {
            Call(checker, "EnterScratch", step);
            AssertJoined(checker);
        }
        // While a question from outside is answered, nothing of its terms has been checked.
        MethodInfo declared = typeof(ValueChecker).GetProperty("CheckDeclaredLevels", Hidden)!.SetMethod!;
        foreach (bool value in new[] { false, true })
        {
            declared.Invoke(checker, [value]);
            Assert.Equal(value, Read<uint>(checker, "_linkGeneration") != 0);
            AssertJoined(checker);
        }
        uint before = Read<uint>(checker, "_generation");
        Call(checker, "ResetPrograms");
        Assert.Equal(before + 1, Read<uint>(checker, "_generation"));
        AssertJoined(checker);

        // The number after the last one is not zero, which would say that no link may be read.
        typeof(ValueChecker).GetField("_generation", Hidden)!.SetValue(checker, uint.MaxValue);
        Call(checker, "ResetPrograms");
        Assert.Equal(1u, Read<uint>(checker, "_generation"));
        AssertJoined(checker);
    }

    [Fact]
    public void They_say_the_same_beside_other_workers_and_when_the_bound_moves()
    {
        var w = new World();
        w.Start();
        ConstantInfo b = w.Tc.Register(ConstantKind.Definition, w.N("b"), [], w.C("A"), w.Arena.App(w.Identity, w.C("a")));
        ConstantInfo c = w.Tc.Register(ConstantKind.Definition, w.N("c"), [], w.C("A"), w.C("b"));
        w.Tc.ScheduleRest();
        w.Arena.Freeze();
        w.Env.Freeze();
        TypeChecker fork = w.Tc.Fork(w.Arena.Fork(w.Levels.Fork()), null);
        foreach (ConstantInfo next in new[] { b, c })
        {
            fork.CheckRegistered(next);
            AssertJoined(fork.ValueCheckerForTesting!);
        }
        Assert.True(fork.IsDefEq(w.C("b"), w.C("a")));
        AssertJoined(fork.ValueCheckerForTesting!);

        ValueChecker checker = fork.ValueCheckerForTesting!;
        foreach (int bound in new[] { 1, 0, int.MaxValue })
        {
            checker.SetVisibilityForTesting(bound);
            AssertJoined(checker);
            // A constant is found exactly below the bound.
            object? found = typeof(ValueChecker).GetMethod("FindConstant", Hidden)!.Invoke(checker, [w.N("a")]);
            Assert.Equal(w.Env.Find(w.N("a"))!.Order < bound, found is not null);
        }
    }

    [Fact]
    public void A_state_of_other_workers_hides_what_is_not_checked_yet()
    {
        // Whoever reads the state has to look at it for every constant, so the plain bound lets none pass.
        var w = new World();
        w.Start();
        ValueChecker checker = w.Checker;
        int place = w.Env.Find(w.N("a"))!.Order;
        var state = new byte[place + 1];
        state[place] = 2;
        typeof(ValueChecker).GetField("_checkState", Hidden)!.SetValue(checker, state);
        typeof(ValueChecker).GetField("_readableState", Hidden)!.SetValue(checker, (byte)1);
        checker.SetVisibilityForTesting(int.MaxValue);
        AssertJoined(checker);
        Assert.NotNull(Record.Exception(() => typeof(ValueChecker).GetMethod("FindConstant", Hidden)!.Invoke(checker, [w.N("a")])));
    }

    // How many links stand in the table that a check on the main store may read.
    private static int Links(ValueChecker checker)
    {
        var table = (Array)typeof(ValueChecker).GetField("_links", Hidden)!.GetValue(checker)!;
        FieldInfo generation = table.GetType().GetElementType()!.GetField("Generation", BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public)!;
        uint now = Read<uint>(checker, "_generation");
        int count = 0;
        foreach (object? link in table) if ((uint)generation.GetValue(link)! == now) count++;
        return count;
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void No_link_is_written_in_scratch(bool scratch)
    {
        // What a link holds are numbers of the store in use, and a scratch store is given back.
        var w = new ApplicationFrameTests.World(loaded: false);
        w.Axiom("A", w.Sort(w.Levels.Literal(1)));
        w.Axiom("a", w.C("A"));
        w.Axiom("f", w.Pi(w.C("A"), w.C("A")));
        ValueChecker checker = w.Checker;
        int before = Links(checker);
        if (scratch) Call(checker, "EnterScratch", 1);
        w.Infer(w.App(w.C("f"), w.C("a")), "");
        Assert.Equal(!scratch, Links(checker) > before);
        if (scratch) Call(checker, "EnterScratch", -1);
        AssertJoined(checker);
    }

    [Fact]
    public void A_limit_forbids_a_check_in_stages()
    {
        // A limit is stated for one traversal, and stages would count another.
        var w = new World();
        w.Start();
        ValueChecker checker = w.Checker;
        PropertyInfo stages = typeof(ValueChecker).GetProperty("CanStageCheck", Hidden)!;
        FieldInfo bound = typeof(ValueChecker).GetField("_boundLimit", Hidden)!;
        foreach (long limit in new[] { TypeChecker.NoLimit, 1_000_000, 0, -1 })
            foreach (int depth in new[] { 0, 1 })
            {
                bound.SetValue(checker, limit);
                Call(checker, "EnterScratch", depth);
                // The value below every count is never a bound outside a scratch store.
                if (limit >= 0 || depth == 0)
                    Assert.Equal(limit == TypeChecker.NoLimit && depth == 0, (bool)stages.GetValue(checker)!);
                Call(checker, "EnterScratch", -depth);
            }
    }

    [Fact]
    public void They_say_the_same_after_a_check_of_closed_types()
    {
        var w = new World();
        w.Start();
        ValueChecker checker = w.Checker;
        checker.SetVisibilityForTesting(1);
        long fuel = TypeChecker.NoLimit;
        checker.CheckClosedTypes([w.C("A")], null, [], order: w.Env.Count, builtinsMask: 0, checkState: null, readableState: 0,
            cancellation: null, resourceBudget: null, nat: null, str: null, natName: default, stringName: default, ref fuel);
        Assert.Equal(int.MaxValue, Read<int>(checker, "_visibleBelow"));
        AssertJoined(checker);
    }
}
