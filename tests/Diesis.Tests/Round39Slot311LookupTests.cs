// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The recursor and the constructors of a compiled case tree are looked up once in a check.
/// These cases fix that a later check looks again, that a step and a place read count the
/// same whether or not they were looked up, and that nothing is kept for a call that failed.
/// </summary>
public sealed class Round39Slot311LookupTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private sealed class Bench
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ValueChecker Checker => Tc.ValueCheckerForTesting!;

        public Bench()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            // Tree : Type with leaf, tip (p : Prop), node (l : Tree) (q : Prop) and lid (p : Prop).
            ExprId tree = C("Tree");
            Tc.AddInductive(new InductiveDecl(N("Tree"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("leaf"), tree),
                new ConstructorDecl(N("tip"), Arrow(Prop, tree)),
                new ConstructorDecl(N("node"), Arrow(tree, Arrow(Prop, tree))),
                new ConstructorDecl(N("lid"), Arrow(Prop, tree)),
            ]), N("Tree.rec"));
            foreach (string name in new[] { "P", "Q", "R", "X", "L" })
                Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], Prop, null);
            // pick (t : Tree) : Prop := Tree.rec X (fun p => p) (fun l q ih => q) (fun p => L) t
            Tc.AddDeclaration(ConstantKind.Definition, N("pick"), [], Arrow(tree, Prop), Lam(tree, Pick(Arena.BVar(0))));
            // over (t : Tree) (p : Prop) : Prop := pick t, whose body gives a call its argument by place.
            Tc.AddDeclaration(ConstantKind.Definition, N("over"), [], Arrow(tree, Arrow(Prop, Prop)),
                Lam(tree, Lam(Prop, Apps(C("pick"), Arena.BVar(1)))));
            // cases (t : Tree) (x : Prop) (f : Prop → Prop) (g : Tree → Prop → Prop) (h : Prop → Prop) : Prop
            //   := Tree.rec x (fun p => f p) (fun l q ih => g l q) (fun p => h p) t
            ExprId onProp = Arrow(Prop, Prop), onNode = Arrow(tree, Arrow(Prop, Prop));
            ExprId[] binders = [tree, Prop, onProp, onNode, onProp];
            ExprId type = Prop, value = Apps(Arena.Const(N("Tree.rec"), [Levels.Literal(1)]), Lam(tree, Prop), Arena.BVar(3),
                Lam(Prop, Apps(Arena.BVar(3), Arena.BVar(0))),
                Lam(tree, Lam(Prop, Lam(Prop, Apps(Arena.BVar(4), Arena.BVar(2), Arena.BVar(1))))),
                Lam(Prop, Apps(Arena.BVar(1), Arena.BVar(0))), Arena.BVar(4));
            foreach (ExprId binder in binders.Reverse())
            {
                type = Arrow(binder, type);
                value = Lam(binder, value);
            }
            Tc.AddDeclaration(ConstantKind.Definition, N("cases"), [], type, value);
            // outer t x f g h := cases t x (fun p => f p) (fun l q => g l q) (fun p => h p)
            value = Cases(Arena.BVar(4), Arena.BVar(3), Lam(Prop, Apps(Arena.BVar(3), Arena.BVar(0))),
                Lam(tree, Lam(Prop, Apps(Arena.BVar(3), Arena.BVar(1), Arena.BVar(0)))), Lam(Prop, Apps(Arena.BVar(1), Arena.BVar(0))));
            foreach (ExprId binder in binders.Reverse()) value = Lam(binder, value);
            Tc.AddDeclaration(ConstantKind.Definition, N("outer"), [], type, value);
            // second (s t : Tree) : Prop := cases t X (fun p => p) (fun l q => cases l X (fun p => p) (fun _ r => r) (fun p => L)) (fun p => L)
            ExprId Pass() => Lam(Prop, Arena.BVar(0));
            ExprId Closed() => Lam(Prop, C("L"));
            ExprId inner = Cases(Arena.BVar(1), C("X"), Pass(), Lam(tree, Pass()), Closed());
            Tc.AddDeclaration(ConstantKind.Definition, N("second"), [], Arrow(tree, Arrow(tree, Prop)),
                Lam(tree, Lam(tree, Cases(Arena.BVar(0), C("X"), Pass(), Lam(tree, Lam(Prop, inner)), Closed()))));
            Tc.AddDeclaration(ConstantKind.Axiom, N("last"), [], Prop, null);
        }

        public ExprId Cases(params ExprId[] arguments) => Apps(C("cases"), arguments);

        private ExprId Pick(ExprId major) => Apps(Arena.Const(N("Tree.rec"), [Levels.Literal(1)]), Lam(C("Tree"), Prop),
            C("X"), Lam(Prop, Arena.BVar(0)), Lam(C("Tree"), Lam(Prop, Lam(Prop, Arena.BVar(1)))), Lam(Prop, C("L")), major);

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId Apps(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }

        public ExprId Tip(string p) => Apps(C("tip"), C(p));
        public ExprId Lid(string p) => Apps(C("lid"), C(p));
        public ExprId Node(string q) => Apps(C("node"), C("leaf"), C(q));
        public int Place(string name) => Env.Find(N(name))!.Order;

        public object? Call(string method, Type[] types, params object?[] arguments)
        {
            try { return typeof(ValueChecker).GetMethod(method, Hidden, types)!.Invoke(Checker, arguments); }
            catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
        }

        public uint Eval(ExprId e)
            => (uint)Call("Eval", [typeof(ExprId), typeof(uint), typeof(uint)], e, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        public uint Reduce(uint value) => (uint)Call("Whnf", [typeof(uint)], value)!;
        public object Get(string field) => new CheckerMember(field).GetValue(Checker)!;
        public void Set(string field, object? value) => new CheckerMember(field).SetValue(Checker, value);

        // Starts looking again, with one constant that must not be read.
        public void Hide(string? name)
        {
            byte[]? state = null;
            if (name is not null)
            {
                state = new byte[Place("last") + 1];
                state[Place(name)] = 2;
            }
            Set("_checkState", state);
            Set("_readableState", (byte)0);
            Checker.SetVisibilityForTesting(int.MaxValue);
        }

        public object Root(string name = "pick")
        {
            object code = ((Array)Get("_cases")).Cast<object>()
                .Where(x => Of<ConstantInfo?>(x, "Owner")?.Name == N(name)).Select(x => Of<object>(x, "Code")).Single();
            return Of<object>(code, "Root");
        }
    }

    private static T Of<T>(object from, string field) => (T)from.GetType().GetField(field, Hidden)!.GetValue(from)!;

    [Theory]
    [InlineData("Tree.rec")]
    [InlineData("Tree")]
    [InlineData("tip")]
    public void A_later_check_does_not_read_what_an_earlier_one_found(string hidden)
    {
        var b = new Bench();
        b.Hide(null);
        Assert.Equal(b.Eval(b.C("Q")), b.Reduce(b.Eval(b.Apps(b.C("pick"), b.Tip("Q")))));
        Assert.Equal(b.Eval(b.C("R")), b.Reduce(b.Eval(b.Apps(b.C("pick"), b.Tip("R")))));
        uint next = b.Eval(b.Apps(b.C("pick"), b.Tip("P")));
        b.Hide(hidden);
        Assert.Throws<InvalidOperationException>(() => b.Reduce(next));
        // The refusal leaves nothing behind that would answer the same question again.
        Assert.Throws<InvalidOperationException>(() => b.Reduce(next));
        b.Hide(null);
        Assert.Equal(b.Eval(b.C("P")), b.Reduce(next));
    }

    // Every way a check starts, and every way the environment can take a name back.
    [Fact]
    public void Every_check_starts_looking_again()
    {
        var b = new Bench();
        long At() => (long)b.Get("_lookupsFrom");
        long before = At();
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("d"), [], b.Prop, b.Apps(b.C("pick"), b.Tip("Q")));
#if DIESIS_PLACES
        Assert.True(At() > before);
#endif
        before = At();
        b.Checker.InvalidateEnvironmentCaches();
        Assert.True(At() > before);
        before = At();
        b.Checker.InvalidateSession();
        Assert.True(At() > before);
        before = At();
        b.Tc.AddInductive(new InductiveDecl(b.N("One"), [], b.Type0, 0, 0,
            [new ConstructorDecl(b.N("One.mk"), b.Arrow(b.Prop, b.C("One")))]), b.N("One.rec"));
        Assert.True(At() > before);
    }

    [Fact]
    public void A_kept_lookup_takes_the_same_steps_and_notes_the_same_places()
    {
        var b = new Bench();
        b.Hide(null);
        ExprId same = b.Lam(b.Prop, b.Arena.BVar(0)), other = b.Lam(b.C("Tree"), same);
        long Steps(string p, bool wrapped = false)
        {
            uint value = b.Eval(wrapped ? b.Apps(b.C("outer"), b.Tip(p), b.C("X"), same, other, same) : b.Apps(b.C("pick"), b.Tip(p)));
            long from = (long)b.Get("_fuelBurned");
            Assert.Equal(b.Eval(b.C(p)), b.Reduce(value));
            return (long)b.Get("_fuelBurned") - from;
        }
        long first = Steps("Q");
        Assert.Equal(first, Steps("R"));
        // One more definition is passed through, which counts as a step of its own.
        first = Steps("Q", wrapped: true);
        Assert.Equal(first, Steps("R", wrapped: true));

        object root = b.Root();
        Assert.Equal((long)b.Get("_lookupsFrom"), Of<long>(root, "CheckedAt"));
#if DIESIS_PLACES
        Assert.Equal(Math.Max(b.Place("Tree"), b.Place("Tree.rec")), Of<int>(root, "LatestRead"));
#endif
        object?[] arguments = [root, b.Eval(b.Tip("P")), 0];
        MethodInfo known = typeof(ValueChecker).GetMethod("KnownBranch", Hidden)!;
#if DIESIS_PLACES
        b.Set("_subtreeMaxOrder", -1);
#endif
        object? taken = known.Invoke(b.Checker, arguments);
        Assert.Same(((Array)Of<object>(root, "Branches")).GetValue(1), taken);
#if DIESIS_PLACES
        Assert.Equal(Math.Max(b.Place("Tree"), b.Place("tip")), (int)b.Get("_subtreeMaxOrder"));
#endif
        // Never taken, applied in part, or not a constructor.
        Assert.Null(known.Invoke(b.Checker, [root, b.Eval(b.Node("P")), 0]));
        Assert.Null(known.Invoke(b.Checker, [root, b.Eval(b.Lid("P")), 0]));
        Assert.Null(known.Invoke(b.Checker, [root, b.Eval(b.C("tip")), 0]));
        Assert.Null(known.Invoke(b.Checker, [root, b.Eval(b.C("last")), 0]));
        b.Hide(null);
        Assert.Null(known.Invoke(b.Checker, arguments));
    }

    // Pair (A : Type) with one constructor mk (p q : Prop). The parameter is not a field.
    [Fact]
    public void A_kept_branch_skips_the_parameters()
    {
        var b = new Bench();
        ExprArena a = b.Arena;
        ExprId Pair(ExprId of) => b.Apps(b.C("Pair"), of);
        b.Tc.AddInductive(new InductiveDecl(b.N("Pair"), [], b.Arrow(b.Type0, b.Type0), 1, 0,
            [new ConstructorDecl(b.N("Pair.mk"), b.Arrow(b.Type0, b.Arrow(b.Prop, b.Arrow(b.Prop, Pair(a.BVar(2))))))]), b.N("Pair.rec"));
        ExprId tree = b.C("Tree");
        // first (x : Pair Tree) : Prop := Pair.rec (fun p q => p) x
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("first"), [], b.Arrow(Pair(tree), b.Prop), b.Lam(Pair(tree),
            b.Apps(a.Const(b.N("Pair.rec"), [b.Levels.Literal(1)]), tree, b.Lam(Pair(tree), b.Prop),
                b.Lam(b.Prop, b.Lam(b.Prop, a.BVar(1))), a.BVar(0))));
        b.Hide(null);
        foreach ((string p, string q) in new[] { ("P", "Q"), ("Q", "R"), ("R", "P") })
            Assert.Equal(b.Eval(b.C(p)), b.Reduce(b.Eval(b.Apps(b.C("first"), b.Apps(b.C("Pair.mk"), tree, b.C(p), b.C(q))))));
    }

    // A body that calls a recursive function gives it its own arguments by their places.
    [Fact]
    public void A_body_gives_a_recursive_call_the_right_arguments()
    {
        var b = new Bench();
        ExprArena a = b.Arena;
        ExprId tree = b.C("Tree"), onTrees = b.Arrow(tree, b.Arrow(tree, b.Prop));
        // deep (t : Tree) : Prop := Tree.rec X (fun p => p) (fun l q ih => ih) (fun p => L) t
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("deep"), [], b.Arrow(tree, b.Prop), b.Lam(tree,
            b.Apps(a.Const(b.N("Tree.rec"), [b.Levels.Literal(1)]), b.Lam(tree, b.Prop), b.C("X"), b.Lam(b.Prop, a.BVar(0)),
                b.Lam(tree, b.Lam(b.Prop, b.Lam(b.Prop, a.BVar(0)))), b.Lam(b.Prop, b.C("L")), a.BVar(0))));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("ofFirst"), [], onTrees, b.Lam(tree, b.Lam(tree, b.Apps(b.C("deep"), a.BVar(1)))));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("ofSecond"), [], onTrees, b.Lam(tree, b.Lam(tree, b.Apps(b.C("deep"), a.BVar(0)))));
        b.Hide(null);
        foreach ((string p, string q) in new[] { ("P", "Q"), ("Q", "R"), ("R", "P") })
        {
            ExprId[] trees = [b.Apps(b.C("node"), b.Tip(p), b.C(q)), b.Apps(b.C("node"), b.Tip(q), b.C(p))];
            Assert.Equal(b.Eval(b.C(p)), b.Reduce(b.Eval(b.Apps(b.C("ofFirst"), trees))));
            Assert.Equal(b.Eval(b.C(q)), b.Reduce(b.Eval(b.Apps(b.C("ofSecond"), trees))));
        }
        foreach ((string name, int place) in new[] { ("ofFirst", 0), ("ofSecond", 1) })
        {
            object body = ((Array)b.Get("_casesBodies")).Cast<object>().Single(x => Of<ConstantInfo?>(x, "Owner")?.Name == b.N(name));
            Assert.Equal([place], Of<int[]>(body, "Places"));
        }
    }

    // What decides before the recursor is asked: a minor that may be constant, numerals, and
    // a minor that binds another number of hypotheses than the rule gives.
    [Fact]
    public void A_node_notes_what_its_recursor_allows()
    {
        var b = new Bench();
        b.Tc.AddInductive(new InductiveDecl(b.N("Coin"), [], b.Type0, 0, 0,
            [new ConstructorDecl(b.N("heads"), b.C("Coin")), new ConstructorDecl(b.N("tails"), b.C("Coin"))]), b.N("Coin.rec"));
        b.Tc.AddInductive(new InductiveDecl(b.N("Two"), [], b.Type0, 0, 0,
            [new ConstructorDecl(b.N("Two.mk"), b.Arrow(b.Prop, b.Arrow(b.Prop, b.C("Two"))))]), b.N("Two.rec"));
        void Choose(string name, string type, params ExprId[] minors)
        {
            ExprId t = b.C(type), rec = b.Arena.Const(b.N(type + ".rec"), [b.Levels.Literal(1)]);
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N(name), [], b.Arrow(t, b.Prop),
                b.Lam(t, b.Apps(b.Apps(rec, [b.Lam(t, b.Prop), .. minors]), b.Arena.BVar(0))));
        }
        Choose("toss", "Coin", b.C("P"), b.C("Q"));
        Choose("left", "Two", b.Lam(b.Prop, b.Lam(b.Prop, b.Arena.BVar(1))));
        b.Hide(null);
        Assert.Equal(b.Eval(b.C("Q")), b.Reduce(b.Eval(b.Apps(b.C("toss"), b.C("tails")))));
        Assert.Equal(b.Eval(b.C("P")), b.Reduce(b.Eval(b.Apps(b.C("left"), b.Apps(b.C("Two.mk"), b.C("P"), b.C("Q"))))));
        Assert.Equal(b.Eval(b.C("P")), b.Reduce(b.Eval(b.Apps(b.C("pick"), b.Node("P")))));
        object toss = b.Root("toss"), left = b.Root("left"), pick = b.Root();
        Assert.False(Of<bool>(toss, "OnNat") || Of<bool>(toss, "OnNatComparison") || Of<bool>(toss, "ConstantMinor"));
        Assert.True(Of<bool>(left, "ConstantMinor"));
        Assert.False(Of<bool>(pick, "ConstantMinor"));

        MethodInfo other = typeof(ValueChecker).GetMethod("OtherBinders", Hidden | BindingFlags.Static)!;
        bool Other(int c) => (bool)other.Invoke(null, [pick, Of<object>(pick, "Meta"), c])!;
        void Write(int c, int binders)
        {
            object branch = ((Array)Of<object>(pick, "Branches")).GetValue(c)!;
            branch.GetType().GetField("ExpectedRecBinders", Hidden)!.SetValue(branch, binders);
        }
        for (int c = 0; c < 4; c++) Assert.False(Other(c));
        // Without a binder count a rule with hypotheses is refused, and one without is not.
        Write(1, -1);
        Write(2, -1);
        Assert.False(Other(1));
        Assert.True(Other(2));
        Write(1, 2);
        Write(2, 2);
        Assert.True(Other(1));
        Assert.True(Other(2));
    }

    // Two definitions that write a record share a place in the table of such definitions.
    [Fact]
    public void Definitions_that_share_a_place_keep_their_own_fields()
    {
        var b = new Bench();
        b.Tc.AddInductive(new InductiveDecl(b.N("Two"), [], b.Type0, 0, 0,
            [new ConstructorDecl(b.N("Two.mk"), b.Arrow(b.Prop, b.Arrow(b.Prop, b.C("Two"))))]), b.N("Two.rec"));
        int places = ((Array)b.Get("_defProjs")).Length;
        NameId one = b.N("one"), other = one;
        for (int i = 0; other == one || (other.Value - one.Value) % places != 0; i++) other = b.N("name" + i);
        ExprId Record(string p, string q) => b.Lam(b.Prop, b.Apps(b.C("Two.mk"), b.C(p), b.C(q)));
        b.Tc.AddDeclaration(ConstantKind.Definition, one, [], b.Arrow(b.Prop, b.C("Two")), Record("P", "Q"));
        b.Tc.AddDeclaration(ConstantKind.Definition, other, [], b.Arrow(b.Prop, b.C("Two")), Record("R", "X"));
        b.Hide(null);
        uint Read(NameId from, uint field, string argument)
            => b.Reduce(b.Eval(b.Arena.Proj(b.N("Two"), field, b.Apps(b.Arena.Const(from, ReadOnlySpan<LevelId>.Empty), b.C(argument)))));
        foreach (string argument in new[] { "P", "Q", "R" })
        {
            Assert.Equal(b.Eval(b.C("P")), Read(one, 0, argument));
            Assert.Equal(b.Eval(b.C("R")), Read(other, 0, argument));
            Assert.Equal(b.Eval(b.C("Q")), Read(one, 1, argument));
            Assert.Equal(b.Eval(b.C("X")), Read(other, 1, argument));
        }
    }

    // The branch a constructor takes and the fields it gives, first looked up and then kept.
    [Fact]
    public void Kept_branches_do_not_mix()
    {
        var b = new Bench();
        b.Hide(null);
        foreach (string call in new[] { "pick", "over" })
            foreach (string p in new[] { "P", "Q", "R" })
            {
                ExprId Of(ExprId t) => call == "pick" ? b.Apps(b.C("pick"), t) : b.Apps(b.C("over"), t, b.C("last"));
                Assert.Equal(b.Eval(b.C(p)), b.Reduce(b.Eval(Of(b.Tip(p)))));
                Assert.Equal(b.Eval(b.C(p)), b.Reduce(b.Eval(Of(b.Node(p)))));
                Assert.Equal(b.Eval(b.C("X")), b.Reduce(b.Eval(Of(b.C("leaf")))));
                Assert.Equal(b.Eval(b.C("L")), b.Reduce(b.Eval(Of(b.Lid(p)))));
            }
        foreach ((string p, string q) in new[] { ("P", "Q"), ("Q", "P"), ("R", "Q") })
        {
            Assert.Equal(b.Eval(b.C(q)), b.Reduce(b.Eval(b.Apps(b.C("second"), b.Tip(p), b.Tip(q)))));
            Assert.Equal(b.Eval(b.C(q)), b.Reduce(b.Eval(b.Apps(b.C("second"), b.Tip(p), b.Apps(b.C("node"), b.Tip(q), b.C(p))))));
        }
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("q"), [], b.C("Q"), null);
        Assert.Throws<TypeCheckException>(() => b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("wrong"), [],
            b.Apps(b.C("pick"), b.Node("P")), b.C("q")));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("right"), [], b.Apps(b.C("pick"), b.Node("Q")), b.C("q"));
    }
}
