#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Structure eta leaves proof fields uncompared, functions that differ only in how they number
/// their captures compare just those, and unfolding that ends at one rigid head goes straight to
/// its arguments. None of them may change an answer, so every acceptance has a near miss.
/// </summary>
public sealed class Round30ConversionTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }
        public ExprId T { get; }

        private readonly bool _loaded;
        private bool _loading;
        private readonly List<Action> _afterLoad = [];

        /// <summary>
        /// With <paramref name="loaded"/>, terms belong to the loaded prefix of the arena, as those
        /// of an export do, and declarations wait for <see cref="EndLoad"/>.
        /// </summary>
        public Fixture(bool loaded = false)
        {
            _loaded = _loading = loaded;
            A = new ExprArena(Levels, blockShift: 8);
            if (loaded) A.BeginBulkLoad();
            Tc = new TypeChecker(Env, A) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(Levels.Literal(1));
            T = Ax("T", Type0);
            foreach (string n in new[] { "a", "b" }) Ax(n, T);
            Ax("P", Pi(T, Prop));
            Ax("Q", Pi(T, Type0));
            Ax("f", Pi(T, T));
        }

        public NameId N(string s) => Names.FromParts(s);
        // An export names each distinct term once. A bulk load does not look for repeats, so
        // share them here: a shortcut that compares terms by id would otherwise never succeed.
        private readonly Dictionary<object, ExprId> _shared = [];
        private ExprId Shared(object key, Func<ExprId> make)
        {
            if (!_shared.TryGetValue(key, out ExprId e)) _shared[key] = e = make();
            return e;
        }

        public ExprId C(string s) => Shared(s, () => A.Const(N(s), ReadOnlySpan<LevelId>.Empty));
        public ExprId V(uint i) => Shared(i, () => A.BVar(i));
        public ExprId Pi(ExprId d, ExprId b) => Shared(("pi", d, b), () => A.Forall(N("x"), d, b));
        public ExprId Lam(ExprId d, ExprId b) => Shared(("lam", d, b), () => A.Lam(N("x"), d, b));
        public ExprId App(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args)
            {
                ExprId head = fn;
                fn = Shared(("app", head, arg), () => A.App(head, arg));
            }
            return fn;
        }

        public ExprId Ax(string name, ExprId type)
        {
            Declare(() => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null));
            return C(name);
        }

        public ExprId Def(string name, ExprId type, ExprId value)
        {
            Declare(() => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value));
            return C(name);
        }

        public void Declare(Action declaration)
        {
            if (_loading) _afterLoad.Add(declaration);
            else declaration();
        }

        public void EndLoad()
        {
            if (_loaded)
            {
                int used = A.Count;
                while (A.Count % 256 != 0) A.BVar(0);
                A.EndBulkLoad();
                Assert.True(A.CompactLoadedBlocks());
                Assert.True(A.LoadedNodes.Length >= used);
            }
            _loading = false;
            foreach (Action declaration in _afterLoad) declaration();
        }

        private readonly Dictionary<ExprId, (ExprId Is, ExprId Holds)> _predicates = [];
        private readonly List<(bool Equal, ExprId Left, ExprId Right, ExprId Goal, ExprId Proof)> _cases = [];
        private int _checked;

        public void Same(ExprId type, ExprId left, ExprId right) => Case(true, type, left, right);
        public void Different(ExprId type, ExprId left, ExprId right) => Case(false, type, left, right);

        // A proof of Is left serves as a proof of Is right exactly when the two are equal.
        private void Case(bool equal, ExprId type, ExprId left, ExprId right)
        {
            if (!_predicates.TryGetValue(type, out var over))
            {
                int k = _predicates.Count;
                ExprId holds = Ax("Is" + k, Pi(type, Prop));
                _predicates[type] = over = (holds, Ax("is" + k, Pi(type, App(holds, V(0)))));
            }
            _cases.Add((equal, left, right, App(over.Is, right), App(over.Holds, left)));
            _cases.Add((equal, right, left, App(over.Is, left), App(over.Holds, right)));
        }

        /// <summary>Compares every pair twice, on its own and while a declaration is checked.</summary>
        public void Run()
        {
            EndLoad();
            for (int round = 0; round < 2; round++)
            {
                // Read the counters before a rejection can replace the checker.
                foreach (var c in _cases) Assert.Equal(c.Equal, Tc.IsDefEq(c.Left, c.Right));
                foreach (var c in _cases)
                    if (c.Equal) Tc.AddDeclaration(ConstantKind.Theorem, N("check" + _checked++), [], c.Goal, c.Proof);
                Walks = Math.Max(Walks, WalkNumber);
                NotCompared = Math.Max(NotCompared, Values.ProofArgumentsNotCompared);
                foreach (var c in _cases)
                    if (!c.Equal)
                        Assert.Throws<TypeCheckException>(() =>
                            Tc.AddDeclaration(ConstantKind.Theorem, N("check" + _checked++), [], c.Goal, c.Proof));
            }
        }

        /// <summary>How many walks compared two closures by the values they captured.</summary>
        public uint Walks { get; private set; }
        public long NotCompared { get; private set; }

        private static readonly FieldInfo WalkField =
            typeof(ValueChecker).GetField("_walk", BindingFlags.Instance | BindingFlags.NonPublic)!;

        public uint WalkNumber
        {
            get => (uint)WalkField.GetValue(Values)!;
            set => WalkField.SetValue(Values, value);
        }

        /// <summary>A structure in Type with one constructor <c>mk</c> of the given type.</summary>
        public void Structure(string name, uint fields, ExprId mkType)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Type0, 0, 0,
                [new ConstructorDecl(N("mk" + name), mkType)]), N("rec" + name));

        public ExprId Proj(string structure, uint field, ExprId e) => A.Proj(N(structure), field, e);
        public ValueChecker Values => Tc.ValueCheckerForTesting!;
    }

    // S = { val : T, ok : P val }
    [Fact]
    public void Structure_eta_accepts_another_proof_and_rejects_other_data()
    {
        var f = new Fixture();
        f.Structure("S", 2, f.Pi(f.T, f.Pi(f.App(f.C("P"), f.V(0)), f.C("S"))));
        ExprId type = f.C("S"), s = f.Ax("s", type), r = f.Ax("r", type), val = f.Proj("S", 0, s);
        ExprId other = f.Ax("other", f.App(f.C("P"), val)), atA = f.Ax("atA", f.App(f.C("P"), f.C("a")));
        f.Same(type, f.App(f.C("mkS"), val, other), s);
        f.Different(type, f.App(f.C("mkS"), f.C("a"), atA), s);
        f.Different(type, f.App(f.C("mkS"), f.Proj("S", 0, r), f.Proj("S", 1, r)), s);
        f.Run();
        Assert.True(f.NotCompared > 0);
    }

    [Fact]
    public void Structure_eta_still_compares_a_data_field_that_depends_on_an_earlier_one()
    {
        // D = { val : T, extra : Q val, ok : P val }. Only the last field is a proof.
        var f = new Fixture();
        f.Structure("D", 3, f.Pi(f.T, f.Pi(f.App(f.C("Q"), f.V(0)), f.Pi(f.App(f.C("P"), f.V(1)), f.C("D")))));
        ExprId type = f.C("D"), d = f.Ax("d", type);
        ExprId val = f.Proj("D", 0, d), extra = f.Proj("D", 1, d);
        ExprId proof = f.Ax("proof", f.App(f.C("P"), val)), data = f.Ax("data", f.App(f.C("Q"), val));
        f.Same(type, f.App(f.C("mkD"), val, extra, proof), d);
        f.Different(type, f.App(f.C("mkD"), val, data, proof), d);
        f.Run();
    }

    [Fact]
    public void Structure_eta_does_not_take_a_field_for_a_proof_because_its_type_is_a_variable()
    {
        // V = { sort : Type, val : sort, prop : Prop, ok : prop }. Only ok is a proof.
        var f = new Fixture();
        f.Tc.AddInductive(new InductiveDecl(f.N("V"), [], f.A.Sort(f.Levels.Literal(2)), 0, 0,
            [new ConstructorDecl(f.N("mkV"), f.Pi(f.Type0, f.Pi(f.V(0), f.Pi(f.Prop, f.Pi(f.V(0), f.C("V"))))))]), f.N("recV"));
        ExprId type = f.C("V"), v = f.Ax("v", type);
        ExprId sort = f.Proj("V", 0, v), val = f.Proj("V", 1, v), prop = f.Proj("V", 2, v);
        ExprId val2 = f.Ax("val2", sort), prop2 = f.Ax("prop2", f.Prop), ok2 = f.Ax("ok2", prop), ok3 = f.Ax("ok3", prop2);
        f.Same(type, f.App(f.C("mkV"), sort, val, prop, ok2), v);
        f.Different(type, f.App(f.C("mkV"), sort, val2, prop, ok2), v);
        f.Different(type, f.App(f.C("mkV"), sort, val, prop2, ok3), v);
        f.Run();
    }

    // fun z => h x y z, or the type (z : domain) -> h x y z, with the captured x and y numbered
    // either way round.
    private static ExprId Captures(Fixture f, ExprId fn, bool swapped, string first, string second, ExprId? typeOver = null)
    {
        ExprId call = f.App(fn, f.V(swapped ? 1u : 2u), f.V(swapped ? 2u : 1u), f.V(0));
        ExprId body = typeOver is { } domain ? f.Pi(domain, call) : f.Lam(f.T, call);
        ExprId closed = f.Lam(f.T, f.Lam(f.T, body));
        return swapped ? f.App(closed, f.C(second), f.C(first)) : f.App(closed, f.C(first), f.C(second));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Terms_that_number_their_captures_differently_compare_what_they_captured(bool loaded)
    {
        var f = new Fixture(loaded);
        ExprId h = f.Ax("h", f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.T))));
        ExprId r = f.Ax("R", f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.Type0))));
        ExprId t2 = f.Def("T2", f.Type0, f.T), u = f.Ax("U", f.Type0);
        ExprId w = f.Ax("W", f.Pi(f.T, f.Pi(f.T, f.Pi(u, f.Type0))));
        foreach (ExprId? over in new ExprId?[] { null, f.T })
        {
            ExprId fn = over is null ? h : r, type = over is null ? f.Pi(f.T, f.T) : f.Type0;
            f.Same(type, Captures(f, fn, false, "a", "b", over), Captures(f, fn, true, "a", "b", over));
            f.Different(type, Captures(f, fn, false, "a", "b", over), Captures(f, fn, true, "b", "a", over));
            f.Different(type, Captures(f, fn, false, "a", "b", over), Captures(f, fn, true, "a", "a", over));
            f.Same(type, Captures(f, fn, false, "b", "b", over), Captures(f, fn, true, "b", "b", over));
        }
        f.Same(f.Type0, Captures(f, r, false, "a", "b", f.T), Captures(f, r, true, "a", "b", t2));
        f.Different(f.Type0, Captures(f, r, false, "a", "b", f.T), Captures(f, w, true, "a", "b", u));
        // The bodies line up, so only the domains can tell these apart.
        ExprId unused = f.Lam(f.T, f.Pi(f.T, f.App(r, f.V(1), f.V(1), f.V(1))));
        ExprId unusedU = f.Lam(f.T, f.Lam(f.T, f.Pi(u, f.App(r, f.V(2), f.V(2), f.V(2)))));
        f.Different(f.Type0, f.App(unused, f.C("a")), f.App(unusedU, f.C("a"), f.C("b")));
        f.Run();
        Assert.Equal(loaded, f.Walks > 0);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void One_captured_variable_may_stand_for_two_only_when_both_hold_the_same_value(bool loaded)
    {
        var f = new Fixture(loaded);
        ExprId h = f.Ax("h", f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.T))));
        // fun z => h x x z against fun z => h x y z.
        ExprId once = f.Lam(f.T, f.Lam(f.T, f.App(h, f.V(1), f.V(1), f.V(0))));
        ExprId twice = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(h, f.V(2), f.V(1), f.V(0)))));
        ExprId a = f.C("a"), b = f.C("b"), one = f.Pi(f.T, f.T), two = f.Pi(f.T, one);
        // A bound variable never lines up with a captured one, not even one with its type.
        ExprId bound = f.Lam(f.T, f.Lam(f.T, f.App(h, f.V(0), f.V(1), f.V(0))));
        // One binder further in, fun z w => h x w z against fun z w => h x z w.
        ExprId deep = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(h, f.V(2), f.V(0), f.V(1)))));
        ExprId deeper = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(h, f.V(3), f.V(1), f.V(0))))));
        ExprId deepSame = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(h, f.V(3), f.V(0), f.V(1))))));
        f.Same(one, f.App(once, a), f.App(twice, a, a));
        f.Different(one, f.App(once, a), f.App(twice, a, b));
        f.Different(one, f.App(once, b), f.App(twice, a, b));
        f.Different(one, f.App(once, a), f.App(bound, a));
        f.Same(two, f.App(deep, a), f.App(deepSame, a, b));
        f.Different(two, f.App(deep, a), f.App(deeper, a, b));
        f.Different(two, f.App(deep, b), f.App(deepSame, a, b));
        f.Run();
        Assert.Equal(loaded, f.Walks > 0);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void One_subterm_on_both_sides_is_equal_only_under_equal_captures(bool loaded)
    {
        var f = new Fixture(loaded);
        ExprId r = f.Ax("R", f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.Type0)))), h = f.Ax("h", f.Pi(f.T, f.Pi(f.T, f.T)));
        // (z : T) -> R (f x) (h y x) z against (z : T) -> R (f x) (h x y) z. Swapping the values of
        // x and y lines up everything but f x, which is the same syntax on both sides.
        ExprId fx = f.App(f.C("f"), f.V(2));
        ExprId Applied(ExprId second, string x, string y)
            => f.App(f.Lam(f.T, f.Lam(f.T, f.Pi(f.T, f.App(r, fx, second, f.V(0))))), f.C(x), f.C(y));
        ExprId yx = f.App(h, f.V(1), f.V(2)), xy = f.App(h, f.V(2), f.V(1));
        f.Different(f.Type0, Applied(yx, "a", "b"), Applied(xy, "b", "a"));
        f.Same(f.Type0, Applied(yx, "a", "a"), Applied(xy, "a", "a"));

        // (z : T) (w : Q y) -> R x y z against (z : T) (w : Q y) -> R y x z, where the domain is the
        // same syntax on both sides and lies outside the scope of w.
        ExprId qy = f.App(f.C("Q"), f.V(1));
        ExprId Bound(uint first, uint second, string x, string y)
            => f.App(f.Lam(f.T, f.Lam(f.T, f.Pi(f.T, f.Pi(qy, f.App(r, f.V(first), f.V(second), f.V(1)))))), f.C(x), f.C(y));
        f.Different(f.Type0, Bound(3, 2, "a", "b"), Bound(2, 3, "b", "a"));
        f.Same(f.Type0, Bound(3, 2, "b", "b"), Bound(2, 3, "b", "b"));
        f.Run();
        Assert.Equal(loaded, f.Walks > 0);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Captures_that_line_up_do_not_hide_a_different_universe(bool loaded)
    {
        var f = new Fixture(loaded);
        NameId v = f.N("v");
        LevelId param = f.Levels.Param(v), zero = LevelArena.Zero, one = f.Levels.Literal(1);
        ExprId type = f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.T))), fn = f.Pi(f.T, f.T);
        ExprId open = f.A.Const(f.N("hv"), [param]);
        ExprId forward = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(open, f.V(2), f.V(1), f.V(0)))));
        ExprId backward = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(open, f.V(1), f.V(2), f.V(0)))));
        f.Declare(() => f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hv"), [v], type, null));
        f.Declare(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.N("forward"), [v], type, forward));
        f.Declare(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.N("backward"), [v], type, backward));
        ExprId Forward(LevelId l) => f.App(f.A.Const(f.N("forward"), [l]), f.C("a"), f.C("b"));
        ExprId Backward(LevelId l) => f.App(f.A.Const(f.N("backward"), [l]), f.C("b"), f.C("a"));
        f.Same(fn, Forward(zero), Backward(zero));
        f.Same(fn, Forward(one), Backward(one));
        f.Different(fn, Forward(zero), Backward(one));
        f.Different(fn, Forward(one), Backward(zero));
        f.Run();
        Assert.Equal(loaded, f.Walks > 0);
    }

    // fun z => k (h x y) (fun w => ...) and its twin that takes x and y in the other order.
    private static (ExprId Forward, ExprId Backward, ExprId Type) MetPairs(Fixture f, bool again)
    {
        ExprId h = f.Ax("h", f.Pi(f.T, f.Pi(f.T, f.T)));
        ExprId k = f.Ax("k", f.Pi(f.T, f.Pi(f.Pi(f.T, f.T), f.T)));
        ExprId Closed(ExprId pair)
        {
            ExprId inner = f.Lam(f.T, again ? f.App(f.C("f"), pair) : f.V(0));
            return f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(k, pair, inner))));
        }
        return (Closed(f.App(h, f.V(2), f.V(1))), Closed(f.App(h, f.V(1), f.V(2))), f.Pi(f.T, f.T));
    }

    [Fact]
    public void A_pair_met_in_one_walk_is_compared_again_in_the_next()
    {
        var f = new Fixture(loaded: true);
        var (forward, backward, type) = MetPairs(f, again: false);
        ExprId a = f.C("a"), b = f.C("b");
        // The same two terms each time, first where every capture agrees.
        f.Same(type, f.App(forward, a, b), f.App(backward, b, a));
        f.Different(type, f.App(forward, a, b), f.App(backward, a, b));
        f.Run();
        Assert.True(f.Walks > 1);
    }

    [Fact]
    public void A_pair_met_outside_a_binder_is_compared_again_inside_it()
    {
        var f = new Fixture(loaded: true);
        var (forward, backward, type) = MetPairs(f, again: true);
        // h x y and h y x agree outside. Inside, the same syntax reads h y z and h z y.
        f.Different(type, f.App(forward, f.C("a"), f.C("b")), f.App(backward, f.C("b"), f.C("a")));
        f.Run();
        Assert.True(f.Walks > 0);
    }

    [Fact]
    public void Pairs_met_before_the_walk_number_wraps_are_forgotten()
    {
        var f = new Fixture(loaded: true);
        var (forward, backward, type) = MetPairs(f, again: false);
        ExprId a = f.C("a"), b = f.C("b");
        ExprId holds = f.Ax("Is", f.Pi(type, f.Prop)), proof = f.Ax("is", f.Pi(type, f.App(holds, f.V(0))));
        ExprId left = f.App(proof, f.App(forward, a, b));
        ExprId same = f.App(holds, f.App(backward, b, a)), other = f.App(holds, f.App(backward, a, b));
        f.EndLoad();
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("same"), [], same, left);
        Assert.Equal(1u, f.WalkNumber);
        f.WalkNumber = uint.MaxValue;
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("other"), [], other, left));
    }

    [Fact]
    public void Pairs_that_share_a_slot_are_each_compared()
    {
        // More pairs than the table has slots, so some must share one. Each in turn is wrong.
        const int Pairs = 70;
        var f = new Fixture(loaded: true);
        ExprId g = f.Ax("g", f.Pi(f.T, f.Pi(f.T, f.T))), type = f.Pi(f.T, f.T);
        var heads = new ExprId[Pairs];
        for (int i = 0; i < Pairs; i++) heads[i] = f.Ax("h" + i, f.Pi(f.T, f.Pi(f.T, f.T)));
        ExprId Chain(bool swapped, int wrong)
        {
            ExprId e = f.V(0);
            for (int i = 0; i < Pairs; i++)
            {
                bool flip = swapped != (i == wrong);
                e = f.App(g, f.App(heads[i], f.V(flip ? 1u : 2u), f.V(flip ? 2u : 1u)), e);
            }
            ExprId closed = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, e)));
            return swapped ? f.App(closed, f.C("b"), f.C("a")) : f.App(closed, f.C("a"), f.C("b"));
        }
        ExprId forward = Chain(false, -1);
        f.Same(type, forward, Chain(true, -1));
        for (int wrong = 0; wrong < Pairs; wrong++) f.Different(type, forward, Chain(true, wrong));
        f.Run();
        Assert.True(f.Walks > Pairs);
    }

    [Fact]
    public void A_closure_past_what_one_walk_holds_is_compared_in_full()
    {
        var f = new Fixture(loaded: true);
        ExprId h = f.Ax("h", f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.T)))), type = f.Pi(f.T, f.T);
        // A chain of arguments longer than the budget of one walk.
        ExprId Deep(bool swapped, string first, string second)
        {
            ExprId e = f.V(0);
            for (int i = 0; i < 300; i++) e = f.App(h, f.V(swapped ? 1u : 2u), f.V(swapped ? 2u : 1u), e);
            ExprId closed = f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, e)));
            return swapped ? f.App(closed, f.C(second), f.C(first)) : f.App(closed, f.C(first), f.C(second));
        }
        // Ten captures in opposite orders. One can be made wrong without changing the set.
        ExprId Many(bool reversed, bool wrong)
        {
            ExprId e = f.V(0);
            for (uint i = 1; i <= 10; i++) e = f.App(h, f.V(reversed ? 11 - i : i), f.V(reversed ? 11 - i : i), e);
            e = f.Lam(f.T, e);
            for (int i = 0; i < 10; i++) e = f.Lam(f.T, e);
            var args = new ExprId[10];
            for (int i = 0; i < 10; i++)
            {
                bool isA = (reversed ? 9 - i : i) % 3 == 0;
                args[i] = f.C(isA != (wrong && i == 4) ? "a" : "b");
            }
            return f.App(e, args);
        }
        f.Same(type, Deep(false, "a", "b"), Deep(true, "a", "b"));
        f.Different(type, Deep(false, "a", "b"), Deep(true, "b", "a"));
        f.Same(type, Many(false, false), Many(true, false));
        f.Different(type, Many(false, false), Many(true, true));
        // More variables than the arena describes exactly: only the last two are used.
        ExprId Far(bool swapped, string first, string second)
        {
            ExprId e = f.Lam(f.T, f.App(h, f.V(swapped ? 40u : 41u), f.V(swapped ? 41u : 40u), f.V(0)));
            for (int i = 0; i < 41; i++) e = f.Lam(f.T, e);
            var args = new ExprId[41];
            Array.Fill(args, f.C("a"));
            args[0] = f.C(swapped ? second : first);
            args[1] = f.C(swapped ? first : second);
            return f.App(e, args);
        }
        f.Same(type, Far(false, "a", "b"), Far(true, "a", "b"));
        f.Different(type, Far(false, "a", "b"), Far(true, "b", "a"));
        f.Run();
    }

    [Theory]
    [InlineData(29)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    public void A_capture_at_the_edge_of_the_support_mask_is_still_compared(int binders)
    {
        // The arena keeps one bit for each of the first 31 variables. A variable past them that
        // moves back into range under a binder leaves its own bit unset, so the outermost
        // argument here is one a mask may leave out. Only that argument differs.
        var f = new Fixture(loaded: true);
        ExprId h = f.Ax("h", f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.T)))), type = f.Pi(f.T, f.T);
        ExprId Edge(string outermost, uint second, bool deep)
        {
            uint last = (uint)binders;
            ExprId call = deep
                ? f.App(f.Lam(f.T, f.App(h, f.V(last + 1), f.V(second + 1), f.V(1))), f.V(0))
                : f.App(h, f.V(last), f.V(second), f.V(0));
            ExprId e = f.Lam(f.T, call);
            for (int i = 0; i < binders; i++) e = f.Lam(f.T, e);
            var args = new ExprId[binders];
            Array.Fill(args, f.C("b"));
            args[0] = f.C(outermost);
            return f.App(e, args);
        }
        foreach (bool deep in new[] { false, true })
        {
            f.Same(type, Edge("a", 5, deep), Edge("a", 6, deep));
            f.Different(type, Edge("a", 5, deep), Edge("b", 6, deep));
        }
        f.Run();
    }

    [Fact]
    public void Two_abbreviations_that_end_at_one_rigid_head_compare_its_arguments()
    {
        var f = new Fixture();
        ExprId a = f.C("a"), b = f.C("b");
        f.Structure("Pair", 2, f.Pi(f.T, f.Pi(f.T, f.C("Pair"))));
        f.Structure("One", 0, f.C("One"));
        f.Def("g", f.Pi(f.T, f.T), f.Lam(f.T, f.App(f.C("f"), f.V(0))));
        ExprId Unfolds(string name, ExprId type, ExprId body) => f.Def(name, f.Pi(f.T, type), f.Lam(f.T, body));
        ExprId F(ExprId x) => f.App(f.C("f"), x);
        ExprId G(ExprId x) => f.App(f.C("g"), x);
        ExprId type1 = Unfolds("type1", f.Type0, f.App(f.C("Q"), F(f.V(0))));
        ExprId type2 = Unfolds("type2", f.Type0, f.App(f.C("Q"), G(f.V(0))));
        f.Same(f.Type0, f.App(type1, a), f.App(type2, a));
        f.Different(f.Type0, f.App(type1, a), f.App(type2, b));

        ExprId pair = f.C("Pair"), mk = f.C("mkPair");
        ExprId pair1 = Unfolds("pair1", pair, f.App(mk, f.V(0), F(f.V(0))));
        ExprId pair2 = Unfolds("pair2", pair, f.App(mk, f.V(0), G(f.V(0))));
        ExprId pair3 = Unfolds("pair3", pair, f.App(mk, f.V(0), f.V(0)));
        f.Same(pair, f.App(pair1, a), f.App(pair2, a));
        f.Different(pair, f.App(pair1, a), f.App(pair2, b));
        f.Different(pair, f.App(pair1, a), f.App(pair3, a));

        // Different arguments to one rigid head are still equal in a type with one value.
        ExprId one = f.C("One"), unit = f.Ax("unit", f.Pi(f.T, one)), many = f.Ax("many", f.Pi(f.T, f.T));
        f.Same(one, f.App(Unfolds("unit1", one, f.App(unit, f.V(0))), a), f.App(Unfolds("unit2", one, f.App(unit, F(f.V(0)))), b));
        ExprId many1 = Unfolds("many1", f.T, f.App(many, f.V(0))), many2 = Unfolds("many2", f.T, f.App(many, F(f.V(0))));
        f.Different(f.T, f.App(many1, a), f.App(many2, b));
        f.Same(f.T, f.App(many1, F(a)), f.App(many2, a));
        f.Run();
    }

    [Fact]
    public void Proofs_from_two_abbreviations_are_equal_exactly_when_their_types_are()
    {
        var f = new Fixture();
        ExprId a = f.C("a"), b = f.C("b"), always = f.Ax("Always", f.Prop);
        ExprId how = f.Ax("how", f.Pi(f.T, always)), each = f.Ax("each", f.Pi(f.T, f.App(f.C("P"), f.V(0))));
        ExprId fx = f.App(f.C("f"), f.V(0)), fa = f.App(f.C("f"), a);
        ExprId how1 = f.Def("how1", f.Pi(f.T, always), f.Lam(f.T, f.App(how, f.V(0))));
        ExprId how2 = f.Def("how2", f.Pi(f.T, always), f.Lam(f.T, f.App(how, fx)));
        ExprId each1 = f.Def("each1", f.Pi(f.T, f.App(f.C("P"), f.V(0))), f.Lam(f.T, f.App(each, f.V(0))));
        ExprId each2 = f.Def("each2", f.Pi(f.T, f.App(f.C("P"), fx)), f.Lam(f.T, f.App(each, fx)));
        f.Same(always, f.App(how1, a), f.App(how2, b));
        f.Same(f.App(f.C("P"), fa), f.App(each1, fa), f.App(each2, a));
        f.EndLoad();
        Assert.False(f.Tc.IsDefEq(f.App(each1, a), f.App(each2, a)));
        f.Run();
    }
}
#endif
