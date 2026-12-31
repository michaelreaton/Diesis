// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A comparison first asks whether both values are applications. Two applications go the common way,
/// all other pairs one of their own. Every answer here is compared with the reference checker, and
/// every pair that is equal has a neighbour that is not.
/// </summary>
public sealed class PairKindsTests
{
    private sealed class World
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        public ExprArena A { get; }
        public TypeChecker Tc { get; }
        public ExprId T { get; }

        public World(bool values)
        {
            A = new ExprArena(_levels, blockShift: 8);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("w"), UseValueChecker = values };
            ExprId prop = A.Sort(LevelArena.Zero), type = A.Sort(_levels.Literal(1));
            T = Axiom("T", type);
            foreach (string name in new[] { "a", "b", "c" }) Axiom(name, T);
            Axiom("f", Fun(T, T));
            Axiom("g", Fun(T, T, T));
            Axiom("g3", Fun(T, T, T, T));
            // Two structures that look the same, and one that holds a function.
            foreach (string name in new[] { "S", "Z" })
            {
                Structure(name, type, Fun(C(name), T, T));
                Axiom("one" + name, C(name));
                Axiom("of" + name, Fun(C(name), T));
            }
            Structure("H", type, Fun(C("H"), Fun(T, T)));
            Axiom("oneH", C("H"));
            Axiom("ofH", Fun(C("H"), T));
            // A proposition over a term with two proofs, and a function that takes one.
            Axiom("P", Fun(prop, T));
            foreach (string name in new[] { "h", "k" }) Axiom(name, Pi(T, App(C("P"), V(0))));
            Axiom("w", Pi(T, Pi(App(C("P"), V(0)), T)));
            // Definitions: one forgets an argument, one turns them round, one calls the first.
            Define("fst", Fun(T, T, T), Lam(T, Lam(T, V(1))));
            Define("flip", Fun(T, T, T), Lam(T, Lam(T, App(C("g"), V(0), V(1)))));
            Define("via", Fun(T, T, T), Lam(T, Lam(T, App(C("fst"), App(C("f"), V(1)), V(0)))));
        }

        public NameId N(string s) => _names.FromParts(s);
        public ExprId C(string s) => A.Const(N(s), []);
        public ExprId V(int i) => A.BVar((uint)i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId Read(string s, uint field, ExprId e) => A.Proj(N(s), field, e);
        public ExprId Fun(ExprId result, params ExprId[] from)
        {
            foreach (ExprId x in from) result = Pi(x, result);
            return result;
        }

        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        private void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        private void Structure(string name, ExprId type, ExprId make)
            => Tc.AddInductive(new InductiveDecl(N(name), [], type, 0, 0, [new ConstructorDecl(N("mk" + name), make)]), N("rec" + name));

        // Under a function of two arguments, a term and a record: g' : T -> T -> T, x : T, s : S.
        public ExprId Close(ExprId body) => Lam(Fun(T, T, T), Lam(T, Lam(C("S"), body)));
    }

    // A term of type T from a fixed sequence of choices. The one with the number wrongAt is made another way.
    private sealed class Maker(World w, int seed, int wrongAt)
    {
        private readonly Random _random = new(seed);
        private int _choices;
        public int Choices => _choices;

        private bool Wrong() => _choices++ == wrongAt;

        public ExprId Term(int depth)
        {
            if (depth == 0)
            {
                int leaf = _random.Next(5);
                if (Wrong()) leaf = (leaf + 1) % 5;
                return leaf switch { 0 => w.C("a"), 1 => w.C("b"), 2 => w.C("c"), _ => w.V(1) };
            }
            int form = _random.Next(12);
            switch (form)
            {
                case 0: return w.App(w.C("f"), Term(depth - 1));
                case 1: return w.App(w.C("g"), Term(depth - 1), Term(depth - 1));
                case 2: return w.App(w.C("g3"), Term(depth - 1), Term(0), Term(depth - 1));
                case 3: return w.App(w.V(2), Term(depth - 1), Term(depth - 1));
                case 4 or 5: return w.App(w.C("fst"), Term(depth - 1), Term(depth - 1));
                case 6: return w.App(w.C("flip"), Term(depth - 1), Term(depth - 1));
                case 7: return w.App(w.C("via"), Term(depth - 1), Term(depth - 1));
                case 8: return w.App(w.Read("H", 0, Holder(depth - 1)), Term(depth - 1));
                case 9:
                    ExprId about = Term(0);
                    return w.App(w.C("w"), about, w.App(w.C(Wrong() ? "h" : "k"), about));
                default:
                    string name = Wrong() ? "Z" : "S";
                    return w.Read(name, _random.Next(2) == 0 ^ Wrong() ? 0u : 1u, Record(name, depth - 1));
            }
        }

        private ExprId Holder(int depth) => _random.Next(3) switch
        {
            0 => w.C("oneH"),
            1 => w.App(w.C("ofH"), Term(depth)),
            _ => w.App(w.C("mkH"), w.App(w.C("g"), Term(depth))),
        };

        private ExprId Record(string name, int depth)
        {
            int form = _random.Next(4);
            ExprId x = Term(depth), y = Term(depth);
            return form switch
            {
                0 => w.C("one" + name),
                1 when name == "S" => w.V(0),
                2 => w.App(w.C("mk" + name), x, y),
                _ => w.App(w.C("of" + name), x),
            };
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Random_pairs_get_the_answer_of_the_reference(int part)
    {
        var values = new World(values: true);
        var reference = new World(values: false);
        int same = 0, other = 0, sameWithADifference = 0;
        for (int n = 0; n < 400; n++)
        {
            int seed = part * 1000 + n, depth = 1 + n % 4;
            var count = new Maker(values, seed, -1);
            count.Term(depth);
            var pick = new Random(seed);
            for (int k = 0; k < 4; k++)
            {
                // The same choices with one of them changed, or none.
                int wrongAt = k == 0 ? -1 : pick.Next(Math.Max(1, count.Choices));
                (ExprId, ExprId) Pair(World w)
                    => (w.Close(new Maker(w, seed, -1).Term(depth)), w.Close(new Maker(w, seed, wrongAt).Term(depth)));
                (ExprId x, ExprId y) = Pair(values);
                (ExprId p, ExprId q) = Pair(reference);
                bool expected = reference.Tc.IsDefEq(p, q);
                Assert.Equal(expected, values.Tc.IsDefEq(x, y));
                Assert.Equal(expected, values.Tc.IsDefEq(y, x));
                Assert.Equal(expected, values.Tc.IsDefEq(x, y));
                if (expected) same++; else other++;
                if (expected && x != y) sameWithADifference++;
            }
        }
        Assert.True(same > 300 && other > 300 && sameWithADifference > 40, $"{same}, {other}, {sameWithADifference}");
    }

    private static void Expect(bool equal, Func<World, ExprId> left, Func<World, ExprId> right)
    {
        foreach (bool values in new[] { true, false })
        {
            var w = new World(values);
            ExprId x = w.Close(left(w)), y = w.Close(right(w));
            for (int turn = 0; turn < 2; turn++)
            {
                Assert.Equal(equal, w.Tc.IsDefEq(x, y));
                Assert.Equal(equal, w.Tc.IsDefEq(y, x));
            }
        }
    }

    // Fields of records that nothing is known of.
    [Fact]
    public void Fields_are_equal_if_structure_field_and_record_are()
    {
        ExprId Of(World w, string name, string argument, string forgotten)
            => w.App(w.C("of" + name), w.App(w.C("fst"), w.C(argument), w.C(forgotten)));
        Expect(true, w => w.Read("S", 0, Of(w, "S", "a", "b")), w => w.Read("S", 0, Of(w, "S", "a", "c")));
        Expect(false, w => w.Read("S", 0, Of(w, "S", "a", "b")), w => w.Read("S", 0, Of(w, "S", "b", "b")));
        Expect(false, w => w.Read("S", 0, w.C("oneS")), w => w.Read("S", 1, w.C("oneS")));
        Expect(false, w => w.Read("S", 0, w.C("oneS")), w => w.Read("Z", 0, w.C("oneZ")));
        // No term has a type here, so only the name of the structure tells them apart.
        Expect(false, w => w.Read("S", 0, w.C("oneS")), w => w.Read("Z", 0, w.C("oneS")));
        Expect(false, w => w.Read("S", 0, w.V(0)), w => w.V(1));
        Expect(false, w => w.Read("S", 0, w.V(0)), w => w.App(w.C("f"), w.V(1)));
        Expect(true, w => w.Read("S", 0, w.App(w.C("mkS"), w.V(1), w.C("a"))), w => w.V(1));
    }

    // Every place of a spine is looked at once a difference was found, the first and the last too.
    [Theory]
    [InlineData("g3")]
    [InlineData("local")]
    public void A_difference_is_found_at_every_place(string head)
    {
        ExprId Spine(World w, params ExprId[] x)
            => head == "local" ? w.App(w.V(2), x[0], w.App(w.V(2), x[1], x[2])) : w.App(w.C(head), x);
        ExprId Hidden(World w, string x, string y) => w.App(w.C("fst"), w.C(x), w.C(y));
        for (int place = -1; place < 3; place++)
        {
            int at = place;
            // The arguments are written differently, so that none is equal at first sight.
            Expect(place < 0,
                w => Spine(w, Hidden(w, "a", "b"), Hidden(w, "b", "c"), Hidden(w, "c", "a")),
                w => Spine(w, at == 0 ? w.C("b") : w.C("a"), at == 1 ? w.C("c") : w.C("b"), at == 2 ? w.C("a") : w.C("c")));
        }
        Expect(false, w => w.App(w.C("g"), w.C("a"), w.C("b")), w => w.App(w.C("f"), w.C("a")));
        Expect(false, w => w.App(w.C("g"), w.C("a"), w.C("b")), w => w.App(w.V(2), w.C("a"), w.C("b")));
    }

    // Two calls of one definition with different arguments are unfolded before the answer is no.
    [Fact]
    public void Different_arguments_of_a_definition_do_not_make_it_different()
    {
        ExprId Call(World w, string definition, string x, string y) => w.App(w.C(definition), w.C(x), w.C(y));
        Expect(true, w => Call(w, "fst", "a", "b"), w => Call(w, "fst", "a", "c"));
        Expect(true, w => Call(w, "via", "a", "b"), w => Call(w, "via", "a", "c"));
        Expect(false, w => Call(w, "fst", "a", "b"), w => Call(w, "fst", "b", "b"));
        Expect(false, w => Call(w, "flip", "a", "b"), w => Call(w, "flip", "a", "c"));
        Expect(false, w => Call(w, "flip", "a", "b"), w => Call(w, "flip", "b", "a"));
        Expect(true, w => Call(w, "flip", "a", "b"), w => w.App(w.C("g"), w.C("b"), w.C("a")));
    }

    // Two proofs of one proposition are equal, what stands beside them has to be equal too.
    [Fact]
    public void Proofs_beside_other_arguments()
    {
        ExprId With(World w, string x, string proof) => w.App(w.C("w"), w.C(x), w.App(w.C(proof), w.C(x)));
        Expect(true, w => With(w, "a", "h"), w => With(w, "a", "k"));
        Expect(false, w => With(w, "a", "h"), w => With(w, "b", "h"));
        Expect(false, w => With(w, "a", "h"), w => With(w, "b", "k"));
    }

    // A comparison goes down with the values. Values as deep as these are made without going down,
    // so it is the comparison that meets the end of the stack. It has to stop there with a refusal.
    [Theory]
    [InlineData(1_000, true)]
    [InlineData(1_000_000, false)]
    public void A_comparison_stops_at_the_end_of_the_stack(int depth, bool fits)
    {
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        var w = new World(values: true);
        Assert.False(w.Tc.IsDefEq(w.C("a"), w.C("b")));
        ValueChecker checker = w.Tc.ValueCheckerForTesting!;
        checker.SetVisibilityForTesting(int.MaxValue);
        ValueStore store = checker.StoreForTesting;
        MethodInfo compare = typeof(ValueChecker).GetMethod("IsDefEq", hidden, [typeof(uint), typeof(uint)])!;
        MethodInfo claim = typeof(ValueChecker).GetMethod("ClaimStack", hidden)!;
        uint head = store.MkConstMono(w.N("f"));
        (uint X, uint Y) Deep(string left, string right)
        {
            uint x = store.MkConstMono(w.N(left)), y = store.MkConstMono(w.N(right));
            for (int i = 0; i < depth; i++) (x, y) = (store.MkApp1(head, x), store.MkApp1(head, y));
            return (x, y);
        }
        (uint u, uint v) = Deep("a", "b");
        object? answer = null;
        Exception? thrown = null;
        var thread = new Thread(() =>
        {
            // As every entry into the checker does: what was measured on the other thread says nothing here.
            claim.Invoke(checker, null);
            try { answer = compare.Invoke(checker, [u, v]); }
            catch (TargetInvocationException e) { thrown = e.InnerException; }
        }, maxStackSize: 1024 * 1024);
        thread.Start();
        thread.Join();
        if (fits)
        {
            Assert.Null(thrown);
            Assert.Equal(false, answer);
        }
        else
        {
            Assert.IsType<BudgetExceededException>(thrown);
            Assert.Contains("stack", thrown.Message, StringComparison.Ordinal);
        }
    }
}
