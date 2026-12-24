// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A judgment made under one list of universe parameters is used again under others. It may only be
/// used where every parameter it names is declared, whatever lists it was used under before.
/// </summary>
public sealed class DeclaredNamesReuseTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        // T : Type, k.{a} : T -> T, m.{a} : T^4 -> T, h.{a} : (T -> T) -> T,
        // P : T -> T -> Prop, r : (x : T) -> P x x.
        public World(bool value)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = value };
            NameId[] a = [N("a")];
            Tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], Arena.Sort(Levels.Literal(1)), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("S"), [], Arena.Sort(Levels.Literal(1)), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("k"), a, Pis(1), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("m"), a, Pis(4), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("h"), a, Arena.Forall(N("f"), Pis(1), T), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], Arena.Forall(N("x"), T, Arena.Forall(N("y"), T, Arena.Sort(LevelArena.Zero))), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("r"), [], Arena.Forall(N("x"), T, App(C("P"), V(0), V(0))), null);
        }

        public ValueChecker Checker => Tc.ValueCheckerForTesting!;
        public NameId N(string s) => Names.FromParts(s);
        public LevelId P(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(int i) => Arena.BVar((uint)i);
        public ExprId T => C("T");
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = Arena.App(f, x);
            return f;
        }

        public ExprId Pis(int n)
        {
            ExprId e = T;
            for (int i = 0; i < n; i++) e = Arena.Forall(N("x"), T, e);
            return e;
        }

        public ExprId Lams(int n, ExprId e)
        {
            for (int i = 0; i < n; i++) e = Arena.Lam(N("x"), T, e);
            return e;
        }

        private int _next;

        public void Expect(bool good, string what, ExprId body, params string[] parameters)
            => Expect(good, what, Pis(4), Lams(4, body), parameters);

        public void Expect(bool good, string what, ExprId type, ExprId value, params string[] parameters)
        {
            NameId name = N($"d{_next++}");
            Exception? thrown = Record.Exception(() => Tc.AddDeclaration(
                ConstantKind.Definition, name, Array.ConvertAll(parameters, N), type, value));
            Assert.True(good ? thrown is null : thrown is TypeCheckException, $"{what}, good={good}: {thrown}");
            Assert.Equal(good, Env.Contains(name));
        }
    }

    private static ExprId Term(World w, string shape, LevelId level) => shape switch
    {
        "staged" => w.App(w.C("m", level), w.V(3), w.V(2), w.V(1), w.V(0)),
        "graph" => w.App(w.C("k", level), w.V(0)),
        "nested" => w.App(w.C("k", LevelArena.Zero), w.App(w.C("m", LevelArena.Zero), w.V(0), w.V(1), w.V(2), w.App(w.C("k", level), w.V(3)))),
        "closed" => w.App(w.C("h", level), w.C("k", level)),
        "function" => w.App(w.C("h", LevelArena.Zero), w.Arena.Lam(w.N("y"), w.T, w.App(w.C("k", level), w.V(0)))),
        "sort" => w.App(w.Arena.Lam(w.N("A"), w.Arena.Sort(w.Levels.Succ(w.Levels.Succ(level))), w.V(1)), w.Arena.Sort(w.Levels.Succ(level))),
        _ => throw new ArgumentException(shape),
    };

    public static TheoryData<bool, string> Shapes()
    {
        var data = new TheoryData<bool, string>();
        foreach (bool value in new[] { true, false })
            foreach (string shape in new[] { "staged", "graph", "nested", "closed", "function", "sort" })
                data.Add(value, shape);
        return data;
    }

    // Lists with and without the names of the term take turns, and each without one is refused.
    [Theory]
    [MemberData(nameof(Shapes))]
    public void A_judgment_needs_its_own_names_under_every_list(bool value, string shape)
    {
        var w = new World(value);
        foreach (var (level, needs) in new[] { (w.P("u"), new[] { "u" }), (w.Levels.Max(w.P("u"), w.P("s")), new[] { "u", "s" }) })
        {
            ExprId term = Term(w, shape, level);
            for (int round = 0; round < 3; round++)
                foreach (string[] list in new string[][]
                    { ["u", "s", "v"], ["w", "u", "s"], ["v"], ["w", "v"], ["s", "x", "u"], ["u"], ["s"], [], ["v", "w", "x"], ["x", "s"], ["u", "x"] })
                    w.Expect(needs.All(list.Contains), $"{shape} under [{string.Join(' ', list)}]", term, list);
        }
    }

    // Two terms checked under [u v] meet different second lists one after the other. What holds
    // for the first one is no answer for the second one.
    [Theory]
    [MemberData(nameof(Shapes))]
    public void Two_judgments_of_one_list_need_different_names(bool value, string shape)
    {
        var w = new World(value);
        ExprId u = Term(w, shape, w.P("u")), v = Term(w, shape, w.P("v"));
        for (int i = 0; i < 2; i++) { w.Expect(true, "u", u, "u", "v"); w.Expect(true, "v", v, "u", "v"); }
        w.Expect(true, "u in u x", u, "u", "x");
        w.Expect(true, "v in v x", v, "v", "x");
        w.Expect(false, "v in u", v, "u");
        w.Expect(true, "v in v", v, "v");
        w.Expect(false, "u in v", u, "v");
        w.Expect(true, "u in u", u, "u");
    }

    // Names behind the 63rd have no bit of their own.
    [Theory]
    [MemberData(nameof(Shapes))]
    public void Names_without_a_bit_are_told_apart_by_name(bool value, string shape)
    {
        var w = new World(value);
        string[] many = [.. Enumerable.Range(0, 70).Select(i => $"p{i}")];
        w.Expect(true, "takes the bits", Term(w, "graph", LevelArena.Zero), many);
        ExprId term = Term(w, shape, w.P("p68"));
        for (int round = 0; round < 2; round++)
        {
            w.Expect(true, "first", term, "p68", "p69");
            w.Expect(true, "second", term, "p67", "p68");
            w.Expect(false, "p69 alone", term, "p69");
            w.Expect(false, "p67 and p69", term, "p67", "p69");
            w.Expect(false, "all others", term, [.. many.Where(p => p != "p68")]);
            w.Expect(true, "all", term, many);
        }
    }

    // The numbers of the lists start again with a session, so the second one gives the numbers of
    // the first to other names.
    [Theory]
    [MemberData(nameof(Shapes))]
    public void The_lists_of_an_earlier_session_are_forgotten(bool value, string shape)
    {
        var w = new World(value);
        void Restart() { if (value) w.Checker.InvalidateSession(); }
        Restart();
        ExprId u = Term(w, shape, w.P("u"));
        w.Expect(true, "u v", u, "u", "v");
        w.Expect(true, "u v again", u, "u", "v");
        w.Expect(true, "u w", u, "u", "w");
        Restart();
        ExprId a = Term(w, shape, w.P("a"));
        w.Expect(true, "a b", a, "a", "b");
        w.Expect(true, "a b again", a, "a", "b");
        w.Expect(true, "a c", a, "a", "c");
        w.Expect(false, "b", a, "b");
        w.Expect(false, "b again", a, "b");
        w.Expect(true, "a", a, "a");
    }

#if DIESIS_V5
    // With one slot every list takes the slot of the one before.
    [Theory]
    [InlineData("graph")]
    [InlineData("nested")]
    [InlineData("closed")]
    public void Lists_that_share_a_slot_do_not_vouch_for_each_other(string shape)
    {
        var w = new World(true);
        w.Expect(true, "opens the session", Term(w, shape, LevelArena.Zero));
        FieldInfo table = typeof(ValueChecker).GetField("_checkedLists", Hidden)!;
        table.SetValue(w.Checker, Array.CreateInstance(table.FieldType.GetElementType()!, 1));
        ExprId u = Term(w, shape, w.P("u")), v = Term(w, shape, w.P("v"));
        for (int round = 0; round < 3; round++)
        {
            w.Expect(true, "u in u v", u, "u", "v");
            w.Expect(true, "v in u v", v, "u", "v");
            w.Expect(true, "u in u x", u, "u", "x");
            w.Expect(false, "v in u x", v, "u", "x");
            w.Expect(false, "u in v x", u, "v", "x");
            w.Expect(true, "v in v x", v, "v", "x");
        }
        Assert.True(((Array)table.GetValue(w.Checker)!).Length == 1);
    }
#endif

    // Two binders are one local only when they are the same binder: P x y has a proof r x exactly
    // where x is y. The binders before, between and behind them have T or S as their domain.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void No_two_binders_of_one_domain_become_one_local(bool value)
    {
        var w = new World(value);
        foreach (int binders in new[] { 2, 7, 8, 9, 16, 17, 33, 63, 64, 65, 70 })
            foreach (int every in new[] { 1, 3 })
            {
                bool IsT(int at) => every == 1 || at % every != 1;
                int last = binders - 1;
                while (!IsT(last)) last--;
                int first = 0, middle = last / 2;
                while (!IsT(middle)) middle--;
                foreach (var (x, y) in new[] { (last, last), (first, first), (first, last), (last, first), (middle, last), (middle, middle), (first, middle) })
                {
                    ExprId type = w.App(w.C("P"), w.V(binders - 1 - x), w.V(binders - 1 - y));
                    ExprId proof = w.App(w.C("r"), w.V(binders - 1 - x));
                    for (int at = binders - 1; at >= 0; at--)
                    {
                        type = w.Arena.Forall(w.N("x"), IsT(at) ? w.T : w.C("S"), type);
                        proof = w.Arena.Lam(w.N("x"), IsT(at) ? w.T : w.C("S"), proof);
                    }
                    w.Expect(x == y, $"{binders} binders, {x} and {y}, every {every}", type, proof);
                }
            }
    }

    // g n counts n down and gives its start: long enough for the scratch stores, which right and
    // wrong claims of a session use in turn.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Scratch_stores_carry_nothing_over(bool value)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, a) { MotiveUniverse = names.FromParts("u"), UseValueChecker = value };
        TestBuiltins b = TestBuiltins.Reserve(names, a, tc).AddNat().AddBool();
        NameId N(string s) => names.FromParts(s);
        ExprId C(string s) => a.Const(N(s), []);
        LevelId one = levels.Literal(1);
        ExprId Claim(ExprId x, ExprId y) => a.App(a.App(C("P"), x), y);
        tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], a.Forall(N("x"), b.Nat, a.Forall(N("y"), b.Nat, a.Sort(LevelArena.Zero))), null);
        tc.AddDeclaration(ConstantKind.Axiom, N("r"), [], a.Forall(N("x"), b.Nat, Claim(a.BVar(0), a.BVar(0))), null);
        void Define(string name, ExprId start) => tc.AddDeclaration(ConstantKind.Definition, N(name), [], b.Arrow(b.Nat, b.Nat),
            a.Lam(N("n"), b.Nat, a.App(a.App(a.App(a.App(a.Const(b.NatRec, [one]), a.Lam(N("_"), b.Nat, b.Nat)), start),
                a.Lam(N("_"), b.Nat, a.Lam(N("ih"), b.Nat, a.BVar(0)))), a.BVar(0))));
        tc.AddDeclaration(ConstantKind.Definition, N("fn"), [], b.Arrow(b.Nat, b.Nat), a.Lam(N("x"), b.Nat, b.Succ(a.BVar(0))));
        for (int i = 0; i < 4; i++) Define($"g{i}", a.App(C("fn"), a.NatLit((ulong)i)));

        int next = 0;
        void Expect(int which, int steps, ulong answer)
        {
            bool good = answer == (ulong)which + 1;
            NameId name = N($"t{next++}");
            Exception? thrown = Record.Exception(() => tc.AddDeclaration(ConstantKind.Theorem, name, [],
                Claim(a.App(C($"g{which}"), a.NatLit((ulong)steps)), a.NatLit(answer)), a.App(C("r"), a.NatLit(answer))));
            Assert.True(good ? thrown is null : thrown is TypeCheckException, $"g{which} {steps} = {answer}, good={good}: {thrown}");
            Assert.Equal(good, env.Contains(name));
        }

        for (int session = 0; session < 3; session++)
        {
            for (int i = 0; i < 8; i++) Expect(i % 4, 20_000 + i, (ulong)(i % 4) + 1);
            // A refusal ends the session.
            for (int i = 0; i < 4; i++)
            {
                Expect(i, 20_000 + i, (ulong)((i + 1) % 4) + 1);
                Expect(i, 20_000 + i, (ulong)i + 1);
                Expect(i, 20_000 + i, 0);
            }
            if (value) tc.ValueCheckerForTesting!.InvalidateSession();
        }
    }
}
