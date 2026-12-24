// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The bookkeeping of open binders and of checks nobody needs a value of. Variables of one
/// type must stay apart at every depth, a check found again must be of the same term under
/// the same bindings, and a function that fits one function type must not pass for another.
/// </summary>
public sealed class Round38Slot292Tests
{
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }
        internal ExprId Type, Prop, D, E, A, F, R, Refl, Use, M;
        private int _next;

        internal World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            Type = Arena.Sort(Levels.Literal(1));
            Prop = Arena.Sort(Levels.Literal(0));
            D = Ax("D", Type);
            E = Ax("E", Type);
            A = Ax("a", D);
            F = Ax("f", Pi(D, D));
            R = Ax("R", Pi(D, Pi(D, Prop)));
            Refl = Ax("refl", Pi(D, App(R, V(0), V(0))));
            Use = Ax("use", Pi(D, Pi(D, D)));
            M = Ax("m", Pi(D, Pi(E, D)));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId V(int index) => Arena.BVar((uint)index);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        internal ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);

        internal ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        internal ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return Arena.Const(N(name), []);
        }

        internal bool Checks(ExprId type, ExprId value)
        {
            try
            {
                Tc.AddDeclaration(ConstantKind.Definition, N("t" + _next++), [], type, value);
                return true;
            }
            catch (TypeCheckException)
            {
                return false;
            }
        }

        // Every term made so far reads from the array of a loaded file.
        internal void Load()
        {
            FieldInfo? field = typeof(ExprArena).GetField("_loaded", BindingFlags.Instance | BindingFlags.NonPublic);
            if (field is null) return;
            var loaded = new Node[Arena.Count];
            for (int i = 0; i < loaded.Length; i++) loaded[i] = Arena[new ExprId((uint)i)];
            field.SetValue(Arena, loaded);
        }

        // Binders of type D, with one of type E after every `every` of them.
        internal ExprId Close(ExprId body, int count, int every, bool pi)
        {
            for (int i = count - 1; i >= 0; i--)
            {
                ExprId domain = IsE(i, every) ? E : D;
                body = pi ? Pi(domain, body) : Lam(domain, body);
            }
            return body;
        }

        internal static bool IsE(int i, int every) => every != 0 && i % (every + 1) == every;
    }

    public static IEnumerable<object[]> Depths()
    {
        foreach (int depth in new[] { 1, 2, 7, 8, 9, 10, 15, 16, 17, 24, 25, 33, 56, 57, 63, 64, 65, 66, 72, 73, 130 })
            foreach (int every in new[] { 0, 1, 3 })
                yield return [depth, every];
    }

    private static IEnumerable<int> Places(int depth, int every)
    {
        foreach (int i in new[] { 0, 1, 6, 7, 8, 9, 15, 16, 17, 31, 32, 55, 56, 62, 63, 64, 65, 71, depth - 2, depth - 1 })
            if (i >= 0 && i < depth && !World.IsE(i, every)) yield return i;
    }

    // fun xs => refl x_i has type R x_i x_j only if i is j.
    [Theory]
    [MemberData(nameof(Depths))]
    public void Variables_of_one_type_stay_apart(int depth, int every)
    {
        var w = new World();
        foreach (int i in Places(depth, every))
            foreach (int j in Places(depth, every))
            {
                ExprId x = w.V(depth - 1 - i), y = w.V(depth - 1 - j);
                ExprId type = w.Close(w.App(w.R, x, y), depth, every, pi: true);
                Assert.Equal(i == j, w.Checks(type, w.Close(w.App(w.Refl, x), depth, every, pi: false)));
            }
    }

    // The same for a closed function checked while other binders are open.
    [Theory]
    [MemberData(nameof(Depths))]
    public void Variables_of_a_closed_function_inside_stay_apart(int depth, int every)
    {
        var w = new World();
        int inner = Math.Min(depth, 20);
        int next = 0;
        foreach (int i in Places(inner, every))
            foreach (int j in Places(inner, every))
            {
                ExprId x = w.V(inner - 1 - i), y = w.V(inner - 1 - j);
                ExprId take = w.Ax("take" + next++, w.Pi(w.Close(w.App(w.R, x, y), inner, every, pi: true), w.Pi(w.D, w.D)));
                ExprId closed = w.Close(w.App(w.Refl, x), inner, every, pi: false);
                ExprId outer = w.V(depth - 1);      // the outermost one is of type D
                ExprId body = w.App(take, closed, w.App(w.Use, outer, outer));
                Assert.Equal(i == j, w.Checks(w.Close(w.D, depth, every, pi: true), w.Close(body, depth, every, pi: false)));
            }
    }

    // Terms of one and two variables, needed for their type alone, under good and bad bindings.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_check_found_again_is_of_the_same_bindings(bool loaded)
    {
        var w = new World();
        ExprId fx = w.App(w.F, w.V(0)), one = w.App(w.Use, fx, w.App(w.Use, fx, fx));
        ExprId mxy = w.App(w.M, w.V(1), w.V(0)), two = w.App(w.Use, mxy, w.App(w.Use, mxy, mxy));
        ExprId both = w.Ax("both", w.Pi(w.Pi(w.D, w.D), w.Pi(w.Pi(w.E, w.D), w.D)));
        ExprId dd = w.Pi(w.D, w.D), ed = w.Pi(w.E, w.D);
        (ExprId Type, ExprId Value, bool Good)[] cases =
        [
            (dd, w.Lam(w.D, one), true),
            (ed, w.Lam(w.E, one), false),
            (w.Pi(w.E, dd), w.Lam(w.E, w.Lam(w.D, one)), true),
            (w.Pi(w.D, ed), w.Lam(w.D, w.Lam(w.E, one)), false),
            (w.Pi(w.D, ed), w.Lam(w.D, w.Lam(w.E, two)), true),
            (w.Pi(w.E, dd), w.Lam(w.E, w.Lam(w.D, two)), false),
            (w.Pi(w.D, dd), w.Lam(w.D, w.Lam(w.D, two)), false),
            (w.Pi(w.E, ed), w.Lam(w.E, w.Lam(w.E, two)), false),
            (w.D, w.App(both, w.Lam(w.D, one), w.Lam(w.E, w.A)), true),
            (w.D, w.App(both, w.Lam(w.D, one), w.Lam(w.E, one)), false),
            (dd, w.Lam(w.D, w.App(both, w.Lam(w.D, one), w.Lam(w.E, two))), true),
            (ed, w.Lam(w.E, w.App(both, w.Lam(w.D, one), w.Lam(w.E, two))), false),
        ];
        if (loaded) w.Load();
        for (int round = 0; round < 3; round++)
            for (int i = 0; i < cases.Length; i++)
            {
                (ExprId type, ExprId value, bool good) = cases[round == 1 ? cases.Length - 1 - i : i];
                Assert.Equal(good, w.Checks(type, value));
            }
    }

    // The slot of a check is picked by the low bits of the term. Terms that share one, good
    // and bad in turn, must each get their own answer. Only a term that reads three variables
    // or more is kept in the slot at its first check, the others at once in the graph.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Terms_that_share_a_slot_keep_their_own_answers(bool wide)
    {
        const int Slots = 8192;
        var w = new World();
        ExprId g = w.Ax("g", w.Pi(w.E, w.D));
        ExprId f3 = w.Ax("f3", w.Pi(w.D, w.Pi(w.D, w.Pi(w.D, w.D))));
        ExprId g3 = w.Ax("g3", w.Pi(w.D, w.Pi(w.D, w.Pi(w.E, w.D))));
        var good = new List<ExprId>();
        var bad = new List<ExprId>();
        uint low = uint.MaxValue;
        int filler = 0;
        for (int k = 0; k < 6; k++)
        {
            ExprId head = k % 2 == 0 ? w.F : g;     // g takes an E, the variable is a D
            for (int depth = 0; depth < k / 2; depth++) head = w.App(w.Use, w.App(w.F, w.V(depth + 1)));
            if (wide)
            {
                ExprId other = w.V(1);
                for (int depth = 0; depth < k / 2; depth++) other = w.App(w.F, other);
                head = w.App(k == 1 ? g3 : f3, w.V(2), other);
            }
            ExprId variable = w.V(0);
            if (low != uint.MaxValue)
                while (((uint)w.Arena.Count & (Slots - 1)) != low) w.Arena.Sort(w.Levels.Literal(100 + filler++));
            ExprId term = w.App(head, variable);
            if (low == uint.MaxValue) low = term.Value & (Slots - 1);
            Assert.Equal(low, term.Value & (Slots - 1));
            (k % 2 == 0 || k / 2 > 0 ? good : bad).Add(term);
        }
        Assert.NotEmpty(bad);
        ExprId ddd = w.Pi(w.D, w.Pi(w.D, w.Pi(w.D, w.D)));
        ExprId Term(ExprId t) => w.Lam(w.D, w.Lam(w.D, w.Lam(w.D, w.App(w.Use, t, w.App(w.Use, t, t)))));
        for (int round = 0; round < 3; round++)
        {
            foreach (ExprId t in good) Assert.True(w.Checks(ddd, Term(t)));
            foreach (ExprId t in bad) Assert.False(w.Checks(ddd, Term(t)));
            foreach (ExprId t in bad)
                foreach (ExprId u in good)
                    Assert.False(w.Checks(ddd, w.Lam(w.D, w.Lam(w.D, w.Lam(w.D, w.App(w.Use, u, w.App(w.Use, t, u)))))));
        }
    }

    // Two good terms of different types in one slot: the first one asked about again must
    // not come back with the type of the second.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_term_does_not_take_the_type_of_another_in_its_slot(bool wide)
    {
        const int Slots = 8192;
        var w = new World();
        ExprId Over(ExprId body) => wide ? w.Pi(w.D, w.Pi(w.D, w.Pi(w.D, body))) : w.Pi(w.D, body);
        ExprId Fun(ExprId body) => wide ? w.Lam(w.D, w.Lam(w.D, w.Lam(w.D, body))) : w.Lam(w.D, body);
        ExprId toD = w.Ax("toD", Over(w.D)), toE = w.Ax("toE", Over(w.E));
        ExprId dede = w.Ax("dede", w.Pi(w.D, w.Pi(w.E, w.Pi(w.D, w.Pi(w.E, w.D)))));
        ExprId deed = w.Ax("deed", w.Pi(w.D, w.Pi(w.E, w.Pi(w.E, w.Pi(w.D, w.D)))));
        ExprId[] x = wide ? [w.V(2), w.V(1), w.V(0)] : [w.V(0)];
        ExprId first = w.App(toD, x), rest = w.App(toE, x[..^1]);
        for (int i = 0; ((uint)w.Arena.Count & (Slots - 1)) != (first.Value & (Slots - 1)); i++) w.Arena.Sort(w.Levels.Literal(100 + i));
        ExprId second = w.App(rest, x[^1]);
        Assert.Equal(first.Value & (Slots - 1), second.Value & (Slots - 1));
        Assert.NotEqual(first, second);
        ExprId dd = Over(w.D);
        for (int round = 0; round < 3; round++)
        {
            Assert.True(w.Checks(dd, Fun(w.App(dede, first, second, first, second))));
            Assert.False(w.Checks(dd, Fun(w.App(deed, first, second, first, second))));
            Assert.True(w.Checks(dd, Fun(w.App(deed, first, second, second, first))));
        }
    }

    // One open function against several function types, right and wrong ones in turn.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_function_is_checked_against_each_type_it_is_given(bool loaded)
    {
        var w = new World();
        // on : (A : Type) -> (B : Type) -> (A -> B) -> D, and dep with a type that depends on the variable
        ExprId on = w.Ax("on", w.Pi(w.Type, w.Pi(w.Type, w.Pi(w.Pi(w.V(1), w.V(1)), w.D))));
        ExprId dep = w.Ax("dep", w.Pi(w.D, w.Pi(w.Pi(w.D, w.App(w.R, w.V(0), w.V(0))), w.D)));
        ExprId off = w.Ax("off", w.Pi(w.D, w.Pi(w.Pi(w.D, w.App(w.R, w.V(0), w.V(1))), w.D)));
        ExprId fn = w.Lam(w.D, w.App(w.Use, w.V(0), w.V(1)));        // open: reads the variable outside
        ExprId proof = w.Lam(w.D, w.App(w.Refl, w.V(0)));
        ExprId constant = w.Lam(w.D, w.App(w.Refl, w.V(1)));         // R z z, whatever the argument
        ExprId dd = w.Pi(w.D, w.D), z = w.V(0);
        ExprId good = w.Lam(w.D, w.App(on, w.D, w.D, fn));
        ExprId[] terms =
        [
            w.Lam(w.D, w.App(on, w.E, w.D, fn)), w.Lam(w.D, w.App(on, w.D, w.E, fn)), w.Lam(w.D, w.App(on, w.E, w.E, fn)),
            w.Lam(w.D, w.App(w.Use, w.App(on, w.D, w.D, fn), w.App(on, w.E, w.D, fn))),
            w.Lam(w.D, w.App(w.Use, w.App(on, w.D, w.D, fn), w.App(on, w.D, w.E, fn))),
            w.Lam(w.D, w.App(off, z, proof)), w.Lam(w.D, w.App(dep, z, constant)), w.Lam(w.D, w.App(off, z, constant)),
        ];
        ExprId[] right = [good, w.Lam(w.D, w.App(dep, z, proof)), w.Lam(w.D, w.App(w.Use, w.App(on, w.D, w.D, fn), w.App(on, w.D, w.D, fn)))];
        if (loaded) w.Load();
        for (int round = 0; round < 3; round++)
        {
            foreach (ExprId term in right) Assert.True(w.Checks(dd, term));
            foreach (ExprId term in terms) Assert.False(w.Checks(dd, term));
        }
    }

    // Closed prefixes that differ in their last argument only, in turn: each must bring its own.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Closed_prefixes_used_in_turn_bring_all_their_arguments(bool loaded)
    {
        var w = new World();
        ExprId on = w.Ax("on", w.Pi(w.Type, w.Pi(w.Type, w.Pi(w.Pi(w.V(1), w.V(1)), w.D))));
        ExprId toE = w.Ax("toE", w.Pi(w.D, w.E));
        ExprId ToD(int n) { ExprId t = w.V(0); for (int i = 0; i < n; i++) t = w.App(w.Use, t, w.V(1)); return w.Lam(w.D, w.App(w.Use, t, w.V(1))); }
        ExprId ToE(int n) { ExprId t = w.V(1); for (int i = 0; i < n; i++) t = w.App(w.Use, t, w.V(0)); return w.Lam(w.D, w.App(toE, w.App(w.Use, t, w.V(0)))); }
        ExprId Chain(int wrong)
        {
            ExprId body = w.V(0);
            for (int i = 0; i < 12; i++)
            {
                bool e = i % 2 == 1;
                body = w.App(w.Use, w.App(on, w.D, e != (i == wrong) ? w.E : w.D, e ? ToE(i) : ToD(i)), body);
            }
            return w.Lam(w.D, body);
        }
        ExprId good = Chain(-1), dd = w.Pi(w.D, w.D);
        var bad = new List<ExprId>();
        for (int i = 0; i < 12; i++) bad.Add(Chain(i));
        if (loaded) w.Load();
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Checks(dd, good));
            foreach (ExprId term in bad) Assert.False(w.Checks(dd, term));
        }
    }

    // A shared function inside itself, many levels deep: 2^40 checks if its parts kept nothing.
    [Fact]
    public void Shared_functions_nested_deeply_are_not_checked_again_and_again()
    {
        var w = new World();
        ExprId pair = w.Ax("pair", w.Pi(w.Pi(w.D, w.D), w.Pi(w.Pi(w.D, w.D), w.D)));
        // Each level reads the variable of its own binder and the outermost one.
        ExprId body = w.App(w.Use, w.V(0), w.V(0));
        for (int level = 0; level < 40; level++)
        {
            ExprId fn = w.Lam(w.D, body);
            body = w.App(w.Use, w.App(pair, fn, fn), w.V(0));
        }
        Assert.True(w.Checks(w.Pi(w.D, w.D), w.Lam(w.D, body)));
        Assert.False(w.Checks(w.Pi(w.E, w.D), w.Lam(w.E, body)));
    }
}
