// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Written applications are checked in a loop of their own, with the usual
/// forms of argument and domain compared in place. Each form must accept what
/// the complete comparison accepts and nothing else, at every arity up to and
/// past the 32 arguments one frame holds, and a failed check may leave nothing behind.
/// </summary>
public sealed class Round37Slot281Tests
{
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }
        internal ExprId Type, Prop, D, E, A, B, Bad, F, P, Pf;
        private int _next;

        internal World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Type = Arena.Sort(Levels.Literal(1));
            Prop = Arena.Sort(Levels.Literal(0));
            D = Ax("D", Type);
            E = Ax("E", Type);
            A = Ax("a", D);
            B = Ax("b", D);
            Bad = Ax("bad", E);
            F = Ax("f", Pi(D, D));
            P = Ax("P", Pi(D, Prop));
            Pf = Ax("pf", Pi(D, App(P, V(0))));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId V(int index) => Arena.BVar((uint)index);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        internal ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        internal ExprId C(string name, params LevelId[] levels) => Arena.Const(N(name), levels);

        internal ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        internal ExprId Ax(string name, ExprId type, params NameId[] levels)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), levels, type, null);
            return Arena.Const(N(name), Array.ConvertAll(levels, Levels.Param));
        }

        internal bool Checks(ExprId type, ExprId value, params NameId[] levels)
        {
            try
            {
                Tc.AddDeclaration(ConstantKind.Definition, N("t" + _next++), levels, type, value);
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
    }

    public static IEnumerable<object[]> Arities()
    {
        foreach (int arity in new[] { 1, 2, 4, 5, 6, 15, 16, 17, 31, 32, 33, 34, 40 })
            foreach (bool loaded in new[] { false, true })
                yield return [arity, loaded];
    }

    [Theory]
    [MemberData(nameof(Arities))]
    public void Each_argument_is_checked_at_every_arity(int arity, bool loaded)
    {
        var w = new World();
        ExprId type = w.D;
        for (int i = 0; i < arity; i++) type = w.Pi(w.D, type);
        ExprId g = w.Ax("g", type);
        ExprId x = w.V(0), fx = w.App(w.F, x), endo = w.Pi(w.D, w.D);
        ExprId Call(int wrong, int closed, ExprId bad)
        {
            var arguments = new ExprId[arity];
            for (int i = 0; i < arity; i++)
                arguments[i] = i == wrong ? bad : i < closed ? w.A : (i & 1) == 0 ? x : fx;
            return w.App(g, arguments);
        }
        var good = new List<ExprId>();
        var wrong = new List<ExprId>();
        foreach (int closed in new[] { 0, 1, arity / 2, arity - 1, arity })
        {
            good.Add(w.Lam(w.D, Call(-1, closed, w.Bad)));
            for (int i = 0; i < arity; i += arity > 8 ? 3 : 1)
            {
                wrong.Add(w.Lam(w.D, Call(i, closed, w.Bad)));
                wrong.Add(w.Lam(w.D, Call(i, closed, w.App(w.F, w.Bad))));
            }
            wrong.Add(w.Lam(w.D, Call(arity - 1, closed, w.App(w.P, x))));
            wrong.Add(w.Lam(w.D, w.App(Call(-1, closed, w.Bad), x)));       // one argument too many
        }
        if (loaded) w.Load();
        for (int round = 0; round < 2; round++)
        {
            foreach (ExprId term in good) Assert.True(w.Checks(endo, term));
            foreach (ExprId term in wrong) Assert.False(w.Checks(endo, term));
        }
        foreach (ExprId term in good) Assert.True(w.Checks(endo, term));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Arguments_after_the_end_of_a_telescope_and_missing_ones_are_checked(bool loaded)
    {
        var w = new World();
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("Endo"), [], w.Type, w.Pi(w.D, w.D));
        ExprId k = w.Ax("k", w.Pi(w.D, w.C("Endo")));
        ExprId h = w.Ax("h", w.Pi(w.D, w.Pi(w.D, w.Pi(w.D, w.D))));
        ExprId dep = w.Ax("dep", w.Pi(w.D, w.Pi(w.App(w.P, w.V(0)), w.D)));
        ExprId x = w.V(0), endo = w.Pi(w.D, w.D);
        ExprId past = w.Lam(w.D, w.App(k, x, w.App(w.F, x)));
        ExprId pastWrong = w.Lam(w.D, w.App(k, x, w.Bad));
        ExprId pastTwice = w.Lam(w.D, w.App(k, x, x, x));
        ExprId part = w.Lam(w.D, w.App(h, x, x));
        ExprId partWrong = w.Lam(w.D, w.App(h, x, w.Bad));
        ExprId partDependent = w.Lam(w.D, w.App(dep, w.App(w.F, x)));
        ExprId variable = w.Lam(endo, w.App(x, w.App(x, w.A)));             // the head is a variable
        ExprId variableWrong = w.Lam(endo, w.App(x, w.App(x, w.Bad)));
        ExprId lambda = w.Lam(w.D, w.App(w.Lam(w.D, w.App(w.F, x)), x));    // the head is a function
        ExprId lambdaWrong = w.Lam(w.D, w.App(w.Lam(w.E, w.A), x));
        if (loaded) w.Load();
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Checks(endo, past));
            Assert.False(w.Checks(endo, pastWrong));
            Assert.False(w.Checks(endo, pastTwice));
            Assert.True(w.Checks(w.Pi(w.D, endo), part));
            Assert.False(w.Checks(endo, part));
            Assert.False(w.Checks(w.Pi(w.D, endo), partWrong));
            Assert.True(w.Checks(w.Pi(w.D, w.Pi(w.App(w.P, w.App(w.F, x)), w.D)), partDependent));
            Assert.False(w.Checks(w.Pi(w.D, w.Pi(w.App(w.P, x), w.D)), partDependent));
            Assert.True(w.Checks(w.Pi(endo, w.D), variable));
            Assert.False(w.Checks(w.Pi(endo, w.D), variableWrong));
            Assert.True(w.Checks(endo, lambda));
            Assert.False(w.Checks(endo, lambdaWrong));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_later_domain_reads_the_value_of_every_kind_of_argument(bool loaded)
    {
        var w = new World();
        ExprId x = w.V(0), endo = w.Pi(w.D, w.D);
        // use (d : D) : P d → D, and at (h : D → D) : P (h a) → D
        ExprId use = w.Ax("use", w.Pi(w.D, w.Pi(w.App(w.P, x), w.D)));
        ExprId at = w.Ax("at", w.Pi(endo, w.Pi(w.App(w.P, w.App(x, w.A)), w.D)));
        // name (S : Type) : (S → Prop) → D
        ExprId name = w.Ax("name", w.Pi(w.Type, w.Pi(w.Pi(x, w.Prop), w.D)));
        // k (d : D) : Endo, so its second argument lies past the telescope.
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("Endo"), [], w.Type, endo);
        ExprId k = w.Ax("k", w.Pi(w.D, w.C("Endo")));
        ExprId fx = w.App(w.F, x), ffx = w.App(w.F, fx);
        ExprId let = w.Arena.Let(w.N("y"), w.D, fx, w.App(w.F, x));         // f (f x)
        ExprId f = w.Lam(w.D, w.App(w.F, x)), constant = w.Lam(w.D, w.V(1));
        ExprId Proof(ExprId of) => w.App(w.Pf, of);
        (ExprId Value, ExprId Same, ExprId Other)[] cases =
        [
            (x, x, fx), (fx, fx, x), (w.A, w.A, w.B), (w.App(w.F, w.A), w.App(w.F, w.A), w.A),
            (let, ffx, fx), (w.App(f, x), fx, ffx),
        ];
        var good = new List<ExprId>();
        var wrong = new List<ExprId>();
        foreach ((ExprId value, ExprId same, ExprId other) in cases)
        {
            good.Add(w.Lam(w.D, w.App(use, value, Proof(same))));
            wrong.Add(w.Lam(w.D, w.App(use, value, Proof(other))));
            wrong.Add(w.Lam(w.D, w.App(use, value, w.App(use, value, Proof(same)))));
        }
        ExprId past = w.App(k, x, fx);
        good.Add(w.Lam(w.D, w.App(use, past, Proof(past))));
        good.Add(w.Lam(w.D, w.App(use, w.App(k, w.A, x), Proof(w.App(k, w.A, x)))));
        wrong.Add(w.Lam(w.D, w.App(use, past, Proof(w.App(k, x, x)))));
        wrong.Add(w.Lam(w.D, w.App(use, past, Proof(w.App(k, fx, fx)))));
        wrong.Add(w.Lam(w.D, w.App(use, w.App(k, x), Proof(w.App(k, x)))));
        wrong.Add(w.Lam(w.D, w.App(use, w.App(k, x, x, x), Proof(x))));
        good.Add(w.Lam(w.D, w.App(at, f, Proof(w.App(w.F, w.A)))));
        good.Add(w.Lam(w.D, w.App(at, constant, Proof(x))));                // the function captures x
        good.Add(w.Lam(w.D, w.App(at, w.F, Proof(w.App(w.F, w.A)))));
        wrong.Add(w.Lam(w.D, w.App(at, f, Proof(w.A))));
        wrong.Add(w.Lam(w.D, w.App(at, constant, Proof(w.A))));
        wrong.Add(w.Lam(w.D, w.App(at, w.Lam(w.E, w.A), Proof(w.A))));
        wrong.Add(w.Lam(w.D, w.App(at, w.Lam(w.D, w.Bad), Proof(w.A))));
        good.Add(w.Lam(w.D, w.App(name, w.D, w.P)));
        wrong.Add(w.Lam(w.D, w.App(name, w.E, w.P)));
        wrong.Add(w.Lam(w.D, w.App(name, w.Type, w.P)));
        wrong.Add(w.Lam(w.D, w.App(name, x, w.P)));
        if (loaded) w.Load();
        for (int round = 0; round < 3; round++)
        {
            foreach (ExprId term in good) Assert.True(w.Checks(endo, term));
            foreach (ExprId term in wrong) Assert.False(w.Checks(endo, term));
        }
    }

    // The first arguments of an application are kept for the next one in the
    // same environment. They are kept as they were written: the check replaces
    // them by their values, and a value's number can be that of another term.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Kept_first_arguments_are_the_written_ones(bool loaded)
    {
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;
        FieldInfo? facts = typeof(ValueChecker).GetField("_facts", hidden);
        if (facts is null) return;                                          // the default build keeps none
        var w = new World();
        ExprId x = w.V(0), fx = w.App(w.F, x), ffx = w.App(w.F, fx);
        foreach (int arity in new[] { 5, 7, 16, 20 })
        {
            ExprId type = w.D;
            for (int i = 0; i < arity; i++) type = w.Pi(w.D, type);
            ExprId use = w.Ax("use" + arity, w.Pi(w.D, w.Pi(w.App(w.P, x), w.D)));
            ExprId g = w.Ax("g" + arity, type);
            var arguments = new ExprId[arity];
            for (int i = 0; i < arity; i++) arguments[i] = (i % 3) switch { 0 => fx, 1 => x, _ => ffx };
            ExprId call = w.App(g, arguments);
            if (loaded) w.Load();
            // Checked once for its type alone and once for its value as well.
            foreach (ExprId body in new[] { call, w.App(use, call, w.App(w.Pf, call)) })
            {
                Assert.True(w.Checks(w.Pi(w.D, w.D), w.Lam(w.D, body)));
                int kept = Math.Min(arity, 16), found = 0;
                foreach (object fact in (Array)facts.GetValue(w.Tc.ValueCheckerForTesting!)!)
                {
                    Type of = fact.GetType();
                    if ((uint)of.GetField("Epoch", hidden)!.GetValue(fact)! == 0 || (int)of.GetField("Len", hidden)!.GetValue(fact)! != kept) continue;
                    object words = of.GetField("Args", hidden)!.GetValue(fact)!;
                    var written = (uint[])typeof(Round37Slot281Tests).GetMethod(nameof(Words), BindingFlags.Static | BindingFlags.NonPublic)!
                        .MakeGenericMethod(words.GetType()).Invoke(null, [words])!;
                    for (int i = 0; i < kept; i++) Assert.Equal(arguments[i].Value, written[i]);
                    found++;
                }
                Assert.True(found > 0);
            }
        }
    }

    private static uint[] Words<T>(T value) where T : struct
        => System.Runtime.InteropServices.MemoryMarshal.Cast<T, uint>(new[] { value }).ToArray();

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_type_argument_is_accepted_at_its_own_level_only(bool loaded)
    {
        var w = new World();
        string[] names = ["u", "v", "w", "x", "y"];
        NameId[] ids = Array.ConvertAll(names, w.N);
        LevelId[] p = Array.ConvertAll(ids, w.Levels.Param);
        LevelId L(int n) => w.Levels.Literal(n);
        ExprId S(LevelId l) => w.Arena.Sort(l);
        // Five parameters, more than a substitution keeps at hand. The domain is
        // the parameter itself, its successor, and a level that is neither.
        for (int i = 0; i < names.Length; i++)
        {
            w.Ax("at" + i, w.Pi(S(p[i]), w.D), ids);
            w.Ax("up" + i, w.Pi(S(w.Levels.Succ(p[i])), w.D), ids);
            w.Ax("max" + i, w.Pi(S(w.Levels.Max(p[i], p[(i + 1) % 5])), w.D), ids);
        }
        w.Ax("fixed", w.Pi(S(L(2)), w.D));
        for (int n = 0; n < 5; n++) w.Ax("T" + n, S(L(n)));                 // T n : Sort n
        w.Ax("TV", S(p[1]), ids);
        w.Ax("TV1", S(w.Levels.Succ(p[1])), ids);
        w.Ax("TM", S(w.Levels.Max(p[1], p[2])), ids);
        w.Ax("TMrev", S(w.Levels.Max(p[2], p[1])), ids);

        var good = new List<ExprId>();
        var wrong = new List<ExprId>();
        for (int i = 0; i < names.Length; i++)
        {
            var levels = new LevelId[5];
            for (int j = 0; j < 5; j++) levels[j] = L(j == i ? 3 : 1);
            for (int n = 0; n < 5; n++)
            {
                ExprId t = w.C("T" + n);
                (n == 3 ? good : wrong).Add(w.App(w.C("at" + i, levels), t));
                (n == 4 ? good : wrong).Add(w.App(w.C("up" + i, levels), t));
                (n == 3 ? good : wrong).Add(w.App(w.C("max" + i, levels), t));
            }
            wrong.Add(w.App(w.C("at" + i, levels), w.A));                    // not a type at all
        }
        good.Add(w.App(w.C("fixed"), w.C("T2")));
        good.Add(w.App(w.C("fixed"), w.Type));
        wrong.Add(w.App(w.C("fixed"), w.C("T1")));
        wrong.Add(w.App(w.C("fixed"), w.Prop));
        // A constant as the domain, and arguments whose types are sorts.
        for (int n = 0; n < 5; n++) wrong.Add(w.App(w.F, w.C("T" + n)));
        wrong.Add(w.App(w.F, w.Prop));
        wrong.Add(w.App(w.F, w.Type));
        // The same under parameters: with the levels in place, and permuted.
        LevelId[] turned = [p[1], p[0], p[2], p[3], p[4]];
        var goodOpen = new List<ExprId>
        {
            w.App(w.C("at1", p), w.C("TV", p)), w.App(w.C("up1", p), w.C("TV1", p)),
            w.App(w.C("max1", p), w.C("TM", p)), w.App(w.C("max1", p), w.C("TMrev", p)),
            w.App(w.C("at0", turned), w.C("TV", p)), w.App(w.C("up0", turned), w.C("TV1", p)),
        };
        var wrongOpen = new List<ExprId>
        {
            w.App(w.C("at0", p), w.C("TV", p)), w.App(w.C("up0", p), w.C("TV1", p)),
            w.App(w.C("at1", p), w.C("TV1", p)), w.App(w.C("up1", p), w.C("TV", p)),
            w.App(w.C("max0", p), w.C("TM", p)), w.App(w.C("at1", turned), w.C("TV", p)),
            w.App(w.C("up1", turned), w.C("TV1", p)), w.App(w.C("at1", p), w.C("T1")),
        };
        ExprId endo = w.Pi(w.D, w.D);
        ExprId Open(ExprId term) => w.Lam(w.D, term);
        good = good.ConvertAll(Open); wrong = wrong.ConvertAll(Open);
        goodOpen = goodOpen.ConvertAll(Open); wrongOpen = wrongOpen.ConvertAll(Open);
        if (loaded) w.Load();
        for (int round = 0; round < 2; round++)
        {
            foreach (ExprId term in good) Assert.True(w.Checks(endo, term));
            foreach (ExprId term in wrong) Assert.False(w.Checks(endo, term));
            foreach (ExprId term in goodOpen) Assert.True(w.Checks(endo, term, ids));
            foreach (ExprId term in wrongOpen) Assert.False(w.Checks(endo, term, ids));
            foreach (ExprId term in goodOpen) Assert.False(w.Checks(endo, term));   // the parameters are not declared
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_domain_that_only_conversion_settles_is_still_settled(bool loaded)
    {
        var w = new World();
        ExprId x = w.V(0), endo = w.Pi(w.D, w.D);
        void Def(string name, ExprId type, ExprId value) => w.Tc.AddDeclaration(ConstantKind.Definition, w.N(name), [], type, value);
        Def("D2", w.Type, w.D);
        Def("Type2", w.Arena.Sort(w.Levels.Literal(2)), w.Type);
        Def("id", endo, w.Lam(w.D, x));
        ExprId d2 = w.Ax("d2", w.C("D2"));
        ExprId hidden = w.Ax("hidden", w.C("Type2"));
        ExprId pair = w.Ax("pair", w.Pi(w.Type, w.Pi(x, w.Pi(w.V(1), w.D))));
        ExprId use = w.Ax("use", w.Pi(w.D, w.Pi(w.App(w.P, x), w.D)));
        ExprId wrapped = w.Ax("wrapped", w.Pi(w.D, w.Pi(w.App(w.P, w.App(w.F, x)), w.D)));
        ExprId id = w.C("id");
        ExprId[] good =
        [
            w.App(w.F, d2), w.App(pair, w.D, x, d2), w.App(pair, w.C("D2"), x, d2),
            w.App(pair, hidden, w.Ax("inHidden", hidden), w.C("inHidden")),
            w.App(use, w.App(id, x), w.App(w.Pf, x)), w.App(use, x, w.App(w.Pf, w.App(id, x))),
            w.App(wrapped, x, w.App(w.Pf, w.App(w.F, w.App(id, x)))),
        ];
        ExprId[] wrong =
        [
            w.App(pair, w.E, x, d2), w.App(pair, w.D, x, w.Bad), w.App(pair, w.A, x, x), w.App(pair, hidden, x, x),
            w.App(use, w.App(id, x), w.App(w.Pf, w.A)), w.App(wrapped, x, w.App(w.Pf, w.App(id, x))),
        ];
        good = Array.ConvertAll(good, t => w.Lam(w.D, t));
        wrong = Array.ConvertAll(wrong, t => w.Lam(w.D, t));
        if (loaded) w.Load();
        for (int round = 0; round < 3; round++)
        {
            foreach (ExprId term in good) Assert.True(w.Checks(endo, term));
            foreach (ExprId term in wrong) Assert.False(w.Checks(endo, term));
        }
    }
}
