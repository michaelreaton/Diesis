// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A compiled type may need every slot a byte can name, and a head that applies a constant to its
/// own parameters runs without a substitution. The type must be the one the term names, whatever
/// its size and whatever its levels.
/// </summary>
public sealed class Round38Slot296Tests
{
    private sealed class World
    {
        private int _serial;
        internal NameTable Names { get; } = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }

        internal World(bool useValueChecker)
        {
            Arena = new ExprArena(new LevelArena());
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = useValueChecker };
        }

        internal NameId N(string name) => Names.FromParts(name);
        internal ExprId C(string name, params ReadOnlySpan<LevelId> levels) => Arena.Const(N(name), levels);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        internal ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }
        internal void Axiom(string name, ExprId type, params NameId[] parameters)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), parameters, type, null);
        internal void Define(ExprId type, ExprId value, params NameId[] parameters)
            => Tc.AddDeclaration(ConstantKind.Definition, N("d" + _serial++), parameters, type, value);
    }

    // The number of operations goes past the former limit of 64, up to the last slot and past it.
    // One wrong atom anywhere in the type must be found, and two arguments in the wrong order too.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Types_of_every_size_are_the_ones_the_term_names(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Axiom("T", w.Arena.Sort(w.Arena.Levels.Literal(1)));
        ExprId t = w.C("T");
        ExprId Arrow(int arity, ExprId to) { while (arity-- > 0) to = w.Pi(t, to); return to; }
        for (int i = 0; i < 40; i++) w.Axiom("a" + i, t);
        w.Axiom("g1", Arrow(1, t));
        w.Axiom("g2", Arrow(2, t));
        w.Axiom("g4", Arrow(4, t));
        w.Axiom("P", w.Pi(t, w.Arena.Sort(w.Arena.Levels.Literal(1))));
        ExprId Atom(int i) => w.C("a" + i);

        // Four chains of pairs of operations, the operation that joins them, the predicate, and as
        // many more around it as the size asks for. No two operations are the same.
        ExprId Type(int operations, Func<int, ExprId> read, int wrong)
        {
            var chains = new ExprId[4];
            int pairs = (operations - 2) / 2, rest = (operations - 2) % 2, made = 0;
            for (int c = 0; c < 4; c++)
            {
                chains[c] = read(c);
                for (int i = 0; i < (pairs + c) / 4; i++)
                    chains[c] = w.Apps(w.C("g2"), chains[c], w.Apps(w.C("g2"), Atom(made++ == wrong ? 39 : 4 + i), read(c)));
            }
            Assert.Equal(pairs, made);
            ExprId joined = w.Apps(w.C("g4"), chains);
            if (rest != 0) joined = w.Apps(w.C("g1"), joined);
            return w.Apps(w.C("P"), joined);
        }

        foreach (int operations in (int[])[8, 31, 32, 33, 62, 63, 64, 65, 66, 67, 95, 125, 126, 127, 128, 129, 130, 160])
        {
            string f = "f" + operations;
            w.Axiom(f, Arrow(4, Type(operations, c => w.Arena.BVar((uint)c), -1)));
            ExprId value = w.Apps(w.C(f), Atom(3), Atom(2), Atom(1), Atom(0));
            ExprId right = Type(operations, Atom, -1);
            w.Define(right, value);
            foreach (int wrong in (int[])[0, 1, (operations - 2) / 4, (operations - 2) / 2 - 1])
            {
                ExprId other = Type(operations, Atom, wrong);
                Assert.Throws<TypeCheckException>(() => w.Define(other, value));
            }
            Assert.Throws<TypeCheckException>(() => w.Define(right, w.Apps(w.C(f), Atom(2), Atom(3), Atom(1), Atom(0))));
            w.Define(right, value);
        }
    }

    // k.{u, v, w} : T.{u} -> T.{v} -> T.{w} at every choice of three levels. Only u, v, w in this
    // order stand for themselves. All others have to be substituted.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_choice_of_levels_gives_its_own_type(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        LevelArena levels = w.Arena.Levels;
        NameId[] parameters = [w.N("u"), w.N("v"), w.N("w")];
        LevelId[] own = [.. parameters.Select(p => levels.Param(p))];
        LevelId[] choices = [.. own, levels.Succ(own[0]), LevelArena.Zero];
        w.Axiom("T", w.Arena.Sort(levels.Succ(own[0])), parameters[0]);
        w.Axiom("t", w.C("T", own[0]), parameters[0]);
        w.Axiom("k", w.Pi(w.C("T", own[0]), w.Pi(w.C("T", own[1]), w.C("T", own[2]))), parameters);
        foreach (LevelId a in choices)
            foreach (LevelId b in choices)
                foreach (LevelId c in choices)
                {
                    ExprId value = w.Apps(w.C("k", a, b, c), w.C("t", a), w.C("t", b));
                    w.Define(w.C("T", c), value, parameters);
                    foreach (LevelId other in choices)
                        if (other != c) Assert.Throws<TypeCheckException>(() => w.Define(w.C("T", other), value, parameters));
                    if (a == b) continue;
                    Assert.Throws<TypeCheckException>(() => w.Define(w.C("T", c), w.Apps(w.C("k", a, b, c), w.C("t", b), w.C("t", a)), parameters));
                }
        // Under fewer parameters the same head names one that is not declared.
        ExprId whole = w.Apps(w.C("k", own), w.C("t", own[0]), w.C("t", own[1]));
        w.Define(w.C("T", own[2]), whole, parameters);
        Assert.Throws<TypeCheckException>(() => w.Define(w.C("T", own[2]), whole, parameters[2]));
    }

    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;
    private static FieldInfo Field(string name)
        => typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name);
    private static MethodInfo Method(string name)
        => typeof(ValueChecker).GetMethod(name, Hidden) ?? throw new MissingMethodException(name);
    private static object Get(object of, string name)
        => (of.GetType().GetField(name, Hidden) ?? throw new MissingFieldException(name)).GetValue(of)!;
    private static int Length(ValueChecker checker, string table) => ((Array)Field(table).GetValue(checker)!).Length;

    private static readonly NameTable Names = new();
    private static NameId N(string s) { lock (Names) return Names.FromParts(s); }

    // Both tables tell a term by its low bits and what its entry says about the others. Terms one
    // table length apart ask for the same place. Each round has two terms in every place.
    private sealed class Tables
    {
        private const int Places = 200;
        internal ExprArena Arena { get; }
        internal ValueChecker Checker { get; }
        internal List<ExprId> Applications { get; } = [];
        internal List<ExprId> Functions { get; } = [];
        internal ExprArena.ArenaMark Between { get; }

        internal Tables()
        {
            Arena = new ExprArena(new LevelArena());
            Checker = new(new TypeChecker(new Env(), Arena) { UseValueChecker = true }, new Env(), Arena, Arena.Levels);
            int programs = Length(Checker, "_programs"), calls = Length(Checker, "_calls");
            Assert.True(int.IsPow2(programs) && int.IsPow2(calls) && calls <= programs);
            for (uint i = 0; i < 24; i++) Arena.BVar(i);
            Fill(0);
            Between = Arena.Mark();
            Assert.True(Arena.Count < programs);
            while (Arena.End < Applications[0].Value + (programs - Places) * TermNodes.Step) Arena.NatLit((ulong)Arena.Count);
            Fill(1);
            // Code is kept only for terms below the last mark.
            Arena.Mark();
            for (int i = 0; i < Applications.Count / 2; i++)
                Assert.Equal(Applications[i].Value + (uint)programs * TermNodes.Step, Applications[i + Applications.Count / 2].Value);
            for (int i = 0; i < Functions.Count / 2; i++)
                Assert.Equal(0u, (Functions[i + Functions.Count / 2].Value - Functions[i].Value) & (uint)(calls - 1));
        }

        // The same number of new terms each time, so both rounds lie alike.
        private void Fill(int round)
        {
            ExprId[] heads = [.. Enumerable.Range(0, Places).Select(i => Arena.Const(N($"head{round}.{i}"), []))];
            for (int i = 0; i < Places; i++) Applications.Add(Arena.App(heads[i], Arena.BVar((uint)((i * 7 + round * 5) % 24))));
            for (int i = 0; i < Places; i++) Functions.Add(Arena.Lam(N("x"), heads[i], Applications[round * Places + i]));
        }

        internal void CheckProgram(ExprId e)
        {
            object code = Method("Program").Invoke(Checker, [e, Arena[e]])!;
            Assert.Equal(Arena.AppFn(e), (ExprId)Get(code, "Head"));
            Assert.Equal(Arena[Arena.AppArg(e)].A + 1, (ulong)Get(code, "Operands"));
        }

        internal void CheckCall(ExprId f, int arity)
        {
            object code = Method("Call").Invoke(Checker, [f, arity])!;
            Assert.Equal(f.Value, (uint)Get(code, "Source"));
            Assert.Equal(arity, (int)Get(code, "Arity"));
            Assert.Equal(1, (int)Get(code, "Count"));
            Assert.Equal(Arena.BindingBody(f), (ExprId)Get(code, "Body"));
            Assert.Equal(Arena.UsesBVar0(Arena.BindingBody(f)) ? 1u : 0u, (uint)Get(code, "Reads"));
        }

        internal void CheckAll(int seed, int applications, int functions)
        {
            var random = new Random(seed);
            for (int i = 0; i < 2000; i++)
            {
                CheckProgram(Applications[random.Next(applications)]);
                CheckCall(Functions[random.Next(functions)], 1 + random.Next(2));
            }
        }
    }

    private static int Kept(Tables t)
        => ((Array)Field("_programs").GetValue(t.Checker)!).Cast<object>().Count(p => (uint)Get(p, "Key") != 0);

    [Fact]
    public void Terms_that_share_a_place_keep_their_own_code()
    {
        var t = new Tables();
        t.CheckAll(1, t.Applications.Count, t.Functions.Count);
        // One right after the other, in both orders.
        int half = t.Applications.Count / 2;
        for (int i = 0; i < half; i++)
            foreach (int k in (int[])[i, i + half, i, i + half, i + half]) { t.CheckProgram(t.Applications[k]); t.CheckCall(t.Functions[k], 1); }
    }

    [Fact]
    public void A_rollback_drops_the_code_of_the_terms_it_takes_back_and_no_other()
    {
        var t = new Tables();
        MethodInfo reset = Method("ResetPrograms");
        reset.Invoke(t.Checker, null);
        int half = t.Applications.Count / 2;
        // The even places belong to terms that stay, the odd ones to terms that go.
        for (int i = 0; i < half; i++)
        {
            t.CheckProgram(t.Applications[i % 2 == 0 ? i : i + half]);
            t.CheckCall(t.Functions[i % 2 == 0 ? i : i + half], 1);
        }
        Assert.Equal(half, Kept(t));
        uint limit = t.Applications[half].Value;
        t.Arena.RollbackTo(t.Between);
        reset.Invoke(t.Checker, null);

        var programs = (Array)Field("_programs").GetValue(t.Checker)!;
        var calls = (Array)Field("_calls").GetValue(t.Checker)!;
        for (int i = 0; i < half; i++)
        {
            uint key = (uint)Get(programs.GetValue((int)(t.Applications[i].Value & (uint)(programs.Length - 1)))!, "Key");
            Assert.Equal(i % 2 == 0, key != 0);
            object call = calls.GetValue((int)(t.Functions[i].Value & (uint)(calls.Length - 1)))!;
            Assert.Equal(i % 2 == 0 ? t.Functions[i].Value : 0, (uint)Get(call, "Source"));
        }
        Assert.True((uint)Field("_codeTop").GetValue(t.Checker)! <= limit);

        // Other terms now have the numbers of those that went.
        var other = new List<ExprId>();
        for (int i = 0; i < half; i++) t.Arena.Const(N("later" + i), []);
        while (t.Arena.End < limit) t.Arena.NatLit((ulong)t.Arena.Count);
        for (int i = 0; i < 2 * half; i++)
            other.Add(t.Arena.App(t.Arena.Const(N("later" + i % half), []), t.Arena.BVar((uint)((i / half * 3 + i) % 24))));
        Assert.Contains(other, e => t.Applications.Contains(e));
        t.Arena.Mark();
        foreach (ExprId e in other) t.CheckProgram(e);
        t.CheckAll(2, half, half);
        foreach (ExprId e in other) t.CheckProgram(e);
    }

    // An entry names its session in the bits that its place already tells. When these are used up,
    // the numbers start again, and nothing of the first sessions may be left.
    [Fact]
    public void The_numbers_of_the_sessions_can_start_again()
    {
        var t = new Tables();
        MethodInfo reset = Method("ResetPrograms");
        FieldInfo stamp = Field("_programStamp"), arena = Field("_codeArena");
        reset.Invoke(t.Checker, null);
        uint first = (uint)stamp.GetValue(t.Checker)!;
        t.CheckAll(3, t.Applications.Count, t.Functions.Count);
        var programs = (Array)Field("_programs").GetValue(t.Checker)!;
        Assert.Equal(200, Kept(t));

        // An arena of its own starts a session.
        arena.SetValue(t.Checker, null);
        reset.Invoke(t.Checker, null);
        Assert.Equal(first + 1, (uint)stamp.GetValue(t.Checker)!);
        t.CheckAll(4, t.Applications.Count, t.Functions.Count);

        stamp.SetValue(t.Checker, (uint)programs.Length - 2);
        arena.SetValue(t.Checker, null);
        reset.Invoke(t.Checker, null);
        Assert.Equal((uint)programs.Length - 1, (uint)stamp.GetValue(t.Checker)!);
        t.CheckAll(5, t.Applications.Count, t.Functions.Count);
        Assert.Equal(200, Kept(t));

        arena.SetValue(t.Checker, null);
        reset.Invoke(t.Checker, null);
        Assert.Equal(1u, (uint)stamp.GetValue(t.Checker)!);
        Assert.Equal(0, Kept(t));
        t.CheckAll(6, t.Applications.Count, t.Functions.Count);
    }
}
