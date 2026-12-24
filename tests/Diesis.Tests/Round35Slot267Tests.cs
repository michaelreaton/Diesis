// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Which declarations are checked before an admission: the ones some admission can reach, all
/// that are registered as soon as one of them is needed.
/// </summary>
public sealed class Round35Slot267Tests
{
    private sealed class Kernel
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Kernel()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
        }

        public ExprId Type => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ConstantInfo Ax(string name, ExprId type, bool awaited = false)
            => Tc.Register(ConstantKind.Axiom, N(name), [], type, null, awaited: awaited);
        public ConstantInfo Def(string name, ExprId type, ExprId value, bool awaited = false)
            => Tc.Register(ConstantKind.Definition, N(name), [], type, value, awaited: awaited);
    }

    private static bool Has(ulong[] bits, int i) => (bits[i >> 6] >> (i & 63) & 1) != 0;

    [Fact]
    public void The_sweep_finds_what_a_walk_from_the_admissions_finds()
    {
        var random = new Random(267);
        for (int file = 0; file < 60; file++)
        {
            var k = new Kernel();
            int count = random.Next(1, 200);
            var terms = new (ExprId Type, ExprId Value)[count];
            var names = new HashSet<int>[count];
            ExprId Term(int before, HashSet<int> named, int depth)
            {
                if (depth == 0 || random.Next(4) == 0)
                {
                    if (before == 0 || random.Next(3) == 0) return k.Type;
                    int c = random.Next(before);
                    named.Add(c);
                    return k.C("c" + c);
                }

                ExprId a = Term(before, named, depth - 1), b = Term(before, named, depth - 1);
                return random.Next(5) switch
                {
                    0 => k.Arena.App(a, b),
                    1 => k.Arena.Lam(k.N("x"), a, b),
                    2 => k.Arena.Let(k.N("x"), a, b, Term(before, named, depth - 1)),
                    3 when before > 0 => k.Arena.App(b, Projection(a)),
                    _ => k.Pi(a, b),
                };

                ExprId Projection(ExprId of)
                {
                    int s = random.Next(before);
                    named.Add(s);
                    return k.Arena.Proj(k.N("c" + s), 0, of);
                }
            }

            for (int i = 0; i < count; i++)
                terms[i] = (Term(i, names[i] = [], 3), Term(i, names[i], 4));

            var admitted = Enumerable.Range(0, count).Where(_ => random.Next(12) == 0).ToHashSet();
            var cone = new AdmissionCone(k.Arena, k.Names.Count, count);
            var expected = new HashSet<int>();
            var open = new Stack<int>(admitted);
            while (open.TryPop(out int d))
                foreach (int named in names[d])
                    if (!admitted.Contains(named) && expected.Add(named)) open.Push(named);
            for (int i = 0; i < count; i++)
            {
                if (admitted.Contains(i))
                {
                    cone.Admitted([terms[i].Type, terms[i].Value]);
                }
                else
                {
                    cone.Registered(k.N("c" + i), terms[i].Type, terms[i].Value);
                }
            }

            ulong[] reached = Assert.IsType<ulong[]>(cone.Sweep());
            for (int i = 0; i < count; i++) Assert.Equal(expected.Contains(i), Has(reached, i));
        }
    }

    [Fact]
    public void A_term_nobody_uses_adds_only_what_it_names_and_only_in_a_reached_record()
    {
        foreach (bool needed in new[] { false, true })
        {
            var k = new Kernel();
            NameId spare = k.N("spare"), user = k.N("user"), top = k.N("top");
            ExprId spareType = k.Type;
            k.C("spare"); // Written before the type of "user", and part of nothing.
            ExprId userType = k.Pi(k.Type, k.Type);
            ExprId topType = needed ? k.Pi(k.C("user"), k.Type) : k.Pi(k.Type, userType);
            var cone = new AdmissionCone(k.Arena, k.Names.Count, 3);
            cone.Registered(spare, spareType, spareType);
            cone.Registered(user, userType, userType);
            cone.Admitted([topType]);

            ulong[] reached = Assert.IsType<ulong[]>(cone.Sweep());
            Assert.Equal(needed, Has(reached, 0));
            Assert.Equal(needed, Has(reached, 1));
            Assert.False(Has(reached, 2));
        }
    }

    [Fact]
    public void A_term_that_names_a_declaration_with_later_terms_gets_no_answer()
    {
        var k = new Kernel();
        ExprId early = k.Pi(k.C("later"), k.Type);
        ExprId type = k.Pi(k.Type, k.Pi(k.Type, k.Type));
        Assert.True(type.Value > early.Value);
        var cone = new AdmissionCone(k.Arena, k.Names.Count, 2);
        cone.Registered(k.N("later"), type, type);
        cone.Admitted([early]);
        Assert.Null(cone.Sweep());

        // A name past the table and a declaration nobody names change nothing.
        var other = new AdmissionCone(k.Arena, 1, 2);
        other.Registered(k.N("later"), type, type);
        other.Admitted([early]);
        Assert.False(Has(Assert.IsType<ulong[]>(other.Sweep()), 0));
    }

    [Fact]
    public void One_needed_declaration_has_all_awaited_ones_checked()
    {
        var k = new Kernel();
        ConstantInfo a = k.Ax("A", k.Type, awaited: true), rest = k.Ax("rest", k.Type);
        ConstantInfo x = k.Ax("x", k.C("A"), awaited: true), y = k.Def("y", k.C("A"), k.C("x"), awaited: true);

        // The one that is needed may be any of them. The round is in file order.
        List<ConstantInfo> round = k.Tc.ScheduleCone([k.C("x")]);
        Assert.Equal([a, x, y], round);
        foreach (ConstantInfo c in round) k.Tc.CheckRegistered(c);
        Assert.Empty(k.Tc.ScheduleCone([k.C("y"), k.C("A")]));

        // The next round holds later declarations only.
        // An admission that reads none of them has them checked all the same.
        ConstantInfo v = k.Ax("v", k.C("A"), awaited: true);
        Assert.Equal([v], k.Tc.ScheduleCone([k.Type]));
        k.Tc.CheckRegistered(v);
        ConstantInfo z = k.Def("z", k.C("A"), k.C("y"), awaited: true), w = k.Def("w", k.C("A"), k.C("z"), awaited: true);
        Assert.Equal([z, w], k.Tc.ScheduleCone([k.C("w")]));
        k.Tc.CheckRegistered(z);
        k.Tc.CheckRegistered(w);
        Assert.Equal([rest], k.Tc.ScheduleRest());
    }

    [Fact]
    public void A_needed_declaration_nobody_awaited_is_found_by_the_walk()
    {
        var k = new Kernel();
        ConstantInfo a = k.Ax("A", k.Type, awaited: true), b = k.Ax("B", k.Type);
        ConstantInfo f = k.Ax("f", k.Pi(k.C("A"), k.C("B")));
        Assert.Equal([a, b, f], k.Tc.ScheduleCone([k.C("f")]));
    }

    [Fact]
    public void A_wrong_hint_is_refused_at_the_lookup_and_accepts_nothing()
    {
        var k = new Kernel();

        // `bad` is awaited and what it names is not, which no sweep says.
        ConstantInfo missed = k.Def("missed", k.Pi(k.Type, k.Type), k.Pi(k.Type, k.Type));
        ConstantInfo bad = k.Ax("bad", k.C("missed"), awaited: true);
        Assert.Equal([bad], k.Tc.ScheduleCone([k.C("bad")]));
        Assert.Throws<InvalidOperationException>(() => k.Tc.CheckRegistered(bad));
        Assert.Equal(2, k.Tc.UncheckedCount);
        Assert.Throws<InvalidOperationException>(() => k.Tc.CheckRegistered(missed));
    }

    [Fact]
    public void An_awaited_declaration_that_is_not_valid_is_refused()
    {
        var k = new Kernel();
        ConstantInfo a = k.Ax("A", k.Type, awaited: true), b = k.Ax("B", k.Type, awaited: true);
        ConstantInfo x = k.Ax("x", k.C("A"), awaited: true), wrong = k.Def("wrong", k.C("B"), k.C("x"), awaited: true);
        ConstantInfo needed = k.Ax("needed", k.C("A"), awaited: true);
        Assert.Equal([a, b, x, wrong, needed], k.Tc.ScheduleCone([k.C("needed")]));
        k.Tc.CheckRegistered(a);
        k.Tc.CheckRegistered(b);
        k.Tc.CheckRegistered(x);
        Assert.Throws<TypeCheckException>(() => k.Tc.CheckRegistered(wrong));
        Assert.Equal(2, k.Tc.UncheckedCount);
    }

    [Fact]
    public void An_awaited_declaration_withdrawn_before_its_round_is_not_checked()
    {
        var k = new Kernel();
        k.Ax("gone", k.Type, awaited: true);
        ConstantInfo a = k.Ax("A", k.Type, awaited: true);
        k.Env.Withdraw(k.N("A"));
        k.Env.Withdraw(k.N("gone"));
        ConstantInfo again = k.Ax("A", k.Pi(k.Type, k.Type), awaited: true);
        Assert.DoesNotContain(a, k.Tc.ScheduleCone([k.C("A")]));
        k.Tc.CheckRegistered(again);
    }
}
