// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A function whose argument has a type with applications inside applications. The type of the
/// argument is compared with the pattern made of that domain, part by part, and a difference in
/// any one part, wherever it stands, must be found.
/// </summary>
public sealed class NestedDomainPatternTests
{
    // Constants 0 to 2 are values, 3 and 4 functions of one argument, 5 and 6 functions of two.
    // Variable stands for the first argument of the function that is called.
    private sealed record Term(int Head, params Term[] Args);
    private const int Variable = -1;

    private static Term Random(Random random, int depth)
    {
        int kind = depth == 0 ? 0 : random.Next(4);
        if (kind == 0) return new Term(random.Next(3) == 0 ? random.Next(3) : Variable);
        return kind == 1
            ? new Term(3 + random.Next(2), Random(random, depth - 1))
            : new Term(5 + random.Next(2), Random(random, depth - 1), Random(random, depth - 1));
    }

    // The term with one constant or variable changed, once for each of them.
    private static IEnumerable<Term> Changed(Term t)
    {
        yield return new Term(t.Head switch { Variable => 1, 0 => 1, 1 => 2, 2 => 0, 3 => 4, 4 => 3, 5 => 6, _ => 5 }, t.Args);
        for (int i = 0; i < t.Args.Length; i++)
            foreach (Term other in Changed(t.Args[i]))
                yield return new Term(t.Head, [.. t.Args.Select((a, j) => j == i ? other : a)]);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void A_difference_in_any_part_of_a_nested_domain_is_found(int seed)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true };
        NameId N(string s) => names.FromParts(s);
        ExprId Pi(ExprId d, ExprId b) => a.Forall(N("x"), d, b);
        ExprId Axiom(string name, ExprId type)
        {
            tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return a.Const(N(name), []);
        }

        ExprId type0 = a.Sort(levels.Literal(1));
        ExprId t = Axiom("T", type0);
        ExprId one = Pi(t, t), two = Pi(t, Pi(t, t));
        ExprId[] constants = [Axiom("a", t), Axiom("b", t), Axiom("c", t), Axiom("f", one), Axiom("g", one), Axiom("h", two), Axiom("k", two)];
        ExprId p = Axiom("P", Pi(t, Pi(t, type0)));
        ExprId Build(Term e, ExprId variable)
            => e.Args.Aggregate(e.Head == Variable ? variable : constants[e.Head], (f, x) => a.App(f, Build(x, variable)));

        var random = new Random(seed);
        int refused = 0;
        for (int n = 0; n < 40; n++)
        {
            Term left = Random(random, 3), right = Random(random, 3);
            ExprId Domain(Term l, Term r, ExprId variable) => a.App(a.App(p, Build(l, variable)), Build(r, variable));
            ExprId use = Axiom($"use{n}", Pi(t, Pi(Domain(left, right, a.BVar(0)), t)));
            int made = 0;
            // use a (d : P ...), closed and below a function, where d has the type with a in the place of the variable.
            void Call(Term l, Term r, bool good)
            {
                ExprId d = Axiom($"d{n}_{made++}", Domain(l, r, constants[0]));
                ExprId closed = a.App(a.App(use, constants[0]), d);
                ExprId open = a.App(a.App(constants[5], a.BVar(0)), closed);
                void Check(string name, ExprId type, ExprId value) => tc.AddDeclaration(ConstantKind.Definition, N($"{name}{n}_{made}"), [], type, value);
                // Below a function the argument is a variable of its own, so nothing is known about it from before.
                ExprId local = a.Lam(N("x"), t, a.Lam(N("y"), Domain(l, r, a.BVar(0)), a.App(a.App(use, a.BVar(1)), a.BVar(0))));
                ExprId localType = Pi(t, Pi(Domain(l, r, a.BVar(0)), t));
                if (good)
                {
                    Check("closed", t, closed);
                    Check("open", one, a.Lam(N("x"), t, open));
                    Check("local", localType, local);
                    return;
                }

                refused++;
                Assert.Throws<TypeCheckException>(() => Check("closed", t, closed));
                Assert.Throws<TypeCheckException>(() => Check("open", one, a.Lam(N("x"), t, open)));
                Assert.Throws<TypeCheckException>(() => Check("local", localType, local));
            }

            Call(left, right, good: true);
            foreach (Term other in Changed(left)) Call(other, right, good: false);
            foreach (Term other in Changed(right)) Call(left, other, good: false);
            Call(left, right, good: true);
        }

        Assert.True(refused > 300, $"{refused}");
    }

    private delegate uint Writer(ExprId pattern, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    /// <summary>
    /// A domain that was not prepared is written out and compared by its number. Each argument
    /// stands in its own place, also when all that are written are the same.
    /// </summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    public void Each_argument_is_compared_with_the_one_in_its_place(int count)
    {
        var names = new NameTable();
        var arena = new ExprArena(new LevelArena());
        var checker = new ValueChecker(new TypeChecker(new Env(), arena) { UseValueChecker = true }, new Env(), arena, arena.Levels);
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;
        ValueStore store = checker;
        var write = typeof(ValueChecker).GetMethod("EvalRev", Hidden)!.CreateDelegate<Writer>(checker);
        uint epoch = 0;
        NameId head = names.FromParts("P");
        uint[] atoms = [.. Enumerable.Range(0, count + 1).Select(i => store.MkConstMono(names.FromParts($"c{i}")))];
        uint Value(IEnumerable<uint> arguments) => store.MkApp(store.MkConstMono(head), arguments.ToArray());

        uint inner = store.MkConstMono(names.FromParts("f"));
        foreach (bool same in (bool[])[false, true])
            for (int nested = -1; nested < count; nested++)
            {
                // Every written argument is a variable: all the same one, or each its own. Variable i stands i places
                // before the end. One of them can be an application, which the walk goes into after the others.
                ExprId Written(int i)
                {
                    ExprId variable = arena.BVar((uint)(same ? 0 : count - 1 - i));
                    return i == nested ? arena.App(arena.Const(names.FromParts("f"), []), variable) : variable;
                }

                ExprId pattern = Enumerable.Range(0, count).Aggregate(arena.Const(head, []), (f, i) => arena.App(f, Written(i)));
                uint[] registers = [.. atoms.Take(count)];
                uint Argument(int i, uint atom) => i == nested ? store.MkApp(inner, [atom]) : atom;
                uint[] arguments = [.. Enumerable.Range(0, count).Select(i => Argument(i, atoms[same ? count - 1 : i]))];
                Assert.True(Value(arguments) == write(pattern, registers, ValueStore.EmptySub, ++epoch), $"{same}, {nested}");
                for (int at = 0; at < count; at++)
                {
                    uint[] other = [.. arguments];
                    other[at] = Argument(at, atoms[count]);
                    Assert.False(Value(other) == write(pattern, registers, ValueStore.EmptySub, ++epoch), $"{same}, {nested}, {at}");
                }
            }
    }
}
