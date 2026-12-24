// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The domain of a binder is compared with an argument's type part by part. A part that is wrong
/// has to be found wherever it stands: behind parts that still wait, below a constant whose
/// level arguments are met for the first time, and below one whose level arguments have
/// a number too large to be kept with the part.
/// </summary>
public sealed class PatternPartsTests
{
    private sealed class World
    {
        private int _serial;
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }
        internal ExprId Type { get; }
        internal ExprId D { get; }
        internal NameId U { get; }

        internal World(bool useValueChecker, int lists = 0)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = useValueChecker };
            Type = Arena.Sort(Levels.Literal(1));
            U = N("u");
            // Lists that come before all others take the numbers that fit in 16 bits.
            for (int i = 0, made = 0; made < lists; i++)
            {
                LevelId first = Levels.Param(N("p" + i));
                for (int k = 0; k <= i; k++, made += 2)
                {
                    LevelId second = Levels.Param(N("p" + k));
                    Arena.Const(N("unused"), [first, second]);
                    Arena.Const(N("unused"), [second, first, first]);
                }
            }
            Axiom("D", Type);
            D = C("D");
            for (int i = 0; i < 6; i++) Axiom("d" + i, D);
            Axiom("Wrap", Pi(Type, Type));
            Axiom("Fam", Pi(D, Type), U);
            Axiom("Pair", Pi(Type, Pi(Type, Type)), U);
            Axiom("Join", Pi(D, Pi(D, D)));
        }

        internal NameId N(string name) => Names.FromParts(name);
        internal ExprId C(string name, params LevelId[] levels) => Arena.Const(N(name), levels);
        internal ExprId V(uint index) => Arena.BVar(index);
        internal LevelId L(int level) => Levels.Literal(level);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);

        internal ExprId App(ExprId head, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) head = Arena.App(head, argument);
            return head;
        }

        internal void Axiom(string name, ExprId type, params NameId[] parameters)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), parameters, type, null);

        // The calls of a function that takes an element and a proof about it, on many elements in
        // one declaration, so that its domain is compiled and then compared with every one.
        internal bool Accepts(string function, string proof, params string[] others)
        {
            ExprId body = C("d0");
            for (int i = 0; i < 6; i++)
                body = App(C("Join"), body, App(C(function), C("d" + i), App(C(proof), C("d" + i))));
            for (int i = 0; i < others.Length; i++)
                body = App(C("Join"), body, App(C(function), C("d" + i), App(C(others[i]), C("d" + i))));
            try
            {
                Tc.AddDeclaration(ConstantKind.Definition, N("t" + _serial++), [], D, body);
                return true;
            }
            catch (TypeCheckException)
            {
                return false;
            }
        }
    }

    private static bool[] Kernels => [true, false];

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_list_with_a_large_number_is_compared_below_the_root_and_at_it(bool atRoot)
    {
        foreach (bool values in Kernels)
        {
            var w = new World(values, lists: 1 << 16);
            ExprId Domain(int level, uint variable)
            {
                ExprId family = w.App(w.C("Fam", w.L(level)), w.V(variable));
                return atRoot ? family : w.App(w.C("Wrap"), family);
            }

            w.Axiom("use", w.Pi(w.D, w.Pi(Domain(3, 0), w.D)));
            w.Axiom("good", w.Pi(w.D, Domain(3, 0)));
            w.Axiom("bad", w.Pi(w.D, Domain(4, 0)));
            Assert.True(w.Accepts("use", "good"));
            Assert.True(w.Accepts("use", "good", "good"));
            Assert.False(w.Accepts("use", "good", "bad"));
            Assert.False(w.Accepts("use", "bad"));
            Assert.True(w.Accepts("use", "good", "good", "good"));
        }
    }

    // Four leaves below three pairs. The last part met is the first looked at, so each leaf is
    // behind another number of parts that wait.
    [Theory]
    [InlineData(0)]
    [InlineData(1 << 16)]
    public void A_wrong_leaf_is_found_behind_parts_that_wait(int lists)
    {
        foreach (bool values in Kernels)
        {
            var w = new World(values, lists);
            ExprId Leaf(int level) => w.App(w.C("Wrap"), w.App(w.C("Fam", w.L(level)), w.V(0)));
            ExprId Tree(int[] leaves, int top)
            {
                ExprId Pair(int level, ExprId left, ExprId right) => w.App(w.C("Pair", w.L(level)), left, right);
                return Pair(top, Pair(6, Leaf(leaves[0]), Leaf(leaves[1])), Pair(7, Leaf(leaves[2]), Leaf(leaves[3])));
            }

            int[] right = [1, 2, 3, 4];
            w.Axiom("use", w.Pi(w.D, w.Pi(Tree(right, 5), w.D)));
            w.Axiom("good", w.Pi(w.D, Tree(right, 5)));
            for (int wrong = 0; wrong < 4; wrong++)
            {
                int[] leaves = [.. right];
                leaves[wrong] = 9;
                w.Axiom("bad" + wrong, w.Pi(w.D, Tree(leaves, 5)));
            }
            w.Axiom("bad4", w.Pi(w.D, Tree(right, 8)));

            Assert.True(w.Accepts("use", "good"));
            for (int wrong = 0; wrong < 5; wrong++)
            {
                Assert.False(w.Accepts("use", "good", "good", "bad" + wrong));
                // What a refused comparison left behind has no part in the next.
                Assert.True(w.Accepts("use", "good", "good"));
            }
        }
    }

    // The level arguments of the parts read a parameter, so they are known only once the
    // function has been given its own, and are new for each.
    [Theory]
    [InlineData(0)]
    [InlineData(1 << 16)]
    public void Parts_with_a_level_parameter_are_compared_under_each_level(int lists)
    {
        foreach (bool values in Kernels)
        {
            var w = new World(values, lists);
            ExprId Tree(LevelId first, LevelId second) => w.App(w.C("Pair", second),
                w.App(w.C("Wrap"), w.App(w.C("Fam", first), w.V(0))),
                w.App(w.C("Pair", first), w.App(w.C("Fam", second), w.V(0)), w.App(w.C("Wrap"), w.App(w.C("Fam", second), w.V(0)))));
            LevelId u = w.Levels.Param(w.U), next = w.Levels.Succ(u);
            w.Axiom("use", w.Pi(w.D, w.Pi(Tree(u, next), w.D)), w.U);
            w.Axiom("make", w.Pi(w.D, Tree(u, next)), w.U);
            w.Axiom("swapped", w.Pi(w.D, Tree(next, u)), w.U);

            bool Accepts(int calls, int wrongAt, string maker, int makerLevel)
            {
                ExprId body = w.C("d0");
                for (int i = 0; i < calls; i++)
                {
                    ExprId element = w.C("d" + i % 6);
                    bool wrong = i == wrongAt;
                    ExprId proof = w.App(w.C(wrong ? maker : "make", w.L(wrong ? makerLevel : 1 + i)), element);
                    body = w.App(w.C("Join"), body, w.App(w.C("use", w.L(1 + i)), element, proof));
                }
                try
                {
                    w.Tc.AddDeclaration(ConstantKind.Definition, w.N($"t{calls}.{wrongAt}.{maker}.{makerLevel}"), [], w.D, body);
                    return true;
                }
                catch (TypeCheckException)
                {
                    return false;
                }
            }

            Assert.True(Accepts(12, -1, "make", 0));
            for (int at = 0; at < 12; at += 3)
            {
                Assert.False(Accepts(12, at, "make", 2 + at));
                Assert.False(Accepts(12, at, "swapped", 1 + at));
                Assert.True(Accepts(13 + at, -1, "make", 0));
            }
        }
    }

    // The caller has a level parameter of the same name. A part that is read without the
    // level that the function was given looks like the caller's own.
    [Theory]
    [InlineData(0)]
    [InlineData(1 << 16)]
    public void A_level_parameter_of_the_function_is_not_the_callers(int lists)
    {
        foreach (bool values in Kernels)
        {
            var w = new World(values, lists);
            LevelId u = w.Levels.Param(w.U), next = w.Levels.Succ(u);
            ExprId Domain(bool deep)
            {
                ExprId family = w.App(w.C("Fam", u), w.V(0));
                return deep ? w.App(w.C("Wrap"), family) : family;
            }

            foreach (bool deep in new[] { false, true })
            {
                string use = "use" + deep, make = "make" + deep;
                w.Axiom(use, w.Pi(w.D, w.Pi(Domain(deep), w.D)), w.U);
                w.Axiom(make, w.Pi(w.D, Domain(deep)), w.U);
                bool Accepts(string name, LevelId last)
                {
                    ExprId body = w.C("d0");
                    for (int i = 0; i < 6; i++)
                    {
                        ExprId element = w.C("d" + i);
                        body = w.App(w.C("Join"), body, w.App(w.C(use, next), element, w.App(w.C(make, i == 5 ? last : next), element)));
                    }
                    try
                    {
                        w.Tc.AddDeclaration(ConstantKind.Definition, w.N(name), [w.U], w.D, body);
                        return true;
                    }
                    catch (TypeCheckException)
                    {
                        return false;
                    }
                }

                Assert.True(Accepts("right" + deep, next));
                Assert.False(Accepts("wrong" + deep, u));
                Assert.True(Accepts("again" + deep, next));
            }
        }
    }
}
