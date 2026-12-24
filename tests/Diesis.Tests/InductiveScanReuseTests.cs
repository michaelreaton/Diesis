// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The occurrence scans of the inductive checks keep their working storage from one declaration to
/// the next. One checker admits a run of families, some nested, some not, some refused half way
/// through a scan, and each answer must be the one a fresh checker gives.
/// </summary>
public sealed class InductiveScanReuseTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }

        public void AddNat()
        {
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(Sub("Nat", "zero"), nat),
                new ConstructorDecl(Sub("Nat", "succ"), Arrow(nat, nat)),
            ]), Sub("Nat", "rec"));
        }

        public void AddList()
        {
            ExprArena a = Arena;
            ExprId listOf(uint alpha) => a.App(C("List"), a.BVar(alpha));
            Tc.AddInductive(new InductiveDecl(N("List"), [], Arrow(Type0, Type0), 1, 0,
            [
                new ConstructorDecl(Sub("List", "nil"), a.Forall(N("α"), Type0, listOf(0))),
                new ConstructorDecl(Sub("List", "cons"),
                    a.Forall(N("α"), Type0,
                        a.Forall(N("head"), a.BVar(0),
                            a.Forall(N("tail"), listOf(1), listOf(2))))),
            ]), Sub("List", "rec"));
        }

        /// <summary>inductive <paramref name="name"/> : Type | node : List name → name</summary>
        public RecursorMeta[] AddRose(string name)
            => Tc.AddInductiveFamily(
                [
                    new InductiveDecl(N(name), [], Type0, 0, 0,
                    [
                        new ConstructorDecl(Sub(name, "node"), Arrow(App(C("List"), C(name)), C(name))),
                    ]),
                ],
                [Sub(name, "rec")],
                k => Sub(name, "rec_" + k));

        /// <summary>inductive <paramref name="name"/> : Type | mk : (List Nat) → (Nat → Nat) → name</summary>
        public RecursorMeta AddFlat(string name)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Type0, 0, 0,
            [
                new ConstructorDecl(Sub(name, "mk"),
                    Arrow(App(C("List"), C("Nat")), Arrow(Arrow(C("Nat"), C("Nat")), C(name)))),
            ]), Sub(name, "rec"));

        /// <summary>inductive <paramref name="name"/> : Type | mk : (name → Nat) → name</summary>
        public void AddNegative(string name)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Type0, 0, 0,
            [
                new ConstructorDecl(Sub(name, "mk"), Arrow(Arrow(C(name), C("Nat")), C(name))),
            ]), Sub(name, "rec"));

        /// <summary>inductive <paramref name="name"/> (α : Type) : Type | mk : name Nat</summary>
        public void AddNonUniform(string name)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Arrow(Type0, Type0), 1, 0,
            [
                new ConstructorDecl(Sub(name, "mk"),
                    Arena.Forall(N("α"), Type0, App(C(name), C("Nat")))),
            ]), Sub(name, "rec"));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_run_of_families_is_admitted_as_each_is_by_itself(bool useValueChecker)
    {
        var f = new Fixture(useValueChecker);
        f.AddNat();
        f.AddList();

        for (int round = 0; round < 6; round++)
        {
            RecursorMeta[] rose = f.AddRose("Rose" + round);
            Assert.Equal(2, rose.Length);
            Assert.Equal(1u, f.Tc.FindInductive(f.N("Rose" + round))!.NumNested);

            RecursorMeta flat = f.AddFlat("Flat" + round);
            Assert.Equal(0u, f.Tc.FindInductive(f.N("Flat" + round))!.NumNested);
            Assert.Equal(1u, flat.NumMinors);

            // A refusal half way through a scan leaves nothing in the next one.
            var negative = Assert.Throws<InductiveException>(() => f.AddNegative("Bad" + round));
            Assert.Equal(InductiveErrorCode.NotStrictlyPositive, negative.Code);
            var uniform = Assert.Throws<InductiveException>(() => f.AddNonUniform("Skew" + round));
            Assert.Equal(InductiveErrorCode.NonUniformOccurrence, uniform.Code);
            Assert.False(f.Env.Contains(f.N("Bad" + round)));
            Assert.False(f.Env.Contains(f.N("Skew" + round)));
        }
    }
}
