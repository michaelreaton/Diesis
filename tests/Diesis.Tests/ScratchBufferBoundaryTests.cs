// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The checker keeps short argument, field and universe lists in fixed scratch buffers of 4, 16,
/// 32, 64 or 128 entries and moves longer ones to rented or heap arrays. These tests take widths
/// on both sides of each capacity and ask for the first, a middle and the last position, so a
/// list that is cut short, shifted or read from the wrong buffer changes an answer.
/// </summary>
public sealed class ScratchBufferBoundaryTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(int width)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            for (int i = 0; i < width; i++)
                Tc.AddDeclaration(ConstantKind.Axiom, N("P" + i), [], Prop, null);
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        /// <summary>fun x0 ... x(width-1) : Prop => x(pick).</summary>
        public ExprId Select(int width, int pick)
        {
            ExprId body = Arena.BVar((uint)(width - 1 - pick));
            for (int i = 0; i < width; i++) body = Arena.Lam(N("x"), Prop, body);
            return body;
        }

        /// <summary>head P0 ... P(count-1).</summary>
        public ExprId ApplyToAxioms(ExprId head, int count)
        {
            for (int i = 0; i < count; i++) head = Arena.App(head, C("P" + i));
            return head;
        }
    }

    public static TheoryData<int> Widths()
    {
        var data = new TheoryData<int>();
        foreach (int capacity in new[] { 4, 16, 32, 64, 128 })
            for (int width = capacity - 1; width <= capacity + 2; width++)
                data.Add(width);
        data.Add(1);
        data.Add(2);
        return data;
    }

    private static IEnumerable<int> Picks(int width)
    {
        yield return 0;
        if (width > 2) yield return width / 2;
        if (width > 1) yield return width - 1;
    }

    private static int Other(int pick, int width) => (pick + 1) % width;

    [Theory]
    [MemberData(nameof(Widths))]
    public void Wide_beta_returns_the_chosen_argument(int width)
    {
        var f = new Fixture(width);
        ExprArena a = f.Arena;
        foreach (int pick in Picks(width))
        {
            ExprId call = f.ApplyToAxioms(f.Select(width, pick), width);
            Assert.True(f.Tc.IsDefEq(f.Tc.Infer(call), f.Prop));
            Assert.True(f.Tc.IsDefEq(call, f.C("P" + pick)));
            Assert.True(f.Tc.IsDefEq(f.C("P" + pick), call));
            if (width > 1) Assert.False(f.Tc.IsDefEq(call, f.C("P" + Other(pick, width))));

            // The same call behind a definition goes through unfolding first.
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("pick" + pick), [], f.Prop, call);
            Assert.True(f.Tc.IsDefEq(f.C("pick" + pick), f.C("P" + pick)));
            if (width > 1) Assert.False(f.Tc.IsDefEq(f.C("pick" + pick), f.C("P" + Other(pick, width))));
        }

        // One argument short of saturation leaves a function of the last argument.
        ExprId partial = f.ApplyToAxioms(f.Select(width, width - 1), width - 1);
        ExprId identity = a.Lam(f.N("x"), f.Prop, a.BVar(0));
        Assert.True(f.Tc.IsDefEq(partial, identity));
        if (width > 1)
        {
            ExprId constant = a.Lam(f.N("x"), f.Prop, f.C("P0"));
            Assert.False(f.Tc.IsDefEq(partial, constant));
            Assert.True(f.Tc.IsDefEq(f.ApplyToAxioms(f.Select(width, 0), width - 1), constant));
        }
    }

    [Theory]
    [MemberData(nameof(Widths))]
    public void Structure_projection_recursor_and_eta_agree_at_every_field(int width)
    {
        var f = new Fixture(width);
        ExprArena a = f.Arena;
        NameId structure = f.N("S");
        ExprId s = f.C("S");
        ExprId mkType = s;
        for (int i = 0; i < width; i++) mkType = f.Arrow(f.Prop, mkType);
        f.Tc.AddInductive(new InductiveDecl(structure, [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("mk"), mkType)]), f.N("S.rec"));

        ExprId value = f.ApplyToAxioms(f.C("mk"), width);
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(value), s));
        ExprId motive = a.Lam(f.N("t"), s, f.Prop);
        ExprId recursor = a.Const(f.N("S.rec"), [f.Levels.Literal(1)]);
        foreach (int pick in Picks(width))
        {
            ExprId expected = f.C("P" + pick);
            ExprId projected = a.Proj(structure, (uint)pick, value);
            Assert.True(f.Tc.IsDefEq(projected, expected));
            ExprId eliminated = a.App(a.App(a.App(recursor, motive), f.Select(width, pick)), value);
            Assert.True(f.Tc.IsDefEq(f.Tc.Infer(eliminated), f.Prop));
            Assert.True(f.Tc.IsDefEq(eliminated, expected));
            Assert.True(f.Tc.IsDefEq(eliminated, projected));
            if (width > 1)
            {
                ExprId other = f.C("P" + Other(pick, width));
                Assert.False(f.Tc.IsDefEq(projected, other));
                Assert.False(f.Tc.IsDefEq(eliminated, other));
            }
        }

        // Eta: an opaque value equals the constructor applied to its own projections,
        // in that order of fields and in no other.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("s"), [], s, null);
        ExprId Rebuild(Func<int, int> field)
        {
            ExprId rebuilt = f.C("mk");
            for (int i = 0; i < width; i++) rebuilt = a.App(rebuilt, a.Proj(structure, (uint)field(i), f.C("s")));
            return rebuilt;
        }
        Assert.True(f.Tc.IsDefEq(Rebuild(i => i), f.C("s")));
        Assert.True(f.Tc.IsDefEq(f.C("s"), Rebuild(i => i)));
        if (width > 1)
        {
            // Exchange the last two fields.
            ExprId exchanged = Rebuild(i => i == width - 1 ? width - 2 : i == width - 2 ? width - 1 : i);
            Assert.False(f.Tc.IsDefEq(exchanged, f.C("s")));
            Assert.False(f.Tc.IsDefEq(f.C("s"), exchanged));
        }

        // A constructor applied to one argument too few is rejected as a value of the structure.
        ExprId shortValue = f.ApplyToAxioms(f.C("mk"), width - 1);
        Assert.False(f.Tc.IsDefEq(f.Tc.Infer(shortValue), s));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(value, f.C("P0"))));
    }

    [Theory]
    [MemberData(nameof(Widths))]
    public void Enumeration_recursor_selects_the_matching_minor(int width)
    {
        var f = new Fixture(width);
        ExprArena a = f.Arena;
        ExprId e = f.C("E");
        var constructors = new ConstructorDecl[width];
        for (int i = 0; i < width; i++) constructors[i] = new ConstructorDecl(f.N("c" + i), e);
        f.Tc.AddInductive(new InductiveDecl(f.N("E"), [], f.Type0, 0, 0, constructors), f.N("E.rec"));

        ExprId motive = a.Lam(f.N("t"), e, f.Prop);
        ExprId minors = f.ApplyToAxioms(a.App(a.Const(f.N("E.rec"), [f.Levels.Literal(1)]), motive), width);
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(minors), f.Arrow(e, f.Prop)));
        foreach (int pick in Picks(width))
        {
            ExprId eliminated = a.App(minors, f.C("c" + pick));
            Assert.True(f.Tc.IsDefEq(eliminated, f.C("P" + pick)));
            if (width > 1) Assert.False(f.Tc.IsDefEq(eliminated, f.C("P" + Other(pick, width))));
            if (width > 1) Assert.False(f.Tc.IsDefEq(f.C("c" + pick), f.C("c" + Other(pick, width))));
        }

        // A constructor name that repeats an earlier one is refused whatever the width.
        var repeated = new ConstructorDecl[width + 1];
        ExprId e2 = f.C("E2");
        for (int i = 0; i < width; i++) repeated[i] = new ConstructorDecl(f.N("d" + i), e2);
        repeated[width] = new ConstructorDecl(f.N("d0"), e2);
        Assert.Throws<InductiveException>(() =>
            f.Tc.AddInductive(new InductiveDecl(f.N("E2"), [], f.Type0, 0, 0, repeated), f.N("E2.rec")));
    }

    [Theory]
    [MemberData(nameof(Widths))]
    public void Universe_lists_instantiate_by_position(int width)
    {
        var f = new Fixture(0);
        ExprArena a = f.Arena;
        var names = new NameId[width];
        var parameters = new LevelId[width];
        var arguments = new LevelId[width];
        for (int i = 0; i < width; i++)
        {
            names[i] = f.N("v" + i);
            parameters[i] = f.Levels.Param(names[i]);
            arguments[i] = f.Levels.Literal(i + 1);
        }

        foreach (int pick in Picks(width))
        {
            LevelId above = f.Levels.Succ(parameters[pick]);
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A" + pick), names, a.Sort(above), null);
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("D" + pick), names,
                a.Sort(f.Levels.Succ(above)), a.Sort(above));

            ExprId expected = a.Sort(f.Levels.Literal(pick + 2));
            ExprId tooHigh = a.Sort(f.Levels.Literal(pick + 3));
            ExprId axiomType = f.Tc.Infer(a.Const(f.N("A" + pick), arguments));
            Assert.True(f.Tc.IsDefEq(axiomType, expected));
            Assert.False(f.Tc.IsDefEq(axiomType, tooHigh));
            ExprId unfolded = a.Const(f.N("D" + pick), arguments);
            Assert.True(f.Tc.IsDefEq(unfolded, expected));
            Assert.False(f.Tc.IsDefEq(unfolded, tooHigh));
        }

        // The maximum of every parameter: arguments 1 to width give width.
        LevelId all = parameters[0];
        for (int i = 1; i < width; i++) all = f.Levels.Max(all, parameters[i]);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), names, a.Sort(all), null);
        ExprId maximum = f.Tc.Infer(a.Const(f.N("M"), arguments));
        Assert.True(f.Tc.IsDefEq(maximum, a.Sort(f.Levels.Literal(width))));
        Assert.False(f.Tc.IsDefEq(maximum, a.Sort(f.Levels.Literal(width + 1))));
        if (width > 1) Assert.False(f.Tc.IsDefEq(maximum, a.Sort(f.Levels.Literal(width - 1))));

        // One universe too few or too many is an error, not a shorter list.
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.Const(f.N("M"), arguments.AsSpan(0, width - 1))));
        var longer = new LevelId[width + 1];
        arguments.CopyTo(longer, 0);
        longer[width] = f.Levels.Literal(1);
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.Const(f.N("M"), longer)));
    }
}
