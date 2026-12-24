// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A projection is of the structure it names: applied to a value of another structure it is
/// refused, whatever that structure's fields are.
/// </summary>
/// <remarks>
/// <c>S</c> has one field, a proof of <c>Bad</c>; <c>T</c> has one field of the type
/// <c>D</c>. <c>(T.mk d).1</c> read as a projection of <c>S</c> would be a proof of
/// <c>Bad</c> made from nothing, if the kernel took the field's type from the structure named
/// without asking that the value is of that structure.
/// </remarks>
public sealed class ProjectionStructureNameTests
{
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_projection_naming_another_structure_than_its_value_is_refused(bool useValueChecker)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { MotiveUniverse = names.FromParts("u"), UseValueChecker = useValueChecker };
        ExprId type0 = arena.Sort(levels.Literal(1));
        ExprId prop = arena.Sort(LevelArena.Zero);
        NameId any = names.FromParts("_");
        ExprId C(string n) => arena.Const(names.FromParts(n), ReadOnlySpan<LevelId>.Empty);

        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("Bad"), [], prop, null);
        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("D"), [], type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("d"), [], C("D"), null);

        NameId s = names.FromParts("S"), t = names.FromParts("T");
        tc.AddInductive(new InductiveDecl(s, [], type0, 0, 0,
            [new ConstructorDecl(names.Str(s, "mk"), arena.Forall(any, C("Bad"), C("S")))]), names.Str(s, "rec"));
        tc.AddInductive(new InductiveDecl(t, [], type0, 0, 0,
            [new ConstructorDecl(names.Str(t, "mk"), arena.Forall(any, C("D"), C("T")))]), names.Str(t, "rec"));

        ExprId tValue = arena.App(arena.Const(names.Str(t, "mk"), ReadOnlySpan<LevelId>.Empty), C("d"));

        // The projection of its own structure is accepted: def ok : D := (T.mk d).1
        long checkedBefore = tc.ValueCheckerDeclarationsChecked;
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok"), [], C("D"), arena.Proj(t, 0, tValue));
        Assert.Equal(useValueChecker ? checkedBefore + 1 : 0, tc.ValueCheckerDeclarationsChecked);

        // theorem oops : Bad := (T.mk d).1, read as a projection of S
        Assert.ThrowsAny<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Theorem, names.FromParts("oops"), [], C("Bad"), arena.Proj(s, 0, tValue)));
        Assert.Null(env.Find(names.FromParts("oops")));
    }
}
