// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An axiom has no value: a constant with a type and a value is a definition, a theorem or an
/// opaque constant, and is declared as one.
/// </summary>
/// <remarks>
/// Admission from a manifest refused an axiom with a value; the full check of either kernel
/// checked the value against the type and admitted the constant as an axiom. Nothing false
/// followed, since the value was checked and the axiom is reported, but the same declaration
/// was accepted one way and refused the other.
/// </remarks>
public sealed class AxiomValueTests
{
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_axiom_with_a_value_is_refused_however_it_is_offered(bool useValueChecker)
    {
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var env = new Env();
        var names = new NameTable();
        var tc = new TypeChecker(env, a) { UseValueChecker = useValueChecker };
        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId type = a.Sort(levels.Literal(1));

        var ex = Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("direct"), [], type, prop));
        Assert.Contains("has a value", ex.Message, StringComparison.Ordinal);
        Assert.Null(env.Find(names.FromParts("direct")));

        ConstantInfo registered = tc.Register(ConstantKind.Axiom, names.FromParts("registered"), [], type, prop);
        Assert.Equal([registered], tc.ScheduleRest());
        ex = Assert.Throws<TypeCheckException>(() => tc.CheckRegistered(registered));
        Assert.Contains("has a value", ex.Message, StringComparison.Ordinal);

        ex = Assert.Throws<TypeCheckException>(() => tc.AdmitPreverified(
            ConstantKind.Axiom, names.FromParts("listed"), [], type, prop, ReducibilityKind.Regular, null));
        Assert.Contains("has a value", ex.Message, StringComparison.Ordinal);
        Assert.Null(env.Find(names.FromParts("listed")));

        // The same constant as a definition is admitted.
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("direct"), [], type, prop);
        Assert.NotNull(env.Find(names.FromParts("direct")));
    }
}
