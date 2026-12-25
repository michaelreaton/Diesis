// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Shared level DAGs kept as written (such as <c>max l l</c>, <c>imax l l</c>, and
/// <c>max (succ l) l</c>) stay linear in DAG size under parameter instantiation,
/// substitution, positivity queries, and declared-universe validation.
/// </summary>
public sealed class LevelDagMemoTests
{
    private const int StepCeiling = 50_000;

    private static LevelId BuildMaxDup(LevelArena levels, LevelId baseLevel, int depth)
    {
        LevelId cur = baseLevel;
        for (int i = 0; i < depth; i++)
            cur = levels.MaxAsWritten(cur, cur);
        return cur;
    }

    private static LevelId BuildIMaxDup(LevelArena levels, LevelId baseLevel, int depth)
    {
        LevelId cur = baseLevel;
        for (int i = 0; i < depth; i++)
            cur = levels.IMaxAsWritten(cur, cur);
        return cur;
    }

    private static LevelId BuildMaxSucc(LevelArena levels, LevelId baseLevel, int depth)
    {
        LevelId cur = baseLevel;
        for (int i = 0; i < depth; i++)
            cur = levels.MaxAsWritten(levels.Succ(cur), cur);
        return cur;
    }

    private static LevelId AddOffset(LevelArena levels, LevelId l, int count)
    {
        for (int i = 0; i < count; i++) l = levels.Succ(l);
        return l;
    }

    [Fact]
    public void Instantiating_shared_as_written_level_dags_stays_linear()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        NameId u = names.FromParts("u");
        NameId v = names.FromParts("v");
        LevelId lu = levels.Param(u);
        LevelId lv = levels.Param(v);

        const int depth = 40;
        LevelId maxDup = BuildMaxDup(levels, lu, depth);
        LevelId imaxDup = BuildIMaxDup(levels, lu, depth);
        LevelId maxSucc = BuildMaxSucc(levels, lu, depth);
        LevelId imaxOfMaxDup = levels.IMaxAsWritten(levels.Succ(lu), maxDup);

        NameId[] ps = [u];
        LevelId[] toV = [lv];
        LevelId[] toOne = [levels.Succ(LevelArena.Zero)];
        LevelId[] toZero = [LevelArena.Zero];

        int steps = 0;
        void Tick()
        {
            if (++steps > StepCeiling)
                throw new InvalidOperationException($"Exceeded {StepCeiling} level instantiation steps.");
        }

        LevelId r1 = levels.InstantiateParams(maxDup, ps, toV, Tick);
        LevelId r2 = levels.InstantiateParams(imaxDup, ps, toOne, Tick);
        LevelId r3 = levels.InstantiateParams(maxSucc, ps, toV, Tick);
        LevelId r4 = levels.InstantiateParams(imaxOfMaxDup, ps, toZero, Tick);

        Assert.True(levels.Equiv(r1, lv));
        Assert.True(levels.Equiv(r2, levels.Succ(LevelArena.Zero)));
        Assert.True(levels.Equiv(r3, AddOffset(levels, lv, depth)));
        Assert.Equal(LevelArena.Zero, r4);
        Assert.True(steps < 2_000, $"Expected linear steps for level DAG instantiation, got {steps}.");
    }

    [Fact]
    public void Substituting_shared_as_written_level_dags_stays_linear()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        LevelId lu = levels.Param(names.FromParts("u"));
        LevelId lv = levels.Param(names.FromParts("v"));

        const int depth = 40;
        LevelId maxDup = BuildMaxDup(levels, lu, depth);
        LevelId imaxDup = BuildIMaxDup(levels, lu, depth);
        LevelId maxSucc = BuildMaxSucc(levels, lu, depth);

        int steps = 0;
        void Tick()
        {
            if (++steps > StepCeiling)
                throw new InvalidOperationException($"Exceeded {StepCeiling} level substitution steps.");
        }

        LevelId r1 = levels.Substitute(maxDup, lu, lv, Tick);
        LevelId r2 = levels.Substitute(imaxDup, lu, lv, Tick);
        LevelId r3 = levels.Substitute(maxSucc, lu, lv, Tick);

        Assert.True(levels.Equiv(r1, lv));
        Assert.True(levels.Equiv(r2, lv));
        Assert.True(levels.Equiv(r3, AddOffset(levels, lv, depth)));
        Assert.True(steps < 2_000, $"Expected linear steps for level DAG substitution, got {steps}.");
    }

    [Fact]
    public void Positivity_and_imax_instantiation_on_shared_dags_stay_exact()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena);

        LevelId lu = levels.Param(names.FromParts("u"));
        LevelId one = levels.Succ(LevelArena.Zero);
        const int depth = 40;

        LevelId maxZero = BuildMaxDup(levels, LevelArena.Zero, depth);
        LevelId maxParam = BuildMaxDup(levels, lu, depth);
        LevelId maxOne = BuildMaxDup(levels, one, depth);
        LevelId imaxParam = BuildIMaxDup(levels, lu, depth);
        LevelId imaxOne = BuildIMaxDup(levels, one, depth);
        LevelId maxSucc = BuildMaxSucc(levels, lu, depth);

        Assert.False(tc.IsNeverZero(maxZero));
        Assert.False(tc.IsNeverZero(maxParam));
        Assert.True(tc.IsNeverZero(maxOne));
        Assert.False(tc.IsNeverZero(imaxParam));
        Assert.True(tc.IsNeverZero(imaxOne));
        Assert.True(tc.IsNeverZero(maxSucc));

        // IMaxInstantiated queries IsNotZero on the right operand.
        LevelId im1 = levels.IMaxInstantiated(lu, maxParam);
        LevelId im2 = levels.IMaxInstantiated(lu, maxOne);
        Assert.True(levels.Equiv(im1, lu));
        Assert.True(levels.Equiv(im2, levels.Max(lu, one)));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Checking_declared_universes_and_inductive_on_shared_dags_stays_linear(bool useValueChecker)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = useValueChecker };
        tc.MotiveUniverse = names.FromParts("m");
        tc.MaxTraverseStepsPerDeclaration = StepCeiling;

        NameId u = names.FromParts("u");
        NameId v = names.FromParts("v");
        NameId undeclared = names.FromParts("w");
        LevelId lu = levels.Param(u);
        LevelId lv = levels.Param(v);
        LevelId lw = levels.Param(undeclared);

        const int depth = 40;
        LevelId maxDup = BuildMaxDup(levels, lu, depth);
        LevelId imaxDup = BuildIMaxDup(levels, lu, depth);
        LevelId maxSucc = BuildMaxSucc(levels, lu, depth);

        // Sort with shared DAGs.
        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("A1"), [u], arena.Sort(maxDup), null);
        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("A2"), [u], arena.Sort(imaxDup), null);
        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("A3"), [u], arena.Sort(maxSucc), null);

        // Constant levels and definition instantiation with shared DAGs.
        NameId dName = names.FromParts("D");
        tc.AddDeclaration(
            ConstantKind.Definition,
            dName,
            [u],
            arena.Sort(levels.Succ(maxSucc)),
            arena.Sort(maxSucc));
        tc.AddDeclaration(
            ConstantKind.Definition,
            names.FromParts("T"),
            [v],
            arena.Sort(levels.Succ(AddOffset(levels, lv, depth))),
            arena.Const(dName, [lv]));

        // Inductive type with shared DAG level.
        NameId indName = names.FromParts("Box");
        ExprId indConst = arena.Const(indName, [lu]);
        tc.AddInductive(
            new InductiveDecl(
                indName,
                [u],
                arena.Sort(levels.Succ(maxDup)),
                0,
                0,
                [new ConstructorDecl(names.Str(indName, "mk"), indConst)]),
            names.Str(indName, "rec"));

        // Soundness: an undeclared universe parameter or metavariable hidden at the base is still rejected.
        LevelId badParam = BuildMaxDup(levels, lw, depth);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("BadParam"), [u], arena.Sort(badParam), null));

        LevelId badSucc = BuildMaxSucc(levels, lw, depth);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("BadSucc"), [u], arena.Sort(badSucc), null));

        LevelId badMVar = BuildMaxDup(levels, levels.MVar(1), depth);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("BadMVar"), [u], arena.Sort(badMVar), null));
    }
}
