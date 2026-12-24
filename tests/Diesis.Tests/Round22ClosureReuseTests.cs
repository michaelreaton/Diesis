// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 22: the recent-closure probe rejects a candidate whose innermost
/// binding differs before comparing the whole support. Open applications
/// evaluated under environments that differ only in variable 0 must stay
/// distinct, and ones that agree must still be shared soundly.
/// </summary>
public abstract class Round22ClosureReuseTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private sealed record Fixture(NameTable Names, ExprArena Arena, Env Env, TypeChecker Tc,
        ExprId A, ExprId Ca, ExprId Cb, ExprId P, ExprId F, ExprId Pair, ExprId Mk);

    private Fixture Build()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };
        ExprId type = arena.Sort(levels.Literal(1));
        ExprId Ax(string n, ExprId ty)
        {
            NameId id = names.FromParts(n);
            tc.AddDeclaration(ConstantKind.Axiom, id, Array.Empty<NameId>(), ty, null);
            return arena.Const(id, ReadOnlySpan<LevelId>.Empty);
        }
        ExprId a = Ax("A", type);
        ExprId ca = Ax("a", a);
        ExprId cb = Ax("b", a);
        ExprId p = Ax("P", arena.Forall(names.FromParts("v"), a, type));
        // f : A -> A -> (q : A) -> P q
        ExprId f = Ax("f", arena.Forall(names.FromParts("x"), a,
            arena.Forall(names.FromParts("z"), a, arena.Forall(names.FromParts("q"), a, arena.App(p, arena.BVar(0))))));
        ExprId pair = Ax("Pair", arena.Forall(names.FromParts("s"), type, arena.Forall(names.FromParts("t"), type, type)));
        // mk : (s t : Type) -> s -> t -> Pair s t
        ExprId mk = Ax("mk", arena.Forall(names.FromParts("s"), type, arena.Forall(names.FromParts("t"), type,
            arena.Forall(names.FromParts("u"), arena.BVar(1), arena.Forall(names.FromParts("w"), arena.BVar(1),
                arena.App(arena.App(pair, arena.BVar(3)), arena.BVar(2)))))));
        return new Fixture(names, arena, env, tc, a, ca, cb, p, f, pair, mk);
    }

    // Under fun x: let w := x; let y := c; f x w y, for c = a and c = b.
    // The body reads three variables, so the graph keys it by environment
    // and the recent-closure probe compares environments that differ only
    // in the innermost binding.
    private static ExprId Inner(Fixture s, ExprId c)
    {
        ExprArena ar = s.Arena;
        ExprId body = ar.App(ar.App(ar.App(s.F, ar.BVar(2)), ar.BVar(1)), ar.BVar(0));
        return ar.Let(s.Names.FromParts("w"), s.A, ar.BVar(0),
            ar.Let(s.Names.FromParts("y"), s.A, c, body));
    }

    [Fact]
    public void Open_applications_differing_only_in_innermost_binding_stay_distinct()
    {
        Fixture s = Build();
        ExprArena ar = s.Arena;
        ExprId pa = ar.App(s.P, s.Ca);
        ExprId pb = ar.App(s.P, s.Cb);
        ExprId value = ar.Lam(s.Names.FromParts("x"), s.A,
            ar.App(ar.App(ar.App(ar.App(s.Mk, pa), pb), Inner(s, s.Ca)), Inner(s, s.Cb)));
        ExprId Ty(ExprId first, ExprId second)
            => ar.Forall(s.Names.FromParts("x"), s.A, ar.App(ar.App(s.Pair, first), second));

        s.Tc.AddDeclaration(ConstantKind.Definition, s.Names.FromParts("reuse_ok"), Array.Empty<NameId>(), Ty(pa, pb), value);
        // A shared value for the two components would make either claim hold.
        Assert.Throws<TypeCheckException>(() =>
            s.Tc.AddDeclaration(ConstantKind.Definition, s.Names.FromParts("reuse_bad"), Array.Empty<NameId>(), Ty(pa, pa), value));
        Assert.Throws<TypeCheckException>(() =>
            s.Tc.AddDeclaration(ConstantKind.Definition, s.Names.FromParts("reuse_bad2"), Array.Empty<NameId>(), Ty(pb, pb), value));
    }

    [Fact]
    public void Many_constants_and_substitutions_survive_larger_session_tables()
    {
        // Polymorphic constants under several substitutions exercise the
        // evaluated-constant, level-list and exact-closure tables together.
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };
        NameId u = names.FromParts("u");
        LevelId lu = levels.Param(u);
        ExprId sortU = arena.Sort(levels.Succ(lu));
        NameId idN = names.FromParts("Idt");
        // Idt.{u} : (α : Sort (u+1)) -> α -> α
        ExprId idTy = arena.Forall(names.FromParts("α"), sortU,
            arena.Forall(names.FromParts("x"), arena.BVar(0), arena.BVar(1)));
        tc.AddDeclaration(ConstantKind.Axiom, idN, new[] { u }, idTy, null);
        ExprId type = arena.Sort(levels.Literal(1));
        NameId aN = names.FromParts("A");
        tc.AddDeclaration(ConstantKind.Axiom, aN, Array.Empty<NameId>(), type, null);
        ExprId a = arena.Const(aN, ReadOnlySpan<LevelId>.Empty);
        NameId xN = names.FromParts("x0");
        tc.AddDeclaration(ConstantKind.Axiom, xN, Array.Empty<NameId>(), a, null);
        ExprId x = arena.Const(xN, ReadOnlySpan<LevelId>.Empty);
        for (int i = 0; i < 64; i++)
        {
            NameId v = names.FromParts($"v{i}");
            LevelId lv = levels.Param(v);
            // def d_i.{v} : A := Idt.{0} A (Idt.{0} A x0) with an unused parameter v
            ExprId idZero = arena.Const(idN, new[] { levels.Literal(0) });
            ExprId val = arena.App(arena.App(idZero, a), arena.App(arena.App(idZero, a), x));
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts($"d{i}"), new[] { v }, a, val);
            _ = lv;
        }
        ExprId wrong = arena.App(arena.App(arena.Const(idN, new[] { levels.Literal(0) }), type), x);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("d_bad"), Array.Empty<NameId>(), a, wrong));
    }
}

public sealed class Round22ClosureReuseTests_V5(ValueKernelClassGuard guard) : Round22ClosureReuseTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round22ClosureReuseTests_Ref(ValueKernelClassGuard guard) : Round22ClosureReuseTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
