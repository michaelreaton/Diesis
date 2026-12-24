// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The value kernel interns sorts and constant level lists with their levels in normal form,
/// so equivalent levels written differently become one value. These declarations need such
/// a level equivalence, or must be rejected because the levels differ. Both kernels must
/// agree on every verdict.
/// </summary>
public abstract class SortLevelIdentityTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }
        public LevelId U { get; }
        public LevelId V { get; }
        private int _count;

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = useValueChecker };
            U = Levels.Param(N("u"));
            V = Levels.Param(N("v"));
        }

        public NameId N(string s) => Names.FromParts(s);
        public LevelId S(LevelId l) => Levels.Succ(l);
        public LevelId Max(LevelId a, LevelId b) => Levels.Max(a, b);
        public LevelId IMax(LevelId a, LevelId b) => Levels.IMax(a, b);
        public ExprId Sort(LevelId l) => Arena.Sort(l);
        public ExprId C(string s, params LevelId[] us) => Arena.Const(N(s), us);

        public void Ax(string name, NameId[] ps, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), ps, type, null);

        private void Def(ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N("d" + _count++), [N("u"), N("v")], type, value);

        public void Accepts(ExprId type, ExprId value) => Def(type, value);

        public void Rejects(ExprId type, ExprId value)
            => Assert.Throws<TypeCheckException>(() => Def(type, value));
    }

    private Fixture NewFixture() => new(UseValueChecker);

    [Fact]
    public void A_successor_of_a_maximum_is_the_maximum_of_successors()
    {
        var f = NewFixture();
        ExprId sort = f.Sort(f.Max(f.U, f.V));
        f.Accepts(f.Sort(f.Max(f.S(f.U), f.S(f.V))), sort);
        f.Accepts(f.Sort(f.S(f.Max(f.U, f.V))), sort);
        f.Accepts(f.Sort(f.Max(f.S(f.V), f.S(f.U))), sort);
        // Repeat to read the interned sorts back.
        f.Accepts(f.Sort(f.Max(f.S(f.U), f.S(f.V))), sort);
        f.Rejects(f.Sort(f.S(f.S(f.Max(f.U, f.V)))), sort);
        f.Rejects(f.Sort(f.Max(f.S(f.U), f.V)), sort);
        f.Rejects(f.Sort(f.Max(f.U, f.V)), sort);
    }

    [Fact]
    public void An_imax_of_one_is_its_second_level()
    {
        var f = NewFixture();
        LevelId one = f.S(LevelArena.Zero);
        f.Accepts(f.Sort(f.S(f.V)), f.Sort(f.IMax(one, f.V)));
        f.Accepts(f.Sort(f.S(f.IMax(one, f.V))), f.Sort(f.V));
        f.Rejects(f.Sort(f.S(f.V)), f.Sort(f.IMax(f.S(one), f.V)));
        f.Rejects(f.Sort(f.V), f.Sort(f.IMax(one, f.V)));
    }

    [Fact]
    public void An_imax_bounded_by_another_operand_keeps_only_its_second_level()
    {
        var f = NewFixture();
        // max(u+1, imax u v) = max(u+1, v): v = 0 gives u+1 on both sides.
        ExprId sort = f.Sort(f.Max(f.S(f.U), f.IMax(f.U, f.V)));
        f.Accepts(f.Sort(f.Max(f.S(f.S(f.U)), f.S(f.V))), sort);
        f.Accepts(f.Sort(f.S(f.Max(f.S(f.U), f.V))), sort);
        // max(v, imax u v) keeps u: u = 1, v = 0 differs from v + 1.
        f.Rejects(f.Sort(f.S(f.V)), f.Sort(f.Max(f.V, f.IMax(f.U, f.V))));
        // An imax bounded by nothing is not a maximum.
        f.Rejects(f.Sort(f.S(f.Max(f.U, f.V))), f.Sort(f.IMax(f.U, f.V)));
        f.Accepts(f.Sort(f.S(f.Max(f.U, f.V))), f.Sort(f.Max(f.U, f.IMax(f.U, f.V))));
    }

    [Fact]
    public void Constants_with_equivalent_levels_are_one_value()
    {
        var f = NewFixture();
        NameId w = f.N("w");
        LevelId lw = f.Levels.Param(w);
        f.Ax("K", [w], f.Sort(f.S(lw)));
        f.Ax("k", [w], f.C("K", lw));
        f.Accepts(f.C("K", f.Max(f.S(f.U), f.S(f.V))), f.C("k", f.S(f.Max(f.U, f.V))));
        f.Accepts(f.C("K", f.S(f.Max(f.V, f.U))), f.C("k", f.Max(f.S(f.U), f.S(f.V))));
        f.Accepts(f.C("K", f.V), f.C("k", f.IMax(f.S(LevelArena.Zero), f.V)));
        f.Rejects(f.C("K", f.Max(f.U, f.V)), f.C("k", f.S(f.Max(f.U, f.V))));
        f.Rejects(f.C("K", f.S(f.V)), f.C("k", f.Max(f.V, f.IMax(f.U, f.V))));
    }

    [Fact]
    public void Substituted_levels_compare_by_their_normal_form()
    {
        var f = NewFixture();
        NameId w = f.N("w");
        LevelId lw = f.Levels.Param(w);
        // F.{w} : Sort (w+1) → Sort (w+1). Its argument binder holds Sort w after substitution.
        f.Ax("F", [w], f.Arena.Forall(f.N("x"), f.Sort(f.S(lw)), f.Sort(f.S(lw))));
        f.Ax("G", [w], f.Arena.Forall(f.N("x"), f.Sort(lw), f.Sort(f.S(lw))));
        ExprId arg = f.Sort(f.Max(f.U, f.V));
        // F.{max u v} expects a Sort (max u v + 1). Sort (max u v) has type Sort (max u v + 1).
        f.Accepts(f.Sort(f.Max(f.S(f.U), f.S(f.V))), f.Arena.App(f.C("F", f.Max(f.U, f.V)), arg));
        f.Accepts(f.Sort(f.S(f.Max(f.V, f.U))), f.Arena.App(f.C("F", f.Max(f.V, f.U)), arg));
        f.Rejects(f.Sort(f.Max(f.S(f.S(f.U)), f.S(f.S(f.V)))), f.Arena.App(f.C("F", f.Max(f.U, f.V)), arg));
        // G.{max (u+1) (v+1)} expects Sort (max (u+1) (v+1)), the type of Sort (max u v).
        f.Accepts(f.Sort(f.S(f.S(f.Max(f.U, f.V)))), f.Arena.App(f.C("G", f.Max(f.S(f.U), f.S(f.V))), arg));
        f.Rejects(f.Sort(f.S(f.S(f.Max(f.U, f.V)))), f.Arena.App(f.C("G", f.Max(f.U, f.V)), arg));
        f.Rejects(f.Sort(f.S(f.S(f.Max(f.U, f.V)))), f.Arena.App(f.C("G", f.S(f.S(f.Max(f.U, f.V)))), arg));
    }
}

public sealed class SortLevelIdentityTests(ValueKernelClassGuard guard) : SortLevelIdentityTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class SortLevelIdentityTests_TermKernel(ValueKernelClassGuard guard) : SortLevelIdentityTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

/// <summary>Normal forms that let the value kernel intern equivalent levels as one value.</summary>
public sealed class LevelNormalFormTests
{
    private static (LevelArena A, LevelId U, LevelId V, LevelId W) Setup()
    {
        var names = new NameTable();
        var a = new LevelArena();
        return (a, a.Param(names.FromParts("u")), a.Param(names.FromParts("v")), a.Param(names.FromParts("w")));
    }

    [Fact]
    public void Equivalent_spellings_preserve_meaning_and_share_a_normal_form_on_V5()
    {
        (LevelArena a, LevelId u, LevelId v, LevelId w) = Setup();
        LevelId one = a.Literal(1);
        void Same(LevelId x, LevelId y)
        {
            // All kernels must preserve meaning. Only V5 distributes successors
            // and removes bounded imax operands to intern identical level ids.
            Assert.True(a.Equiv(a.Normalize(x), a.Normalize(y)));
#if DIESIS_V5
            Assert.Equal(a.Normalize(x), a.Normalize(y));
#endif
            Assert.True(a.Equiv(x, y));
        }

        Same(a.Succ(a.Max(u, v)), a.Max(a.Succ(u), a.Succ(v)));
        Same(a.Succ(a.Succ(a.Max(u, a.Max(v, w)))), a.Max(a.Succ(a.Succ(w)), a.Max(a.Succ(a.Succ(v)), a.Succ(a.Succ(u)))));
        Same(a.Succ(a.Max(u, a.IMax(v, w))), a.Max(a.Succ(a.IMax(v, w)), a.Succ(u)));
        Same(a.IMax(one, v), v);
        Same(a.Max(a.Succ(u), a.IMax(u, v)), a.Max(a.Succ(u), v));
        Same(a.Max(u, a.IMax(u, v)), a.Max(u, v));
        Same(a.Max(a.Max(u, w), a.IMax(a.Max(u, w), v)), a.Max(a.Max(u, w), v));
        Same(a.Max(one, a.IMax(LevelArena.Zero, v)), a.Max(one, v));
    }

    [Fact]
    public void An_unbounded_imax_is_kept()
    {
        (LevelArena a, LevelId u, LevelId v, LevelId w) = Setup();
        Assert.NotEqual(a.Normalize(a.Max(v, a.IMax(u, v))), a.Normalize(a.Max(v, u)));
        Assert.False(a.Equiv(a.Max(v, a.IMax(u, v)), a.Max(v, u)));
        Assert.NotEqual(a.Normalize(a.Max(w, a.IMax(a.Succ(u), v))), a.Normalize(a.Max(w, v)));
        Assert.False(a.Equiv(a.Max(w, a.IMax(a.Succ(u), v)), a.Max(w, v)));
        Assert.Equal(LevelKind.IMax, a.Kind(a.Normalize(a.IMax(a.Literal(2), v))));
    }

    [Fact]
    public void Normal_forms_keep_their_meaning_and_are_stable()
    {
        (LevelArena a, LevelId u, LevelId v, LevelId w) = Setup();
        LevelId[] atoms = [LevelArena.Zero, a.Literal(1), u, v, a.Succ(w)];
        var levels = new List<LevelId>(atoms);
        foreach (LevelId x in atoms)
        foreach (LevelId y in atoms)
        {
            levels.Add(a.Succ(a.Max(x, y)));
            levels.Add(a.IMax(x, y));
            foreach (LevelId z in atoms)
            {
                levels.Add(a.Max(x, a.IMax(y, z)));
                levels.Add(a.Max(a.Succ(x), a.IMax(y, z)));
                levels.Add(a.Succ(a.Max(x, a.IMax(y, z))));
                levels.Add(a.IMax(a.Succ(x), a.Max(y, z)));
            }
        }

        foreach (LevelId x in levels)
        {
            LevelId n = a.Normalize(x);
            Assert.Equal(n, a.Normalize(n));
            for (int du = 0; du <= 5; du++)
            for (int dv = 0; dv <= 5; dv++)
            for (int dw = 0; dw <= 5; dw++)
                Assert.Equal(Eval(a, x, u, v, w, du, dv, dw), Eval(a, n, u, v, w, du, dv, dw));
        }
    }

    private static int Eval(LevelArena a, LevelId l, LevelId u, LevelId v, LevelId w, int du, int dv, int dw)
    {
        switch (a.Kind(l))
        {
            case LevelKind.Zero: return 0;
            case LevelKind.Succ: return Eval(a, a.ChildA(l), u, v, w, du, dv, dw) + 1;
            case LevelKind.Max:
                return Math.Max(Eval(a, a.ChildA(l), u, v, w, du, dv, dw), Eval(a, a.ChildB(l), u, v, w, du, dv, dw));
            case LevelKind.IMax:
            {
                int rhs = Eval(a, a.ChildB(l), u, v, w, du, dv, dw);
                return rhs == 0 ? 0 : Math.Max(Eval(a, a.ChildA(l), u, v, w, du, dv, dw), rhs);
            }
            case LevelKind.Param:
                return l == u ? du : l == v ? dv : l == w ? dw : throw new InvalidOperationException();
            default:
                throw new InvalidOperationException();
        }
    }
}
