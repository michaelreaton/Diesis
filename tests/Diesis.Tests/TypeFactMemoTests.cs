// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The value kernel keeps, for the session, whether a type value is a proposition and whether
/// it is unit-like. A kept answer must be the one a fresh computation would give: proofs of
/// one proposition stay equal, inhabitants of an ordinary type stay distinct, and the two
/// facts about one value never answer for each other. Both kernels must agree.
/// </summary>
public abstract class TypeFactMemoTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }
        private int _count;

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId App(ExprId f, ExprId a) => Arena.App(f, a);

        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        private void Def(ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N("d" + _count++), [], type, value);

        public void Accepts(ExprId type, ExprId value) => Def(type, value);

        public void Rejects(ExprId type, ExprId value)
            => Assert.Throws<TypeCheckException>(() => Def(type, value));
    }

    private Fixture NewFixture() => new(UseValueChecker);

    [Fact]
    public void Proofs_stay_equal_and_ordinary_inhabitants_stay_distinct_across_declarations()
    {
        var f = NewFixture();
        ExprId p = f.Ax("p", f.Prop);
        ExprId h1 = f.Ax("h1", p);
        ExprId h2 = f.Ax("h2", p);
        ExprId t = f.Ax("T", f.Arrow(p, f.Type0));
        ExprId t1 = f.Ax("t1", f.App(t, h1));

        ExprId q = f.Ax("q", f.Type0);
        ExprId a1 = f.Ax("a1", q);
        ExprId a2 = f.Ax("a2", q);
        ExprId u = f.Ax("U", f.Arrow(q, f.Type0));
        ExprId u1 = f.Ax("u1", f.App(u, a1));

        for (int round = 0; round < 3; round++)
        {
            f.Accepts(f.App(t, h2), t1);
            f.Rejects(f.App(u, a2), u1);
            f.Accepts(f.App(t, h1), t1);
            f.Accepts(f.App(u, a1), u1);
        }
    }

    [Fact]
    public void A_function_type_into_a_proposition_is_a_proposition_and_its_inhabitants_are_equal()
    {
        var f = NewFixture();
        ExprId q = f.Ax("q", f.Type0);
        ExprId p = f.Ax("p", f.Prop);
        ExprId fun = f.Arrow(q, p);
        ExprId g1 = f.Ax("g1", fun);
        ExprId g2 = f.Ax("g2", fun);
        ExprId t = f.Ax("T", f.Arrow(fun, f.Type0));
        ExprId tg = f.Ax("tg", f.App(t, g1));
        ExprId back = f.Arrow(p, q);
        ExprId k1 = f.Ax("k1", back);
        ExprId k2 = f.Ax("k2", back);
        ExprId s = f.Ax("S", f.Arrow(back, f.Type0));
        ExprId sk = f.Ax("sk", f.App(s, k1));

        for (int round = 0; round < 2; round++)
        {
            f.Accepts(f.App(t, g2), tg);
            f.Rejects(f.App(s, k2), sk);
        }
    }

    [Fact]
    public void Unit_like_eta_is_kept_only_for_a_fieldless_structure()
    {
        var f = NewFixture();
        f.Tc.AddInductive(
            new InductiveDecl(f.N("One"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("One", "mk"), f.C("One"))]),
            f.Sub("One", "rec"));
        ExprId d = f.Ax("D", f.Type0);
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("Box", "mk"), f.Arrow(d, f.C("Box")))]),
            f.Sub("Box", "rec"));

        ExprId left = f.Ax("left", f.C("One"));
        ExprId right = f.Ax("right", f.C("One"));
        ExprId fam = f.Ax("F", f.Arrow(f.C("One"), f.Type0));
        ExprId fl = f.Ax("fl", f.App(fam, left));

        ExprId b1 = f.Ax("b1", f.C("Box"));
        ExprId b2 = f.Ax("b2", f.C("Box"));
        ExprId kam = f.Ax("K", f.Arrow(f.C("Box"), f.Type0));
        ExprId kb = f.Ax("kb", f.App(kam, b1));

        for (int round = 0; round < 3; round++)
        {
            f.Accepts(f.App(fam, right), fl);
            f.Rejects(f.App(kam, b2), kb);
        }
    }
}

public sealed class TypeFactMemoTests(ValueKernelClassGuard guard) : TypeFactMemoTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class TypeFactMemoTests_TermKernel(ValueKernelClassGuard guard) : TypeFactMemoTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
