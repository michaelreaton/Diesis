// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What is declared while an admission is open is withdrawn with it when it is not kept,
/// whatever kind of declaration it is.
/// </summary>
/// <remarks>
/// Only the constants of inductive declarations were withdrawn. A theorem admitted inside an
/// open admission, proved by a constructor the admission then withdrew, stayed in the
/// environment as checked; with the type declared again as an empty proposition, and the
/// constructor's name given to something else, the theorem still proved it. The driver
/// declares nothing but the family inside its admissions, so a caller of the library could do
/// this and a file could not.
/// </remarks>
public sealed class OpenAdmissionTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);

        /// <summary>A proposition with the given constructors, each taking nothing.</summary>
        public void Declare(string name, params string[] constructors)
        {
            var ctors = new ConstructorDecl[constructors.Length];
            for (int i = 0; i < ctors.Length; i++) ctors[i] = new ConstructorDecl(N(constructors[i]), C(name));
            Tc.AddInductive(new InductiveDecl(N(name), [], Prop, 0, 0, ctors), N(name + "_rec"));
        }
    }

    [Theory]
    [InlineData(true, false)]
    [InlineData(false, false)]
    [InlineData(true, true)]
    [InlineData(false, true)]
    public void A_theorem_declared_inside_a_withdrawn_admission_goes_with_it(bool useValueChecker, bool fromManifest)
    {
        var w = new World(useValueChecker);
        using (w.Tc.OpenAdmission())
        {
            w.Declare("P", "mk");
            if (fromManifest)
                w.Tc.AdmitPreverified(
                    ConstantKind.Theorem, w.N("stale"), [], w.C("P"), w.C("mk"), ReducibilityKind.Regular, null);
            else
                w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("stale"), [], w.C("P"), w.C("mk"));
            w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("given"), [], w.C("P"), null);
            Assert.NotNull(w.Env.Find(w.N("stale")));
        }

        Assert.Null(w.Env.Find(w.N("P")));
        Assert.Null(w.Env.Find(w.N("mk")));
        Assert.Null(w.Env.Find(w.N("stale")));
        Assert.Null(w.Env.Find(w.N("given")));

        // P again, with no constructor, and the constructor's name given to another type.
        w.Declare("P");
        w.Declare("Q", "mk");
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("direct"), [], w.C("P"), w.C("mk")));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("bad"), [], w.C("P"), w.C("stale")));
        Assert.Null(w.Env.Find(w.N("bad")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_theorem_declared_inside_a_committed_admission_stays(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        using (InductiveAdmission admission = w.Tc.OpenAdmission())
        {
            w.Declare("P", "mk");
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("holds"), [], w.C("P"), w.C("mk"));
            admission.Commit();
        }

        Assert.NotNull(w.Env.Find(w.N("holds")));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("again"), [], w.C("P"), w.C("holds"));

        // And nothing of it is taken by a later admission that is withdrawn.
        using (w.Tc.OpenAdmission())
            w.Declare("Q", "other");
        Assert.NotNull(w.Env.Find(w.N("holds")));
        Assert.NotNull(w.Env.Find(w.N("P")));
        Assert.Null(w.Env.Find(w.N("Q")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Nothing_is_registered_and_no_quotient_admitted_while_an_admission_is_open(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprArena a = w.Arena;
        NameId u = w.N("v");
        ExprId sortU = a.Sort(w.Levels.Param(u));
        ExprId relation = a.Forall(w.N("_"), a.BVar(0), a.Forall(w.N("_"), a.BVar(1), w.Prop));
        ExprId quotType = a.Forall(w.N("α"), sortU, a.Forall(w.N("_"), relation, LeanProfile.Renovated ? a.Sort(w.Levels.Max(w.Levels.Literal(1), w.Levels.Param(u))) : sortU));
        var names = new QuotNames(w.N("Quot"), w.N("mk"), w.N("lift"), w.N("ind"), w.N("Eq"), w.N("refl"));

        using (w.Tc.OpenAdmission())
        {
            Assert.Throws<InvalidOperationException>(() =>
                w.Tc.Register(ConstantKind.Axiom, w.N("later"), [], w.Prop, null));
            Assert.Throws<InvalidOperationException>(() =>
                w.Tc.AddQuot(names, QuotConstant.Type, w.N("Quot"), [u], quotType));
        }

        Assert.Null(w.Env.Find(w.N("later")));
        Assert.Null(w.Env.Find(w.N("Quot")));
        Assert.Equal(0, w.Tc.UncheckedCount);

        w.Tc.Register(ConstantKind.Axiom, w.N("later"), [], w.Prop, null);
        w.Tc.AddQuot(names, QuotConstant.Type, w.N("Quot"), [u], quotType);
        Assert.NotNull(w.Env.Find(w.N("Quot")));
    }
}
