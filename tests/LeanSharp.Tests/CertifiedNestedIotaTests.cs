using System;
using LeanSharp;
using LeanSharp.Ref;
using Xunit;

namespace LeanSharp.Tests;

public sealed class CertifiedNestedIotaTests
{
    [Fact]
    public void Optimized_and_reference_iota_follow_certified_virtual_edges_not_exported_rhs()
    {
        var f = new Fixture();
        f.AddCertifiedFamily();

        ExprId leaf = f.C(f.Leaf);
        ExprId boxed = f.Apply(f.C(f.BoxMk), f.C(f.Outer), leaf);
        ExprId wrapped = f.Apply(f.C(f.Wrap), boxed);
        ExprId[] prefix =
        [
            f.C("MOuter"),
            f.C("MBox"),
            f.C("leafCase"),
            f.C("wrapCase"),
            f.C("boxCase"),
        ];

        ExprId auxiliaryCall = f.Apply(f.C(f.AuxRec), [.. prefix, boxed]);
        ExprId primaryCall = f.Apply(f.C(f.PrimaryRec), [.. prefix, wrapped]);
        ExprId expectedPrimary = f.Apply(f.C("wrapCase"), boxed, auxiliaryCall);
        ExprId expectedAuxiliary = f.Apply(
            f.C("boxCase"), leaf, f.Apply(f.C(f.PrimaryRec), [.. prefix, leaf]));

        Assert.Equal(expectedPrimary, f.Tc.Whnf(primaryCall));
        Assert.Equal(expectedAuxiliary, f.Tc.Whnf(auxiliaryCall));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.Equal(expectedPrimary, reference.Whnf(primaryCall));
        reference.ResetFuel();
        Assert.Equal(expectedAuxiliary, reference.Whnf(auxiliaryCall));
    }

    [Fact]
    public void Certified_cases_must_cover_every_exported_constructor_rule()
    {
        var f = new Fixture();

        InductiveException ex = Assert.Throws<InductiveException>(
            () => f.AddCertifiedFamily(omitBoxCase: true));

        Assert.Equal(InductiveErrorCode.BadElimination, ex.Code);
    }

    private sealed class Fixture
    {
        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena);
            Box = N("Box");
            BoxMk = Sub(Box, "mk");
            Outer = N("Outer");
            Leaf = Sub(Outer, "leaf");
            Wrap = Sub(Outer, "wrap");
            PrimaryRec = Sub(Outer, "rec");
            AuxRec = Sub(Outer, "rec_1");
        }

        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public NameId Box { get; }
        public NameId BoxMk { get; }
        public NameId Outer { get; }
        public NameId Leaf { get; }
        public NameId Wrap { get; }
        public NameId PrimaryRec { get; }
        public NameId AuxRec { get; }
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));

        public void AddCertifiedFamily(bool omitBoxCase = false)
        {
            ExprId boxType = Arena.Forall(N("A"), Type0, Type0);
            ExprId boxCtorType = Arena.Forall(N("A"), Type0,
                Arena.Forall(N("x"), Arena.BVar(0),
                    Arena.App(C(Box), Arena.BVar(1))));
            Tc.AddTrustedFamily(
                [new TrustedTypeSpec(Box, [], boxType, 1, 0, false)],
                [new TrustedCtorSpec(BoxMk, [], boxCtorType, Box, 0, 1, 1)],
                []);

            ExprId boxOuter = Arena.App(C(Box), C(Outer));
            Tc.AddDeclaration(ConstantKind.Axiom, N("BAD"), [], Type0, null);
            foreach (string name in new[] { "MOuter", "MBox", "leafCase", "wrapCase", "boxCase" })
                Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], Type0, null);

            CertifiedRecursorCaseSpec[] cases = omitBoxCase
                ?
                [
                    new(Leaf, 0, [], []),
                    new(Wrap, 1, [0], [AuxRec]),
                ]
                :
                [
                    new(Leaf, 0, [], []),
                    new(Wrap, 1, [0], [AuxRec]),
                    new(BoxMk, 2, [0], [PrimaryRec]),
                ];
            (NameId, uint, ExprId)[] primaryRules =
            [
                (Leaf, 0, C("BAD")),
                (Wrap, 1, C("BAD")),
            ];
            (NameId, uint, ExprId)[] auxiliaryRules = [(BoxMk, 1, C("BAD"))];

            var primary = new TrustedRecSpec(
                PrimaryRec, [], Type0, Outer, 0, 0, 2, 3, primaryRules, false)
            {
                CertifiedCases = cases,
                MajorTypeParameterCount = 0,
            };
            var auxiliary = new TrustedRecSpec(
                AuxRec, [], Type0, Outer, 0, 0, 2, 3, auxiliaryRules, false)
            {
                CertifiedCases = cases,
                MajorTypeParameterCount = 1,
            };

            Tc.AddTrustedFamily(
                [new TrustedTypeSpec(Outer, [], Type0, 0, 0, true)],
                [
                    new TrustedCtorSpec(Leaf, [], C(Outer), Outer, 0, 0, 0),
                    new TrustedCtorSpec(Wrap, [], Arena.Forall(N("box"), boxOuter, C(Outer)),
                        Outer, 1, 0, 1),
                ],
                [primary, auxiliary]);
        }

        public NameId N(string value) => Names.FromParts(value);
        public NameId Sub(NameId prefix, string suffix) => Names.Str(prefix, suffix);
        public ExprId C(string value) => C(N(value));
        public ExprId C(NameId name) => Arena.Const(name, ReadOnlySpan<LevelId>.Empty);

        public ExprId Apply(ExprId function, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) function = Arena.App(function, argument);
            return function;
        }
    }
}
