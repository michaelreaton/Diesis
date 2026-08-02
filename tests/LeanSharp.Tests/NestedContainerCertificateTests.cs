using System;
using LeanSharp;
using LeanSharp.Load;
using Xunit;

namespace LeanSharp.Tests;

public sealed class NestedContainerCertificateTests
{
    [Fact]
    public void Certifies_the_audited_List_shape()
    {
        var fixture = new Fixture();
        NameId element = fixture.Name("Syntax");
        NestedContainerCertification result = fixture.Certify(NestedContainerKind.List, element);

        Assert.True(result.IsCertified);
        NestedContainerCertificate certificate = Assert.IsType<NestedContainerCertificate>(result.Certificate);
        Assert.Equal(NestedContainerKind.List, certificate.Kind);
        Assert.Equal(fixture.Name("List"), certificate.Container);
        Assert.Equal(fixture.Const(element), certificate.ElementType);
    }

    [Fact]
    public void Certifies_the_audited_Array_shape()
    {
        var fixture = new Fixture();
        NameId element = fixture.Name("Syntax");
        NestedContainerCertification result = fixture.Certify(NestedContainerKind.Array, element);

        Assert.True(result.IsCertified);
        NestedContainerCertificate certificate = Assert.IsType<NestedContainerCertificate>(result.Certificate);
        Assert.Equal(NestedContainerKind.Array, certificate.Kind);
        Assert.Equal(fixture.Name("Array"), certificate.Container);
        Assert.Equal(fixture.Const(element), certificate.ElementType);
    }

    [Fact]
    public void Rejects_an_arbitrary_unary_application()
    {
        var fixture = new Fixture();
        NestedTypeFormerSpec nested = fixture.Nested(fixture.Name("Box"), fixture.Name("Syntax"));
        NestedContainerCertification result = NestedContainerCertificateExtractor.Certify(
            nested, fixture.Family(NestedContainerKind.List), fixture.Arena, fixture.Names);

        Assert.False(result.IsCertified);
        Assert.Equal(NestedContainerFailure.UnrecognizedContainer, result.Failure);
        Assert.Null(result.Certificate);
    }

    [Fact]
    public void Rejects_a_container_with_non_audited_constructors()
    {
        var fixture = new Fixture();
        NestedContainerCertification result = fixture.Certify(NestedContainerKind.List, fixture.Name("Syntax"), wrongConstructors: true);

        Assert.False(result.IsCertified);
        Assert.Equal(NestedContainerFailure.WrongConstructors, result.Failure);
        Assert.Null(result.Certificate);
    }

    [Fact]
    public void Rejects_a_container_with_non_audited_recursor_metadata()
    {
        var fixture = new Fixture();
        NestedContainerCertification result = fixture.Certify(NestedContainerKind.Array, fixture.Name("Syntax"), wrongRecursor: true);

        Assert.False(result.IsCertified);
        Assert.Equal(NestedContainerFailure.WrongRecursor, result.Failure);
        Assert.Null(result.Certificate);
    }

    [Fact]
    public void Rejects_an_extra_constructor_not_declared_by_the_certificate()
    {
        var fixture = new Fixture();
        NestedContainerCertification result = fixture.Certify(
            NestedContainerKind.List, fixture.Name("Syntax"), extraConstructor: true);

        Assert.False(result.IsCertified);
        Assert.Equal(NestedContainerFailure.WrongConstructors, result.Failure);
        Assert.Null(result.Certificate);
    }

    [Fact]
    public void Rejects_a_rule_with_the_wrong_field_count()
    {
        var fixture = new Fixture();
        NestedContainerCertification result = fixture.Certify(
            NestedContainerKind.List, fixture.Name("Syntax"), wrongRuleFields: true);

        Assert.False(result.IsCertified);
        Assert.Equal(NestedContainerFailure.WrongRecursor, result.Failure);
        Assert.Null(result.Certificate);
    }

    [Fact]
    public void Rejects_indexed_auxiliary_slots()
    {
        var fixture = new Fixture();
        NestedTypeFormerSpec nested = new(1, 1, fixture.App(fixture.Name("List"), fixture.Name("Syntax")));
        NestedContainerCertification result = NestedContainerCertificateExtractor.Certify(
            nested, fixture.Family(NestedContainerKind.List), fixture.Arena, fixture.Names);

        Assert.False(result.IsCertified);
        Assert.Equal(NestedContainerFailure.UnexpectedIndices, result.Failure);
    }

    private sealed class Fixture
    {
        private readonly LevelArena _levels = new();

        public Fixture() => Arena = new ExprArena(_levels);

        public NameTable Names { get; } = new();
        public ExprArena Arena { get; }

        public NameId Name(string value) => Names.FromParts(value);

        public ExprId App(NameId container, NameId element)
            => Arena.App(Const(container), Const(element));

        public ExprId Const(NameId name) => Arena.Const(name, ReadOnlySpan<LevelId>.Empty);

        public NestedTypeFormerSpec Nested(NameId container, NameId element)
            => new(1, 0, App(container, element));

        public NestedContainerCertification Certify(NestedContainerKind kind, NameId element,
            bool wrongConstructors = false, bool wrongRecursor = false,
            bool extraConstructor = false, bool wrongRuleFields = false)
        {
            NameId container = Name(kind.ToString());
            return NestedContainerCertificateExtractor.Certify(Nested(container, element),
                Family(kind, wrongConstructors, wrongRecursor, extraConstructor, wrongRuleFields),
                Arena, Names);
        }

        public ExportedInductive Family(NestedContainerKind kind, bool wrongConstructors = false,
            bool wrongRecursor = false, bool extraConstructor = false, bool wrongRuleFields = false)
        {
            NameId container = Name(kind.ToString());
            NameId[] ctorNames = kind == NestedContainerKind.List
                ? [Names.Str(container, "nil"), Names.Str(container, "cons")]
                : [Names.Str(container, "mk")];
            ConstructorInfo[] ctors = kind == NestedContainerKind.List
                ? [Ctor(ctorNames[0], container, 0, 0), Ctor(ctorNames[1], container, 1, wrongConstructors ? 1u : 2u)]
                : [Ctor(ctorNames[0], container, 0, wrongConstructors ? 2u : 1u)];
            if (extraConstructor)
                ctors = [.. ctors, Ctor(Name("extra"), container, (uint)ctors.Length, 0)];
            var rules = new RecursorRule[ctorNames.Length];
            for (int i = 0; i < ctorNames.Length; i++)
            {
                uint fields = kind == NestedContainerKind.List ? (i == 0 ? 0u : 2u) : 1u;
                if (wrongRuleFields && i == rules.Length - 1) fields++;
                rules[i] = new RecursorRule(ctorNames[i], fields, Type);
            }
            if (wrongRecursor) rules[0] = new RecursorRule(Name("Other"), 0, Type);
            var inductive = new InductiveType(container, [], Type, 1, 0, [container], ctorNames, 0, true, false, false);
            var recursor = new RecursorInfo(Names.Str(container, "rec"), [], Type, [container], 1, 0, 1,
                (uint)ctorNames.Length, rules, false, false);
            return new ExportedInductive([inductive], ctors, [recursor]);
        }

        private ExprId Type => Arena.Sort(_levels.Literal(1));

        private ConstructorInfo Ctor(NameId name, NameId owner, uint cidx, uint fields)
            => new(name, [], Type, owner, cidx, 1, fields, false);
    }
}
