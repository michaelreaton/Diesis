using LeanSharp.Load;
using Xunit;

namespace LeanSharp.Tests;

public sealed class NestedTypeFormerExtractorTests
{
    [Fact]
    public void Auxiliary_motive_is_exposed_as_a_structured_nested_type_former()
    {
        ExportFile file = ShowInductiveBlockTests.ReadAuxiliaryFixture(malformed: false);
        var family = Assert.IsType<ExportedInductive>(Assert.Single(file.Declarations));
        MotiveShapeExtraction result = NestedTypeFormerExtractor.Extract(family, Assert.Single(family.Recs), file.Exprs);

        Assert.True(result.IsValid);
        Assert.Equal(MotiveShapeFailure.None, result.Failure);
        Assert.Equal(2, result.Motives.Length);
        Assert.False(result.Motives[0].IsAuxiliary);
        Assert.True(result.Motives[1].IsAuxiliary);
        NestedTypeFormerSpec nested = Assert.Single(result.NestedTypeFormers);
        Assert.Equal(1, nested.Ordinal);
        Assert.Equal(0, nested.IndexCount);
    }

    [Fact]
    public void Malformed_motive_has_a_structured_failure_reason()
    {
        ExportFile file = ShowInductiveBlockTests.ReadAuxiliaryFixture(malformed: true);
        var family = Assert.IsType<ExportedInductive>(Assert.Single(file.Declarations));
        MotiveShapeExtraction result = NestedTypeFormerExtractor.Extract(family, Assert.Single(family.Recs), file.Exprs);

        Assert.False(result.IsValid);
        Assert.Equal(MotiveShapeFailure.MotiveTelescope, result.Failure);
        Assert.Contains("motive[1]", result.Detail);
    }

    [Fact]
    public void Family_extraction_rejects_recursors_with_different_motive_shapes()
    {
        ExportFile file = ShowInductiveBlockTests.ReadAuxiliaryFixture(malformed: false);
        var original = Assert.IsType<ExportedInductive>(Assert.Single(file.Declarations));
        RecursorInfo first = Assert.Single(original.Recs);

        NameId treeName = file.Names.FromParts("Tree");
        NameId listName = file.Names.FromParts("List");
        NameId x = file.Names.FromParts("x");
        ExprId tree = file.Exprs.Const(treeName, []);
        ExprId listTree = file.Exprs.App(file.Exprs.Const(listName, []), tree);
        ExprId sort = file.Exprs.Sort(file.Levels.Literal(1));
        ExprId primary = file.Exprs.Forall(x, tree, sort);
        ExprId auxiliary = file.Exprs.Forall(x, listTree, sort);
        ExprId minor = file.Exprs.Forall(x, sort, sort);
        ExprId alternateType = file.Exprs.Forall(x, primary,
            file.Exprs.Forall(x, auxiliary, minor, BinderInfo.Implicit), BinderInfo.Implicit);
        var alternate = new RecursorInfo(first.Name, first.LevelParams, alternateType, first.All,
            first.NumParams, first.NumIndices, first.NumMotives, first.NumMinors,
            first.Rules, first.K, first.IsUnsafe);
        var family = new ExportedInductive(original.Types, original.Ctors, [first, alternate]);

        MotiveShapeExtraction result = NestedTypeFormerExtractor.ExtractFamily(family, file.Exprs);

        Assert.False(result.IsValid);
        Assert.Equal(MotiveShapeFailure.RecursorMotiveDisagreement, result.Failure);
    }
}
