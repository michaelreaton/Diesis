using System.IO;
using LeanSharp.Cli;
using LeanSharp.Load;
using Xunit;

namespace LeanSharp.Tests;

public sealed class ShowInductiveBlockTests
{
    [Fact]
    public void Mutual_block_report_preserves_export_order_and_all_metadata()
    {
        ExportFile file = ReadFixture();
        var output = new StringWriter { NewLine = "\n" };
        var error = new StringWriter { NewLine = "\n" };

        int exit = ShowInductiveBlock.Write(file, "A", output, error);

        Assert.Equal(0, exit);
        Assert.Empty(error.ToString());
        Assert.Equal(
            "inductive-block A\n" +
            "members 2  constructors 2  recursors 2\n" +
            "member[0] A: numParams 0  numIndices 0  numNested 0  all [A, B]  ctors [A.mk]\n" +
            "member[1] B: numParams 0  numIndices 1  numNested 0  all [A, B]  ctors [B.mk]\n" +
            "ctor[0] A.mk: owner A  cidx 0  numParams 0  numFields 1\n" +
            "ctor[1] B.mk: owner B  cidx 0  numParams 0  numFields 2\n" +
            "pair[0] member A  recursor A.rec\n" +
            "pair[1] member B  recursor B.rec\n" +
            "recursor[0] A.rec: numParams 0  numIndices 0  numMotives 2  numMinors 2  k false  all [A, B]\n" +
            "  motive[0] primary  indices 0  major A\n" +
            "  motive[1] primary  indices 0  major B\n" +
            "  rule[0] ctor A.mk  nfields 1\n" +
            "  rule[1] ctor B.mk  nfields 2\n" +
            "recursor[1] B.rec: numParams 0  numIndices 1  numMotives 2  numMinors 2  k false  all [A, B]\n" +
            "  motive[0] primary  indices 0  major A\n" +
            "  motive[1] primary  indices 0  major B\n" +
            "  rule[0] ctor A.mk  nfields 1\n" +
            "  rule[1] ctor B.mk  nfields 2\n",
            output.ToString());
    }

    [Fact]
    public void Unknown_and_noninductive_members_are_reported_clearly()
    {
        ExportFile file = ReadFixture();
        var output = new StringWriter { NewLine = "\n" };
        var error = new StringWriter { NewLine = "\n" };

        Assert.Equal(1, ShowInductiveBlock.Write(file, "missing", output, error));
        Assert.Equal("error: inductive member 'missing' was not found\n", error.ToString());

        error.GetStringBuilder().Clear();
        Assert.Equal(1, ShowInductiveBlock.Write(file, "ordinary", output, error));
        Assert.Equal("error: 'ordinary' is not an inductive member\n", error.ToString());
    }

    [Fact]
    public void Auxiliary_motive_shape_is_rendered_and_malformed_motives_fail_clearly()
    {
        ExportFile valid = ReadAuxiliaryFixture(malformed: false);
        var output = new StringWriter { NewLine = "\n" };
        var error = new StringWriter { NewLine = "\n" };

        Assert.Equal(0, ShowInductiveBlock.Write(valid, "Tree", output, error));
        Assert.Contains("motive[0] primary  indices 0  major Tree\n", output.ToString());
        Assert.Contains("motive[1] auxiliary  indices 0  major (Box Tree)\n", output.ToString());
        Assert.Empty(error.ToString());

        ExportFile malformed = ReadAuxiliaryFixture(malformed: true);
        output.GetStringBuilder().Clear();
        Assert.Equal(1, ShowInductiveBlock.Write(malformed, "Tree", output, error));
        Assert.Contains("error: inductive block 'Tree' motive shape MotiveTelescope: motive[1] is not a telescope ending in Sort\n", error.ToString());
    }

    internal static ExportFile ReadAuxiliaryFixture(bool malformed)
    {
        string auxiliaryMotive = malformed
            ? """{"ie":5,"sort":1}"""
            : """{"ie":5,"forallE":{"binderInfo":"default","body":0,"name":5,"type":3}}""";

        return ReaderTests.Read(
            ReaderTests.Header,
            """{"in":1,"str":{"pre":0,"str":"Tree"}}""",
            """{"in":2,"str":{"pre":0,"str":"Box"}}""",
            """{"in":3,"str":{"pre":1,"str":"mk"}}""",
            """{"in":4,"str":{"pre":1,"str":"rec"}}""",
            """{"in":5,"str":{"pre":0,"str":"x"}}""",
            """{"in":6,"str":{"pre":0,"str":"m0"}}""",
            """{"in":7,"str":{"pre":0,"str":"m1"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"const":{"name":2,"us":[]}}""",
            """{"ie":3,"app":{"arg":1,"fn":2}}""",
            """{"ie":4,"forallE":{"binderInfo":"default","body":0,"name":5,"type":1}}""",
            auxiliaryMotive,
            """{"ie":6,"forallE":{"binderInfo":"default","body":0,"name":3,"type":0}}""",
            """{"ie":7,"forallE":{"binderInfo":"implicit","body":6,"name":7,"type":5}}""",
            """{"ie":8,"forallE":{"binderInfo":"implicit","body":7,"name":6,"type":4}}""",
            """{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":4,"numIndices":0,"numMinors":1,"numMotives":2,"numParams":0,"rules":[],"type":8}],"types":[{"all":[1],"ctors":[3],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":1,"numParams":0,"type":0}]}}""");
    }

    private static ExportFile ReadFixture()
        => ReaderTests.Read(
            ReaderTests.Header,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"in":2,"str":{"pre":0,"str":"B"}}""",
            """{"in":3,"str":{"pre":1,"str":"mk"}}""",
            """{"in":4,"str":{"pre":2,"str":"mk"}}""",
            """{"in":5,"str":{"pre":1,"str":"rec"}}""",
            """{"in":6,"str":{"pre":2,"str":"rec"}}""",
            """{"in":7,"str":{"pre":0,"str":"ordinary"}}""",
            """{"in":8,"str":{"pre":0,"str":"x"}}""",
            """{"in":9,"str":{"pre":0,"str":"m0"}}""",
            """{"in":10,"str":{"pre":0,"str":"m1"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"const":{"name":2,"us":[]}}""",
            """{"ie":3,"forallE":{"binderInfo":"default","body":0,"name":8,"type":1}}""",
            """{"ie":4,"forallE":{"binderInfo":"default","body":0,"name":8,"type":2}}""",
            """{"ie":5,"forallE":{"binderInfo":"default","body":0,"name":3,"type":0}}""",
            """{"ie":6,"forallE":{"binderInfo":"default","body":5,"name":4,"type":0}}""",
            """{"ie":7,"forallE":{"binderInfo":"implicit","body":6,"name":10,"type":4}}""",
            """{"ie":8,"forallE":{"binderInfo":"implicit","body":7,"name":9,"type":3}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":7,"type":0}}""",
            """{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":1,"numParams":0,"type":1},{"cidx":0,"induct":2,"isUnsafe":false,"levelParams":[],"name":4,"numFields":2,"numParams":0,"type":2}],"recs":[{"all":[1,2],"isUnsafe":false,"k":false,"levelParams":[],"name":5,"numIndices":0,"numMinors":2,"numMotives":2,"numParams":0,"rules":[{"ctor":3,"nfields":1,"rhs":1},{"ctor":4,"nfields":2,"rhs":1}],"type":8},{"all":[1,2],"isUnsafe":false,"k":false,"levelParams":[],"name":6,"numIndices":1,"numMinors":2,"numMotives":2,"numParams":0,"rules":[{"ctor":3,"nfields":1,"rhs":1},{"ctor":4,"nfields":2,"rhs":1}],"type":8}],"types":[{"all":[1,2],"ctors":[3],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0},{"all":[1,2],"ctors":[4],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":1,"numNested":0,"numParams":0,"type":0}]}}""");
}
