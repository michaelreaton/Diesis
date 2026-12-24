// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The records the reader takes directly from their bytes, without the JSON reader: a line is
/// taken only in the exact layout the exporter writes, and what is read from it is what the
/// general reader reads from the same line, errors included.
/// </summary>
public sealed class ReaderPlainRecordTests
{
    private const string Header = ReaderTests.Header;

    private static bool Plain(string line, out ExportReader.PlainRecord record, List<int>? levels = null)
        => ExportReader.TryReadPlain(Encoding.UTF8.GetBytes(line), levels ?? [], out record);

    // ---- what is taken ---------------------------------------------------

    [Fact]
    public void An_application_in_the_writers_layout_is_read_directly()
    {
        Assert.True(Plain("""{"app":{"arg":12,"fn":7},"ie":40}""", out ExportReader.PlainRecord r));
        Assert.Equal(ExportReader.PlainKind.App, r.Kind);
        Assert.Equal((7, 12, 40), (r.A, r.B, r.Index));
    }

    [Theory]
    [InlineData("default", BinderInfo.Default)]
    [InlineData("implicit", BinderInfo.Implicit)]
    [InlineData("instImplicit", BinderInfo.InstImplicit)]
    [InlineData("strictImplicit", BinderInfo.StrictImplicit)]
    public void Both_binders_in_the_writers_layout_are_read_directly(string annotation, BinderInfo expected)
    {
        Assert.True(Plain(
            "{\"forallE\":{\"binderInfo\":\"" + annotation + "\",\"body\":4,\"name\":10,\"type\":3},\"ie\":5}",
            out ExportReader.PlainRecord pi));
        Assert.Equal(ExportReader.PlainKind.Forall, pi.Kind);
        Assert.Equal((10, 3, 4, 5, expected), (pi.A, pi.B, pi.C, pi.Index, pi.Binder));

        Assert.True(Plain(
            "{\"ie\":9,\"lam\":{\"binderInfo\":\"" + annotation + "\",\"body\":8,\"name\":2,\"type\":6}}",
            out ExportReader.PlainRecord lam));
        Assert.Equal(ExportReader.PlainKind.Lam, lam.Kind);
        Assert.Equal((2, 6, 8, 9, expected), (lam.A, lam.B, lam.C, lam.Index, lam.Binder));
    }

    [Theory]
    [InlineData("""{"const":{"name":4,"us":[]},"ie":17}""", new int[0])]
    [InlineData("""{"const":{"name":4,"us":[1]},"ie":17}""", new[] { 1 })]
    [InlineData("""{"const":{"name":4,"us":[3,0,25,7,7]},"ie":17}""", new[] { 3, 0, 25, 7, 7 })]
    public void A_constant_in_the_writers_layout_is_read_directly(string line, int[] universes)
    {
        var levels = new List<int> { 99 };
        Assert.True(Plain(line, out ExportReader.PlainRecord r, levels));
        Assert.Equal(ExportReader.PlainKind.Const, r.Kind);
        Assert.Equal((4, 17, 1, universes.Length), (r.A, r.Index, r.B, r.C));
        Assert.Equal([99, .. universes], levels);
    }

    [Fact]
    public void Both_name_components_in_the_writers_layout_are_read_directly()
    {
        const string line = """{"in":21,"str":{"pre":20,"str":"_private.Foo'_1!"}}""";
        Assert.True(Plain(line, out ExportReader.PlainRecord s));
        Assert.Equal(ExportReader.PlainKind.NameStr, s.Kind);
        Assert.Equal((20, 21), (s.A, s.Index));
        Assert.Equal("_private.Foo'_1!", line.Substring(s.B, s.C));

        Assert.True(Plain("""{"in":10,"num":{"i":9223372036854775807,"pre":9}}""", out ExportReader.PlainRecord n));
        Assert.Equal(ExportReader.PlainKind.NameNum, n.Kind);
        Assert.Equal((9, 10, long.MaxValue), (n.A, n.Index, n.Num));

        Assert.True(Plain("""{"in":1,"str":{"pre":0,"str":""}}""", out ExportReader.PlainRecord empty));
        Assert.Equal(0, empty.C);
    }

    // ---- what is left to the general reader -----------------------------

    [Theory]
    // not the writer's layout
    [InlineData("""{"app":{"fn":7,"arg":12},"ie":40}""")]
    [InlineData("""{"ie":40,"app":{"arg":12,"fn":7}}""")]
    [InlineData("""{"app":{"arg":12,"fn":7},"ie":40} """)]
    [InlineData(""" {"app":{"arg":12,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":12, "fn":7},"ie":40}""")]
    [InlineData("{\"app\":{\"arg\":12,\"fn\":7},\"ie\":40}\r")]
    [InlineData("""{"app":{"arg":12,"fn":7},"ie":40}{"app":{"arg":12,"fn":7},"ie":41}""")]
    [InlineData("""{"app":{"arg":12,"fn":7},"ie":40,"x":1}""")]
    [InlineData("""{"app":{"arg":12,"fn":7,"x":1},"ie":40}""")]
    [InlineData("""{"app":{"arg":12,"fn":7}}""")]
    // numbers that are not plain
    [InlineData("""{"app":{"arg":012,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":-1,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":+1,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":1.0,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":1e2,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":"1","fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":2147483648,"fn":7},"ie":40}""")]
    [InlineData("""{"app":{"arg":12,"fn":7},"ie":99999999999}""")]
    // binders
    [InlineData("""{"forallE":{"binderInfo":"explicit","body":4,"name":10,"type":3},"ie":5}""")]
    [InlineData("""{"forallE":{"binderInfo":"defaultx","body":4,"name":10,"type":3},"ie":5}""")]
    [InlineData("""{"forallE":{"binderInfo":"default","body":4,"name":10,"type":3},"ie":5}}""")]
    [InlineData("""{"forallE":{"binderInfo":"default","body":4,"name":10,"type":3}}""")]
    [InlineData("""{"forallE":{"body":4,"binderInfo":"default","name":10,"type":3},"ie":5}""")]
    [InlineData("""{"forallE":{"binderInfo":"default","body":4,"name":10},"ie":5}""")]
    [InlineData("""{"ie":9,"lam":{"binderInfo":"default","body":8,"name":2,"type":6}}}""")]
    [InlineData("""{"ie":9,"lam":{"binderInfo":"default","body":8,"name":2,"type":6}""")]
    [InlineData("""{"ie":9,"lam":{"binderInfo":"default","body":8,"name":2,"type":06}}""")]
    [InlineData("""{"ie":9,"letE":{"body":8,"name":2,"nondep":false,"type":6,"value":7}}""")]
    // constants
    [InlineData("""{"const":{"name":4,"us":[1,]},"ie":17}""")]
    [InlineData("""{"const":{"name":4,"us":[,1]},"ie":17}""")]
    [InlineData("""{"const":{"name":4,"us":[1 ,2]},"ie":17}""")]
    [InlineData("""{"const":{"name":4,"us":[01]},"ie":17}""")]
    [InlineData("""{"const":{"name":4,"us":[1,2},"ie":17}""")]
    [InlineData("""{"const":{"name":4,"us":[1,2]},"ie":17""")]
    [InlineData("""{"const":{"name":4},"ie":17}""")]
    [InlineData("""{"const":{"us":[1],"name":4},"ie":17}""")]
    // names
    [InlineData("""{"in":21,"str":{"pre":20,"str":"a\"b"}}""")]
    [InlineData("""{"in":21,"str":{"pre":20,"str":"a\\b"}}""")]
    [InlineData("{\"in\":21,\"str\":{\"pre\":20,\"str\":\"a\\u0041\"}}")]
    [InlineData("""{"in":21,"str":{"pre":20,"str":"α"}}""")]
    [InlineData("{\"in\":21,\"str\":{\"pre\":20,\"str\":\"a\tb\"}}")]
    [InlineData("{\"in\":21,\"str\":{\"pre\":20,\"str\":\"a\u007Fb\"}}")]
    [InlineData("""{"in":21,"str":{"pre":20,"str":"ab"}""")]
    [InlineData("""{"in":21,"str":{"pre":20,"str":"ab"}}}""")]
    [InlineData("""{"in":21,"str":{"pre":20,"str":"ab"},"x":1}""")]
    [InlineData("""{"in":21,"str":{"str":"ab","pre":20}}""")]
    [InlineData("""{"in":10,"num":{"i":9223372036854775808,"pre":9}}""")]
    [InlineData("""{"in":10,"num":{"i":-1,"pre":9}}""")]
    [InlineData("""{"in":10,"num":{"i":01,"pre":9}}""")]
    [InlineData("""{"in":10,"num":{"pre":9,"i":1}}""")]
    // other records and fragments
    [InlineData("""{"ie":0,"sort":2}""")]
    [InlineData("""{"bvar":0,"ie":2}""")]
    [InlineData("""{"il":2,"succ":1}""")]
    [InlineData("""{"ie":57,"proj":{"idx":0,"struct":2,"typeName":1}}""")]
    [InlineData("")]
    [InlineData("{")]
    [InlineData("{\"")]
    [InlineData("{\"a")]
    [InlineData("{\"i")]
    [InlineData("{\"ie")]
    [InlineData("{\"in\":")]
    [InlineData("{\"const\":{\"name\":4,\"us\":[")]
    [InlineData("{\"const\":{\"name\":4,\"us\":[1")]
    [InlineData("{\"in\":21,\"str\":{\"pre\":20,\"str\":\"ab")]
    public void A_line_in_any_other_form_is_left_to_the_general_reader(string line)
    {
        var levels = new List<int> { 99 };
        Assert.False(Plain(line, out _, levels));

        // A constant given up half way leaves nothing behind in the list of universes.
        Assert.Equal([99], levels);
    }

    // ---- the same result as the general reader --------------------------

    private static ExportFile Read(bool plain, string text, out ExportReader reader)
    {
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(text));
        reader = new ExportReader(new ExportReaderOptions
        {
            ReadPlainRecords = plain,
            RequireSequentialIndices = false,
        });
        return reader.Read(ms);
    }

    private const string Theorem =
        """{"thm":{"all":[3],"levelParams":[2,1],"name":1,"type":0,"value":1}}""";
    private const string Definition =
        """{"def":{"all":[2],"hints":{"regular":17},"levelParams":[],"name":3,"safety":"safe","type":1,"value":0}}""";

    private static string Declarations(string declaration) => string.Join('\n',
        Header,
        """{"in":1,"str":{"pre":0,"str":"A"}}""",
        """{"in":2,"str":{"pre":0,"str":"B"}}""",
        """{"in":3,"str":{"pre":0,"str":"C"}}""",
        """{"ie":0,"sort":0}""",
        """{"bvar":0,"ie":1}""",
        declaration);

    [Fact]
    public void Direct_declarations_preserve_each_reference_and_hint()
    {
        string text = Declarations(string.Join('\n', Theorem, Definition,
            Definition.Replace("""{"regular":17}""", "\"abbrev\"").Replace("Params\":[]", "Params\":[1]")));
        ExportFile direct = Read(true, text, out ExportReader reader);
        ExportFile general = Read(false, text, out _);
        Assert.Equal(6, reader.PlainRecords); // three name records and three declarations
        Assert.Equal(3, direct.Declarations.Count);
        for (int i = 0; i < direct.Declarations.Count; i++)
        {
            var a = general.Declarations[i];
            var b = direct.Declarations[i];
            Assert.Equal(a.Name, b.Name);
            Assert.Equal(a.LevelParams, b.LevelParams);
            if (a is ExportedTheorem thm)
            {
                var actual = Assert.IsType<ExportedTheorem>(b);
                Assert.Equal(thm.All, actual.All);
                Assert.Equal((thm.Type, thm.Value), (actual.Type, actual.Value));
            }
            else
            {
                var def = Assert.IsType<ExportedDefinition>(a);
                var actual = Assert.IsType<ExportedDefinition>(b);
                Assert.Equal(def.All, actual.All);
                Assert.Equal((def.Type, def.Value, def.Hints, def.Safety),
                    (actual.Type, actual.Value, actual.Hints, actual.Safety));
            }
        }
    }

    [Fact]
    public void A_direct_declaration_must_be_complete_and_safe()
    {
        foreach (string line in new[]
        {
            Theorem + Theorem,
            Theorem[..^1] + ",\"def\":{}}",
            Theorem.Replace("[3]", "[4]").Replace("[2,1]", "[7,]"),
            Theorem.Replace("[3]", "[4]"),
            Theorem.Replace("[2,1]", "[2,4]"),
            Theorem.Replace("name\":1", "name\":4"),
            Theorem.Replace("type\":0", "type\":3"),
            Theorem.Replace("value\":1", "value\":3"),
            Theorem.Replace("value\":1", "value\":01"),
            Definition.Replace("safe", "unsafe"),
            Definition.Replace("safe", "partial"),
            Definition.Replace("17", "2147483648"),
            Definition[..^1],
        })
        {
            string text = Declarations(line);
            var expected = Assert.Throws<ExportFormatException>(() => Read(false, text, out _));
            var actual = Assert.Throws<ExportFormatException>(() => Read(true, text, out _));
            Assert.Equal((expected.Code, expected.Line, expected.Message), (actual.Code, actual.Line, actual.Message));
        }
    }

    [Fact]
    public void Leans_own_declarations_read_the_same_with_and_without_the_direct_readers()
    {
        string text = LeanCorePrelude.Text();

        ExportFile direct = Read(plain: true, text, out ExportReader directReader);
        ExportFile general = Read(plain: false, text, out ExportReader generalReader);

        // Nearly every line is one of the six records, and the direct readers do take them.
        Assert.Equal(0, generalReader.PlainRecords);
        Assert.Equal(generalReader.Lines, directReader.Lines);
        Assert.True(directReader.PlainRecords > directReader.Lines * 95 / 100,
            $"{directReader.PlainRecords} of {directReader.Lines} lines were read directly");

        // Interning is in file order either way, so the two files are the same id for id.
        Assert.Equal(general.Names.Count, direct.Names.Count);
        Assert.Equal(general.Levels.Count, direct.Levels.Count);
        Assert.Equal(general.Exprs.Count, direct.Exprs.Count);
        Assert.Equal(general.Declarations.Count, direct.Declarations.Count);
        for (int i = 0; i < general.Names.Count; i++)
            Assert.Equal(general.Names.Format(new NameId(i)), direct.Names.Format(new NameId(i)));
        for (uint i = 0; i < (uint)general.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(general.Exprs.Kind(id), direct.Exprs.Kind(id));
            Assert.Null(CheckExportDifference(general.Exprs, direct.Exprs, id));
        }

        for (int i = 0; i < general.Declarations.Count; i++)
        {
            Assert.Equal(general.Declarations[i].GetType(), direct.Declarations[i].GetType());
            Assert.Equal(general.Declarations[i].Name, direct.Declarations[i].Name);
        }
    }

    /// <summary>What differs between the same node of two arenas, or null.</summary>
    private static string? CheckExportDifference(ExprArena x, ExprArena y, ExprId id)
    {
        switch (x.Kind(id))
        {
            case ExprKind.App:
                return x.AppFn(id) == y.AppFn(id) && x.AppArg(id) == y.AppArg(id) ? null : $"application {id.Value}";
            case ExprKind.Lam:
            case ExprKind.ForallE:
                return x.BindingDomain(id) == y.BindingDomain(id) && x.BindingBody(id) == y.BindingBody(id)
                    && x.Binder(id) == y.Binder(id) && x.BinderName(id) == y.BinderName(id)
                    ? null
                    : $"binder {id.Value}";
            case ExprKind.Const:
                return x.ConstName(id) == y.ConstName(id)
                    && x.ConstLevels(id).SequenceEqual(y.ConstLevels(id))
                    ? null
                    : $"constant {id.Value}";
            default:
                return null;
        }
    }

    public static TheoryData<string[]> WrongRecords => new()
    {
        // references to what is not defined yet, in each position
        { ["""{"app":{"arg":0,"fn":5},"ie":1}"""] },
        { ["""{"app":{"arg":5,"fn":0},"ie":1}"""] },
        { ["""{"app":{"arg":5,"fn":6},"ie":1}"""] },
        { ["""{"forallE":{"binderInfo":"default","body":0,"name":7,"type":0},"ie":1}"""] },
        { ["""{"forallE":{"binderInfo":"default","body":0,"name":1,"type":9},"ie":1}"""] },
        { ["""{"forallE":{"binderInfo":"default","body":9,"name":1,"type":0},"ie":1}"""] },
        { ["""{"forallE":{"binderInfo":"default","body":8,"name":7,"type":9},"ie":1}"""] },
        { ["""{"ie":1,"lam":{"binderInfo":"implicit","body":8,"name":7,"type":9}}"""] },
        { ["""{"ie":1,"lam":{"binderInfo":"implicit","body":8,"name":1,"type":0}}"""] },
        { ["""{"const":{"name":7,"us":[]},"ie":1}"""] },
        { ["""{"const":{"name":1,"us":[1,9]},"ie":1}"""] },
        { ["""{"const":{"name":7,"us":[9]},"ie":1}"""] },
        { ["""{"in":2,"str":{"pre":9,"str":"b"}}"""] },
        { ["""{"in":2,"num":{"i":4,"pre":9}}"""] },
        // an index defined twice, alone and together with a reference that is not defined
        { ["""{"app":{"arg":0,"fn":0},"ie":0}"""] },
        { ["""{"app":{"arg":5,"fn":0},"ie":0}"""] },
        { ["""{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":0}"""] },
        { ["""{"ie":0,"lam":{"binderInfo":"default","body":0,"name":1,"type":0}}"""] },
        { ["""{"ie":0,"lam":{"binderInfo":"default","body":9,"name":1,"type":0}}"""] },
        { ["""{"const":{"name":1,"us":[1]},"ie":0}"""] },
        { ["""{"const":{"name":7,"us":[1]},"ie":0}"""] },
        { ["""{"in":1,"str":{"pre":0,"str":"b"}}"""] },
        { ["""{"in":1,"str":{"pre":9,"str":"b"}}"""] },
        { ["""{"in":1,"num":{"i":4,"pre":0}}"""] },
        { ["""{"in":1,"num":{"i":4,"pre":9}}"""] },
        // the second of two lines
        { ["""{"app":{"arg":0,"fn":0},"ie":1}""", """{"app":{"arg":1,"fn":2},"ie":2}"""] },
    };

    [Theory]
    [MemberData(nameof(WrongRecords))]
    public void A_wrong_record_is_refused_with_the_same_error_either_way(string[] lines)
    {
        // A : Sort 1 as name 1, level 1 and expression 0.
        string text = string.Join('\n',
        [
            Header,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            .. lines,
        ]);

        var direct = Assert.Throws<ExportFormatException>(() => Read(plain: true, text, out _));
        var general = Assert.Throws<ExportFormatException>(() => Read(plain: false, text, out _));

        Assert.Equal(general.Code, direct.Code);
        Assert.Equal(general.Line, direct.Line);
        Assert.Equal(general.Message, direct.Message);
    }

    [Fact]
    public void The_direct_readers_take_the_lines_of_a_small_file()
    {
        string text = string.Join('\n',
        [
            Header,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"in":2,"num":{"i":7,"pre":1}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"const":{"name":1,"us":[]},"ie":1}""",
            """{"forallE":{"binderInfo":"default","body":1,"name":2,"type":1},"ie":2}""",
            """{"ie":3,"lam":{"binderInfo":"instImplicit","body":1,"name":2,"type":1}}""",
            """{"app":{"arg":1,"fn":3},"ie":4}""",
        ]);

        ExportFile file = Read(plain: true, text, out ExportReader reader);

        Assert.Equal(6, reader.PlainRecords);
        Assert.Equal(9, reader.Lines);
        Assert.Equal("A.7", file.Names.Format(new NameId(2)));
        Assert.Equal(5, file.Exprs.Count);
    }
}
