// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The reader's share of the unsoundness corpus.
/// </summary>
/// <remarks>
/// <para>
/// Parser strictness is a conformance surface, not plumbing. The documented
/// leanchecker/trepplein divergence included a case where one checker skipped validating
/// lines it did not need and therefore accepted malformed input the other rejected — a
/// difference in the *format* layer, entirely independent of the logic.
/// </para>
/// <para>
/// Every case here asserts the specific <see cref="ExportErrorCode"/> that fired, not merely
/// that something was thrown. A coincidental rejection masks a missing check, and a suite
/// that accepts any exception cannot tell the two apart.
/// </para>
/// </remarks>
public sealed class ReaderMalformedTests
{
    private const string Header = ReaderTests.Header;

    [Theory]
    [InlineData("""{"ie":0,"strVal":"\ud800"}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"\udfff"}}""")]
    public void Unpaired_surrogates_are_malformed_input(string record)
        => RejectWith(ExportErrorCode.MalformedJson, Header, record);

    [Theory]
    [InlineData("0")]
    [InlineData("AF")]
    [InlineData("0x01")]
    [InlineData("gg")]
    public void Byte_literals_require_lowercase_hex_pairs(string digits)
    {
        string record = $$$"""{"ie":0,"byteArrayVal":"{{{digits}}}"}""";
        Assert.Equal(LeanProfile.Renovated ? ExportErrorCode.InvalidLiteral : ExportErrorCode.UnknownProperty,
            ReaderTests.ReadExpectingError(ProfileFixtures.Header, record).Code);
    }

    private static ExportFormatException Reject(ExportReaderOptions? options, params string[] lines)
    {
        string text = string.Join('\n', lines);
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(text));
        return Assert.Throws<ExportFormatException>(() => new ExportReader(options).Read(ms));
    }

    private static void RejectWith(ExportErrorCode expected, params string[] lines)
    {
        ExportFormatException ex = Reject(null, lines);
        Assert.Equal(expected, ex.Code);
    }

    [Fact]
    public void A_line_that_is_not_a_json_object_is_rejected()
    {
        RejectWith(ExportErrorCode.MalformedJson, Header, "[1,2,3]");
        RejectWith(ExportErrorCode.MalformedJson, Header, "not json at all");
    }

    [Fact]
    public void An_unknown_property_is_rejected_rather_than_ignored()
    {
        // The historical bug class: a checker that skips properties it does not recognize
        // accepts files a stricter one rejects, and the difference is invisible until two
        // implementations are compared.
        RejectWith(ExportErrorCode.UnknownProperty,
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"},"bogus":1}""");
    }

    [Fact]
    public void An_unknown_property_inside_a_payload_is_rejected()
    {
        RejectWith(ExportErrorCode.UnknownProperty,
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat","extra":true}}""");
    }

    [Fact]
    public void A_record_with_no_recognized_kind_is_rejected()
    {
        RejectWith(ExportErrorCode.UnknownRecordKind, Header, """{"whatever":5}""");
        RejectWith(ExportErrorCode.UnknownRecordKind, Header, "{}");
    }

    [Fact]
    public void An_index_with_no_payload_is_a_missing_payload_not_an_unknown_kind()
    {
        // Worth distinguishing: "this record is unrecognizable" and "this record is a name
        // record with nothing in it" are different defects, and a suite that accepts either
        // code cannot tell a missing validation from a coincidental rejection.
        RejectWith(ExportErrorCode.MissingProperty, Header, """{"in":1}""");
        RejectWith(ExportErrorCode.MissingProperty, Header, """{"il":1}""");
        RejectWith(ExportErrorCode.MissingProperty, Header, """{"ie":0}""");
    }

    [Fact]
    public void A_record_declaring_two_kinds_is_rejected()
    {
        RejectWith(ExportErrorCode.AmbiguousRecordKind,
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"},"num":{"pre":0,"i":1}}""");
    }

    [Fact]
    public void A_missing_required_property_is_rejected()
    {
        // No index.
        RejectWith(ExportErrorCode.MissingProperty, Header, """{"str":{"pre":0,"str":"Nat"}}""");

        // No payload.
        RejectWith(ExportErrorCode.MissingProperty, Header, """{"ie":0}""");

        // An app missing an operand.
        RejectWith(ExportErrorCode.MissingProperty,
            Header,
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"app":{"fn":0}}""");
    }

    [Fact]
    public void A_property_of_the_wrong_json_type_is_rejected()
    {
        RejectWith(ExportErrorCode.WrongPropertyType, Header, """{"in":"one","str":{"pre":0,"str":"Nat"}}""");
        RejectWith(ExportErrorCode.WrongPropertyType, Header, """{"in":1,"str":5}""");
    }

    [Fact]
    public void A_skipped_index_is_rejected()
    {
        // Strict mode requires each index to be exactly the next one.
        RejectWith(ExportErrorCode.NonSequentialIndex,
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":3,"str":{"pre":0,"str":"Int"}}""");
    }

    [Fact]
    public void Indices_may_skip_and_arrive_out_of_order_when_sequence_is_not_enforced()
    {
        // The format asks that an index be unused when it is defined and defined before it
        // is used. Level 2 is defined before level 1 here, and the expression is number 4
        // with nothing before it.
        var relaxed = new ExportReaderOptions { RequireSequentialIndices = false };
        string text = string.Join('\n',
            Header,
            """{"in":3,"str":{"pre":0,"str":"foo"}}""",
            """{"il":2,"succ":0}""",
            """{"il":1,"succ":2}""",
            """{"ie":4,"sort":1}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":4}}""");
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(text));

        ExportFile f = new ExportReader(relaxed).Read(ms);

        ExportedAxiom axiom = Assert.IsType<ExportedAxiom>(Assert.Single(f.Declarations));
        Assert.Equal("foo", f.Names.Format(axiom.Name));
        Assert.Equal(ExprKind.Sort, f.Exprs.Kind(axiom.Type));
    }

    [Fact]
    public void A_skipped_index_is_never_a_defined_one()
    {
        // Index 2 was passed over, not defined. Referring to it is a forward reference like
        // any other, and must not quietly resolve to whatever a gap happens to hold.
        var relaxed = new ExportReaderOptions { RequireSequentialIndices = false };
        ExportFormatException ex = Reject(relaxed,
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":3,"str":{"pre":0,"str":"Int"}}""",
            """{"in":4,"str":{"pre":2,"str":"x"}}""");

        Assert.Equal(ExportErrorCode.ForwardReference, ex.Code);
    }

    [Fact]
    public void A_reused_index_is_rejected_even_when_sequence_is_not_enforced()
    {
        var relaxed = new ExportReaderOptions { RequireSequentialIndices = false };
        ExportFormatException ex = Reject(relaxed,
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":1,"str":{"pre":0,"str":"Int"}}""");

        Assert.Equal(ExportErrorCode.DuplicateIndex, ex.Code);
    }

    [Fact]
    public void A_forward_reference_is_rejected()
    {
        // Children must be defined before parents. Trusting an index instead of validating
        // it is how a reader ends up reading uninitialized table slots.
        RejectWith(ExportErrorCode.ForwardReference,
            Header,
            """{"ie":0,"app":{"fn":5,"arg":5}}""");

        RejectWith(ExportErrorCode.ForwardReference,
            Header,
            """{"in":1,"str":{"pre":99,"str":"Nat"}}""");

        RejectWith(ExportErrorCode.ForwardReference,
            Header,
            """{"il":1,"succ":7}""");
    }

    [Fact]
    public void A_self_reference_is_rejected()
    {
        // An expression referring to its own index would be a cycle in a format that is
        // defined to be acyclic.
        RejectWith(ExportErrorCode.ForwardReference,
            Header,
            """{"ie":0,"app":{"fn":0,"arg":0}}""");
    }

    [Fact]
    public void An_enumeration_value_outside_its_domain_is_rejected()
    {
        RejectWith(ExportErrorCode.InvalidEnumValue,
            Header,
            """{"in":1,"str":{"pre":0,"str":"x"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"lam":{"binderInfo":"telepathic","body":0,"name":1,"type":0}}""");

        RejectWith(ExportErrorCode.InvalidEnumValue,
            Header,
            """{"in":1,"str":{"pre":0,"str":"x"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"quot":{"kind":"nonsense","levelParams":[],"name":1,"type":0}}""");

        RejectWith(ExportErrorCode.InvalidEnumValue,
            Header,
            """{"in":1,"str":{"pre":0,"str":"x"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"def":{"all":[],"hints":"abbrev","levelParams":[],"name":1,"safety":"reckless","type":0,"value":0}}""");
    }

    [Fact]
    public void A_malformed_natural_literal_is_rejected()
    {
        RejectWith(ExportErrorCode.InvalidLiteral, Header, """{"ie":0,"natVal":"twelve"}""");
        RejectWith(ExportErrorCode.InvalidLiteral, Header, """{"ie":0,"natVal":"-1"}""");
        RejectWith(ExportErrorCode.InvalidLiteral, Header, """{"ie":0,"natVal":""}""");
    }

    [Fact]
    public void A_missing_header_is_rejected()
    {
        RejectWith(ExportErrorCode.BadHeader, """{"in":1,"str":{"pre":0,"str":"Nat"}}""");
    }

    [Fact]
    public void An_unrecognized_format_version_is_rejected_rather_than_guessed()
    {
        // The format has changed shape between versions: in 3.0.0 the def and thm payloads
        // were arrays and became objects by 3.1.0. Reading an unknown version optimistically
        // would silently misinterpret real files.
        ExportFormatException ex = Reject(null,
            """{"meta":{"exporter":{"name":"lean4export","version":"2.0.0"},"format":{"version":"2.0.0"},"lean":{"githash":"x","version":"4.0.0"}}}""");

        Assert.Equal(ExportErrorCode.BadHeader, ex.Code);
        Assert.Contains("3.1.0", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void An_unsafe_declaration_is_not_admitted_to_a_checking_run()
    {
        // Unsafe declarations bypass termination checking; admitting one to a run that
        // reports "verified" would be a lie about what was verified.
        ExportFormatException ex = Reject(null,
            Header,
            """{"in":1,"str":{"pre":0,"str":"loop"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"axiom":{"isUnsafe":true,"levelParams":[],"name":1,"type":0}}""");

        Assert.Equal(ExportErrorCode.InvalidEnumValue, ex.Code);

        // But they can be admitted deliberately, for use as negative examples.
        var permissive = new ExportReaderOptions { RejectUnsafe = false };
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(string.Join('\n', new[]
        {
            Header,
            """{"in":1,"str":{"pre":0,"str":"loop"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"axiom":{"isUnsafe":true,"levelParams":[],"name":1,"type":0}}""",
        })));

        ExportFile f = new ExportReader(permissive).Read(ms);
        Assert.True(Assert.IsType<ExportedAxiom>(Assert.Single(f.Declarations)).IsUnsafe);
    }

    [Fact]
    public void Errors_report_the_line_they_occurred_on()
    {
        ExportFormatException ex = Reject(null,
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":2,"str":{"pre":0,"str":"Int"}}""",
            """{"in":9,"str":{"pre":0,"str":"Bad"}}""");

        Assert.Equal(ExportErrorCode.NonSequentialIndex, ex.Code);
        Assert.Equal(4, ex.Line);
    }
}
