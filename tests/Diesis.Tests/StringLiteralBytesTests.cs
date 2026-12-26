// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using Diesis.Cli;
using Diesis.Load;
using Diesis.Tests.Rulebook;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// From Lean 4.38 a string literal is its bytes. What the file has for writing them decides whether
/// the literal is expanded, and nothing else does: not the number of workers and not what comes later.
/// </summary>
public abstract class StringLiteralBytesTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-literal-bytes-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    private string Write(Action<Book> build)
    {
        var book = new Book(LeanProfile.Version);
        build(book);
        string path = Path.Combine(_dir, Guid.NewGuid().ToString("N") + ".ndjson");
        File.WriteAllText(path, book.Text);
        return path;
    }

    // UInt8.ofNat of a file in which every byte is 0.
    private static readonly T Zero = T.Lam(T.Local("n", T.C("Nat")), T.C("UInt8.mk")[T.Nat("0")]);

    private static Action<Book> Literal(T? byteOfNat = null, bool bytesLast = false)
        => BuiltinRows.LiteralFile(T.C("String"), BuiltinRows.WrittenText, T.Str("a"), byteOfNat: byteOfNat, bytesLast: bytesLast);

    [Theory]
    [InlineData("1")]
    [InlineData("4")]
    public void Bytes_declared_after_the_string_do_not_count_for_any_number_of_workers(string jobs)
    {
        string path = Write(Literal(bytesLast: true));

        int expected = LeanProfile.Renovated ? CheckExport.ExitRejected : CheckExport.ExitAccepted;
        Assert.Equal(expected, Cli.RunWithKernel(UseValueChecker, "--check-export", path, "--jobs", jobs).Exit);
        Assert.Equal(CheckExport.ExitAccepted, Cli.RunWithKernel(UseValueChecker, "--check-export", Write(Literal()), "--jobs", jobs).Exit);
    }

    [Theory]
    [InlineData("1")]
    [InlineData("4")]
    public void Another_meaning_of_a_byte_makes_it_another_string(string jobs)
    {
        int expected = LeanProfile.Renovated ? CheckExport.ExitRejected : CheckExport.ExitAccepted;
        Assert.Equal(expected, Cli.RunWithKernel(UseValueChecker, "--check-export", Write(Literal(Zero)), "--jobs", jobs).Exit);
    }

    [Fact]
    public void The_fingerprint_of_a_literal_covers_what_its_bytes_are_written_with()
    {
        Fingerprint Last(T? byteOfNat) => LastFingerprint(Write(b =>
        {
            Literal(byteOfNat, bytesLast: true)(b);
            b.Def("literal", T.C("String"), T.Str("a"));
        }));

        Fingerprint honest = Last(null), other = Last(Zero);

        Assert.Equal(honest, Last(null));
        Assert.Equal(LeanProfile.Renovated, honest != other);
    }

    [Fact]
    public void A_byte_array_literal_and_the_bytes_written_out_have_two_fingerprints()
    {
        if (!LeanProfile.Renovated) return; // No other format has the literal.

        Fingerprint Last(T bytes) => LastFingerprint(Write(b =>
        {
            Literal()(b);
            b.Def("bytes", T.C("ByteArray"), bytes);
        }));

        T empty = T.C("ByteArray.mk")[T.C("Array.mk", Rulebook.Lv.Zero)[T.C("UInt8"), T.C("List.nil", Rulebook.Lv.Zero)[T.C("UInt8")]]];
        Assert.NotEqual(Last(T.Hex("")), Last(T.Let("b", T.C("ByteArray"), empty, T.Var(0))));
    }

    private static Fingerprint LastFingerprint(string path)
    {
        ExportFile file = ExportReader.ReadFile(path);
        var fingerprinter = new Fingerprinter(file);
        Fingerprint last = default;
        foreach (ExportedDeclaration declaration in file.Declarations)
        {
            last = fingerprinter.OfDeclaration(declaration);
            fingerprinter.Record(declaration, last);
        }

        return last;
    }
}

public sealed class StringLiteralBytesTests(ValueKernelClassGuard guard) : StringLiteralBytesTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class StringLiteralBytesTests_TermKernel(ValueKernelClassGuard guard) : StringLiteralBytesTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
