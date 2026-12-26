// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Diesis.Cli;
using Diesis.Tests.Rulebook;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Every condition of Lean's kernel that can refuse a declaration, each with a file that breaks it
/// and one that satisfies it.
/// </summary>
/// <remarks>
/// <para>
/// The rows of <c>Rulebook/</c> name the place in Lean's source and the place here. What Lean says
/// about each file was asked of <c>leanchecker --from-export</c> of Lean 4.36.0, 4.37.0, 4.37.1 and
/// 4.38.0-rc1 on 25 December 2026, and is written in the row where it is not a refusal.
/// </para>
/// <para>
/// A row with <see cref="Row.Differs"/> is a file this kernel refuses and Lean's program accepts,
/// on purpose. There is no row the other way round. A row with <see cref="Row.Declines"/> is a
/// file this kernel leaves undecided.
/// </para>
/// </remarks>
public abstract class RulebookTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private static readonly Dictionary<string, Row> Rows =
        new[] { InductiveRows.All(), QuotientRows.All(), WrittenRows.All(), KernelRows.All(), BuiltinRows.All(), BuiltinRows.Limits(), BuiltinRows.Texts() }.SelectMany(static r => r).ToDictionary(static r => r.Id);

    public static TheoryData<string> Broken { get; } = Ids(static r => r.Breaks is not null);
    public static TheoryData<string> Satisfied { get; } = Ids(static r => r.Satisfies is not null);

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-rulebook-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    private static TheoryData<string> Ids(Func<Row, bool> has)
        => [.. Rows.Values.Where(r => has(r) && r.Versions.Contains(LeanProfile.Version)).Select(static r => r.Id)];

    private (int Exit, string Out) Check(Action<Book> build)
    {
        var book = new Book(LeanProfile.Version);
        build(book);
        string path = Path.Combine(_dir, "export.ndjson");
        File.WriteAllText(path, book.Text);
        (int exit, string output, _) = Cli.RunWithKernel(UseValueChecker, "--check-export", path);
        return (exit, output);
    }

    [Theory]
    [MemberData(nameof(Broken))]
    public void A_file_that_breaks_one_condition_gets_the_answer_of_Lean(string id)
    {
        Row row = Rows[id];
        (int exit, string output) = Check(row.Breaks!);

        bool accepted = row.LeanAcceptsIn(LeanProfile.Version) && row.Differs.Length == 0;
        int expected = row.Declines ? CheckExport.ExitDeclined : accepted ? CheckExport.ExitAccepted : CheckExport.ExitRejected;
        Assert.True(exit == expected, $"exit {exit}: {row.What}\n{output}");
        // The report cuts the reason short where a declaration is not Lean's own built-in.
        if (!accepted) Assert.Contains(row.Trace.Length == 0 ? row.Says : "is reserved for a built-in", output, StringComparison.Ordinal);
    }

    [Theory]
    [MemberData(nameof(Satisfied))]
    public void The_same_file_with_the_condition_satisfied_is_accepted(string id)
    {
        (int exit, string output) = Check(Rows[id].Satisfies!);

        Assert.True(exit == CheckExport.ExitAccepted, $"exit {exit}: {Rows[id].What}\n{output}");
    }
}

public sealed class RulebookTests(ValueKernelClassGuard guard) : RulebookTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class RulebookTests_TermKernel(ValueKernelClassGuard guard) : RulebookTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
