// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>The tables of a checker of a large file are asked to lie on pages of 2 MB, each as it is made.</summary>
public sealed class LargePagesOfTablesTests
{
    private const int LargePage = 2 * 1024 * 1024;

    [Fact]
    public void Only_a_large_file_asks_and_only_while_a_checker_is_made()
    {
        ExportFile large = File(TypeChecker.TermsOfLongRounds + (1 << 18)), small = File(1_000);
        Assert.True(large.Exprs.LoadedCount > TypeChecker.TermsOfLongRounds);

        Assert.True(Asks(large, shortChecks: false));
        Assert.False(Asks(large, shortChecks: true));
        Assert.False(Asks(small, shortChecks: false));
        Assert.False(LargePages.AdvisesTables);
    }

    [Fact]
    public void A_checker_that_can_not_be_made_leaves_nothing_behind()
    {
        TypeChecker checker = Checker(File(TypeChecker.TermsOfLongRounds + (1 << 18)));
        Assert.Throws<InvalidOperationException>(() => checker.WithLargePages<int>(() =>
        {
            Assert.True(LargePages.AdvisesTables);
            throw new InvalidOperationException();
        }));
        Assert.False(LargePages.AdvisesTables);
    }

    [Fact]
    public void Another_thread_does_not_ask_meanwhile()
    {
        bool other = true;
        Checker(File(TypeChecker.TermsOfLongRounds + (1 << 18))).WithLargePages(() =>
        {
            var thread = new Thread(() => other = LargePages.AdvisesTables);
            thread.Start();
            thread.Join();
            return 0;
        });
        Assert.False(other);
    }

    [Fact]
    public void The_tables_of_a_large_file_have_been_asked_for()
    {
        // Other systems, and a Linux without large pages, have nothing to ask.
        if (!Directory.Exists("/sys/kernel/mm/transparent_hugepage") || !System.IO.File.Exists("/proc/self/smaps")) return;
        ExportFile file = File(TypeChecker.TermsOfLongRounds + (1 << 18));
        TypeChecker checker = Checker(file);
        Assert.Null(checker.ValueCheckerForTesting);
        checker.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts("P"), [], file.Exprs.Sort(file.Levels.Succ(LevelArena.Zero)), null);
        ValueChecker? made = checker.ValueCheckerForTesting;
        Assert.NotNull(made);

        // Each of them from its first to its last element, however small: they lie side by side.
        List<(ulong From, ulong To, bool Asked)> memory = Memory();
        foreach (string name in Tables)
        {
            Array table = Table(made, name);
            using var pin = new PinnedGCHandle<Array>(table);
            foreach (int at in (int[])[0, table.Length / 2, table.Length - 1])
            {
                ulong address = (ulong)Marshal.UnsafeAddrOfPinnedArrayElement(table, at);
                Assert.True(memory.Exists(m => m.From <= address && address < m.To && m.Asked), $"{name}[{at}]");
            }
        }
    }

    /// <summary>On a system without large pages, or without the call, the tables are made and the answers are the same.</summary>
    [Fact]
    public void Without_large_pages_a_large_file_gets_the_same_answers()
    {
        FieldInfo unavailable = typeof(LargePages).GetField("_unavailable", BindingFlags.Static | BindingFlags.NonPublic)!;
        object before = unavailable.GetValue(null)!;
        Assert.Equal((true, false), Answers());
        try
        {
            unavailable.SetValue(null, true);
            Assert.Equal((true, false), Answers());
            Assert.True((bool)unavailable.GetValue(null)!);
        }
        finally
        {
            unavailable.SetValue(null, before);
        }

        // Prop : Type 0 is right and Prop : Prop is not.
        static (bool Right, bool Wrong) Answers()
        {
            ExportFile file = File(TypeChecker.TermsOfLongRounds + (1 << 18));
            TypeChecker checker = Checker(file);
            ExprId prop = file.Exprs.Sort(LevelArena.Zero), type = file.Exprs.Sort(file.Levels.Succ(LevelArena.Zero));
            bool right = Accepts("right", type), wrong = Accepts("wrong", prop);
            Assert.NotNull(checker.ValueCheckerForTesting);
            return (right, wrong);

            bool Accepts(string name, ExprId stated)
            {
                Exception? refused = Record.Exception(() => checker.AddDeclaration(ConstantKind.Definition, file.Names.FromParts(name), [], stated, prop));
                Assert.True(refused is null or TypeCheckException, refused?.ToString());
                return refused is null;
            }
        }
    }

    /// <summary>The system refuses the advice for what is no memory of the process, and nothing follows from that.</summary>
    [Fact]
    public void An_empty_or_small_table_is_not_asked_for()
    {
        LargePages.Advise(Array.Empty<uint>());
        LargePages.Advise(new uint[1_000]);
        Assert.False(LargePages.AdvisesTables);
    }

    [Theory]
    [InlineData(21_249)]
    [InlineData(21_250)]
    [InlineData(100_000)]
    [InlineData(LargePage / sizeof(uint))]
    [InlineData(3_000_001)]
    public void Tables_side_by_side_are_zeroed_and_keep_what_is_written(int length)
    {
        // Pages between two tables are asked for twice, the second time after the first was written.
        var tables = new uint[6][];
        try
        {
            LargePages.AdvisesTables = true;
            for (int t = 0; t < tables.Length; t++)
            {
                tables[t] = LargePages.NewArray<uint>(length);
                Assert.Equal(length, tables[t].Length);
                Assert.True(Array.TrueForAll(tables[t], v => v == 0));
                Array.Fill(tables[t], (uint)t + 1);
            }
        }
        finally
        {
            LargePages.AdvisesTables = false;
        }
        GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
        for (int t = 0; t < tables.Length; t++) Assert.True(Array.TrueForAll(tables[t], v => v == (uint)t + 1));
    }

    private static bool Asks(ExportFile file, bool shortChecks)
    {
        TypeChecker checker = Checker(file);
        checker.ShortChecks = shortChecks;
        bool asks = checker.WithLargePages(() => LargePages.AdvisesTables);
        Assert.False(LargePages.AdvisesTables);
        return asks;
    }

    private static TypeChecker Checker(ExportFile file)
        => new(new Env(), file.Exprs) { UseValueChecker = true };

    // Of the store: its values, their index and its memos. Of the checker: what it knows of code and plans.
    private static readonly string[] Tables =
    [
        "NodeUnits", "SpinePool", "EnvUnits", "EnvPool", "ClosureUnits", "_valSlots", "_envFrameSlots", "_graphIndex",
        "_evalConstSlots", "_lvlSubstSlots", "_lvlListSubstSlots", "_constValSlots", "_constTypeSlots", "_subFastSlots",
        "_checkedExprSlots", "_conversions", "_identLevelListSlots", "_exactClosures", "_recentClosure", "_inferOnlySlots",
        "_prefix", "_fieldReads", "_revLambdas", "_programs", "_envPlans", "_calls", "_links", "_planMemo", "_telescopes",
    ];

    private static Array Table(ValueChecker checker, string name)
    {
        for (Type? type = checker.GetType(); type is not null; type = type.BaseType)
            if (type.GetField(name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic) is { } field)
                return (Array)field.GetValue(checker)!;
        throw new InvalidOperationException(name);
    }

    // The ranges of the process, and whether large pages were asked for: the system notes "hg".
    private static List<(ulong From, ulong To, bool Asked)> Memory()
    {
        var ranges = new List<(ulong From, ulong To, bool Asked)>();
        foreach (string line in System.IO.File.ReadLines("/proc/self/smaps"))
        {
            string first = line.Split(' ')[0];
            int dash = first.IndexOf('-');
            if (dash > 0 && ulong.TryParse(first.AsSpan(0, dash), NumberStyles.HexNumber, null, out ulong from)
                && ulong.TryParse(first.AsSpan(dash + 1), NumberStyles.HexNumber, null, out ulong to))
                ranges.Add((from, to, false));
            else if (first == "VmFlags:" && line.Contains(" hg", StringComparison.Ordinal))
                ranges[^1] = ranges[^1] with { Asked = true };
        }
        return ranges;
    }

    // A file of that many terms, the way the command reads a large one.
    private static ExportFile File(int terms)
    {
        var text = new StringBuilder("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n");
        for (int i = 0; i < terms; i++) text.Append("{\"bvar\":0,\"ie\":").Append(i).Append("}\n");
        return new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
    }
}
