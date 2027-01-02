// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods that read a part of one array and write to another one that they made, and their neighbours where the write is seen through the part.</summary>
internal static class WritesBesideAPart
{
    internal struct Spot { public int X, Y; }

    internal sealed class Owner { public int[] All = new int[4]; public int Count; }

    private static void Set(ref int place, int value) => place = value;
    private static void SetAll(Span<int> places, int value) => places.Fill(value);
    private static void SetIn(Owner owner, int value) => owner.All[1] = value;
    private static int[] Three(int middle) { int[] made = new int[3]; made[1] = middle; return made; }

    // To an array that the method made and took no part of.
    public static int AnElement(int[] a, int n) { int[] b = new int[3]; ReadOnlySpan<int> part = a.AsSpan(1); b[1] = n; return part.Length + b[1]; }
    public static int ACopyOfAll(int[] a, int n) { ReadOnlySpan<int> part = a.AsSpan(1); int[] b = [.. a]; b[1] = n; return part.Length > 0 ? part[0] : b[1]; }
    public static int WhatThePartWasCopiedTo(int[] a, int n) { ReadOnlySpan<int> part = a.AsSpan(1); int[] b = new int[9]; part.CopyTo(b); b[0] += n; return b[0] * 3 + (part.Length > 0 ? part[0] : 0); }
    public static int AFieldOfAnElement(Spot[] a, int n) { Spot[] b = new Spot[3]; ReadOnlySpan<Spot> part = a.AsSpan(1); b[1].X = n; b[1].Y = 2; return part.Length + b[1].X * b[1].Y; }
    public static int ThroughAReference(int[] a, int n) { int[] b = new int[3]; ref int place = ref b[1]; ReadOnlySpan<int> part = a.AsSpan(1); place = n; Set(ref b[2], n); return part.Length + b[1] + b[2]; }
    public static int InACall(int[] a, int n) { int[] b = new int[3]; ReadOnlySpan<int> part = a.AsSpan(1); SetAll(b, n); return part.Length + b[2]; }
    public static int WhatACallMade(int[] a, int n) { ReadOnlySpan<int> part = a.AsSpan(1); int[] b = Three(n); b[0] = 2; return part.Length + b[0] + b[1]; }

    // The part is of the array that is written to.
    public static int BehindThePart(int n) { int[] a = new int[4]; ReadOnlySpan<int> part = a.AsSpan(1); a[1] = n; return part[0]; }
    public static int BeforeThePart(int n) { int[] a = new int[4]; a[1] = n; ReadOnlySpan<int> part = a.AsSpan(1); a[1] = 3; return part[0]; }
    public static int ThroughThePart(int n) { int[] a = new int[4]; Span<int> part = a.AsSpan(1); part[0] = n; return a[1]; }
    public static int ThroughAnotherName(int n) { int[] a = new int[4], b = a; ReadOnlySpan<int> part = b.AsSpan(1); a[1] = n; return part[0]; }
    public static int ThroughAReferenceToIt(int n) { int[] a = new int[4]; ref int place = ref a[1]; ReadOnlySpan<int> part = a.AsSpan(1); place = n; return part[0]; }
    public static int ThroughAMemory(int n) { int[] a = new int[4]; Memory<int> all = a; ReadOnlyMemory<int> part = all[1..]; a[1] = n; return part.Span[0]; }
    // The array gets into an object after the part was taken.
    public static int ThroughAnObject(int n) { int[] a = new int[4]; ReadOnlySpan<int> part = a.AsSpan(1); var owner = new Owner(); owner.All = a; if (n > 3) owner.Count = 5; SetIn(owner, n); return part[0]; }
    public static int AfterTheObjectLetItGo(int n) { int[] a = new int[4]; var owner = new Owner(); owner.All = a; ReadOnlySpan<int> part = owner.All.AsSpan(1); owner.All = new int[2]; a[1] = n; return part[0]; }
    public static int OfAnObject(int n) { var owner = new Owner(); ReadOnlySpan<int> part = owner.All.AsSpan(1); SetIn(owner, n); return part[0]; }
}

public class WritesBesideAPartTests
{
    private static readonly string Here = typeof(WritesBesideAPartTests).Assembly.Location;

    private static CilMethod Find(CodeLibrary library, string method) => Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(WritesBesideAPart).FullName}.{method}"));

    [Theory]
    [InlineData(nameof(WritesBesideAPart.AnElement))]
    [InlineData(nameof(WritesBesideAPart.ACopyOfAll))]
    [InlineData(nameof(WritesBesideAPart.WhatThePartWasCopiedTo))]
    [InlineData(nameof(WritesBesideAPart.AFieldOfAnElement))]
    [InlineData(nameof(WritesBesideAPart.ThroughAReference))]
    [InlineData(nameof(WritesBesideAPart.InACall))]
    [InlineData(nameof(WritesBesideAPart.WhatACallMade))]
    public void An_array_that_the_method_made_can_be_written_to_beside_a_part_of_another(string method) => AssertSame(method, 1);

    private static void AssertSame(string method, int leastExceptions)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        var models = new CodeModels();
        string name = models.Add(Find(library, method));
        MethodModel model = models.Methods.Single(m => m.Name == name).Model;
        var runner = new ModelRunner(models);
        MethodInfo compiled = typeof(WritesBesideAPart).GetMethod(method)!;
        int threw = 0, gave = 0;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(5), 200))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, Assert.Fail);
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {exception ?? result?.ToString()}");
            if (exception is null) gave++; else threw++;
        }
        Assert.True(gave > 20 && threw >= leastExceptions, $"{gave} runs with a result, {threw} with an exception");
    }

    /// <summary>When the array of the part is written to as well, the part is a place in it.</summary>
    [Theory]
    [InlineData(nameof(WritesBesideAPart.BehindThePart))]
    [InlineData(nameof(WritesBesideAPart.BeforeThePart))]
    [InlineData(nameof(WritesBesideAPart.ThroughThePart))]
    [InlineData(nameof(WritesBesideAPart.ThroughAnotherName))]
    [InlineData(nameof(WritesBesideAPart.ThroughAReferenceToIt))]
    [InlineData(nameof(WritesBesideAPart.ThroughAMemory))]
    [InlineData(nameof(WritesBesideAPart.AfterTheObjectLetItGo))]
    public void A_write_that_a_part_can_see_is_seen_there(string method) => AssertSame(method, 0);

    /// <summary>A called method may have given the object another array.</summary>
    [Theory]
    [InlineData(nameof(WritesBesideAPart.ThroughAnObject))]
    [InlineData(nameof(WritesBesideAPart.OfAnObject))]
    public void A_write_in_a_call_that_a_part_may_see_is_refused(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Find(library, method);
        Assert.Equal("an array or object that a call may have replaced", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct);
    }
}
