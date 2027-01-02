// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Diagnostics;
using System.Linq;
using System.Reflection;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Without optimization a method is longer, so that more of them stay calls in a model, and a fault can show in one way only. Two projects with samples are built in one way for each build of the tests, and CI takes both.
/// </summary>
public class SamplesBuildTests
{
    [Fact]
    public void The_samples_are_optimized_as_the_build_was_told()
    {
        string told = typeof(SamplesBuildTests).Assembly.GetCustomAttributes<AssemblyMetadataAttribute>().Single(static m => m.Key == "SamplesOptimize").Value!;
        foreach (Assembly samples in new[] { typeof(MadeTextSamples).Assembly, typeof(AnyClassSamples).Assembly })
        {
            bool isOptimized = samples.GetCustomAttribute<DebuggableAttribute>() is not { IsJITOptimizerDisabled: true };
            Assert.Equal($"{samples.GetName().Name}: {told}", $"{samples.GetName().Name}: {(isOptimized ? "true" : "false")}");
        }
    }
}
