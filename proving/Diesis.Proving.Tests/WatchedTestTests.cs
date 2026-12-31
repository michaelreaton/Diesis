// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Threading;
using System.Threading.Tasks;
using Xunit;
using static Diesis.Proving.Tests.CodeProofsTests;

namespace Diesis.Proving.Tests;

/// <summary>
/// Runs alone. What an old test runs is known by what .NET compiles meanwhile. When .NET makes a method part of a dynamic one, as a test does that calls the samples in this way, it does not say of which
/// copy of the assembly the method is. Then its name decides, and it is counted, which can only be too much.
/// </summary>
[CollectionDefinition(Name, DisableParallelization = true)]
public sealed class CompilationGroup
{
    public const string Name = "what .NET compiles (not parallel)";
}

/// <summary>Old tests that run once more, to find out what they call. Those here that need others at the same time bring them.</summary>
[Collection(CompilationGroup.Name)]
public class WatchedTestTests
{
    private static ClaimResult Run(string oldTest, params Type[] apart)
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        return CodeProofsTests.Proofs.CheckByRunning(new CodeClaim
        {
            Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, About = [Method("Sign")], Otherwise = Old(oldTest), ApartTypes = apart,
        });
    }

    [Theory]
    [InlineData("SignThroughHelpers")]
    [InlineData("Later")]
    [InlineData("InGenericType")]
    public void A_test_that_runs_nothing_else_is_replaced(string oldTest)
    {
        ClaimResult result = Run(oldTest);
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
        // The second time has a copy of its own again.
        Assert.Equal(ClaimStatus.Proved, Run(oldTest).Status);
    }

    /// <summary>Test classes run side by side, so while an old test runs, .NET compiles methods of the same names for other tests.</summary>
    [Fact]
    public void What_other_tests_run_at_the_same_time_is_not_counted()
    {
        int calls = 0;
        AppContext.SetData("Diesis.Samples.Others", () =>
        {
            var others = new System.Runtime.Loader.AssemblyLoadContext("others", isCollectible: true);
            Type integers = others.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true)).GetType("Diesis.Samples.Integers", throwOnError: true)!;
            Assert.Equal(3, integers.GetMethod("Midpoint")!.Invoke(null, [2, 4]));
            others.Unload();
            calls++;
        });
        try
        {
            ClaimResult result = Run("SignWhileOthersRun");
            Assert.True(result.Status == ClaimStatus.Proved, result.Message);
            Assert.Equal(1, calls);
        }
        finally
        {
            AppContext.SetData("Diesis.Samples.Others", null);
        }
    }

    /// <summary>Here .NET names the small method that became part of a dynamic one, but not the copy of the project that it is from. So it is counted, and the message says that it may not be the old test's.</summary>
    [Fact]
    public void A_method_that_another_test_may_have_called_is_named_as_such()
    {
        AppContext.SetData("Diesis.Samples.Others", static () =>
        {
            var others = new System.Runtime.Loader.AssemblyLoadContext("others", isCollectible: true);
            MethodInfo midpoint = others.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true)).GetType("Diesis.Samples.Integers", throwOnError: true)!.GetMethod("Midpoint")!;
            var call = new DynamicMethod("call", typeof(int), [], typeof(WatchedTestTests).Module, skipVisibility: true);
            ILGenerator code = call.GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_2);
            code.Emit(OpCodes.Ldc_I4_4);
            code.Emit(OpCodes.Call, midpoint);
            code.Emit(OpCodes.Ret);
            Assert.Equal(3, call.CreateDelegate<Func<int>>()());
            others.Unload();
        });
        try
        {
            ClaimResult result = Run("SignWhileOthersRun");
            Assert.Equal(["Diesis.Samples.Integers.Midpoint(int, int)"], LeftOut(result));
            Assert.Contains("another test that ran at the same time and called Diesis.Samples.Integers.Midpoint(int, int)", result.Message, StringComparison.Ordinal);
        }
        finally
        {
            AppContext.SetData("Diesis.Samples.Others", null);
        }
    }

    /// <summary>.NET says of which module a method is when it has compiled it. When the old test ends, it may be in the middle of one that another test has called.</summary>
    [Fact]
    public async Task What_is_still_being_compiled_for_other_tests_is_not_counted()
    {
        string path = Old("SignAndHidden").Method.Module.Assembly.Location;
        using var stop = new CancellationTokenSource();
        Task[] others = [.. Enumerable.Range(0, 4).Select(_ => Task.Factory.StartNew(() =>
        {
            while (!stop.IsCancellationRequested)
            {
                var context = new System.Runtime.Loader.AssemblyLoadContext("others", isCollectible: true);
                context.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true));
                Type tests = context.LoadFromAssemblyPath(path).GetTypes().Single(static t => t.GetMethod("Busy") is not null);
                Assert.Equal(3, tests.GetMethod("Busy")!.Invoke(null, [3]));
                context.Unload();
            }
        }, stop.Token, TaskCreationOptions.LongRunning, TaskScheduler.Default))];
        try
        {
            for (int i = 0; i < 20; i++)
                Assert.Equal(["Diesis.Samples.Counter.Next()", "Diesis.Samples.Counter.new()"], LeftOut(Run("SignAndHidden", Sample("Shelf"))));
        }
        finally
        {
            await stop.CancelAsync();
            await Task.WhenAll(others);
        }
    }

    [Fact]
    public void A_method_that_only_dotnet_calls_is_found_when_the_old_test_runs()
    {
        Assert.Equal(["Diesis.Samples.Counter.Next()", "Diesis.Samples.Counter.new()"], LeftOut(Run("SignAndHidden", Sample("Shelf"))));
        Assert.Equal(["Diesis.Samples.Shelf.ToString()", "Diesis.Samples.Shelf.new(int)"], LeftOut(Run("SignAndHidden", Sample("Counter"))));
        Assert.DoesNotContain("Another test", Run("SignAndHidden", Sample("Shelf")).Message, StringComparison.Ordinal);
    }

    /// <summary>The compiler has written the methods of these properties. The theorem says nothing about the fields behind them, and the code of the old test does not name them.</summary>
    [Fact]
    public void A_property_that_only_reflection_uses_is_found_when_the_old_test_runs()
        => Assert.Equal(["Diesis.Samples.Cell.get_Row()", "Diesis.Samples.ForATypeParameter.Middle..cctor()", "Diesis.Samples.ForATypeParameter.Middle.get_Last()", "Diesis.Samples.ForATypeParameter.Middle.set_Last(int)", "Diesis.Samples.Integers.Midpoint(int, int)"], LeftOut(Run("SignAndHiddenProperties")));

    /// <summary>The theorem speaks about payments, and so about the two properties of one.</summary>
    [Fact]
    public void A_property_of_what_the_theorem_speaks_about_needs_no_mention_when_the_old_test_runs()
    {
        const string Theorem = "Claims.payments_add_in_any_order";
        Type payment = Sample("Payment");
        (string states, string print) = Agreed(Theorem, payment);
        ClaimResult result = CodeProofsTests.Proofs.CheckByRunning(new CodeClaim { Theorem = Theorem, States = states, Fingerprint = print, AboutTypes = [payment], Otherwise = Old("PaymentsAdd") });
        Assert.Equal(["Diesis.Samples.Payment.new(long, string)"], LeftOut(result));
    }

    [Fact]
    public void What_the_old_test_throws_is_not_hidden_when_it_runs()
        => Assert.Equal("The old test failed.", Assert.Throws<InvalidOperationException>(static () => Run("SignAndFail")).Message);

    [Fact]
    public void A_test_that_needs_variables_cannot_be_run_again()
        => Assert.Contains("uses no variables", Assert.Throws<CodeProofException>(static () => Run("SignOfGiven")).Message, StringComparison.Ordinal);

    [Fact]
    public void A_generic_method_that_the_old_test_runs_is_the_one_of_the_claim()
        => Assert.Equal(ClaimStatus.Proved, CodeProofsTests.Proofs.CheckByRunning(AboutEither("EitherOfInt")).Status);
}
