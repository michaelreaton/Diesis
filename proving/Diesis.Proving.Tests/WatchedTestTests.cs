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

/// <summary>Old tests that run once more, each in a process of its own, to find out what they call.</summary>
public class WatchedTestTests
{
    private static readonly string[] s_atOnce = ["SignThroughHelpers", "SignAndName", "Later", "SignAndName", "InGenericType", "SignThroughHelpers"];

    internal static ClaimResult Run(string oldTest, params Type[] apart)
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
    [InlineData("SignAndWaited")]
    [InlineData("WrittenAndUnloaded")]
    [InlineData("TypeInACatch")]
    [InlineData("TypeOfALocal")]
    [InlineData("TypeOfAParameter")]
    [InlineData("TypeOfAField")]
    [InlineData("CallThatIsNotMade")]
    [InlineData("SignWithConsole")]
    [InlineData("SignWithInput")]
    public void A_test_that_runs_nothing_else_is_replaced(string oldTest)
    {
        ClaimResult result = Run(oldTest);
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
        // The second time has a process of its own again.
        Assert.Equal(ClaimStatus.Proved, Run(oldTest).Status);
    }

    /// <summary>Test classes run side by side, so while an old test runs, other tests call methods of the same names here.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task What_other_tests_run_at_the_same_time_is_not_counted(bool fromDynamicCode)
    {
        using var stop = new CancellationTokenSource();
        var begun = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        var others = Task.Factory.StartNew(() =>
        {
            // One copy after another, so that .NET compiles the method again and again. They stay, so there is an end.
            for (int i = 0; i < 50 && !stop.IsCancellationRequested; i++)
            {
                MethodInfo midpoint = LoadedCopies.New("others").LoadFromAssemblyPath(CompiledCodeSupport.Samples(true)).GetType("Diesis.Samples.Integers", throwOnError: true)!.GetMethod("Midpoint")!;
                Assert.Equal(3, fromDynamicCode ? FromDynamicCode(midpoint) : midpoint.Invoke(null, [2, 4]));
                begun.TrySetResult();
            }
        }, stop.Token, TaskCreationOptions.LongRunning, TaskScheduler.Default);
        await begun.Task;
        ClaimResult result = Run("SignThroughHelpers");
        await stop.CancelAsync();
        await others;
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);

        static int FromDynamicCode(MethodInfo midpoint)
        {
            var call = new DynamicMethod("call", typeof(int), [], typeof(WatchedTestTests).Module, skipVisibility: true);
            ILGenerator code = call.GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_2);
            code.Emit(OpCodes.Ldc_I4_4);
            code.Emit(OpCodes.Call, midpoint);
            code.Emit(OpCodes.Ret);
            return call.CreateDelegate<Func<int>>()();
        }
    }

    /// <summary>A delegate that another test has left in a place that all share. In a process of its own the old test does not find it, and it would seem to do less than it does.</summary>
    [Fact]
    public void A_test_that_asks_for_what_others_have_left_is_not_replaced()
    {
        AppContext.SetData("Diesis.Samples.Others", static () => { });
        try
        {
            Assert.Contains("calls System.AppContext.GetData in Diesis.Samples.OldTests.OldTests.SignWhileOthersRun()", Refused("SignWhileOthersRun"), StringComparison.Ordinal);
        }
        finally
        {
            AppContext.SetData("Diesis.Samples.Others", null);
        }
    }

    /// <summary>When it runs alone, the object of its own class is there. After <c>KeepAPrice</c> it is one of the project.</summary>
    [Fact]
    public void A_test_that_asks_an_object_that_others_can_have_left_is_not_replaced()
        => Assert.Equal(["what another test has left in Diesis.Samples.OldTests.OldTests.Kept.s_item"], LeftOut(Run("SignOfAKeptObject")));

    /// <summary>A framework can have the questions in one type and the answers in another.</summary>
    [Theory]
    [InlineData("Xunit.ITestContext", "get_Test", true)]
    [InlineData("Xunit.TestContextExtensions", "GetFixture", true)]
    [InlineData("NUnit.Framework.TestContext.TestAdapter", "get_Name", true)]
    [InlineData("Xunit.TestContext", "get_Current", false)]
    [InlineData("Xunit.ITestContext", "get_CancellationToken", false)]
    [InlineData("Diesis.Samples.Shelf", "get_Test", false)]
    public void A_question_to_the_framework_about_the_run_is_noticed(string type, string name, bool isAbout) => Assert.Equal(isAbout, WatchedTest.IsAboutTheRun(type, name));

    /// <summary>Its code was written at run time and is in no file. So nobody can read it, and no other process can run it.</summary>
    [Fact]
    public void An_old_test_that_is_in_no_file_is_not_replaced()
    {
        var old = new DynamicMethod("old", typeof(void), [typeof(string)], typeof(WatchedTestTests).Module, skipVisibility: true);
        old.GetILGenerator().Emit(OpCodes.Ret);
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        var claim = new CodeClaim { Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, About = [Method("Sign")], Otherwise = old.CreateDelegate<Action<string>>() };
        Assert.Equal(ClaimStatus.DoesNotReplace, CodeProofsTests.Proofs.Check(claim).Status);
        Assert.Equal(ClaimStatus.DoesNotReplace, CodeProofsTests.Proofs.CheckByRunning(claim).Status);
    }

    private static string Refused(string oldTest) => Assert.Throws<CodeProofException>(() => Run(oldTest)).Message;

    [Fact]
    public async Task Several_old_tests_can_run_at_the_same_time()
    {
        ClaimResult[] all = await Task.WhenAll(s_atOnce.Select(static name => Task.Run(() => Run(name))));
        Assert.Equal(s_atOnce.Select(static name => name == "SignAndName" ? ClaimStatus.DoesNotReplace : ClaimStatus.Proved), all.Select(static r => r.Status));
    }

    /// <summary>.NET says of which module a method is when it has compiled it. When the old test ends, it may be in the middle of one that another test has called. That is another process, and here nobody hears of it.</summary>
    [Fact]
    public async Task What_is_still_being_compiled_for_other_tests_is_not_counted()
    {
        string path = Old("SignAndHidden").Method.Module.Assembly.Location;
        using var stop = new CancellationTokenSource();
        Task[] others = [.. Enumerable.Range(0, 4).Select(_ => Task.Factory.StartNew(() =>
        {
            while (!stop.IsCancellationRequested)
            {
                var context = LoadedCopies.New("others");
                context.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true));
                Type tests = context.LoadFromAssemblyPath(path).GetTypes().Single(static t => t.GetMethod("Busy") is not null);
                Assert.Equal(3, tests.GetMethod("Busy")!.Invoke(null, [3]));
            }
        }, stop.Token, TaskCreationOptions.LongRunning, TaskScheduler.Default))];
        try
        {
            for (int i = 0; i < 3; i++)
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

    /// <summary>However the test gets at the assembly, and whoever looks for the class, there is one process and one copy.</summary>
    [Theory]
    [InlineData("SignAndLoadedFirst")]
    [InlineData("SignAndFile")]
    [InlineData("SignAndUsual")]
    [InlineData("SignAndName")]
    [InlineData("SignAndExpression")]
    [InlineData("SignAndHandle")]
    [InlineData("SignAndConverter")]
    [InlineData("SignAfterHidden")]
    [InlineData("SignAndFinalizer")]
    [InlineData("SignAndFinalizers")]
    public void A_method_that_the_old_test_finds_by_its_name_is_found(string oldTest)
    {
        string[] found = LeftOut(Run(oldTest, Sample("Counter")));
        Assert.Equal(["Diesis.Samples.Integers.Midpoint(int, int)"], found);
    }

    /// <summary>In three of these no method of the project runs. But .NET loads the type, or the code that names it runs.</summary>
    [Theory]
    [InlineData("StaticField", "Diesis.Samples.NeverWritten, which it finds by its name")]
    [InlineData("NamesOfAnEnum", "Diesis.Samples.Grade, which it finds by its name")]
    [InlineData("FieldBeside", "the field Diesis.Samples.NeverWritten.Number")]
    [InlineData("Attribute", "Diesis.Samples.LabelAttribute.new(string)")]
    public void What_the_old_test_finds_by_its_name_needs_no_method(string oldTest, string expected) => Assert.Equal([expected], LeftOut(Run(oldTest)));

    [Fact]
    public void A_type_that_the_old_test_finds_by_its_name_can_be_set_apart() => Assert.Equal(ClaimStatus.Proved, Run("StaticField", Sample("NeverWritten")).Status);

    /// <summary>A method of this class runs, so it says nothing that .NET loads it. What can read its fields is known, and not which ones it reads.</summary>
    [Theory]
    [InlineData("FieldOfAnObject", "System.Reflection.FieldInfo.GetValue in Diesis.Samples.OldTests.ByName.<>c")]
    [InlineData("FieldAsAMember", "System.Type.InvokeMember")]
    [InlineData("FieldOfAnAccessor", "[UnsafeAccessor] Count in Diesis.Samples.OldTests.ByName.<>c")]
    [InlineData("FieldInWrittenCode", "System.Reflection.Emit.ILGenerator.Emit in Diesis.Samples.OldTests.ByName.<>c")]
    [InlineData("NoFieldInWrittenCode", null)]
    [InlineData("FieldsOfTwoStructs", null)]
    [InlineData("MethodOfAnAccessor", null)]
    public void A_field_that_the_old_test_can_find_by_its_name_is_named(string oldTest, string? with)
    {
        string[] methods = ["Diesis.Samples.Counter.Next()", "Diesis.Samples.Counter.new()"];
        Assert.Equal(with is null ? methods : [.. methods, $"a field of Diesis.Samples.Counter, which it can find by its name with {with}"], LeftOut(Run(oldTest)));
    }

    [Fact]
    public void A_class_that_the_compiler_makes_is_not_named()
        => Assert.Equal(["Diesis.Samples.Counter.Next()", "Diesis.Samples.Counter.new()", "Diesis.Samples.Queries.Added(int[])", "a field of Diesis.Samples.Counter, which it can find by its name with System.Reflection.FieldInfo.GetValue in Diesis.Samples.OldTests.ByName.<>c"],
            LeftOut(Run("FieldBesideAFunction")));

    [Theory]
    [InlineData("System.Reflection.FieldInfo", "GetRawConstantValue", true)]
    [InlineData("System.Reflection.FieldInfo", "GetValue", true)]
    [InlineData("System.Reflection.FieldInfo", "GetValueDirect", true)]
    [InlineData("System.Reflection.FieldInfo", "SetValue", true)]
    [InlineData("System.Reflection.FieldInfo", "SetValueDirect", true)]
    [InlineData("System.Reflection.FieldInfo", "get_FieldHandle", true)]
    [InlineData("System.Reflection.FieldInfo", "get_IsStatic", false)]
    [InlineData("System.Reflection.PropertyInfo", "GetValue", false)]
    public void What_gives_the_value_of_a_field_is_noticed(string type, string name, bool gives) => Assert.Equal(gives, FoundByName.GivesAField(type, name));

    /// <summary>What nobody can see is refused, and the message names it.</summary>
    [Theory]
    [InlineData("SignAndBytes", "runs Diesis.Samples.Integers.", "which does not come from a file that is there")]
    [InlineData("OfBytes", "loads Diesis.Samples.NeverWritten, which does not come from a file that is there", "Nobody can see what runs there")]
    [InlineData("OfAnotherFile", "loads two files of one library: ", "A claim can be about one of them only")]
    [InlineData("SignAndProcess", "starts another program, or talks to one: ", "Nobody can see what runs there")]
#if NET11_0_OR_GREATER
    [InlineData("SignAndRun", "starts another program, or talks to one: ", "Nobody can see what runs there")]
    [InlineData("SignAndForget", "starts another program, or talks to one: ", "Nobody can see what runs there")]
#endif
    [InlineData("SignAndNotWaited", "something that it has begun goes on: ", "Let the test wait for it")]
    [InlineData("SignAndOperation", "goes on: Async: <Tomorrow>", "a Task.Delay that nobody needs any more ends with its CancellationToken")]
    [InlineData("SignAndConfigured", "goes on: Async: <Tomorrow>", "Let the test wait for it")]
    [InlineData("SignAndTimer", "goes on: a timer.", "a Timer and a CancellationTokenSource with a time end with Dispose")]
    [InlineData("SignAndQueue", "goes on: work of the thread pool.", "Let the test wait for it")]
    [InlineData("SignAndThread", "goes on: a thread.", "Let the test wait for it")]
    [InlineData("SignAndUnseenThread", "goes on: a thread.", "Let the test wait for it")]
    [InlineData("SignAndFinalizerWithTimer", "goes on: a timer.", "Let the test wait for it")]
    [InlineData("SignAndFinalizersForEver", "finalizers that make new ones again and again", "Nobody can see what the last one runs")]
    [InlineData("SignAndLibrary", "calls something that is not .NET: System.Runtime.InteropServices.NativeLibrary.TryLoad", "Nobody can see what runs there")]
    [InlineData("SignAndDelegateOfAddress", "calls something that is not .NET: System.Runtime.InteropServices.Marshal.GetDelegateForFunctionPointer", "Nobody can see what runs there")]
    [InlineData("SignAndObjectForOthers", "System.Runtime.InteropServices.Marshal.GetIDispatchForObject, System.Runtime.InteropServices.Marshal.GetIUnknownForObject, System.Runtime.InteropServices.Marshal.GetComInterfaceForObject", "Nobody can see what runs there")]
    [InlineData("SignAndAddress", "calls something that is not .NET: a function by its address in Diesis.Samples.OldTests.OldTests.SignAndAddress()", "Nobody can see what runs there")]
    [InlineData("SignAndWrittenAddress", "calls something that is not .NET: System.Reflection.Emit.DynamicILGenerator.EmitCalli", "Nobody can see what runs there")]
    [InlineData("SignAndEndOfProcess", "gives .NET something to call at another time: System.AppDomain.add_ProcessExit", "Nobody can see what runs there")]
    [InlineData("SignAndUnloading", "gives .NET something to call at another time: System.Runtime.Loader.AssemblyLoadContext.add_Unloading", "Nobody can see what runs there")]
    [InlineData("SignAndHandleOfTheSystem", "gives .NET something to call at another time: System.Threading.ThreadPool.RegisterWaitForSingleObject", "Nobody can see what runs there")]
    [InlineData("SignAndSignal", "gives .NET something to call at another time: System.Runtime.InteropServices.PosixSignalRegistration.", "Nobody can see what runs there")]
    public void A_test_that_can_run_more_than_anybody_sees_is_not_replaced(string oldTest, string what, string why)
    {
        string message = Refused(oldTest);
        Assert.Contains(what, message, StringComparison.Ordinal);
        Assert.Contains(why, message, StringComparison.Ordinal);
    }

    [Fact]
    public void Another_build_of_the_project_is_not_taken_for_the_one_that_is_loaded()
        => Assert.Contains("is another build of Diesis.Samples than the one that is loaded", Refused("SignAndOtherBuild"), StringComparison.Ordinal);

    /// <summary>A function outside of .NET can start a program, or anything else. Nobody reads its code.</summary>
    [Theory]
    [InlineData("SignAndNative")]
    [InlineData("SignAndHiddenNative")]
    public void A_test_that_calls_a_native_function_is_not_replaced(string oldTest)
    {
        string expected = oldTest == "SignAndNative" ? $"{(OperatingSystem.IsWindows() ? "GetTickCount" : "getpid")} in Diesis.Samples.OldTests.OldTests.SignAndNative()"
            : $"Diesis.Samples.OldTests.Native.{(OperatingSystem.IsWindows() ? "OfWindows" : "OfOthers")}";
        Assert.Contains("calls something that is not .NET: " + expected, Refused(oldTest), StringComparison.Ordinal);
    }

    /// <summary>To look at a process starts none.</summary>
    [Fact]
    public void A_test_that_only_looks_at_its_process_is_replaced()
    {
        ClaimResult result = Run("SignAndOwnProcess");
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
    }

    [Theory]
    [InlineData("SignForIntegers")]
    [InlineData("SignOfFreshObject")]
    [InlineData("SignOfAnObject")]
    [InlineData("SignOfFreshTime")]
    [InlineData("SignOfFreshValue")]
    public void A_test_of_an_object_like_any_other_of_its_class_is_replaced(string oldTest)
    {
        ClaimResult result = Run(oldTest);
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
    }

    /// <summary>The process makes an object with the constructor. This one can be another, and then the test would do something else.</summary>
    [Theory]
    [InlineData("SignOfGivenObject", "is not as its constructor makes one", "new SignOfGivenObject().OldTest()")]
    [InlineData("SignOfGivenTime", "is not as its constructor makes one", "new SignOfGivenTime().OldTest()")]
    [InlineData("SignOfGivenStruct", "is not as its constructor makes one", "new SignOfGivenValue().OldTest()")]
    [InlineData("SignOfGivenNumber", "is not as its constructor makes one", "new SignOfGivenValue().OldTest()")]
    [InlineData("SignOfGivenRate", "is not as its constructor makes one", "new SignOfGivenValue().OldTest()")]
    [InlineData("SignOfGivenText", "is not as its constructor makes one", "new SignOfGivenValue().OldTest()")]
    [InlineData("SignOfGivenList", "has something in SignOfGivenList._numbers", "new SignOfGivenList().OldTest()")]
    public void A_test_of_an_object_that_can_be_another_is_not_replaced(string oldTest, string why, string advice)
    {
        string message = Refused(oldTest);
        Assert.Contains(why, message, StringComparison.Ordinal);
        Assert.Contains($"Let Otherwise make it, as in static _ => {advice}.", message, StringComparison.Ordinal);
    }

    [Fact]
    public void Two_old_tests_in_one_delegate_are_not_replaced()
    {
        (string states, string print) = Agreed("Claims.sign_is_one_of_three");
        CodeClaim two = new() { Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, About = [Method("Sign")], Otherwise = Old("SignAndHidden") + Old("Sign") };
        Assert.Contains("more than one old test", Assert.Throws<CodeProofException>(() => CodeProofsTests.Proofs.CheckByRunning(two)).Message, StringComparison.Ordinal);
    }

    [Fact]
    public void What_the_old_test_throws_is_not_hidden_when_it_runs()
        => Assert.Contains("System.InvalidOperationException: The old test failed.", Refused("SignAndFail"), StringComparison.Ordinal);

    [Fact]
    public void A_test_that_needs_variables_cannot_be_run_again()
        => Assert.Contains("uses no variables", Assert.Throws<CodeProofException>(static () => Run("SignOfGiven")).Message, StringComparison.Ordinal);

    [Fact]
    public void A_generic_method_that_the_old_test_runs_is_the_one_of_the_claim()
        => Assert.Equal(ClaimStatus.Proved, CodeProofsTests.Proofs.CheckByRunning(AboutEither("EitherOfInt")).Status);
}
