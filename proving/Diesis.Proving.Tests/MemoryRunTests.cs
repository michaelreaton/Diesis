// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata.Ecma335;
using System.Threading.Tasks;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Models with one memory beside the methods that .NET has compiled: how each call ends, what it returns or throws, and every object that is another one afterwards.</summary>
public class MemoryRunTests
{
    /// <summary>The methods that are not compared, each with the reason: those without a model, and those that nobody can run here.</summary>
    private static readonly Dictionary<string, string> s_notCompared = new()
    {
        // The model asks that the static constructor has ended, and this one never does.
        ["Ends.OfUnready(bool)"] = "Diesis.Samples.Memory.Unready, whose static constructor does not come to its end",
        // .NET calls a method of the object for it.
        ["InterfacesAsked.OfItself(bool)"] = SaysItself,
        ["InterfacesAsked.CallOfItself(bool)"] = SaysItself,
        ["InterfacesAsked.InstanceOfItself(bool)"] = SaysItself,
        ["InterfacesAsked.OfOneOfTwo(bool, bool)"] = SaysItself,
        // For which class such a call runs, no model says yet: the object is of a class that the program can derive from, or a delegate that was kept in a field.
        ["Threads.OfCountdown(int)"] = "Nobody knows what virtual void System.Threading.ManualResetEventSlim.Dispose(bool) does.",
        ["Threads.OfLazy(int)"] = "Nobody knows what virtual int System.Func<int>.Invoke() does.",
        ["Threads.OfLazyThatFails(int)"] = "Nobody knows what virtual int System.Func<int>.Invoke() does.",
        ["Tasks.AwaitsFault(string)"] = "Nobody knows what virtual string System.Exception.get_Message() does.",
        ["Tasks.Cancels(int)"] = "Nobody knows what virtual void System.Threading.ContextCallback.Invoke(object) does.",
        ["Tasks.Runs(int)"] = "Nobody knows what virtual void System.Threading.Tasks.TaskScheduler.QueueTask(System.Threading.Tasks.Task) does.",
        // What a caller has put into the array need not be texts.
        ["TakenForAnother.WordsOf(object[], int)"] = "a reference to a place as one of another type",
        ["DelegatesAsValues.TakenAway(bool)"] = "Nobody knows what virtual bool object.Equals(object) does.",
        // The random bytes of the system.
        ["Asked.OfGuid()"] = "a number that only the system knows decides on the way",
        // The model has the hash code of a delegate as a number that it does not know.
        ["DelegatesAsValues.SameHash(int)"] = "the hash code of a delegate that the model has made",
        ["CastsAndArrays.ClearAll(System.Array)"] = "Nobody knows what void System.Array.Clear(System.Array) does.",
        // Inputs for a struct with pointers in it are not made.
        // A class of the program or a provider writes a part of a text. Such a part is a call of its own, and the model does not know what it does.
        ["Written.Room()"] = ByAFormat,
        ["Written.RoomBehindALiteral()"] = ByAFormat,
        ["Written.RoomBehindANumber(int)"] = ByAFormat,
        ["Written.RoomBehindAText(string)"] = ByAFormat,
        ["Written.IsSameRoom(int)"] = ByAFormat,
        ["Written.InAnyFormat(int, string)"] = "a part of a text in a format that the code does not say",
        ["Written.NumberByAFormatter(int)"] = "string string.Format(System.IFormatProvider, string, object) as string.Create does it does.",
        ["Written.TextByAFormatter(string)"] = "string string.Format(System.IFormatProvider, string, object) as string.Create does it does.",
        ["Written.NumberByAProvider(int)"] = "string string.Format(System.IFormatProvider, string, object) as string.Create does it does.",
    };

    private const string SaysItself = "an object that says itself which interfaces it has", IsLost = "the model is lost", ByAFormat = "string string.Format(System.IFormatProvider, string, object) does.";

    /// <summary>The same for the build with optimization, where one copy is made of either array. The code does not say its type then, and the model ends there.</summary>
    private static readonly Dictionary<string, string> s_notComparedOptimized = new() { ["TwoWays.Copies(bool)"] = "an array of which the code does not say the type" };

    public static TheoryData<bool, string> Types()
    {
        var data = new TheoryData<bool, string>();
        foreach (bool optimized in new[] { true, false })
            foreach (string type in new[] { "Repeated", "Layouts", "LampOfText", "Names", "Node", "Leaf", "Twig", "TwoWays", "Pointers", "Copies", "OfDotnet", "Shared", "Pools", "Lanes", "Machine", "Ends", "Square", "Strip", "Calls", "Conditions", "Locked", "Written",
                "Threads", "Tasks", "Asked", "Counter", "DelegatesAsValues", "CastsAndArrays", "InterfacesAsked", "Handles", "LeftToProcessor", "Instructions", "TooLong", "OwnTypes", "Lifetimes", "TakenForAnother", "TornWords", "TakenByType" }) data.Add(optimized, "Diesis.Samples.Memory." + type);
        // Such a model is about processors where these vectors have 32 bytes.
        if (System.Numerics.Vector<byte>.Count == 32)
            foreach (bool optimized in new[] { true, false }) data.Add(optimized, "Diesis.Samples.Memory.LongVectors");
        return data;
    }

    [Theory]
    [MemberData(nameof(Types))]
    public void A_model_with_one_memory_ends_as_the_compiled_method_does(bool optimized, string type)
    {
        var wrong = new List<string>();
        int compared = 0;
        WithSamples("Diesis.Samples.Memory", optimized, (library, assembly, loaded) =>
        {
            foreach (CilMethod method in MethodsOf(assembly, type))
            {
                string name = method.Display[(type.LastIndexOf('.') + 1)..];
                string? reason = s_notCompared.GetValueOrDefault(name) ?? (optimized ? s_notComparedOptimized.GetValueOrDefault(name) : null);
                try
                {
                    // What is compared is what stands in a file of Lean, too.
                    new CodeModels().AddInMemory(method);
                    var make = new RealInputs(new Random(1), loaded);
                    MemoryCheck check = new MemoryRuns(library, loaded).Check(method, 60, make);
                    compared += check.Same;
                    if (check.Difference is { } difference) wrong.Add($"{name}: {difference}");
                    else if (check.Same == 0 ? reason is null || !(check.Why ?? (check.Lost > 0 ? IsLost : "")).Contains(reason, StringComparison.Ordinal) : reason is not null) wrong.Add($"{name}: {check.Same} inputs the same, {check.Lost} lost, {check.NotRun} not run because of {check.Why}");
                }
                catch (Exception problem) when (problem is NotModeledException or NotSupportedException)
                {
                    string why = problem is NotModeledException { Construct: var construct } ? construct : problem.Message;
                    if (why != reason) wrong.Add($"{name}: {why}");
                }
            }
        });
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        // Most inputs lead to something that can be compared.
        Assert.InRange(compared, 60, int.MaxValue);
    }

    /// <summary>A caller can hand in an object that says itself which interfaces it has, and that can say something else each time. So a theorem has to speak of the others only, and here .NET shows why.</summary>
    [Fact]
    public void Whoever_asks_an_object_of_an_unknown_class_for_an_interface_says_that_the_class_decides()
    {
        const string Samples = "Diesis.Samples.Memory.";
        WithSamples("Diesis.Samples.Memory", optimized: true, (library, assembly, loaded) =>
        {
            CilMethod[] methods = MethodsOf(assembly, Samples + "InterfacesAsked");
            Assert.Equal(["InstanceOfAny", "Kept", "OfAny", "Put"], methods.Where(static m => CodeModels.WithConditionsOf(CodeModels.InMemoryOf(m)).AsksForInterfaces).Select(static m => m.Name).Order(StringComparer.Ordinal));
            var models = new CodeModels();
            models.AddInMemory(methods.Single(static m => m.Name == "OfAny"));
            Assert.Contains(": Dotnet.InterfacesByClass)", models.Write(), StringComparison.Ordinal);

            Type itself = loaded.GetType(Samples + "SaysItself", throwOnError: true)!, asked = loaded.GetType(Samples + "IGives", throwOnError: true)!;
            MethodInfo ofAny = loaded.GetType(Samples + "InterfacesAsked", throwOnError: true)!.GetMethod("OfAny")!;
            Assert.False(asked.IsAssignableFrom(itself));
            Assert.True(Answer(true));
            Assert.False(Answer(false));

            bool Answer(bool isOne) => (bool)ofAny.Invoke(null, [Activator.CreateInstance(itself, [isOne])])!;
        });
    }

    /// <summary>With the methods that it calls in the place of their calls, this one has far more instructions than the translator takes. Then it has its own instructions, and the calls stay calls.</summary>
    [Fact]
    public void A_method_that_gets_too_long_with_what_it_calls_keeps_its_calls()
    {
        string folder = Directory.CreateTempSubdirectory().FullName;
        try
        {
            var written = new PersistedAssemblyBuilder(new AssemblyName("TooLong"), typeof(object).Assembly);
            TypeBuilder steps = written.DefineDynamicModule("TooLong").DefineType("Steps", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            MethodBuilder one = Define("One", il => il.Emit(OpCodes.Ldc_I4_7)), three = Define("Three", il => Repeat(il, 3, one)), all = Define("All", il => Repeat(il, 1_500, three));
            steps.CreateType();
            string path = Path.Combine(folder, "TooLong.dll");
            written.Save(path);
            WithLibrary(path, (library, assembly, loaded) =>
            {
                CilMethod method = MethodsOf(assembly, "Steps").Single(m => m.Name == all.Name);
                Assert.Equal(1_500, CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(method)).Count);
                MemoryCheck check = new MemoryRuns(library, loaded).Check(method, 5, new RealInputs(new Random(1), loaded));
                Assert.Equal((5, null), (check.Same, check.Difference));
            });

            MethodBuilder Define(string name, Action<ILGenerator> write)
            {
                MethodBuilder method = steps.DefineMethod(name, MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]);
                ILGenerator il = method.GetILGenerator();
                il.Emit(OpCodes.Ldarg_0);
                write(il);
                if (name == "One") il.Emit(OpCodes.Add);
                il.Emit(OpCodes.Ret);
                return method;
            }
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }

        static void Repeat(ILGenerator il, int times, MethodBuilder called)
        {
            for (int i = 0; i < times; i++) il.Emit(OpCodes.Call, called);
        }
    }

    /// <summary>The code gives back an object, and .NET gives the caller a task that has it. A model of the code alone would give the caller the object.</summary>
    [Theory]
    [InlineData(0, null)]
    [InlineData(0x2000, "a method that the runtime makes into a task")]
    public void A_method_that_the_runtime_makes_into_a_task_has_no_model_from_its_code(int implementation, string? reason)
    {
        string folder = Directory.CreateTempSubdirectory().FullName;
        try
        {
            var written = new PersistedAssemblyBuilder(new AssemblyName("Waits"), typeof(object).Assembly);
            TypeBuilder type = written.DefineDynamicModule("Waits").DefineType("Waits", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            MethodBuilder method = type.DefineMethod("Gives", MethodAttributes.Public | MethodAttributes.Static, typeof(Task<object>), [typeof(Task<object>)]);
            method.SetImplementationFlags((MethodImplAttributes)implementation);
            method.GetILGenerator().Emit(OpCodes.Ldarg_0);
            method.GetILGenerator().Emit(OpCodes.Ret);
            type.CreateType();
            string path = Path.Combine(folder, "Waits.dll");
            written.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(path);
            Assert.Equal(reason, CodeModels.WhyNotInMemory(MethodsOf(library.Open(path), "Waits").Single())?.Construct);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>The functions of the system run in the middle of the model and in its order. So it has to open, write and close what the method does, with the same bytes.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_model_does_with_files_what_the_compiled_method_does(bool optimized)
    {
        // .NET for another system asks other functions.
        if (!OperatingSystem.IsLinux()) return;
        var wrong = new List<string>();
        int compared = 0;
        WithSamples("Diesis.Samples.Memory", optimized, (library, assembly, loaded) =>
        {
            foreach (CilMethod method in MethodsOf(assembly, "Diesis.Samples.Memory.Files"))
            {
                // The model does not know the text of a message of .NET, and on most ways these two ask for its characters.
                string? reason = method.Name is "OpensNothing" or "Names" ? "the characters of a text of .NET" : null;
                MemoryCheck check = new MemoryRuns(library, loaded) { MayRun = static _ => true, AsksSystem = true }.CheckInPieces(method, 10, i => new RealInputs(new Random(i), loaded) { Below = 6 });
                compared += check.Same;
                if (check.Difference is { } difference) wrong.Add($"{method.Name}: {difference}");
                else if (check.Lost > 0 || (reason is null ? check.Same == 0 : check.Why != reason)) wrong.Add($"{method.Name}: {check.Same} inputs the same, {check.Lost} lost, {check.NotRun} not run because of {check.Why}");
            }
        });
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        Assert.InRange(compared, 60, int.MaxValue);
    }

    /// <summary>A text of .NET never changes, but while .NET makes it, whoever has the address of a character can write there. So until then it is no text for a model, and every call that nobody knows can change it.</summary>
    [Theory, InlineData(true), InlineData(false)]
    public void Others_change_a_text_until_it_is_finished(bool optimized)
        => WithSamples("Diesis.Samples.Memory", optimized, static (library, assembly, loaded) =>
        {
            (s_keptLetter, s_keptObject) = (loaded.GetType("Diesis.Samples.Memory.KeptLetter")!.GetField("At")!, loaded.GetType("Diesis.Samples.Memory.KeptLetter")!.GetField("One")!);
            foreach (CilMethod method in MethodsOf(assembly, "Diesis.Samples.Memory.Unfinished"))
            {
                CodeModels.InMemoryWithCallees(method);
                var call = new RealCall(loaded.ManifestModule.ResolveMethod(MetadataTokens.GetToken(method.Handle))!);
                int asked = 0;
                var runs = new MemoryRuns(library, loaded) { MayRun = static _ => true, Asked = names => asked += names.Count };
                foreach (Delegate act in method.Signature.ParameterTypes[0].Text == "System.Action" ? [WritesAnX, WritesNothing, ThrowsAfterAnX] : new Delegate[] { WritesInto })
                    foreach (int n in (int[])[0, 1, -3])
                    {
                        (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(CodeModels.InMemoryOf(method), call, () =>
                        {
                            s_keptLetter.SetValue(null, null);
                            s_keptObject.SetValue(null, null);
                            return method.Signature.ParameterTypes.Length == 1 ? [act] : [act, n];
                        });
                        Assert.True(outcome == MemoryRunOutcome.Same, $"{method.Name} with {act.Method.Name} and {n}: {outcome}, {about}");
                    }
                Assert.True(asked > 0, $"{method.Name}: no code that nobody knows has run.");
                // The call is given nothing of the text. So what it can change there the model has to say of the text itself.
                MemoryCallStep unknown = Assert.Single(CodeModels.InMemoryWithCallees(method).SelectMany(static g => g).SelectMany(static m => MethodTranslator.EveryPlace(CodeModels.InMemoryOf(m).Root)).Select(static p => p.Step).OfType<MemoryCallStep>(), static c => c.Unknown is not null);
                Assert.Empty(unknown.Written ?? []);
                Assert.Equal(method.Name != "OfAnArray", TextOf(method).Contains(".finishText ", StringComparison.Ordinal));
            }
        });

    private static FieldInfo s_keptLetter = null!, s_keptObject = null!;

    private static unsafe void WritesAnX()
    {
        if (Pointer.Unbox(s_keptLetter.GetValue(null)!) is var at && at is not null) *(char*)at = 'x';
        if (s_keptObject.GetValue(null) is { } one) WritesInto(one);
    }

    private static void WritesNothing()
    {
    }

    private static void ThrowsAfterAnX()
    {
        WritesAnX();
        throw new InvalidOperationException();
    }

    private static unsafe void WritesInto(object one) => *(char*)Pointer.Unbox(one.GetType().GetField("At")!.GetValue(one)!) = 'x';

    /// <summary>A model knows where a copy goes that the method makes itself. Where the struct comes from somebody else, or goes to somebody else, it asks for what it cannot see.</summary>
    [Fact]
    public void A_struct_that_goes_through_a_call_asks_that_no_copy_lies_partly_over_another()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            string[] asking = [.. MethodsOf(assembly, "Diesis.Samples.Memory.Copies").Where(static m => CodeModels.InMemoryOf(m).PassesStructs).Select(static m => m.Name).Order(StringComparer.Ordinal)];
            Assert.Equal(["At", "ByLongMethod", "ByLongParameter", "ReadChecked", "WriteChecked"], asking);
            CilMethod direct = MethodsOf(assembly, "Diesis.Samples.Memory.Copies").Single(static m => m.Name == "Direct"), passing = MethodsOf(assembly, "Diesis.Samples.Memory.Copies").Single(static m => m.Name == "ByLongMethod");
            var models = new CodeModels();
            Assert.EndsWith(".inMemory", models.AddInMemory(direct), StringComparison.Ordinal);
            Assert.EndsWith(".inMemory.when", models.AddInMemory(passing), StringComparison.Ordinal);
            Assert.Contains("overlaid", models.Write(), StringComparison.Ordinal);
            Assert.Contains("(_whole : Dotnet.StructsApart)", models.Write(), StringComparison.Ordinal);
        });

    /// <summary>The collector can move an object as soon as no <c>fixed</c> holds it. Where a pointer to it leads from then on, nobody knows.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Nothing_is_known_of_a_pointer_behind_the_fixed_that_held_its_object(bool optimized)
        => WithSamples("Diesis.Samples.Memory", optimized, static (library, assembly, _) =>
        {
            // It is the address that the object had then.
            Assert.All(MethodsOf(assembly, "Diesis.Samples.Memory.AfterFixed"), static m => Assert.Contains("addressOf", OwnTextOf(m), StringComparison.Ordinal));
            Assert.All(MethodsOf(assembly, "Diesis.Samples.Memory.Lifetimes").Where(static m => !m.Name.Contains("Number", StringComparison.Ordinal) && m.Name != "PutAddress"), static m => Assert.DoesNotContain("addressOf", OwnTextOf(m), StringComparison.Ordinal));
            Assert.All(MethodsOf(assembly, "Diesis.Samples.Memory.NotCleared"), static m => Assert.Contains(EndsIn(m), static e => e.Contains("an array with pointers that .NET does not clear", StringComparison.Ordinal)));
        });

    /// <summary>Whoever gets a pointer can have it for longer than the object stays where it is. Of a null pointer, a number, and a pointer that somebody had before, the method adds nothing to that.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_method_that_gives_a_pointer_away_asks_that_nobody_uses_it_for_too_long(bool optimized)
        => WithSamples("Diesis.Samples.Memory", optimized, static (library, assembly, _) =>
        {
            string[] asking = [.. MethodsOf(assembly, "Diesis.Samples.Memory.GivenAway").Where(static m => CodeModels.WithConditionsOf(CodeModels.InMemoryOf(m)).ShowsAddresses).Select(static m => m.Name).Order(StringComparer.Ordinal)];
            Assert.Equal(["Given", "InAField"], asking);
            var models = new CodeModels();
            models.AddInMemory(MethodsOf(assembly, "Diesis.Samples.Memory.GivenAway").Single(static m => m.Name == "Given"));
            Assert.Contains("(_ended : Dotnet.AddressesEnd)", models.Write(), StringComparison.Ordinal);
        });

    /// <summary>.NET copies a struct in pieces, also one with references. A place that is read after it was written to has something else in it than before.</summary>
    [Fact]
    public void Nobody_knows_what_a_struct_with_references_has_after_a_copy_partly_over_itself()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            Assert.Contains("overlaidCells", OwnTextOf(MethodsOf(assembly, "Diesis.Samples.Memory.TornWord").Single()), StringComparison.Ordinal);
            Assert.DoesNotContain("overlaidCells", OwnTextOf(MethodsOf(assembly, "Diesis.Samples.Memory.TornWords").Single(static m => m.Name == "Whole")), StringComparison.Ordinal);
        });

    /// <summary>The model of a method in Lean, without what it calls.</summary>
    private static string OwnTextOf(CilMethod method) => string.Concat(ModelWriter.Write(CodeModels.InMemoryOf(method)).Select(static d => d.Write()));

    private static string[] EndsIn(CilMethod method)
        => [.. CodeModels.InMemoryWithCallees(method).SelectMany(static g => g).SelectMany(static m => CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(m))).Where(static c => c.IsRest).Select(static c => c.Unknown!)];

    /// <summary>.NET puts an object that is no exception into an exception of its own, when the assembly says so, and that is what a <c>catch</c> gets. No code of C# throws one.</summary>
    [Fact]
    public void A_model_says_nothing_about_the_throw_of_an_object_that_is_no_exception()
    {
        string folder = Directory.CreateTempSubdirectory().FullName;
        try
        {
            var written = new PersistedAssemblyBuilder(new AssemblyName("Throws"), typeof(object).Assembly);
            TypeBuilder type = written.DefineDynamicModule("Throws").DefineType("Throws", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            Define("AText", static il => il.Emit(OpCodes.Ldstr, "no exception"));
            Define("AnException", static il => il.Emit(OpCodes.Newobj, typeof(InvalidOperationException).GetConstructor([])!));
            type.CreateType();
            string path = Path.Combine(folder, "Throws.dll");
            written.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(path, Path.GetDirectoryName(typeof(object).Assembly.Location));
            CilMethod[] methods = MethodsOf(library.Open(path), "Throws");
            Assert.True(CanBeLost(methods.Single(static m => m.Name == "AText")));
            Assert.False(CanBeLost(methods.Single(static m => m.Name == "AnException")));

            static bool CanBeLost(CilMethod method) => MethodTranslator.EveryPlace(CodeModels.InMemoryOf(method).Root).Any(static p => p.Step is ReturnStep { Result.Operation: ModelOperation.EndLost });

            void Define(string name, Action<ILGenerator> thrown)
            {
                ILGenerator il = type.DefineMethod(name, MethodAttributes.Public | MethodAttributes.Static, typeof(int), []).GetILGenerator();
                LocalBuilder result = il.DeclareLocal(typeof(int));
                il.BeginExceptionBlock();
                thrown(il);
                il.Emit(OpCodes.Throw);
                Catch(il, typeof(Exception), 1, result);
                Catch(il, typeof(object), 2, result);
                il.EndExceptionBlock();
                il.Emit(OpCodes.Ldloc, result);
                il.Emit(OpCodes.Ret);
            }

            static void Catch(ILGenerator il, Type type, int number, LocalBuilder result)
            {
                il.BeginCatchBlock(type);
                il.Emit(OpCodes.Pop);
                il.Emit(OpCodes.Ldc_I4, number);
                il.Emit(OpCodes.Stloc, result);
            }
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>Two references into two objects have two addresses. Nobody knows these, but the method goes on.</summary>
    [Theory]
    [InlineData("IsOneBegin")]
    [InlineData("AreEqual")]
    [InlineData("HaveSame")]
    [InlineData("Meet")]
    [InlineData("IsBefore")]
    public void References_into_two_objects_are_compared_by_addresses(string name)
        => WithSamples("Diesis.Samples.Memory", true, (library, assembly, loaded) =>
        {
            MemoryCheck check = new MemoryRuns(library, loaded).Check(MethodsOf(assembly, "Diesis.Samples.Memory.Pointers").Single(m => m.Name == name), 200, new RealInputs(new Random(1), loaded));
            Assert.Null(check.Difference);
            Assert.Equal(0, check.Lost);
            Assert.InRange(check.Same, 20, 200);
        });

    /// <summary>The model that knows no memory has such an enum as a number, too, and declares no type for it.</summary>
    [Fact]
    public void An_enum_in_a_generic_type_is_a_number()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            CilMethod next = Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.LampOfText.Next"));
            var models = new CodeModels();
            models.Add(next);
            string text = models.Write();
            Assert.Contains("BitVec 16", text, StringComparison.Ordinal);
            Assert.DoesNotContain("structure", text, StringComparison.Ordinal);
        });

    /// <summary>The constructor of this one asks the runtime for its text, and does no more than that.</summary>
    [Fact]
    public void An_exception_with_a_text_of_the_runtime_has_a_model()
        => WithSamples("Diesis.Samples.Memory", true, static (library, _, _) =>
        {
            CilMethod full = Assert.Single(CodeModels.Find(library.Open(typeof(object).Assembly.Location), "System.ThrowHelper.ThrowOutOfMemoryException"));
            Assert.Contains("System.OutOfMemoryException", TextOf(full), StringComparison.Ordinal);
        });

    /// <summary>Which method a virtual call runs is known for the classes that the code has. For any other class, and for what nobody knows, the model names the call and goes on behind it.</summary>
    [Fact]
    public void A_virtual_call_goes_on_where_nobody_knows_the_class()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            string rest = TextOf(Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.Calls.Rest")));
            Assert.Contains("isOf it \"Diesis.Samples.Memory.RealPause\"", rest, StringComparison.Ordinal);
            Assert.Contains("Compiled.Diesis.Samples.Memory.RealPause.Take.inMemory m it", rest, StringComparison.Ordinal);
            Assert.Contains("m.unknown (BitVec 32) \"virtual int Diesis.Samples.Memory.Pause.Take()\" it", rest, StringComparison.Ordinal);
            Assert.DoesNotContain("lost", rest, StringComparison.Ordinal);
        });

    /// <summary>Two methods can have different conditions with the same things in their hands, and then the answers can be different. So the answer depends on the method and on all that it was given.</summary>
    [Fact]
    public void The_answer_of_a_condition_that_changes_something_depends_on_the_method()
        => WithSamples("Diesis.Samples.Memory", true, static (_, assembly, _) =>
        {
            string text = TextOf(Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.Conditions.OfALateChange")));
            text = text[text.IndexOf("def Compiled.Diesis.Samples.Memory.Conditions.OfALateChange.inMemory", StringComparison.Ordinal)..];
            int told = text.IndexOf(".tellMemory m", StringComparison.Ordinal), name = text.IndexOf("\"Diesis.Samples.Memory.Conditions.OfALateChange(int[], int)\"", StringComparison.Ordinal), asked = text.IndexOf("\"the condition of a catch\"", StringComparison.Ordinal);
            Assert.InRange(told, 0, asked);
            Assert.InRange(name, told, asked);
        });

    /// <summary>All types of addresses of code are written in one way. .NET tells them apart by what the code takes and gives, and so does a model.</summary>
    [Fact]
    public void Two_addresses_of_code_have_one_type_where_dotnet_says_so()
        => WithSamples("Diesis.Samples.Memory", true, static (_, assembly, loaded) =>
        {
            CilType[] types = [.. Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.CodeTypesInAList.Take")).Signature.ParameterTypes];
            Type[] real = [.. loaded.GetType("Diesis.Samples.Memory.CodeTypesInAList", throwOnError: true)!.GetMethod("Take")!.GetParameters().Select(static p => p.ParameterType)];
            Assert.Equal(real.Length, types.Length);
            for (int i = 0; i < types.Length; i++)
                for (int k = 0; k < types.Length; k++) Assert.True((real[i] == real[k]) == types[i].SameAs(types[k]), $"{i} and {k}: {real[i]} and {real[k]}");
            Assert.Equal(11, real.Distinct().Count());
        });

    /// <summary>A library can have a hidden class with the name of one of .NET, and then both can be in one file of Lean. Whoever asks for the method itself still finds it by its model.</summary>
    [Fact]
    public void A_hidden_class_with_a_name_of_dotnet_has_its_library_in_the_name_of_the_model()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            const string Name = "Compiled.System.Collections.HashHelpers.GetPrime";
            string either = TextOf(Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.Names.RoomFor")));
            string[] models = [.. either.Split('\n').Where(static l => l.StartsWith("def " + Name, StringComparison.Ordinal)).Select(static l => l[4..(l.IndexOf(LeanNames.InMemory, StringComparison.Ordinal) + LeanNames.InMemory.Length)]).Distinct()];
            Assert.Equal([Name + LeanNames.InMemory, Name + ".«in Diesis_Samples_Memory»" + LeanNames.InMemory], models.Order(StringComparer.Ordinal));
            CilMethod own = Assert.Single(CodeModels.Find(assembly, "System.Collections.HashHelpers.GetPrime"));
            Assert.Equal(Name, LeanNames.Of(own));
            Assert.Equal(Name, LeanNames.WithoutMemory(LeanNames.OfInMemory(own)));
            Assert.Equal(Name, LeanNames.WithoutMemory(LeanNames.OfInMemory(own) + LeanNames.When));
            CilMethod usual = Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.Names.Length"));
            Assert.Equal(LeanNames.Of(usual) + LeanNames.InMemory, LeanNames.OfInMemory(usual));
        });

    /// <summary>System.Private.CoreLib and System.Runtime.Numerics both have a type System.Number, and some of its methods have the same names.</summary>
    [Fact]
    public void Two_types_of_dotnet_with_one_name_have_two_names_in_Lean()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            string digits = TextOf(Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.Machine.Digits")));
            string[] names = [.. digits.Split('\n').Where(static l => l.StartsWith("def Compiled.System.Number.", StringComparison.Ordinal)).Select(static l => l.Split(' ')[1])];
            Assert.Contains(names, static n => n.EndsWith("_in_System_Runtime_Numerics.inMemory", StringComparison.Ordinal));
            Assert.Contains(names, static n => !n.Contains("_in_", StringComparison.Ordinal));
            Assert.Equal(names.Length, names.Distinct().Count());
        });

    /// <summary>What a method calculates with two numbers that only the system knows is compared in no byte on which the worlds agree by chance.</summary>
    [Fact]
    public void Two_worlds_have_all_numbers_and_addresses_in_opposite_orders()
        => WithSamples("Diesis.Samples.Memory", true, static (library, _, loaded) =>
        {
            RealMemory one = new(library, loaded, 1), other = new(library, loaded, 2);
            for (ulong i = 0; i < 1000; i++) Assert.NotEqual(one.Answer("bytes", i) < one.Answer("bytes", i + 1), other.Answer("bytes", i) < other.Answer("bytes", i + 1));
            // The same for addresses, of which the lowest byte differs, too.
            for (ulong i = 1; i < 1000; i++)
            {
                Assert.NotEqual(one.AddressOf(i, 1) < one.AddressOf(i + 1, 1), other.AddressOf(i, 1) < other.AddressOf(i + 1, 1));
                Assert.NotEqual((byte)one.AddressOf(i, 1), (byte)other.AddressOf(i, 1));
            }
        });

    private static string TextOf(CilMethod method)
    {
        var models = new CodeModels();
        models.AddInMemory(method);
        return models.Write();
    }

    /// <summary>Of a text with characters in it that nobody knows, a run is compared with what stands before them and behind them.</summary>
    [Fact]
    public void A_text_with_unknown_characters_is_compared_at_both_ends()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, loaded) =>
        {
            CilMethod[] all = MethodsOf(assembly, "Diesis.Samples.Memory.Written");
            MethodModel model = CodeModels.InMemoryOf(all.Single(static m => m.Name == "Between"));
            Type written = loaded.GetType("Diesis.Samples.Memory.Written")!;
            foreach (int n in new[] { 0, 7, -1_234_567 })
            {
                Assert.Equal((MemoryRunOutcome.Same, "returns"), With("Between", n));
                IsAnother("BetweenOthers", n);
                IsAnother("BeforeAnother", n);
            }

            void IsAnother(string method, int n)
            {
                (MemoryRunOutcome outcome, string about) = With(method, n);
                Assert.Equal(MemoryRunOutcome.Different, outcome);
                Assert.Contains("the model has a text that begins with 'from ' and ends with ' on', the method '", about, StringComparison.Ordinal);
            }

            (MemoryRunOutcome, string) With(string name, int n) => new MemoryRuns(library, loaded).Compare(model, new RealCall(written.GetMethod(name)!), [n]);
        });

    /// <summary>A test can load an assembly with a type of its own that has the name <c>int</c>, and it stays there for the tests behind it. What a model calls so is the number.</summary>
    [Fact]
    public void A_word_of_CSharp_is_the_type_of_CSharp()
        => TwinTypesTests.InAFolder(static folder =>
        {
            TwinTypesTests.Save(folder, "Written", static module => module.DefineEnum("int", TypeAttributes.Public, typeof(byte)).CreateType());
            TwinTypesTests.InDotnet(folder, "Written", static loaded =>
            {
                Assert.Same(typeof(int), RealMemory.TypeNamed(loaded, "int"));
                Assert.Same(typeof(List<int[]>), RealMemory.TypeNamed(loaded, "System.Collections.Generic.List<int[]>"));
            });
        });

    private static CilMethod[] MethodsOf(CodeAssembly assembly, string type)
        => [.. assembly.Metadata.TypeDefinitions.Where(t => assembly.NameOf(t) == type).SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsMadeByCompiler)
            .SelectMany(m => m.IsOpen ? assembly.Uses.Generic[m.Handle] : [m])];

    private static void WithSamples(string name, bool optimized, Action<CodeLibrary, CodeAssembly, Assembly> run)
        => WithLibrary(Path.Combine(AppContext.BaseDirectory, "samples", optimized ? "optimized" : "plain", name + ".dll"), run);

    private static void WithLibrary(string path, Action<CodeLibrary, CodeAssembly, Assembly> run)
    {
        using CodeLibrary library = CodeLibrary.Beside(path);
        run(library, library.Open(path), CompiledCodeSupport.LoadCopy(LoadedCopies.New(Path.GetFileNameWithoutExtension(path)), path));
    }
}
