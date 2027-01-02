// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Whose method a virtual call runs when the object comes from another method or from a field.</summary>
public sealed class ClassesGivenTests : IDisposable
{
    private readonly Assembly _loaded = typeof(ClassesGivenSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(ClassesGivenSamples).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    private static readonly Type[] s_samples = [typeof(ClassesGivenSamples), typeof(ElementsGivenSamples), typeof(ArrayAsListSamples)];

    private static MethodInfo[] Methods() => [.. s_samples.SelectMany(static t => t.GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly))];

    public static TheoryData<string> Names => [.. Methods().Select(FullNameOf)];

    private static string FullNameOf(MethodInfo method) => $"{method.DeclaringType!.Name}.{method.Name}";

    private CilMethod Compiled(MethodInfo method) => new(_library.Open(_loaded.Location), (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken));

    [Theory, MemberData(nameof(Names))]
    public void A_virtual_call_runs_the_method_of_the_class_that_the_object_has(string name)
    {
        MethodInfo method = Methods().Single(m => FullNameOf(m) == name);
        var models = new CodeModels();
        models.AddInMemory(Compiled(method));
        var runs = new MemoryRuns(_library, _loaded);
        var call = new RealCall(method);
        int same = 0;
        foreach (object?[] given in InputsFor(method))
        {
            (MemoryRunOutcome outcome, string about) = runs.Compare(CodeModels.InMemoryOf(Compiled(method)), call, given);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}({string.Join(", ", given)}): {outcome}: {about}");
            same++;
        }
        Assert.True(same > 0);
    }

    /// <summary>Before, a model said for some of them what the array says behind an interface with a type argument, which is something else.</summary>
    [Theory]
    [InlineData(nameof(ArrayAsOldListSamples.ByPosition))]
    [InlineData(nameof(ArrayAsOldListSamples.PutByPosition))]
    [InlineData(nameof(ArrayAsOldListSamples.PutAnotherByPosition))]
    [InlineData(nameof(ArrayAsOldListSamples.WhereIsAnotherByObject))]
    [InlineData(nameof(ArrayAsOldListSamples.EachAsObject))]
    [InlineData(nameof(ArrayAsOldListSamples.HasOwnText))]
    [InlineData(nameof(ArrayAsOldListSamples.WithTwoSides))]
    public void What_the_runtime_alone_knows_of_an_array_is_an_unknown_answer(string name)
    {
        CilMethod method = Compiled(typeof(ArrayAsOldListSamples).GetMethod(name)!);
        var models = new CodeModels();
        models.AddInMemory(method);
        (MemoryRunOutcome outcome, string about) = new MemoryRuns(_library, _loaded).Compare(CodeModels.InMemoryOf(method), new RealCall(typeof(ArrayAsOldListSamples).GetMethod(name)!), []);
        Assert.True(outcome is MemoryRunOutcome.NotRun or MemoryRunOutcome.Lost, $"{outcome}: {about}");
    }

    /// <summary>What the code says of the methods that are called there. <c>?</c> stands for any class, and a number for an argument of the method.</summary>
    [Theory]
    [InlineData("UpTo", "<UpTo>d__5")]
    [InlineData("Maker.Create", "Two")]
    [InlineData("Maker.Perhaps", "null, One")]
    [InlineData("Link.Itself", "0")]
    [InlineData("Link.Or", "1")]
    [InlineData("Two.Or", "0")]
    [InlineData("Two.Next", "Three")]
    [InlineData("Three.Next", "null")]
    [InlineData("Last", "null, One, Three, Two")]
    [InlineData("NoOne", "null, Two")]
    [InlineData("Through", "?")]
    [InlineData("Changed", "One, Two")]
    [InlineData("Caught", "One, Three, Two")]
    [InlineData("MadeBy", "?")]
    [InlineData("Filled", "One, Two")]
    [InlineData("Written", "One, Two")]
    [InlineData("Uncast", "0")]
    public void A_method_gives_only_what_its_code_makes(string name, string classes) => Gives(typeof(ClassesGivenSamples), name, classes);

    /// <summary>The same for the elements of an array and for what is written through a reference. Of an array or a place that somebody else has, nothing is said.</summary>
    [Theory]
    [InlineData("OfOwn", "null, One, Two")]
    [InlineData("OfChanged", "null, One, Three, Two")]
    [InlineData("OfMade", "null, One, Three, Two")]
    [InlineData("OfField", "null, One, Three")]
    [InlineData("Row.First", "null, Three, Two")]
    [InlineData("Turned.Last", "null, One, Two")]
    [InlineData("OfFilled", "?")]
    [InlineData("OfSpan", "?")]
    [InlineData("BehindFirst", "?")]
    [InlineData("OfAllFrom", "?")]
    [InlineData("OfCast", "?")]
    [InlineData("OfInner", "?")]
    [InlineData("Open.OfShown", "?")]
    [InlineData("Open.OfKept", "?")]
    [InlineData("Open.OfLent", "?")]
    [InlineData("Found", "One, Three")]
    [InlineData("OfEither", "One, Two")]
    [InlineData("FoundBy", "Two")]
    [InlineData("OfSame", "?")]
    [InlineData("OfMoved", "null, One, Two")]
    [InlineData("OfKeptPlace", "?")]
    [InlineData("OfOtherType", "?")]
    public void An_element_has_what_is_written_there_when_nobody_else_has_the_array(string name, string classes) => Gives(typeof(ElementsGivenSamples), name, classes);

    private void Gives(Type samples, string name, string classes)
    {
        MethodInfo method = samples.GetNestedTypes(Any).Prepend(samples).SelectMany(static t => t.GetMethods(Any)).Single(m => NameOf(m) == name);
        Assert.Equal(classes, Shown(_library.ClassesGiven.GivenBy(Compiled(method))));

        string NameOf(MethodInfo method) => method.DeclaringType == samples ? method.Name : FullNameOf(method);
    }

    /// <summary>A field has what its own assembly writes there, when nobody else can write to it. This assembly has a friend, which can write to what is <c>internal</c>. To some fields of an exception and of a delegate the runtime writes.</summary>
    [Theory]
    [InlineData(typeof(ClassesGivenSamples.Holder), "_first", "null, Three")]
    [InlineData(typeof(ClassesGivenSamples.Holder), "_any", "null, Two")]
    [InlineData(typeof(ClassesGivenSamples.Holder), "_later", "null, Two")]
    [InlineData(typeof(ClassesGivenSamples.Holder), "_once", "null, One")]
    [InlineData(typeof(ClassesGivenSamples.Row), "_links", "null, Link[]")]
    [InlineData(typeof(ClassesGivenSamples.Same<int>), "<Usual>k__BackingField", "null, System.Collections.Generic.GenericEqualityComparer<int>")]
    [InlineData(typeof(ClassesGivenSamples.Open), "_given", "?")]
    [InlineData(typeof(ClassesGivenSamples.Open), "_byPlace", "null, One, Two")]
    [InlineData(typeof(ClassesGivenSamples.Open), "Seen", "?")]
    [InlineData(typeof(ClassesGivenSamples.Open), "_byName", "?")]
    [InlineData(typeof(ClassesGivenSamples.Open), "_marked", "?")]
    [InlineData(typeof(ClassesGivenSamples.Shelf<int>), "_link", "null, One, Two")]
    [InlineData(typeof(ClassesGivenSamples.Shelf<long>), "_link", "null, One")]
    [InlineData(typeof(ClassesGivenSamples.OnePlace), "_first", "?")]
    [InlineData(typeof(ClassesGivenSamples.Filed), "_link", "?")]
    [InlineData(typeof(ClassesGivenSamples.Pair), "_one", "?")]
    [InlineData(typeof(ClassesGivenSamples.Open), "Inside", "?")]
    [InlineData(typeof(Exception), "_stackTrace", "?")]
    [InlineData(typeof(Exception), "_data", "?")]
    [InlineData(typeof(Delegate), "_target", "?")]
    public void A_field_has_only_what_its_assembly_writes_there(Type type, string field, string classes)
    {
        ClassesGiven all = _library.ClassesGiven;
        CodeAssembly assembly = _library.Open(type.Assembly.Location);
        FieldInfo declared = (type.IsGenericType ? type.GetGenericTypeDefinition() : type).GetField(field, Any)!;
        CilType[] arguments = [.. type.GetGenericArguments().Select(a => assembly.Types.GetPrimitiveType(a == typeof(int) ? PrimitiveTypeCode.Int32 : PrimitiveTypeCode.Int64))];
        Assert.Equal(classes, Shown(all.In(assembly, (FieldDefinitionHandle)MetadataTokens.EntityHandle(declared.MetadataToken), arguments)));
    }

    /// <summary>A model for any class speaks of <c>Shelf&lt;string&gt;</c> too. So the field has what is written only there, and not what is written for a number.</summary>
    [Fact]
    public void For_any_class_a_field_has_what_is_written_for_one_class()
    {
        CodeAssembly assembly = _library.Open(typeof(ClassesGivenSamples).Assembly.Location);
        FieldInfo declared = typeof(ClassesGivenSamples.Shelf<>).GetField("_link", Any)!;
        Assert.Equal("null, One, Three", Shown(_library.ClassesGiven.In(assembly, (FieldDefinitionHandle)MetadataTokens.EntityHandle(declared.MetadataToken), [new CilType(CilTypeKind.AnyClass, AnyClass.Mark + "T")])));
    }

    private static string Shown(ClassesGiven.Answer answer)
    {
        string here = typeof(ClassesGivenSamples).FullName + ".";
        return !answer.IsKnown ? "?" : string.Join(", ", ((string[])(answer.OrNull ? ["null"] : [])).Concat(answer.Arguments.Select(static a => a.ToString(null, null))).Concat(answer.Classes.Select(c => c.Text.Replace(here, "", StringComparison.Ordinal))));
    }

    /// <summary>Of the object that a method gives or a field has, the model knows whose method runs. Only these calls are left, of which nobody can tell.</summary>
    [Theory]
    [InlineData(nameof(ClassesGivenSamples.SumOfLoop))]
    [InlineData(nameof(ClassesGivenSamples.SumOfGenericLoop))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfCreated))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfPerhaps))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfItself))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfOther))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfSecond))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfFirst))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfLater))]
    [InlineData(nameof(ClassesGivenSamples.HashOfHeld))]
    [InlineData(nameof(ClassesGivenSamples.HashOfBoxed))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfOnce))]
    [InlineData(nameof(ClassesGivenSamples.NumberOnOtherShelf))]
    [InlineData(nameof(ClassesGivenSamples.NumberOnShelf))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfLast))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfCaught))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfFilled))]
    [InlineData(nameof(ClassesGivenSamples.AreOneText))]
    [InlineData(nameof(ClassesGivenSamples.CountInRow))]
    [InlineData(nameof(ClassesGivenSamples.SumOfDelegate))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfSome))]
    [InlineData(nameof(ClassesGivenSamples.NumberByChosen))]
    [InlineData(nameof(ClassesGivenSamples.NumberByGiven))]
    [InlineData(nameof(ClassesGivenSamples.NumberOfHanded))]
    public void Nothing_is_unknown_of_an_object_whose_class_the_code_says(string name)
    {
        CilMethod method = Compiled(Methods().Single(m => m.DeclaringType == typeof(ClassesGivenSamples) && m.Name == name));
        Assert.Empty(CodeModels.InMemoryWithCallees(method).SelectMany(static g => g).SelectMany(m => CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(m))).Select(static c => c.Unknown).OfType<string>());
    }

    /// <summary>Before .NET 11 some methods of <c>Delegate</c> are virtual. A call of one runs what <c>MulticastDelegate</c> has, since .NET loads no other class directly below <c>Delegate</c>.</summary>
    [Fact]
    public void A_virtual_method_of_Delegate_is_that_of_MulticastDelegate()
    {
        CodeAssembly core = _library.Load("System.Private.CoreLib");
        Assert.True(core.TryFindType("System.Delegate", out TypeDefinitionHandle type));
        CilMethod[] open = [.. CilMethod.OfType(core, type).Where(static m => m.IsOverridable)];
        string[] last = [.. open.Where(static m => MemoryCode.OfEachDelegate(m) is { TypeName: "System.MulticastDelegate" } runs && runs.Name == m.Name).Select(static m => m.Name).Order(StringComparer.Ordinal)];
        Assert.Equal(Environment.Version.Major >= 11 ? [] : ["CombineImpl", "Equals", "GetHashCode", "GetInvocationList", "RemoveImpl"], last);
        ModuleBuilder module = AssemblyBuilder.DefineDynamicAssembly(new AssemblyName("below"), AssemblyBuilderAccess.Run).DefineDynamicModule("below");
        Assert.Equal(typeof(Exception), Below(typeof(Exception)).BaseType);
        Assert.Throws<TypeLoadException>(() => Below(typeof(Delegate)));

        Type Below(Type above)
        {
            TypeBuilder below = module.DefineType("Below" + above.Name, TypeAttributes.Public, above);
            below.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, []).GetILGenerator().Emit(OpCodes.Ret);
            return below.CreateType();
        }
    }

    private const BindingFlags Any = BindingFlags.Static | BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;

    private static IEnumerable<object?[]> InputsFor(MethodInfo method)
        => method.GetParameters() is [var only] ? ((int[])[0, 1, 2, 3, 4, 7]).Select(n => (object?[])[Convert.ChangeType(n, only.ParameterType, null)]) : [[]];
}
