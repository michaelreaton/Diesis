// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// What is written into arrays, and what is in them when nobody wrote: each operation with each kind of element. An array of a class can really be one of a derived class, into which not every object of the
/// class can be written, and .NET fills an array of objects with null. A model either says the same or is refused.
/// </summary>
public class ElementTests
{
    /// <summary>The methods of <c>RecordCalls</c> that run a method of the object, which a derived record can have of its own.</summary>
    private static readonly string[] AnsweredByAMethod =
    [
        "IsNothing", "IsSomething", "ThereIsNothing", "ThereIsSomething", "AreEqual", "AreNotEqual", "AreEqualOrNull", "EqualsAnother", "Changed", "Copied", "ReadsWhatOthersCanWrite", "CallsWhatOthersCanWrite",
        "ByTheComparer",
    ];

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_operation_on_each_kind_of_element_is_as_in_NET(bool optimized)
    {
        var needless = new List<string>();
        (List<string> wrong, int modeled) = Compare(optimized, "ElementsOf`1", "KindsOfElement", (name, kind, construct) =>
        {
            // Neither refusal is wider than what .NET does with these elements.
            if (construct == "a write into an array that may be one of a derived class" && kind.Derived is null) needless.Add(name);
            if (construct == "an array of objects that is cleared" && !HoldsAnObject(kind.Type)) needless.Add(name);
        });
        Assert.True(wrong.Count == 0, Shown(wrong));
        Assert.Equal("", string.Join("\n", needless));
        Assert.True(modeled >= 900, $"only {modeled} have a model");

        // The class itself, or a field of a struct that has one and does not say that it may be null.
        static bool HoldsAnObject(Type type) => !type.IsValueType || type.Name == "WithObject";
    }

    /// <summary>
    /// .NET fills with zeros what nobody has written, and where an object belongs, that is null: behind a null of <c>T?</c>, in a new array, in what a search gives that found nothing. A model has no null for a
    /// field that C# does not mark, so it is refused where a program could see one.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_way_to_a_value_of_zeros_is_as_in_NET(bool optimized)
    {
        const string mayBeNull = "the value of a struct that may be null";
        var needless = new List<string>();
        var asked = new HashSet<string>();
        (List<string> wrong, int modeled) = Compare(optimized, "ZerosOf`1", "KindsOfStruct", (name, kind, construct) =>
        {
            if (construct != mayBeNull) return;
            asked.Add(kind.Name);
            // Without an array or object in the struct, its zeros are a value like any other. And after the question whether there is one, nobody sees zeros.
            if (kind.Name is not ("StructWithAnObject" or "StructWithAnArray" or "StructInAStruct" or "StructWithABeginning" or "RecordStruct" or "Pair")) needless.Add(name);
            if (name.Split(' ')[0] is "ValueOrAnother" or "Chosen" or "Value" or "AfterAQuestion" or "AfterTheOtherQuestion" or "AfterTwoQuestions" or "ByAPattern" or "InALoop") needless.Add(name);
        });
        Assert.True(wrong.Count == 0, Shown(wrong));
        Assert.Equal("", string.Join("\n", needless));
        Assert.Equal(6, asked.Count);
        Assert.True(modeled >= 400, $"only {modeled} have a model");
    }

    private static string Shown(List<string> wrong) => $"{wrong.Count} wrong: {string.Join("\n", wrong.DistinctBy(static w => w[..w.IndexOf(" on (", StringComparison.Ordinal)]).Take(40))}";

    /// <summary>Runs each public method of a generic class of the samples for each kind of a type, beside its model.</summary>
    /// <param name="optimized">Which build of the samples.</param>
    /// <param name="operations">The generic class.</param>
    /// <param name="kinds">The class with a field of each type.</param>
    /// <param name="refused">Is told of each method without a model: its name, the kind, and what has no model.</param>
    /// <returns>What a model says that .NET does not do, and how many methods have a model.</returns>
    private static (List<string> Wrong, int Modeled) Compare(bool optimized, string operations, string kinds, Action<string, Kind, string> refused)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("elements");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(5);
        var wrong = new List<string>();
        int modeled = 0;
        foreach (Kind kind in KindsOf(samples, loaded, kinds))
            foreach (CilMethod declared in CilMethod.OfType(samples, TypeNamed(samples, operations)).Where(static m => (m.Assembly.Metadata.GetMethodDefinition(m.Handle).Attributes & MethodAttributes.Public) == MethodAttributes.Public))
            {
                var method = new CilMethod(samples, declared.Handle, new CilContext([kind.Code], []));
                string name = $"{declared.Name} of {kind.Name}";
                var models = new CodeModels();
                try
                {
                    models.AddWithCondition(method);
                }
                catch (NotModeledException problem)
                {
                    refused(name, kind, problem.Construct);
                    continue;
                }
                MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
                MethodInfo compiled = loaded.GetType("Diesis.Samples." + operations, throwOnError: true)!.MakeGenericType(kind.Type).GetMethod(declared.Name, BindingFlags.Static | BindingFlags.Public)!;
                var runner = new ModelRunner(models);
                modeled++;
                foreach (object?[] input in CompiledCodeSupport.Inputs([.. CompiledCodeSupport.LeavesOf(model, compiled).Select(kind.LeafFor)], random, 60))
                    foreach (int derived in kind.Derived is null ? (int[])[0] : [0, 1, 2, 3])
                    {
                        int arrays = 0;
                        object? Instead(object? given) => given is not null && given.GetType() == kind.Type.MakeArrayType() && (derived >> arrays++ & 1) == 1 ? kind.Derived!((Array)given) : given;
                        string call = $"{name} on ({string.Join(", ", input)}){(derived == 0 ? "" : $", derived {derived}")}";
                        try
                        {
                            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [.. input.Select(kind.Fitting)], place => wrong.Add($"{call} changes {place}"), instead: Instead);
                            if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
                        }
                        // The method left a null where the model has none.
                        catch (ArgumentNullException)
                        {
                            wrong.Add($"{call}: null, of which the model does not speak");
                        }
                    }
            }
        return (wrong, modeled);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_is_asked_of_a_record_is_as_in_NET_also_for_a_derived_one(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("records");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        CilType number = samples.Types.GetPrimitiveType(PrimitiveTypeCode.Int32);
        Type open = loaded.GetType("Diesis.Samples.OpenDot", throwOnError: true)!, equalToAll = loaded.GetType("Diesis.Samples.EqualToAll", throwOnError: true)!;
        var random = new Random(5);
        var wrong = new List<string>();
        var refused = new List<string>();
        var exact = new List<string>();
        foreach (CilMethod declared in CilMethod.OfType(samples, TypeNamed(samples, "RecordCalls`1")))
        {
            var method = new CilMethod(samples, declared.Handle, new CilContext([number], []));
            var models = new CodeModels();
            try
            {
                models.AddWithCondition(method);
            }
            catch (NotModeledException problem)
            {
                refused.Add($"{declared.Name}: {problem.Construct}");
                continue;
            }
            MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
            var runner = new ModelRunner(models);
            if (model.ExactClasses.Count > 0) exact.Add(declared.Name);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 200))
                // Where the model has the condition that the objects are of exactly this class, it says nothing about others.
                for (int derived = 0; derived < (model.ExactClasses.Count > 0 ? 1 : 4); derived++)
                {
                    int objects = 0;
                    object? Instead(object? given) => given is not null && given.GetType() == open && (derived >> objects++ & 1) == 1
                        ? Activator.CreateInstance(equalToAll, open.GetProperty("X")!.GetValue(given), open.GetProperty("Y")!.GetValue(given)) : given;
                    string call = $"{declared.Name} on ({string.Join(", ", input)}), derived {derived}";
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"), instead: Instead);
                    if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
                }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong.DistinctBy(static w => w[..w.IndexOf(" on (", StringComparison.Ordinal)]))}\nrefused: {string.Join("\n", refused)}");
        // An object of the derived record would run a method of its own. So the model says that there is none, or there is no model. The questions that no method answers have a model without a condition,
        // and so have all of the sealed record.
        Assert.Equal(AnsweredByAMethod.Order(StringComparer.Ordinal), exact.Order(StringComparer.Ordinal));
        // The Equals for objects hands null to the one for the record's own type when it has null or an object of another type, and the model of that one does not take null. The model of an Equals that leaves the question for
        // null to one that a person wrote takes it, so EqualsNullBelow is not among them.
        string[] expected = [.. ((string[])["EqualsNull", "EqualsAnyNull", "EqualsAny"]).Select(static name => $"{name}: an argument that is null"),
            "AreEqualOrNullBelowPlain: a comparison of objects", "EqualsOfTwo: the type object", "AreOne: a comparison of objects",
            // The class is known here, but neither the hash code nor the text of a record has a model.
            "Hash: the method System.Collections.Generic.EqualityComparer<System.Type>.get_Default()", "Text: the method System.String.GetRawStringData()", "InAText: the text of a value of the type Diesis.Samples.OpenDot"];
        Assert.True(expected.Order(StringComparer.Ordinal).SequenceEqual(refused.Order(StringComparer.Ordinal)), $"not refused: {string.Join("; ", expected.Except(refused))}\nrefused: {string.Join("; ", refused.Except(expected))}");
    }

    private static TypeDefinitionHandle TypeNamed(CodeAssembly samples, string name) => samples.Metadata.TypeDefinitions.Single(t => samples.Metadata.GetString(samples.Metadata.GetTypeDefinition(t).Name) == name);

    /// <summary>The fields of a class of the samples, with a type from which another one is derived where there is one.</summary>
    private static IEnumerable<Kind> KindsOf(CodeAssembly samples, Assembly loaded, string name)
    {
        const BindingFlags any = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
        Type kinds = loaded.GetType("Diesis.Samples." + name, throwOnError: true)!;
        foreach (FieldDefinitionHandle handle in samples.Metadata.GetTypeDefinition(TypeNamed(samples, name)).GetFields())
        {
            FieldDefinition field = samples.Metadata.GetFieldDefinition(handle);
            string called = samples.Metadata.GetString(field.Name);
            Type type = kinds.GetField(called, any)!.FieldType;
            MethodInfo? derived = kinds.GetMethod("Derived", any, [type]);
            yield return new Kind(called, field.DecodeSignature(samples.Types, CilContext.None), type, derived is null ? null : given =>
            {
                Array made = Array.CreateInstance(derived.ReturnType, given.Length);
                for (int i = 0; i < given.Length; i++) made.SetValue(derived.Invoke(null, [given.GetValue(i)]), i);
                return made;
            }, loaded.GetType("Diesis.Samples.KindsOfElement+Valued")!);
        }
    }

    /// <summary>A type of elements.</summary>
    /// <param name="Name">The field that has it.</param>
    /// <param name="Code">The type as the compiled code names it.</param>
    /// <param name="Type">The type as .NET has it.</param>
    /// <param name="Derived">Gives an array of a derived type for one of this type, if there is a derived one.</param>
    /// <param name="Behind">A class for the elements of an array of the interface.</param>
    private sealed record Kind(string Name, CilType Code, Type Type, Func<Array, Array>? Derived, Type Behind)
    {
        /// <summary>An interface has no objects of its own.</summary>
        public Type LeafFor(Type leaf) => Type.IsInterface && leaf == Type.MakeArrayType() ? Behind.MakeArrayType() : leaf;

        public object? Fitting(object? leaf)
        {
            if (!Type.IsInterface || leaf is not Array { Rank: 1 } some || some.GetType() != Behind.MakeArrayType()) return leaf;
            Array fitting = Array.CreateInstance(Type, some.Length);
            Array.Copy(some, fitting, some.Length);
            return fitting;
        }
    }
}
