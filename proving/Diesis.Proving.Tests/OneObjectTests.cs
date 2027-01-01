// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// One object under two names that a method gets from one parameter, or that it gives to another method itself. Nothing in a model can tell them apart, so either a condition says that they are two, or
/// there is no model.
/// </summary>
public sealed class OneObjectTests
{
    private const string Samples = "Diesis.Samples.", OnePlace = "two references that may be to one place";

    /// <summary>
    /// Each kind of class that can have itself in a field, with each way to write to it. A model without a condition has to be right for an object that has itself there. That is seen without the model:
    /// it gets the same for two objects with equal fields, so .NET must not give something else for them.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_object_in_a_field_of_its_own_needs_a_condition_wherever_it_makes_a_difference(bool optimized)
    {
        using var code = new Loaded(optimized);
        var wrong = new List<string>();
        var asked = new HashSet<string>();
        int differ = 0, conditions = 0, without = 0;
        foreach (CilMethod method in code.Methods("Own").Where(static m => m.Signature.ParameterTypes.Length == 1 && m.Name.StartsWith("Made", StringComparison.Ordinal) is false))
        {
            asked.Add(method.TypeName);
            MethodBase compiled = CompiledCodeSupport.Loaded(code.Assembly, method);
            Type type = compiled.GetParameters()[0].ParameterType;
            object? two = Answer(compiled, Made(type, false)), one = Answer(compiled, Made(type, true));
            bool matters = !Equals(one, two);
            if (matters) differ++;
            MethodModel model;
            try
            {
                model = CodeModels.ModelOf(method);
            }
            catch (NotModeledException)
            {
                continue;
            }
            if (model.Apart.Count > 0) conditions++;
            else if (matters) wrong.Add($"{method.Display} gives {one} for an object that has itself in it, and {two} for two objects, and the model has no condition");
            else without++;
        }
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assert.True(asked.Count > 13 && differ > 100 && conditions > 70 && without > 5, $"{asked.Count} classes, {differ} methods that differ, {conditions} conditions, {without} without one");
    }

    /// <summary>The model for calls with different places is still right for them.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Under_the_condition_the_model_gives_what_the_method_gives(bool optimized)
    {
        using var code = new Loaded(optimized);
        (int modeled, List<string> wrong) = code.Compare("Own", conditions: true);
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assert.True(modeled > 80, $"only {modeled} models");
    }

    [Theory]
    [InlineData("OwnBaseField.WriteItAndReadTheOther", "d and d.Other")]
    [InlineData("OwnBaseField.PutBack", "d and d.Other")]
    [InlineData("OwnBaseField.InACall", "d and d.Other")]
    [InlineData("OwnBaseField.InACallWithBoth", "d and d.Other")]
    [InlineData("OwnPerhapsNull.WriteByAMethod", "d and d.Other")]
    [InlineData("OwnThreeLevels.WriteTheOtherAndReadIt", "d and d.Other")]
    [InlineData("OwnGenericItself.InARound", "d and d.Other")]
    [InlineData("OwnTwoSteps.WriteItAndReadTheOther", "d and d.Over.Back")]
    [InlineData("OwnOneFieldFurther.PutBack", "d.H and d.H.Other")]
    [InlineData("OwnFields.OfARow", "d.Row and d.Other.Row")]
    [InlineData("OwnFields.OfAnotherRow", "d and d.Other")]
    [InlineData("BehindInterfaces.OfAList", "a and b")]
    [InlineData("OwnBaseField.OnlyRead", "")]
    [InlineData("OwnFieldsApart.OfAnotherClass", "")]
    [InlineData("OwnFieldsApart.OfAGenericClass", "")]
    [InlineData("OwnFieldsApart.MadeHere", "")]
    [InlineData("OwnFieldsApart.MadeHereForACall", "")]
    [InlineData("OwnFieldsApart.MadeHereForBoth", "")]
    [InlineData("BehindInterfaces.OfAnotherClass", "")]
    [InlineData("NotShared.WithANewOne", "")]
    [InlineData("NotShared.WithANewOneTurned", "")]
    [InlineData("NotShared.WithAGivenOne", "")]
    [InlineData("NotShared.TheOneThatWasPutIn", "")]
    [InlineData("NotShared.InANewObject", "")]
    [InlineData("NotShared.OfAGivenList", "")]
    [InlineData("NotShared.OfACopy", "")]
    public void The_condition_says_which_two_and_only_where_they_can_be_one(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            using var code = new Loaded(optimized);
            Assert.Equal(expected, string.Join("; ", CodeModels.ModelOf(Assert.Single(code.Methods(method))).DifferentPlaces().Select(static p => $"{p.First} and {p.Second}")));
        }
    }

    /// <summary>Each container, each way in which it and something else have one object, and each way to write to that in a call which puts back what was there.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_a_called_method_writes_for_a_while_is_seen_in_a_container_or_there_is_no_model(bool optimized)
    {
        using var code = new Loaded(optimized);
        foreach (string kind in (string[])["Shared", "Given", "Twice", "Taken"])
        {
            (int _, List<string> wrong) = code.Compare(kind, conditions: false);
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }
        (int known, List<string> also) = code.Compare("NotShared", conditions: false);
        Assert.True(also.Count == 0, string.Join("\n", also));
        Assert.Equal(7, known);
        Assert.True(code.Methods("Shared").Concat(code.Methods("Given")).Concat(code.Methods("Twice")).Count() > 190);
    }

    [Theory]
    [InlineData("SharedAList.TheOneAndTheOther")]
    [InlineData("SharedAList.TheOtherAndTheOne")]
    [InlineData("SharedAList.ANumberInTheOne")]
    [InlineData("SharedAList.OverACall")]
    [InlineData("SharedAListOfLists.TheOneAndTheOther")]
    [InlineData("SharedAnObject.TheOneAndTheOther")]
    [InlineData("SharedACopy.TheOneAndTheOther")]
    [InlineData("SharedAnArrayOfIt.TheOneAndTheOther")]
    [InlineData("GivenAndInACopy.TheOneAndTheOther")]
    [InlineData("GivenAloneInACopy.TheOneAndTheOther")]
    [InlineData("GivenAloneInAnObjectThatGetsIt.TheOneAndTheOther")]
    [InlineData("TwiceACopy.TheOneAndTheOther")]
    [InlineData("GivenHolders.TheOneAndTheOther")]
    [InlineData("GivenArray.TheOneAndTheOther")]
    [InlineData("TakenFromAField.TheOneAndTheOther")]
    public void Two_names_of_one_object_in_a_container_are_refused_by_name(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            using var code = new Loaded(optimized);
            Assert.Equal(OnePlace, Assert.Throws<NotModeledException>(() => CodeModels.ModelOf(Assert.Single(code.Methods(method)))).Construct);
        }
    }

    [Theory]
    [InlineData("Written")]
    [InlineData("WrittenOfAnArray")]
    [InlineData("WrittenInside")]
    [InlineData("WrittenWithin")]
    [InlineData("WrittenBeside")]
    public void An_object_out_of_a_copied_list_is_not_a_new_one(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            using var code = new Loaded(optimized);
            Assert.Equal("a result that the caller may have already", Assert.Throws<NotModeledException>(() => CodeModels.ModelOf(Assert.Single(code.Methods("TakenOutOfACopy." + method)))).Construct);
        }
    }

    private static object? Answer(MethodBase method, object given)
    {
        try
        {
            return method.Invoke(null, [given]);
        }
        catch (TargetInvocationException problem)
        {
            return problem.InnerException!.GetType();
        }
    }

    /// <summary>An object with a 1 in each field for a number. Every field, also of what is in it, that can have the object itself has it if that is asked for.</summary>
    private static object Made(Type type, bool hasItself)
    {
        object made = Activator.CreateInstance(type)!;
        Fill(made, [], 0);
        return made;

        void Fill(object at, object[] above, int depth)
        {
            for (Type? of = at.GetType(); of is not null && of != typeof(object); of = of.BaseType)
            {
                foreach (FieldInfo field in of.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
                {
                    if (field.FieldType == typeof(int))
                    {
                        field.SetValue(at, 1);
                        continue;
                    }
                    object there = field.GetValue(at)!;
                    object[] all = at.GetType().IsValueType ? above : [.. above, at];
                    if (there is IList list and not int[])
                    {
                        if (hasItself && all.FirstOrDefault(o => Element(field.FieldType).IsInstanceOfType(o)) is { } own) list[0] = own;
                        else Fill(list[0]!, all, depth + 1);
                    }
                    else if (hasItself && all.FirstOrDefault(field.FieldType.IsInstanceOfType) is { } itself) field.SetValue(at, itself);
                    else if (there is not int[])
                    {
                        Fill(there, all, depth + 1);
                        if (field.FieldType.IsValueType) field.SetValue(at, there);
                    }
                }
            }
        }

        static Type Element(Type list) => list.IsArray ? list.GetElementType()! : list.GetGenericArguments()[0];
    }

    /// <summary>The samples, to be read and to be run.</summary>
    private sealed class Loaded : IDisposable
    {
        private readonly System.Runtime.Loader.AssemblyLoadContext _context = LoadedCopies.New("one-object");
        private readonly CodeLibrary _library;
        private readonly CodeAssembly _samples;

        public Loaded(bool optimized)
        {
            string path = CompiledCodeSupport.Samples(optimized);
            Assembly = _context.LoadFromAssemblyPath(path);
            _library = CodeLibrary.Beside(path);
            _samples = _library.Open(path);
        }

        public Assembly Assembly { get; }

        /// <summary>The methods of the classes whose names begin so, or one method.</summary>
        public CilMethod[] Methods(string name)
            => name.Contains('.', StringComparison.Ordinal) ? [.. CodeModels.Find(_samples, Samples + name)]
                : [.. _samples.Metadata.TypeDefinitions.Where(t => _samples.NameOf(t).StartsWith(Samples + name, StringComparison.Ordinal)).SelectMany(t => CilMethod.OfType(_samples, t))
                    .Where(static m => m.IsStatic && m.Signature.ReturnType.Is(PrimitiveTypeCode.Int32) && !m.Signature.ParameterTypes.Any(static p => p.IsPlace))];

        /// <summary>Runs each method that has a model beside it.</summary>
        public (int Modeled, List<string> Wrong) Compare(string name, bool conditions)
        {
            var wrong = new List<string>();
            var random = new Random(6);
            int modeled = 0;
            foreach (CilMethod method in Methods(name))
            {
                var models = new CodeModels();
                MethodModel model;
                try
                {
                    if (conditions) models.AddWithCondition(method);
                    else models.Add(method);
                    model = CodeModels.ModelOf(method);
                }
                catch (NotModeledException)
                {
                    continue;
                }
                modeled++;
                MethodBase compiled = CompiledCodeSupport.Loaded(Assembly, method);
                var runner = new ModelRunner(models);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 40))
                {
                    string call = $"{method.Display} on ({string.Join(", ", input)})";
                    int before = wrong.Count;
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                    if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
                    if (wrong.Count > before) break;
                }
            }
            return (modeled, wrong);
        }

        public void Dispose() => _library.Dispose();
    }
}
