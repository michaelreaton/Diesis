// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Resources;
using System.Runtime.CompilerServices;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>.NET loads no array with so many dimensions.</summary>
internal static class BesideALargeArray
{
    public static int Next(int x) => x + 1;
    public static bool IsThere(int[,,,,,,,,,,,,,,,,,,,,,,,,,,,,,,,,]? array) => array is not null;
}

/// <summary>A constructor is asked for by <c>new</c>, and C# has a way to call a method so, too.</summary>
internal sealed class Made(int length)
{
    public readonly int Length = length;
    public static int @new(int x) => x + 1;
}

/// <summary>
/// C# compiles types that .NET does not load. A method that names one fails before its first instruction, and nothing in its code says so. The types are written here instruction by instruction, because
/// with one of them in this file nobody could list the types of the tests.
/// </summary>
public class LoadedTypesTests
{
    private const string NotLoaded = "a type that .NET may not load", OwnLayout = "a type with a layout of its own";

    [Theory]
    [InlineData("two numbers in one place", true)]
    [InlineData("a struct with two such numbers", true)]
    [InlineData("two objects in one place", true)]
    [InlineData("a pointer and a number", true)]
    [InlineData("an object beside a number", true)]
    [InlineData("nothing", true)]
    [InlineData("two structs that only have a size", true)]
    [InlineData("a number that others can change at any time", true)]
    [InlineData("an object beside three numbers in one place", true)]
    [InlineData("two structs of one form with an object", true)]
    [InlineData("a struct with an object behind a number", true)]
    [InlineData("two structs with an object and something else behind it", false)]
    [InlineData("two structs of one form at two places", false)]
    [InlineData("two structs with an object, and an enum or a number of its size", false)]
    [InlineData("two structs with an object, and an enum or another object", false)]
    [InlineData("a struct with an object over a number", false)]
    [InlineData("a struct with an object at an odd place", false)]
    [InlineData("an object over a number", false)]
    [InlineData("an object over a part of a number", false)]
    [InlineData("an object over a struct without fields", false)]
    [InlineData("an object at an odd place", false)]
    [InlineData("a struct with a thousand million numbers in it", false)]
    [InlineData("a number that is far away", false)]
    [InlineData("a type parameter", false)]
    public void A_type_with_offsets_has_models_where_NET_loads_it(string content, bool isLoaded)
        => KeptDelegateTests.Check(isLoaded ? null : OwnLayout, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), inner = Struct(module, "Inner", TypeAttributes.ExplicitLayout), holder = Struct(module, "Holder", TypeAttributes.ExplicitLayout);
            TypeBuilder room = module.DefineType("Written.Room", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout, typeof(ValueType), PackingSize.Unspecified, 48);
            Field(inner, "A", typeof(int), 0);
            Field(inner, "B", typeof(uint), 0);
            Type own = holder;
            List<TypeBuilder> types = [inner, room];
            switch (content)
            {
                case "a number that others can change at any time":
                    holder.DefineField("A", typeof(int), [typeof(IsVolatile)], null, FieldAttributes.Public).SetOffset(0);
                    break;
                case "an object beside three numbers in one place":
                    types.Add(Struct(module, "Three", TypeAttributes.ExplicitLayout));
                    foreach (string name in FourNames[..3]) Field(types[^1], name, typeof(int), 0);
                    Field(holder, "A", types[^1], 0);
                    Field(holder, "B", typeof(string), 8);
                    break;
                case "an object over a struct without fields":
                    types.Add(Struct(module, "Empty", TypeAttributes.ExplicitLayout));
                    Field(holder, "A", types[^1], 0);
                    Field(holder, "B", typeof(string), 0);
                    break;
                case "a struct with a thousand million numbers in it":
                    types.Add(Four(module, "Four`1"));
                    Type many = typeof(byte);
                    for (int i = 0; i < 15; i++) many = types[^1].MakeGenericType(many);
                    Field(holder, "A", many, 0);
                    break;
                case "two structs of one form with an object":
                    types.Add(Part(module));
                    Field(holder, "A", types[^1].MakeGenericType(typeof(byte)), 0);
                    Field(holder, "B", types[^1].MakeGenericType(typeof(decimal)), 0);
                    Field(holder, "C", types[^1].MakeGenericType(typeof(string)), 0);
                    break;
                case "a struct with an object behind a number":
                    types.Add(Part(module));
                    Field(holder, "A", typeof(long), 0);
                    Field(holder, "B", types[^1].MakeGenericType(typeof(byte)), 8);
                    break;
                case "two structs with an object and something else behind it":
                    types.Add(Part(module));
                    types.Add(Struct(module, "Objects", TypeAttributes.SequentialLayout));
                    foreach (string name in FourNames) types[^1].DefineField(name, typeof(object), FieldAttributes.Public);
                    Field(holder, "A", types[^2].MakeGenericType(typeof(byte)), 0);
                    Field(holder, "B", types[^1], 0);
                    break;
                case "two structs of one form at two places":
                    types.Add(Part(module));
                    Field(holder, "A", types[^1].MakeGenericType(typeof(byte)), 0);
                    Field(holder, "B", types[^1].MakeGenericType(typeof(int)), 8);
                    break;
                case "two structs with an object, and an enum or a number of its size":
                case "two structs with an object, and an enum or another object":
                    TypeBuilder names = module.DefineType("Written.Many", TypeAttributes.Public | TypeAttributes.Sealed, typeof(Enum));
                    names.DefineField("value__", typeof(long), FieldAttributes.Public | FieldAttributes.SpecialName | FieldAttributes.RTSpecialName);
                    types.Add(names);
                    foreach (string name in FourNames[..2])
                    {
                        types.Add(Struct(module, "One" + name, TypeAttributes.SequentialLayout));
                        types[^1].DefineField("Value", name == FourNames[0] ? typeof(long) : typeof(object), FieldAttributes.Public);
                    }
                    TypeBuilder number = types[^2], thing = types[^1];
                    foreach (Type last in new Type[] { names, content.EndsWith("size", StringComparison.Ordinal) ? number : typeof(object) })
                    {
                        types.Add(Struct(module, "With" + last.Name, TypeAttributes.SequentialLayout));
                        types[^1].DefineField("A", typeof(object), FieldAttributes.Public);
                        types[^1].DefineField("B", thing, FieldAttributes.Public);
                        types[^1].DefineField("C", last, FieldAttributes.Public);
                        Field(holder, "Of" + last.Name, types[^1], 0);
                    }
                    break;
                case "a struct with an object over a number":
                    types.Add(Part(module));
                    Field(holder, "A", types[^1].MakeGenericType(typeof(byte)), 0);
                    Field(holder, "B", typeof(long), 0);
                    break;
                case "a struct with an object at an odd place":
                    types.Add(Part(module));
                    Field(holder, "A", types[^1].MakeGenericType(typeof(byte)), 4);
                    break;
                case "two numbers in one place":
                    Field(holder, "A", typeof(long), 0);
                    Field(holder, "B", typeof(double), 0);
                    break;
                case "a struct with two such numbers":
                    Field(holder, "A", inner, 0);
                    Field(holder, "B", typeof(string), 8);
                    break;
                case "two objects in one place":
                    Field(holder, "A", typeof(object), 0);
                    Field(holder, "B", typeof(string), 0);
                    break;
                case "a pointer and a number":
                    Field(holder, "A", typeof(int*), 0);
                    Field(holder, "B", typeof(long), 0);
                    break;
                case "an object beside a number":
                    Field(holder, "A", typeof(int), 8);
                    Field(holder, "B", typeof(string), 0);
                    break;
                case "two structs that only have a size":
                    Field(holder, "A", room, 0);
                    Field(holder, "B", room, 48);
                    break;
                case "an object over a number":
                    Field(holder, "A", typeof(int), 0);
                    Field(holder, "B", typeof(string), 0);
                    break;
                case "an object over a part of a number":
                    Field(holder, "A", typeof(long), 4);
                    Field(holder, "B", typeof(string), 8);
                    break;
                case "an object at an odd place":
                    Field(holder, "A", typeof(string), 1);
                    break;
                case "a number that is far away":
                    Field(holder, "A", typeof(int), 0x70000000);
                    break;
                case "a type parameter":
                    own = holder.MakeGenericType(holder.DefineGenericParameters("T"));
                    Field(holder, "A", typeof(int), 0);
                    own = holder.MakeGenericType(typeof(int));
                    break;
            }
            MethodBuilder next = Next(holder);
            CallNext(user, own == holder ? next : TypeBuilder.GetMethod(own, next));
            return [.. types, holder, user];
        }, isLoaded);

    /// <summary>
    /// The runtime knows a struct that has its field twice by the name of an attribute and the namespace beside it. It does not ask whether the attribute stands in another type or has type arguments. Then the objects behind such
    /// a struct are at other places.
    /// </summary>
    [Theory]
    [InlineData(false, false)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(true, true)]
    public void A_struct_that_has_its_number_twice_is_told_from_one_that_has_it_once(bool isInside, bool isGeneric)
        => KeptDelegateTests.Check(OwnLayout, "", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), holder = Struct(module, "Holder", TypeAttributes.ExplicitLayout), thing = Struct(module, "Thing", TypeAttributes.SequentialLayout);
            thing.DefineField("Value", typeof(object), FieldAttributes.Public);
            List<TypeBuilder> types = [thing, .. AttributeOf(module, typeof(InlineArrayAttribute).FullName!, isInside, isGeneric, [typeof(int)], out ConstructorInfo mark)];
            foreach (string name in FourNames[..2])
            {
                TypeBuilder number = Struct(module, "Number" + name, TypeAttributes.SequentialLayout), whole = Struct(module, "Whole" + name, TypeAttributes.SequentialLayout);
                number.DefineField("Value", typeof(long), FieldAttributes.Public);
                if (name == FourNames[1]) number.SetCustomAttribute(mark, [1, 0, 2, 0, 0, 0, 0, 0]);
                whole.DefineField("Number", number, FieldAttributes.Public);
                whole.DefineField("Thing", thing, FieldAttributes.Public);
                Field(holder, name, whole, 0);
                types.AddRange([number, whole]);
            }
            CallNext(user, Next(holder));
            return [.. types, holder, user];
        }, isLoaded: false);

    /// <summary>The same for a struct that only stands in variables. What only looks like the name to C# is none for the runtime, and here we go by what the runtime says.</summary>
    [Theory]
    [InlineData("System.Runtime.CompilerServices.IsByRefLikeAttribute", false, false, true)]
    [InlineData("System.Runtime.CompilerServices.IsByRefLikeAttribute", true, false, true)]
    [InlineData("System.Runtime.CompilerServices.IsByRefLikeAttribute", false, true, true)]
    [InlineData("System.Runtime.CompilerServices.IsByRefLikeAttribute", true, true, true)]
    [InlineData("System.Runtime.CompilerServices.IsByRefLikeAttribute`1", false, true, false)]
    [InlineData("IsByRefLikeAttribute", true, false, false)]
    [InlineData("IsByRefLikeAttribute", false, false, false)]
    public void A_struct_only_stands_in_variables_when_the_runtime_says_so(string attribute, bool isInside, bool isGeneric, bool isSo)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = Struct(module, "Marked", TypeAttributes.SequentialLayout);
                type.DefineField("Value", typeof(long), FieldAttributes.Public);
                TypeBuilder[] types = AttributeOf(module, attribute, isInside, isGeneric, [], out ConstructorInfo mark);
                type.SetCustomAttribute(mark, [1, 0, 0, 0]);
                foreach (TypeBuilder one in types.Append(type)) one.CreateType();
            });
            using CodeLibrary library = TwinTypesTests.Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            Assert.True(read.TryFindType("Written.Marked", out TypeDefinitionHandle marked));
            Assert.Equal(isSo, CodeTypes.IsRefStruct(read, marked));
            TwinTypesTests.InDotnet(folder, "Written", assembly => Assert.Equal(isSo, assembly.GetType("Written.Marked")!.IsByRefLike));
        });

    /// <summary>
    /// .NET loads a type with what it is derived from, with the structs in its fields and with its type arguments, and not with the classes in its fields. It asks for those when it compiles a method that uses the field, and
    /// the same field can be used elsewhere. So a type that only names one has no models either.
    /// </summary>
    [Theory]
    [InlineData("a static method", OwnLayout, false)]
    [InlineData("a static field", OwnLayout, false)]
    [InlineData("typeof", OwnLayout, false)]
    [InlineData("a variable", OwnLayout, null)]
    [InlineData("a class derived from it", OwnLayout, false)]
    [InlineData("a class with a struct of the kind", OwnLayout, false)]
    [InlineData("a class with a struct of the kind for all", OwnLayout, false)]
    [InlineData("a type argument", OwnLayout, false)]
    [InlineData("a class with an object of it", OwnLayout, true)]
    [InlineData("a static constructor", OwnLayout, false)]
    [InlineData("an interface that is derived from a class", NotLoaded, false)]
    public void A_type_that_NET_does_not_load_has_no_models_wherever_it_is_named(string where, string? construct, bool? isLoaded)
        => KeptDelegateTests.Check(construct, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), bad = module.DefineType("Written.Bad", TypeAttributes.Public | TypeAttributes.ExplicitLayout, typeof(object)), badStruct = Struct(module, "BadStruct", TypeAttributes.ExplicitLayout);
            foreach (TypeBuilder one in new[] { bad, badStruct })
            {
                Field(one, "A", typeof(int), 0);
                Field(one, "B", typeof(string), 0);
            }
            FieldBuilder number = bad.DefineField("Number", typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
            TypeBuilder other = where switch
            {
                "a class derived from it" => module.DefineType("Written.Other", TypeAttributes.Public, bad),
                "an interface that is derived from a class" => module.DefineType("Written.Other", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, typeof(object)),
                _ => module.DefineType("Written.Other", TypeAttributes.Public, typeof(object)),
            };
            if (where == "a class with a struct of the kind") other.DefineField("One", badStruct, FieldAttributes.Public);
            if (where == "a class with a struct of the kind for all") other.DefineField("One", badStruct, FieldAttributes.Public | FieldAttributes.Static);
            if (where == "a class with an object of it") other.DefineField("One", bad, FieldAttributes.Public);
            FieldBuilder given = other.DefineField("Given", typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
            MethodBuilder nextOfBad = Next(bad), next = Next(other);
            if (where == "a static constructor")
            {
                ILGenerator start = other.DefineTypeInitializer().GetILGenerator();
                start.Emit(OpCodes.Ldc_I4_1);
                start.Emit(OpCodes.Call, nextOfBad);
                start.Emit(OpCodes.Stsfld, given);
                start.Emit(OpCodes.Ret);
            }
            if (where is not ("a static method" or "a static field" or "typeof" or "a variable" or "a type argument" or "a static constructor"))
            {
                CallNext(user, next);
                return [bad, badStruct, other, user];
            }
            MethodBuilder any = user.DefineMethod("Any", MethodAttributes.Public | MethodAttributes.Static);
            any.DefineGenericParameters("T");
            any.SetReturnType(typeof(int));
            ILGenerator code = any.GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Ret);
            code = KeptDelegateTests.Method(user, "Use", out _);
            if (where == "a variable") code.DeclareLocal(bad);
            code.Emit(OpCodes.Ldarg_0);
            switch (where)
            {
                case "a static method":
                    code.Emit(OpCodes.Call, nextOfBad);
                    break;
                case "a static field":
                    code.Emit(OpCodes.Ldsfld, number);
                    code.Emit(OpCodes.Add);
                    break;
                case "a static constructor":
                    code.Emit(OpCodes.Ldsfld, given);
                    code.Emit(OpCodes.Add);
                    break;
                case "a type argument":
                    code.Emit(OpCodes.Call, any.MakeGenericMethod(bad));
                    code.Emit(OpCodes.Add);
                    break;
                case "typeof":
                    foreach (int _ in new int[2])
                    {
                        code.Emit(OpCodes.Ldtoken, bad);
                        code.Emit(OpCodes.Call, typeof(Type).GetMethod("GetTypeFromHandle")!);
                    }
                    code.Emit(OpCodes.Call, typeof(Type).GetMethod("op_Equality")!);
                    code.Emit(OpCodes.Add);
                    break;
            }
            code.Emit(OpCodes.Ret);
            return [bad, badStruct, other, user];
        }, isLoaded);

    /// <summary>.NET also asks for these: for what a method catches when an exception comes by, for the type around another one, and for what stands in code that has no model of its own.</summary>
    [Theory]
    [InlineData("a type that is caught", OwnLayout)]
    [InlineData("a type that is caught after the right one", OwnLayout)]
    [InlineData("the type around it", OwnLayout)]
    [InlineData("a field that gets null", OwnLayout)]
    [InlineData("a type argument in a static constructor", "a type with a static constructor")]
    [InlineData("a variable of the constructor of an exception", OwnLayout)]
    [InlineData("a variable of a property of an exception", "an exception with a type of its own")]
    public void A_type_that_NET_does_not_load_is_found_where_no_instruction_of_the_method_names_it(string where, string construct)
        => KeptDelegateTests.Check(construct, "", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), bad = module.DefineType("Written.Bad", TypeAttributes.Public | TypeAttributes.ExplicitLayout, typeof(Exception));
            Field(bad, "A", typeof(int), 0);
            Field(bad, "B", typeof(string), 0);
            TypeBuilder other = where == "the type around it" ? bad.DefineNestedType("Other", TypeAttributes.NestedPublic, typeof(object)) : module.DefineType("Written.Other", TypeAttributes.Public, typeof(Exception));
            MethodBuilder next = Next(other);
            ILGenerator code;
            switch (where)
            {
                case "a type that is caught" or "a type that is caught after the right one":
                    code = KeptDelegateTests.Method(user, "Use", out _);
                    LocalBuilder result = code.DeclareLocal(typeof(int));
                    code.BeginExceptionBlock();
                    code.Emit(OpCodes.Ldc_I4_5);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_3);
                    code.Emit(OpCodes.Sub);
                    code.Emit(OpCodes.Div);
                    code.Emit(OpCodes.Stloc, result);
                    foreach (Type caught in where == "a type that is caught" ? new Type[] { bad } : [typeof(DivideByZeroException), bad])
                    {
                        code.BeginCatchBlock(caught);
                        code.Emit(OpCodes.Pop);
                        code.Emit(OpCodes.Ldc_I4_1);
                        code.Emit(OpCodes.Stloc, result);
                    }
                    code.EndExceptionBlock();
                    code.Emit(OpCodes.Ldloc, result);
                    code.Emit(OpCodes.Ret);
                    return [bad, other, user];
                case "a variable of the constructor of an exception":
                    ConstructorBuilder made = other.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
                    code = made.GetILGenerator();
                    code.DeclareLocal(bad);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Call, typeof(Exception).GetConstructor([])!);
                    code.Emit(OpCodes.Ret);
                    code = KeptDelegateTests.Method(user, "Use", out _);
                    code.Emit(OpCodes.Newobj, made);
                    code.Emit(OpCodes.Throw);
                    return [bad, other, user];
                case "a variable of a property of an exception":
                    FieldBuilder number = other.DefineField("_number", typeof(int), FieldAttributes.Private);
                    MethodBuilder set = other.DefineMethod("set_Number", MethodAttributes.Public | MethodAttributes.SpecialName, typeof(void), [typeof(int)]);
                    code = set.GetILGenerator();
                    code.DeclareLocal(bad);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Stfld, number);
                    code.Emit(OpCodes.Ret);
                    ConstructorBuilder withNumber = other.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
                    code = withNumber.GetILGenerator();
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Call, typeof(Exception).GetConstructor([])!);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Call, set);
                    code.Emit(OpCodes.Ret);
                    code = KeptDelegateTests.Method(user, "Use", out _);
                    code.Emit(OpCodes.Newobj, withNumber);
                    code.Emit(OpCodes.Throw);
                    return [bad, other, user];
                case "a field that gets null" or "a type argument in a static constructor":
                    FieldBuilder kept = other.DefineField("Kept", where == "a field that gets null" ? bad : typeof(object), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
                    code = other.DefineTypeInitializer().GetILGenerator();
                    if (where == "a field that gets null") code.Emit(OpCodes.Ldnull);
                    else code.Emit(OpCodes.Call, typeof(Array).GetMethod("Empty")!.MakeGenericMethod(bad));
                    code.Emit(OpCodes.Stsfld, kept);
                    code.Emit(OpCodes.Ret);
                    break;
            }
            CallNext(user, next);
            return [bad, other, user];
        }, false);

    /// <summary>No compiler writes these. But a class can be the last one in a newer version of its library.</summary>
    [Theory]
    [InlineData("a class derived from another one", true)]
    [InlineData("a class derived from the last one", false)]
    [InlineData("a span in a ref struct", true)]
    [InlineData("a span in a struct", false)]
    [InlineData("a span in a class", false)]
    [InlineData("a span with a mark in a class", false)]
    [InlineData("a place with a mark in a class", false)]
    [InlineData("a class of .NET that is named as a struct", false)]
    [InlineData("a distance of three between its fields", false)]
    [InlineData("a span for all", false)]
    [InlineData("a span for all in a ref struct", false)]
    [InlineData("a place in a ref struct", true)]
    [InlineData("a place in a class", false)]
    [InlineData("a reference with its type in a class", false)]
    [InlineData("a class derived from the array of .NET", false)]
    [InlineData("a class derived from the delegate of .NET", false)]
    [InlineData("a class derived from the enum of .NET", false)]
    [InlineData("a row of a field in a struct", true)]
    [InlineData("a row of two fields in a struct", false)]
    [InlineData("a row of no field in a struct", false)]
    public void A_type_that_only_a_tool_can_write_has_no_models(string which, bool isLoaded)
        => KeptDelegateTests.Check(isLoaded ? null : NotLoaded, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            TypeBuilder below = module.DefineType("Written.Below", TypeAttributes.Public | (which.EndsWith("the last one", StringComparison.Ordinal) ? TypeAttributes.Sealed : default), typeof(object));
            bool isStruct = which.EndsWith("struct", StringComparison.Ordinal);
            Type basis = which switch
            {
                "a class derived from the array of .NET" => typeof(Array),
                "a class derived from the delegate of .NET" => typeof(Delegate),
                "a class derived from the enum of .NET" => typeof(Enum),
                _ => which.Contains("derived", StringComparison.Ordinal) ? below : typeof(object),
            };
            TypeBuilder holder = isStruct ? Struct(module, "Holder", TypeAttributes.SequentialLayout)
                : which.StartsWith("a distance", StringComparison.Ordinal) ? module.DefineType("Written.Holder", TypeAttributes.Public | TypeAttributes.ExplicitLayout, basis, (PackingSize)3, 0)
                : module.DefineType("Written.Holder", TypeAttributes.Public, basis);
            if (which.EndsWith("ref struct", StringComparison.Ordinal)) holder.SetCustomAttribute(new CustomAttributeBuilder(typeof(IsByRefLikeAttribute).GetConstructor([])!, []));
            if (which.StartsWith("a row", StringComparison.Ordinal))
            {
                holder.SetCustomAttribute(Times(4));
                foreach (string name in which.Contains("two", StringComparison.Ordinal) ? ["One", "Two"] : which.Contains("no field", StringComparison.Ordinal) ? Array.Empty<string>() : ["One"]) holder.DefineField(name, typeof(int), FieldAttributes.Public);
            }
            else if (which.Contains("with a mark", StringComparison.Ordinal))
                holder.DefineField("One", which.StartsWith("a span", StringComparison.Ordinal) ? typeof(Span<int>) : typeof(int).MakeByRefType(), [typeof(IsVolatile)], null, FieldAttributes.Public);
            else if (which.StartsWith("a class of .NET", StringComparison.Ordinal))
                holder.DefineField("One", typeof(Version), FieldAttributes.Public);
            else if (which.StartsWith("a distance", StringComparison.Ordinal))
                Field(holder, "One", typeof(int), 0);
            else if (!which.Contains("derived", StringComparison.Ordinal))
                holder.DefineField("One", which.StartsWith("a reference with", StringComparison.Ordinal) ? typeof(TypedReference) : which.StartsWith("a span", StringComparison.Ordinal) ? typeof(Span<int>) : typeof(int).MakeByRefType(), FieldAttributes.Public | (which.Contains("for all", StringComparison.Ordinal) ? FieldAttributes.Static : default));
            // Without a constructor of its own, the class would need one of the class that it is derived from.
            if (!isStruct) holder.DefineConstructor(MethodAttributes.Private, CallingConventions.Standard, []).GetILGenerator().Emit(OpCodes.Ret);
            CallNext(user, Next(holder));
            return [below, holder, user];
        }, isLoaded, which != "a class of .NET that is named as a struct" ? null : (Action<PersistedAssemblyBuilder, string>)(static (assembly, path) =>
        {
            assembly.Save(path);
            byte[] file = File.ReadAllBytes(path);
            // Three bytes: a field, the mark of a class, and the number of its name.
            int at = file.AsSpan().IndexOf((ReadOnlySpan<byte>)[3, (byte)SignatureKind.Field, (byte)SignatureTypeKind.Class]);
            file[at + 2] = (byte)SignatureTypeKind.ValueType;
            File.WriteAllBytes(path, file);
        }));

    private static readonly string[] FourNames = ["One", "Two", "Three", "Four"];

    /// <summary>What stands for a type parameter counts for what .NET loads with a type, and for how large it is.</summary>
    [Theory]
    [InlineData("a large struct", null, true)]
    [InlineData("a class that names itself with more and more around it", null, true)]
    // .NET needs no larger one here, because an array is only a reference in the struct. Diesis does not go into that.
    [InlineData("a class with a struct for a larger one of itself", NotLoaded, true)]
    [InlineData("a base class with an array of a type that is not loaded", OwnLayout, false)]
    [InlineData("four large structs for all", NotLoaded, false)]
    [InlineData("a base class with four large structs", NotLoaded, false)]
    [InlineData("four large structs in a generic class", NotLoaded, false)]
    [InlineData("a large struct in each of three classes", NotLoaded, false)]
    [InlineData("a base class that needs the class itself without an end", NotLoaded, false)]
    [InlineData("a base class that needs the class itself twice without an end", NotLoaded, null)]
    [InlineData("a finalizer that fewer can call", NotLoaded, false)]
    [InlineData("a finalizer where the one below is the last", NotLoaded, false)]
    [InlineData("two interfaces that ask for each other", NotLoaded, false)]
    [InlineData("a method for objects of a type that is not loaded", OwnLayout, false)]
    [InlineData("a method for objects with four large structs", NotLoaded, false)]
    [InlineData("a method for objects of an array with 33 dimensions", "an array with more than 32 dimensions", false)]
    [InlineData("a method for objects of a larger type of the same class", null, true)]
    [InlineData("a method for objects with four times the type argument", null, true)]
    // Its constructor reads the field of a larger one each time. .NET makes no object of any of them.
    [InlineData("a static field of a class with larger ones of itself", NotLoaded, true)]
    [InlineData("a static field of a class with a larger one of itself", NotLoaded, true)]
    [InlineData("a method that is called for four large structs", NotLoaded, false)]
    public void What_a_type_is_loaded_with_is_found_with_its_type_arguments(string which, string? construct, bool? isLoaded)
        => KeptDelegateTests.Check(construct, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), bad = module.DefineType("Written.Bad", TypeAttributes.Public | TypeAttributes.ExplicitLayout, typeof(object));
            Field(bad, "A", typeof(int), 0);
            Field(bad, "B", typeof(string), 0);
            TypeBuilder large = module.DefineType("Written.Large", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout, typeof(ValueType), PackingSize.Size8, 50_000_000);
            TypeBuilder four = Struct(module, "Four`1", TypeAttributes.SequentialLayout), fourInClass = Open("FourInClass`1"), of = Open("Of`1"), below = Open("Below"), middle = module.DefineType("Written.Middle", TypeAttributes.Public, below);
            foreach (TypeBuilder one in new[] { four, fourInClass })
            {
                Type content = one.DefineGenericParameters("T")[0];
                foreach (string name in FourNames) one.DefineField(name, content, FieldAttributes.Public);
            }
            of.DefineGenericParameters("T");
            TypeBuilder other = which.StartsWith("a base class that needs", StringComparison.Ordinal) || which.StartsWith("a class that names", StringComparison.Ordinal) || which.StartsWith("a class with a struct", StringComparison.Ordinal)
                || which.EndsWith("same class", StringComparison.Ordinal) || which.EndsWith("type argument", StringComparison.Ordinal) || which.EndsWith("of itself", StringComparison.Ordinal) ? Open("Other`1") : Open("Other");
            MethodInfo next = Next(which == "four large structs in a generic class" ? fourInClass : other);
            switch (which)
            {
                case "a large struct":
                    other.DefineField("One", large, FieldAttributes.Public);
                    break;
                case "a class with a struct for a larger one of itself":
                    Type item = other.DefineGenericParameters("T")[0];
                    other.DefineField("One", typeof(ValueTuple<,>).MakeGenericType(item, other.MakeGenericType(item.MakeArrayType())), FieldAttributes.Public);
                    next = TypeBuilder.GetMethod(other.MakeGenericType(typeof(int)), next);
                    break;
                case "a class that names itself with more and more around it":
                    Type any = other.DefineGenericParameters("T")[0];
                    other.DefineField("One", other.MakeGenericType(other.MakeGenericType(any)), FieldAttributes.Public);
                    next = TypeBuilder.GetMethod(other.MakeGenericType(typeof(int)), next);
                    break;
                case "a base class with an array of a type that is not loaded":
                    other.SetParent(of.MakeGenericType(bad.MakeArrayType()));
                    break;
                case "four large structs for all":
                    other.DefineField("One", four.MakeGenericType(large), FieldAttributes.Public | FieldAttributes.Static);
                    break;
                case "a base class with four large structs":
                    other.SetParent(of.MakeGenericType(four.MakeGenericType(large)));
                    break;
                case "four large structs in a generic class":
                    next = TypeBuilder.GetMethod(fourInClass.MakeGenericType(large), next);
                    break;
                case "a large struct in each of three classes":
                    other.SetParent(middle);
                    foreach (TypeBuilder one in new[] { below, middle, other }) one.DefineField("One", large, FieldAttributes.Public);
                    break;
                case "a base class that needs the class itself without an end" or "a base class that needs the class itself twice without an end":
                    Type content = other.DefineGenericParameters("T")[0];
                    Type inner = other.MakeGenericType(content);
                    other.SetParent(of.MakeGenericType(other.MakeGenericType(which.Contains("twice", StringComparison.Ordinal) ? typeof(ValueTuple<,>).MakeGenericType(inner, inner) : inner)));
                    next = TypeBuilder.GetMethod(other.MakeGenericType(typeof(int)), next);
                    break;
                case "two interfaces that ask for each other":
                    TypeBuilder[] both = [Interface("IOne"), Interface("ITwo")];
                    both[0].AddInterfaceImplementation(both[1]);
                    both[1].AddInterfaceImplementation(both[0]);
                    other.AddInterfaceImplementation(both[0]);
                    CallNext(user, next);
                    return [.. both, bad, large, four, fourInClass, of, below, middle, other, user];
                case "a method for objects of a type that is not loaded" or "a method for objects with four large structs":
                    MethodBuilder nobodyCallsIt = other.DefineMethod("Nobody", MethodAttributes.Public | MethodAttributes.Static);
                    nobodyCallsIt.DefineGenericParameters("T")[0].SetBaseTypeConstraint(which.EndsWith("structs", StringComparison.Ordinal) ? of.MakeGenericType(four.MakeGenericType(large)) : bad);
                    nobodyCallsIt.GetILGenerator().Emit(OpCodes.Ret);
                    break;
                case "a method for objects of an array with 33 dimensions":
                    Nobody(large.MakeArrayType(33));
                    break;
                case "a method for objects of a larger type of the same class":
                    Type itself = other.DefineGenericParameters("T")[0];
                    Nobody(other.MakeGenericType(itself.MakeArrayType()));
                    next = TypeBuilder.GetMethod(other.MakeGenericType(typeof(int)), next);
                    break;
                case "a method for objects with four times the type argument":
                    Nobody(of.MakeGenericType(four.MakeGenericType(other.DefineGenericParameters("T")[0])));
                    next = TypeBuilder.GetMethod(other.MakeGenericType(large), next);
                    break;
                case "a static field of a class with larger ones of itself" or "a static field of a class with a larger one of itself":
                    Type own = other.DefineGenericParameters("T")[0];
                    FieldBuilder read = other.DefineField("Read", typeof(int), FieldAttributes.Public | FieldAttributes.Static);
                    ILGenerator code = other.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []).GetILGenerator();
                    foreach (Type larger in which.Contains("ones", StringComparison.Ordinal) ? new[] { own.MakeArrayType(), own.MakeArrayType(2) } : [own.MakeArrayType()])
                    {
                        code.Emit(OpCodes.Ldsfld, TypeBuilder.GetField(other.MakeGenericType(larger), read));
                        code.Emit(OpCodes.Pop);
                    }
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                    code.Emit(OpCodes.Ret);
                    code = KeptDelegateTests.Method(user, "Use", out _);
                    Label end = code.DefineLabel();
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Brfalse_S, end);
                    code.Emit(OpCodes.Ldsfld, TypeBuilder.GetField(other.MakeGenericType(typeof(int)), read));
                    code.Emit(OpCodes.Pop);
                    code.MarkLabel(end);
                    AddOne(code);
                    return [bad, large, four, fourInClass, of, below, middle, other, user];
                case "a method that is called for four large structs":
                    // An IAsked<object> is an IAsked<string>, and one of any other class.
                    TypeBuilder asked = Interface("IAsked`1"), answer = Open("Answer");
                    asked.DefineGenericParameters("T")[0].SetGenericParameterAttributes(GenericParameterAttributes.Contravariant);
                    answer.AddInterfaceImplementation(asked.MakeGenericType(typeof(object)));
                    MethodBuilder forAny = other.DefineMethod("ForAny", MethodAttributes.Public | MethodAttributes.Static);
                    GenericTypeParameterBuilder[] two = forAny.DefineGenericParameters("T", "U");
                    two[0].SetInterfaceConstraints(asked.MakeGenericType(fourInClass.MakeGenericType(two[1])));
                    forAny.SetReturnType(typeof(int));
                    forAny.SetParameters(typeof(int));
                    AddOne(forAny.GetILGenerator());
                    CallNext(user, forAny.MakeGenericMethod(answer, large));
                    return [asked, answer, bad, large, four, fourInClass, of, below, middle, other, user];
                case "a finalizer that fewer can call" or "a finalizer where the one below is the last":
                    other.SetParent(below);
                    MethodAttributes marksBelow = which.EndsWith("last", StringComparison.Ordinal) ? MethodAttributes.Family | MethodAttributes.Final : MethodAttributes.Public;
                    foreach ((TypeBuilder one, MethodAttributes marks) in new[] { (below, marksBelow | MethodAttributes.NewSlot), (other, MethodAttributes.Family) })
                        one.DefineMethod("Finalize", marks | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(void), []).GetILGenerator().Emit(OpCodes.Ret);
                    break;
            }
            CallNext(user, next);
            return [bad, large, four, fourInClass, of, below, middle, other, user];

            void Nobody(Type asked)
            {
                MethodBuilder nobody = other.DefineMethod("Nobody", MethodAttributes.Public | MethodAttributes.Static);
                nobody.DefineGenericParameters("U")[0].SetBaseTypeConstraint(asked);
                nobody.GetILGenerator().Emit(OpCodes.Ret);
            }

            TypeBuilder Open(string name) => module.DefineType("Written." + name, TypeAttributes.Public, typeof(object));
            TypeBuilder Interface(string name) => module.DefineType("Written." + name, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        }, isLoaded);

    /// <summary>C# keeps the numbers of an array in a struct with offsets and without fields, which only has a size, and all these structs of an assembly are in the fields of one class.</summary>
    [Theory]
    [InlineData(16, null)]
    [InlineData(1_000_000, null)]
    [InlineData(0x70000000, NotLoaded)]
    public void The_numbers_of_a_large_array_do_not_stop_a_class_from_being_loaded(int bytes, string? construct)
        => KeptDelegateTests.Check(construct, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), holder = KeptDelegateTests.Class(module, "Holder", false);
            TypeBuilder numbers = module.DefineType("Written.Numbers", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout, typeof(ValueType), PackingSize.Size1, bytes);
            holder.DefineField("One", numbers, FieldAttributes.Public | FieldAttributes.Static);
            CallNext(user, Next(holder));
            return [numbers, holder, user];
        }, construct is null ? true : null);

    /// <summary>No type may have more than 128 megabytes.</summary>
    [Theory]
    [InlineData("eight numbers in a row", true)]
    [InlineData("three pairs of pairs", true)]
    [InlineData("two thousand million numbers in a row", false)]
    [InlineData("rows in a row", false)]
    [InlineData("two hundred million structs without fields in a row", false)]
    [InlineData("pairs of pairs", false)]
    public void A_type_that_is_too_large_has_no_models(string which, bool isLoaded)
        => KeptDelegateTests.Check(isLoaded ? null : NotLoaded, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), row = Struct(module, "Row", TypeAttributes.SequentialLayout), pair = Struct(module, "Pair`1", TypeAttributes.SequentialLayout);
            row.DefineField("One", typeof(long), FieldAttributes.Public);
            row.SetCustomAttribute(Times(65536));
            Type content = pair.DefineGenericParameters("T")[0];
            pair.DefineField("One", content, FieldAttributes.Public);
            pair.DefineField("Two", content, FieldAttributes.Public);
            TypeBuilder holder = Struct(module, "Holder", TypeAttributes.SequentialLayout);
            TypeBuilder empty = Struct(module, "Empty", TypeAttributes.SequentialLayout);
            holder.DefineField("One", which == "rows in a row" ? row : which.Contains("without fields", StringComparison.Ordinal) ? empty : typeof(long), FieldAttributes.Public);
            if (which.Contains("without fields", StringComparison.Ordinal)) holder.SetCustomAttribute(Times(200_000_000));
            if (which == "eight numbers in a row") holder.SetCustomAttribute(Times(8));
            if (which == "two thousand million numbers in a row") holder.SetCustomAttribute(Times(int.MaxValue));
            if (which == "rows in a row") holder.SetCustomAttribute(Times(65536));
            MethodBuilder next = Next(which.EndsWith("pairs of pairs", StringComparison.Ordinal) ? pair : holder);
            Type own = typeof(long);
            for (int i = 0; i < (which == "three pairs of pairs" ? 3 : 26); i++) own = pair.MakeGenericType(own);
            CallNext(user, which.EndsWith("pairs of pairs", StringComparison.Ordinal) ? TypeBuilder.GetMethod(own, next) : next);
            return [row, pair, empty, holder, user];
        }, isLoaded);

    /// <summary>A class with a static constructor of another form is not loaded either. That shows where the code only has a variable for it, or where another static constructor calls it.</summary>
    [Theory]
    [InlineData("a static constructor", "a method of an object", null, true)]
    [InlineData("a static constructor with a parameter", "a method of an object", "a static constructor that .NET does not take", false)]
    [InlineData("a static constructor", "another static constructor", null, true)]
    [InlineData("a static constructor with a parameter", "another static constructor", "a static constructor that .NET does not take", false)]
    public void A_class_with_a_static_constructor_of_another_form_is_refused_wherever_it_is_named(string way, string where, string? construct, bool isLoaded)
        => KeptDelegateTests.Check(construct, where == "a method of an object" ? "x1" : "x1 + 2#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), holder = module.DefineType("Written.Holder", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, typeof(object)), other = KeptDelegateTests.Class(module, "Other", false);
            KeptDelegateTests.StaticConstructor(holder, way).GetILGenerator().Emit(OpCodes.Ret);
            MethodBuilder next = Next(holder), get = holder.DefineMethod("Get", MethodAttributes.Public, typeof(int), []);
            ILGenerator code = get.GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_5);
            code.Emit(OpCodes.Ret);
            FieldBuilder given = other.DefineField("Given", typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
            code = other.DefineTypeInitializer().GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Call, next);
            code.Emit(OpCodes.Stsfld, given);
            code.Emit(OpCodes.Ret);
            code = KeptDelegateTests.Method(user, "Use", out _);
            if (where == "a method of an object")
            {
                // The object is never there where the method would be called, and .NET asks for the class all the same.
                Label isMissing = code.DefineLabel();
                LocalBuilder one = code.DeclareLocal(holder);
                code.Emit(OpCodes.Ldloc, one);
                code.Emit(OpCodes.Brfalse_S, isMissing);
                code.Emit(OpCodes.Ldloc, one);
                code.Emit(OpCodes.Callvirt, get);
                code.Emit(OpCodes.Ret);
                code.MarkLabel(isMissing);
                code.Emit(OpCodes.Ldarg_0);
            }
            else
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldsfld, given);
                code.Emit(OpCodes.Add);
            }
            code.Emit(OpCodes.Ret);
            return [holder, other, user];
        }, isLoaded);

    /// <summary>.NET loads the type in which a method stands before the method runs, with all that it is loaded with, also when nobody but the test calls the method. The same holds for the type around it.</summary>
    [Theory]
    [InlineData("nothing", null)]
    [InlineData("a static field", NotLoaded)]
    [InlineData("the class that it is derived from", NotLoaded)]
    [InlineData("an interface", NotLoaded)]
    [InlineData("a static field of the type around it", NotLoaded)]
    [InlineData("the class that the type around it is derived from", NotLoaded)]
    [InlineData("a type around it that needs itself without an end", NotLoaded)]
    public void The_type_in_which_a_method_stands_is_loaded_too(string where, string? construct)
        => KeptDelegateTests.Check(construct, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), large = Large(module), four = Four(module, "Four`1"), of = module.DefineType("Written.Of`1", TypeAttributes.Public, typeof(object));
            of.DefineGenericParameters("T");
            TypeBuilder asked = module.DefineType("Written.IOf`1", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract), outer = module.DefineType("Written.Outer" + (where.Contains("end", StringComparison.Ordinal) ? "`1" : ""), TypeAttributes.Public, typeof(object));
            asked.DefineGenericParameters("T");
            Type tooLarge = four.MakeGenericType(large);
            TypeBuilder inner = outer.DefineNestedType("Inner", TypeAttributes.NestedPublic, typeof(object));
            MethodInfo next = Next(inner);
            switch (where)
            {
                case "a static field":
                    user.DefineField("All", tooLarge, FieldAttributes.Public | FieldAttributes.Static);
                    break;
                case "the class that it is derived from":
                    user.SetParent(of.MakeGenericType(tooLarge));
                    break;
                case "an interface":
                    user.AddInterfaceImplementation(asked.MakeGenericType(tooLarge));
                    break;
                case "a static field of the type around it":
                    outer.DefineField("All", tooLarge, FieldAttributes.Public | FieldAttributes.Static);
                    break;
                case "the class that the type around it is derived from":
                    outer.SetParent(of.MakeGenericType(tooLarge));
                    break;
                case "a type around it that needs itself without an end":
                    Type content = outer.DefineGenericParameters("T")[0];
                    outer.SetParent(of.MakeGenericType(outer.MakeGenericType(outer.MakeGenericType(content))));
                    inner.DefineGenericParameters("T");
                    next = TypeBuilder.GetMethod(inner.MakeGenericType(typeof(int)), next);
                    break;
            }
            if (where.Contains("around", StringComparison.Ordinal)) CallNext(user, next);
            else AddOne(KeptDelegateTests.Method(user, "Use", out _));
            return [large, four, of, asked, outer, inner, user];
        }, construct is null);

    /// <summary>
    /// The static constructor of a generic type runs once for each choice of what stands for its type parameters. That it ends is known for all of them, but .NET may not load what its code names for one of them. When it calls a
    /// method of the program, there is no model. If that changes, the types that this method names have to be asked for, too.
    /// </summary>
    [Theory]
    [InlineData("its own code", "numbers", null)]
    [InlineData("its own code", "large structs", NotLoaded)]
    [InlineData("its own code", "numbers and large structs", NotLoaded)]
    [InlineData("a method that it calls", "numbers", "a type with a static constructor")]
    public void A_static_constructor_is_asked_for_each_choice_of_type_arguments(string where, string arguments, string? construct)
        => KeptDelegateTests.Check(construct, "1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), large = Large(module), four = Four(module, "Four`1");
            TypeBuilder start = module.DefineType("Written.Start`1", TypeAttributes.Public, typeof(object)), help = module.DefineType("Written.Help", TypeAttributes.Public, typeof(object));
            Type any = start.DefineGenericParameters("T")[0];
            MethodBuilder make = help.DefineMethod("Make", MethodAttributes.Public | MethodAttributes.Static);
            Type anyOfMake = make.DefineGenericParameters("T")[0];
            make.SetReturnType(typeof(int));
            ILGenerator code = make.GetILGenerator();
            code.DeclareLocal(four.MakeGenericType(anyOfMake));
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Ret);
            FieldBuilder kept = start.DefineField("Kept", where == "its own code" ? typeof(object) : typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
            code = start.DefineTypeInitializer().GetILGenerator();
            code.Emit(OpCodes.Call, where == "its own code" ? typeof(Array).GetMethod("Empty")!.MakeGenericMethod(four.MakeGenericType(any)) : make.MakeGenericMethod(any));
            code.Emit(OpCodes.Stsfld, TypeBuilder.GetField(start.MakeGenericType(any), kept));
            code.Emit(OpCodes.Ret);
            MethodBuilder next = Next(start);
            code = KeptDelegateTests.Method(user, "Use", out _);
            code.Emit(OpCodes.Ldarg_0);
            if (arguments.StartsWith("numbers", StringComparison.Ordinal)) code.Emit(OpCodes.Call, TypeBuilder.GetMethod(start.MakeGenericType(typeof(int)), next));
            if (arguments.EndsWith("large structs", StringComparison.Ordinal)) code.Emit(OpCodes.Call, TypeBuilder.GetMethod(start.MakeGenericType(large), next));
            code.Emit(OpCodes.Ret);
            return [large, four, start, help, user];
        }, construct != NotLoaded);

    /// <summary>For some calls a model says from the code of the method what they do, without a model of the method. .NET asks for the types of its variables all the same.</summary>
    [Theory]
    [InlineData("== with null", false)]
    [InlineData("== with null", true)]
    [InlineData("a property of a derived class", false)]
    [InlineData("a property of a derived class", true)]
    public void What_the_code_of_a_method_says_counts_only_when_NET_loads_its_types(string call, bool isBad)
        => KeptDelegateTests.Check(isBad ? OwnLayout : null, "x1", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), bad = Bad(module), one = module.DefineType("Written.One", TypeAttributes.Public, typeof(object)), other = module.DefineType("Written.Other", TypeAttributes.Public, one);
            const MethodAttributes Marks = MethodAttributes.Public | MethodAttributes.HideBySig;
            FieldBuilder items = one.DefineField("_items", typeof(int[]), FieldAttributes.Family);
            MethodBuilder? setItems = null;
            foreach (TypeBuilder type in new[] { one, other })
            {
                MethodBuilder set = type.DefineMethod("set_Items", Marks | MethodAttributes.Virtual | MethodAttributes.SpecialName | (type == one ? MethodAttributes.NewSlot : 0), typeof(void), [typeof(int[])]);
                setItems ??= set;
                ILGenerator write = set.GetILGenerator();
                if (isBad && type == other) write.DeclareLocal(bad);
                write.Emit(OpCodes.Ldarg_0);
                write.Emit(OpCodes.Ldarg_1);
                write.Emit(OpCodes.Stfld, items);
                write.Emit(OpCodes.Ret);
            }
            MethodBuilder equals = one.DefineMethod("Equals", Marks, typeof(bool), [one]), operation = one.DefineMethod("op_Equality", Marks | MethodAttributes.Static | MethodAttributes.SpecialName, typeof(bool), [one, one]);
            operation.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
            ILGenerator code = equals.GetILGenerator();
            if (isBad) code.DeclareLocal(bad);
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Cgt_Un);
            code.Emit(OpCodes.Ret);
            code = operation.GetILGenerator();
            Label isMissing = code.DefineLabel();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Brfalse, isMissing);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Call, equals);
            code.Emit(OpCodes.Ret);
            code.MarkLabel(isMissing);
            code.Emit(OpCodes.Ldc_I4_0);
            code.Emit(OpCodes.Ret);
            ConstructorBuilder makeOne = one.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []), makeOther = other.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            foreach ((ConstructorBuilder made, ConstructorInfo below) in new[] { (makeOne, typeof(object).GetConstructor([])!), (makeOther, makeOne) })
            {
                code = made.GetILGenerator();
                if (made == makeOne)
                {
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Newarr, typeof(int));
                    code.Emit(OpCodes.Stfld, items);
                }
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, below);
                code.Emit(OpCodes.Ret);
            }
            code = KeptDelegateTests.Method(user, "Use", out _);
            if (call == "== with null")
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Newobj, makeOne);
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Call, operation);
                code.Emit(OpCodes.Add);
            }
            else
            {
                code.Emit(OpCodes.Newobj, makeOther);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Newarr, typeof(int));
                code.Emit(OpCodes.Callvirt, setItems!);
                code.Emit(OpCodes.Ldarg_0);
            }
            code.Emit(OpCodes.Ret);
            return [bad, one, other, user];
        }, !isBad);

    /// <summary>The text of an exception can come from a resource. A model says so when the two properties do nothing but look it up.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_text_from_a_resource_counts_only_when_NET_loads_the_types_of_its_property(bool isBad)
        => KeptDelegateTests.Check(isBad ? OwnLayout : null, ".throws .argument", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), bad = Bad(module), texts = KeptDelegateTests.Class(module, "Texts", false);
            FieldBuilder kept = texts.DefineField("_all", typeof(ResourceManager), FieldAttributes.Private | FieldAttributes.Static);
            MethodBuilder all = texts.DefineMethod("get_All", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.SpecialName, typeof(ResourceManager), []), wrong = texts.DefineMethod("get_Wrong", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.SpecialName, typeof(string), []);
            ILGenerator code = all.GetILGenerator();
            if (isBad) code.DeclareLocal(bad);
            Label isThere = code.DefineLabel();
            code.Emit(OpCodes.Ldsfld, kept);
            code.Emit(OpCodes.Brtrue, isThere);
            code.Emit(OpCodes.Ldstr, "Written.Texts");
            code.Emit(OpCodes.Ldtoken, texts);
            code.Emit(OpCodes.Call, typeof(Type).GetMethod("GetTypeFromHandle")!);
            code.Emit(OpCodes.Callvirt, typeof(Type).GetProperty("Assembly")!.GetMethod!);
            code.Emit(OpCodes.Newobj, typeof(ResourceManager).GetConstructor([typeof(string), typeof(Assembly)])!);
            code.Emit(OpCodes.Stsfld, kept);
            code.MarkLabel(isThere);
            code.Emit(OpCodes.Ldsfld, kept);
            code.Emit(OpCodes.Ret);
            code = wrong.GetILGenerator();
            code.Emit(OpCodes.Call, all);
            code.Emit(OpCodes.Ldstr, "Wrong");
            code.Emit(OpCodes.Callvirt, typeof(ResourceManager).GetMethod("GetString", [typeof(string)])!);
            code.Emit(OpCodes.Ret);
            code = KeptDelegateTests.Method(user, "Use", out _);
            code.Emit(OpCodes.Call, wrong);
            code.Emit(OpCodes.Newobj, typeof(ArgumentException).GetConstructor([typeof(string)])!);
            code.Emit(OpCodes.Throw);
            return [bad, texts, user];
        }, isBad ? false : null, SaveWithAText);

    private static void SaveWithAText(PersistedAssemblyBuilder assembly, string path)
    {
        using var content = new MemoryStream();
        using (var writer = new ResourceWriter(content))
        {
            writer.AddResource("Wrong", "wrong");
            writer.Generate();
            var resources = new BlobBuilder();
            resources.WriteInt32((int)content.Length);
            resources.WriteBytes(content.ToArray());
            MetadataBuilder metadata = assembly.GenerateMetadata(out BlobBuilder code, out BlobBuilder data);
            metadata.AddManifestResource(ManifestResourceAttributes.Public, metadata.GetOrAddString("Written.Texts.resources"), default, 0);
            var file = new BlobBuilder();
            new ManagedPEBuilder(new PEHeaderBuilder(imageCharacteristics: Characteristics.ExecutableImage | Characteristics.Dll), new MetadataRootBuilder(metadata), code, data, resources).Serialize(file);
            File.WriteAllBytes(path, file.ToArray());
        }
    }

    /// <summary>C# compiles <c>[InlineArray(4)]</c> beside <c>[StructLayout(LayoutKind.Sequential, Size = 100)]</c>. .NET does not take the two together.</summary>
    [Theory]
    [InlineData(0, true)]
    [InlineData(100, false)]
    public void A_row_with_a_size_of_its_own_has_no_models(int bytes, bool isLoaded)
        => KeptDelegateTests.Check(isLoaded ? null : NotLoaded, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), row = module.DefineType("Written.Row", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout, typeof(ValueType), PackingSize.Unspecified, bytes);
            row.DefineField("One", typeof(int), FieldAttributes.Public);
            row.SetCustomAttribute(Times(4));
            CallNext(user, Next(row));
            return [row, user];
        }, isLoaded, static (assembly, path) =>
        {
            // The writer of .NET leaves the size out where the fields lie in a row. So the mark for that is set afterwards.
            assembly.Save(path);
            byte[] file = File.ReadAllBytes(path);
            using (var reader = new PEReader(new MemoryStream(file)))
            {
                MetadataReader metadata = reader.GetMetadataReader();
                foreach (TypeDefinitionHandle type in metadata.TypeDefinitions)
                {
                    TypeAttributes marks = metadata.GetTypeDefinition(type).Attributes;
                    if ((marks & TypeAttributes.LayoutMask) != TypeAttributes.ExplicitLayout) continue;
                    int at = reader.PEHeaders.MetadataStartOffset + metadata.GetTableMetadataOffset(TableIndex.TypeDef) + metadata.GetTableRowSize(TableIndex.TypeDef) * (MetadataTokens.GetRowNumber(type) - 1);
                    Assert.Equal((int)marks, BinaryPrimitives.ReadInt32LittleEndian(file.AsSpan(at)));
                    BinaryPrimitives.WriteInt32LittleEndian(file.AsSpan(at), (int)(marks & ~TypeAttributes.LayoutMask | TypeAttributes.SequentialLayout));
                }
            }
            File.WriteAllBytes(path, file);
        });

    /// <summary>How many bytes a <c>Vector&lt;T&gt;</c> has depends on the processor, and its field does not say so. It counts with as many as it can have, which is 64.</summary>
    [Theory]
    [InlineData(1_000_000, true)]
    [InlineData(1_100_000, false)]
    public void A_vector_counts_with_the_most_bytes_that_it_can_have(int times, bool hasModel)
        => KeptDelegateTests.Check(hasModel ? null : NotLoaded, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), row = Struct(module, "Row", TypeAttributes.SequentialLayout);
            row.DefineField("One", typeof(Vector<byte>), FieldAttributes.Public);
            row.SetCustomAttribute(Times(times));
            CallNext(user, Next(row));
            return [row, user];
        }, true);

    /// <summary>Each class is derived from the one below, with sixteen thousand times its own type argument. After a few of them, the name of a type has more letters than there is room for.</summary>
    [Fact]
    public void A_type_with_a_name_without_an_end_has_no_models()
        => KeptDelegateTests.Check("a type with a name of more than a hundred thousand letters", "", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), of = module.DefineType("Written.Of`4", TypeAttributes.Public, typeof(object));
            of.DefineGenericParameters("A", "B", "C", "D");
            List<TypeBuilder> types = [of];
            for (int i = 0; i < 3; i++)
            {
                TypeBuilder next = module.DefineType($"Written.Level{i}`1", TypeAttributes.Public, typeof(object));
                Type any = next.DefineGenericParameters("T")[0];
                for (int k = 0; k < 5; k++) any = of.MakeGenericType(any, any, any, any);
                if (i > 0) next.SetParent(types[^1].MakeGenericType(any));
                types.Add(next);
            }
            CallNext(user, TypeBuilder.GetMethod(types[^1].MakeGenericType(typeof(int)), Next(types[^1])));
            return [.. types, user];
        }, true);

    /// <summary>What the type parameter of a method asks for names itself in a mark, or the one before it twice, twenty times over.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(20)]
    public void A_type_in_a_file_that_names_the_place_of_itself_has_no_models(int count)
        => KeptDelegateTests.Check("a type that names the place of another one in the file", "", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), other = module.DefineType("Written.Other", TypeAttributes.Public, typeof(object));
            MethodBuilder nobody = other.DefineMethod("Nobody", MethodAttributes.Public | MethodAttributes.Static);
            nobody.DefineGenericParameters("T");
            nobody.GetILGenerator().Emit(OpCodes.Ret);
            CallNext(user, Next(other));
            return [other, user];
        }, null, (assembly, path) =>
        {
            MetadataBuilder metadata = assembly.GenerateMetadata(out BlobBuilder code, out BlobBuilder data);
            int first = metadata.GetRowCount(TableIndex.TypeSpec) + 1;
            for (int i = 0; i < count; i++)
            {
                var signature = new BlobBuilder();
                for (int k = 0; k < 2; k++)
                {
                    signature.WriteByte((byte)SignatureTypeCode.OptionalModifier);
                    signature.WriteCompressedInteger(CodedIndex.TypeDefOrRefOrSpec(MetadataTokens.TypeSpecificationHandle(Math.Max(first, first + i - 1))));
                }
                signature.WriteByte((byte)SignatureTypeCode.Int32);
                metadata.AddTypeSpecification(metadata.GetOrAddBlob(signature));
            }
            metadata.AddGenericParameterConstraint(MetadataTokens.GenericParameterHandle(1), MetadataTokens.TypeSpecificationHandle(first + count - 1));
            var file = new BlobBuilder();
            new ManagedPEBuilder(PEHeaderBuilder.CreateLibraryHeader(), new MetadataRootBuilder(metadata), code, data).Serialize(file);
            using FileStream to = File.Create(path);
            file.WriteContentTo(to);
        });

    /// <summary>What .NET loads, although it is large in some other way or looks like something else.</summary>
    [Theory]
    [InlineData("a row of three million bytes")]
    [InlineData("sixteen thousand numbers in structs")]
    [InlineData("a class with ten thousand types behind it")]
    [InlineData("two type parameters that change their places")]
    [InlineData("a method with the name of a finalizer and a result")]
    [InlineData("structs of .NET at the places of a class with offsets")]
    [InlineData("structs of .NET over each other")]
    public void A_type_that_NET_loads_has_models(string which)
        => KeptDelegateTests.Check(null, "x1 + 1#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), row = Struct(module, "Row", TypeAttributes.SequentialLayout);
            row.DefineField("One", typeof(byte), FieldAttributes.Public);
            row.SetCustomAttribute(Times(3_000_000));
            List<TypeBuilder> types = [row];
            switch (which)
            {
                case "a row of three million bytes":
                    CallNext(user, Next(row));
                    break;
                case "sixteen thousand numbers in structs":
                    Type content = typeof(double);
                    for (int i = 0; i < 14; i++)
                    {
                        types.Add(Struct(module, $"Pair{i}", TypeAttributes.SequentialLayout));
                        types[^1].DefineField("One", content, FieldAttributes.Public);
                        types[^1].DefineField("Two", content, FieldAttributes.Public);
                        content = types[^1];
                    }
                    CallNext(user, Next(types[^1]));
                    break;
                case "a class with ten thousand types behind it":
                    TypeBuilder? below = null;
                    // Each names the type parameter of the one below twice.
                    for (int i = 0; i < 13; i++)
                    {
                        TypeBuilder next = module.DefineType($"Written.Level{i}`1", TypeAttributes.Public, typeof(object));
                        Type any = next.DefineGenericParameters("T")[0];
                        if (below is not null) next.SetParent(below.MakeGenericType(typeof(ValueTuple<,>).MakeGenericType(any, any)));
                        types.Add(below = next);
                    }
                    CallNext(user, TypeBuilder.GetMethod(below!.MakeGenericType(typeof(int)), Next(below)));
                    break;
                case "two type parameters that change their places":
                    TypeBuilder asked = module.DefineType("Written.IAsked`1", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract), both = module.DefineType("Written.Both`2", TypeAttributes.Public, typeof(object));
                    asked.DefineGenericParameters("T");
                    GenericTypeParameterBuilder[] two = both.DefineGenericParameters("T", "U");
                    both.AddInterfaceImplementation(asked.MakeGenericType(both.MakeGenericType(two[1], two[0])));
                    types.AddRange([asked, both]);
                    CallNext(user, TypeBuilder.GetMethod(both.MakeGenericType(typeof(int), typeof(string)), Next(both)));
                    break;
                case "a method with the name of a finalizer and a result":
                    TypeBuilder basis = module.DefineType("Written.Basis", TypeAttributes.Public, typeof(object)), derived = module.DefineType("Written.Derived", TypeAttributes.Public, basis);
                    ILGenerator code = basis.DefineMethod("Finalize", MethodAttributes.Public | MethodAttributes.NewSlot | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(int), []).GetILGenerator();
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Ret);
                    derived.DefineMethod("Finalize", MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(void), []).GetILGenerator().Emit(OpCodes.Ret);
                    types.AddRange([basis, derived]);
                    CallNext(user, Next(derived));
                    break;
                default:
                    TypeBuilder places = Struct(module, "Places", TypeAttributes.ExplicitLayout);
                    int offset = 8;
                    if (which == "structs of .NET at the places of a class with offsets") Field(places, "Name", typeof(string), 0);
                    foreach (Type one in new[] { typeof(Guid), typeof(DateTime), typeof(DateTimeOffset), typeof(TimeSpan), typeof(decimal), typeof(Int128), typeof(int?), typeof(DayOfWeek) })
                    {
                        Field(places, one.Name, one, offset);
                        if (which != "structs of .NET over each other") offset += 16;
                    }
                    types.Add(places);
                    CallNext(user, Next(places));
                    break;
            }
            return [.. types, user];
        }, true);

    internal static TypeBuilder Large(ModuleBuilder module) => module.DefineType("Written.Large", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout, typeof(ValueType), PackingSize.Size8, 50_000_000);

    internal static TypeBuilder Four(ModuleBuilder module, string name)
    {
        TypeBuilder four = Struct(module, name, TypeAttributes.SequentialLayout);
        Type content = four.DefineGenericParameters("T")[0];
        foreach (string field in FourNames) four.DefineField(field, content, FieldAttributes.Public);
        return four;
    }

    /// <summary>A struct with an object and numbers in it. What stands for the type parameter does not change its size.</summary>
    private static TypeBuilder Part(ModuleBuilder module)
    {
        TypeBuilder part = Struct(module, "Part`1", TypeAttributes.SequentialLayout);
        Type content = part.DefineGenericParameters("T")[0];
        foreach (Type of in new[] { typeof(byte), typeof(object), content.MakePointerType(), typeof(KeyValuePair<string, int>), content.MakeArrayType() }) part.DefineField("Of" + of.Name, of, FieldAttributes.Public);
        return part;
    }

    /// <summary>An attribute with a certain name and a constructor, and the type around it.</summary>
    private static TypeBuilder[] AttributeOf(ModuleBuilder module, string name, bool isInside, bool isGeneric, Type[] parameters, out ConstructorInfo constructor)
    {
        TypeBuilder outer = module.DefineType("Written.Outer", TypeAttributes.Public);
        TypeBuilder type = isInside ? outer.DefineNestedType(name, TypeAttributes.NestedPublic | TypeAttributes.Sealed, typeof(Attribute)) : module.DefineType(name, TypeAttributes.Public | TypeAttributes.Sealed, typeof(Attribute));
        if (isGeneric) type.DefineGenericParameters("T");
        ConstructorBuilder made = type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, parameters);
        ILGenerator code = made.GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Call, typeof(Attribute).GetConstructor(BindingFlags.NonPublic | BindingFlags.Instance, [])!);
        code.Emit(OpCodes.Ret);
        constructor = isGeneric ? TypeBuilder.GetConstructor(type.MakeGenericType(typeof(int)), made) : made;
        return [outer, type];
    }

    /// <summary>A class that .NET does not load.</summary>
    private static TypeBuilder Bad(ModuleBuilder module)
    {
        TypeBuilder bad = module.DefineType("Written.Bad", TypeAttributes.Public | TypeAttributes.ExplicitLayout, typeof(object));
        Field(bad, "A", typeof(int), 0);
        Field(bad, "B", typeof(string), 0);
        return bad;
    }

    private static TypeBuilder Struct(ModuleBuilder module, string name, TypeAttributes layout) => module.DefineType("Written." + name, TypeAttributes.Public | TypeAttributes.Sealed | layout, typeof(ValueType));

    private static void Field(TypeBuilder type, string name, Type content, int offset) => type.DefineField(name, content, FieldAttributes.Public).SetOffset(offset);

    private static CustomAttributeBuilder Times(int number) => new(typeof(InlineArrayAttribute).GetConstructor([typeof(int)])!, [number]);

    private static MethodBuilder Next(TypeBuilder type)
    {
        AddOne(KeptDelegateTests.Method(type, "Next", out MethodBuilder next));
        return next;
    }

    private static void AddOne(ILGenerator code)
    {
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldc_I4_1);
        code.Emit(OpCodes.Add);
        code.Emit(OpCodes.Ret);
    }

    private static void CallNext(TypeBuilder user, MethodInfo next)
    {
        ILGenerator code = KeptDelegateTests.Method(user, "Use", out _);
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Call, next);
        code.Emit(OpCodes.Ret);
    }

    /// <summary>.NET can load what a method beside another one names, so both are refused. That is an answer about the file, and no fault of the program.</summary>
    [Theory]
    [InlineData(".Next")]
    [InlineData(".IsThere")]
    [InlineData("")]
    public void Whoever_names_a_type_with_a_method_that_cannot_be_read_gets_a_refusal(string method)
        => Assert.Equal(CheckExport.ExitRefused, ModelCommand.Run([typeof(BesideALargeArray).Assembly.Location, typeof(BesideALargeArray).FullName + method], static (_, run) => run()));

    [Fact]
    public void A_method_can_have_the_name_by_which_a_constructor_is_asked_for()
    {
        string path = typeof(Made).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        Assert.Equal([true, false], CodeModels.Find(library.Open(path), $"{typeof(Made).FullName}.new").Select(static m => m.IsConstructor).OrderDescending());
    }

    /// <summary>The class of .NET with this name is no struct. A struct of a person is one, and .NET loads it.</summary>
    [Fact]
    public void A_struct_can_have_the_name_of_the_class_below_all_enums()
        => KeptDelegateTests.Check(null, "x1 + 1#32", static module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), number = module.DefineType("System.Enum", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(ValueType));
            number.DefineField("Value", typeof(int), FieldAttributes.Public);
            ILGenerator beside = user.DefineMethod("Beside", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [number]).GetILGenerator();
            beside.Emit(OpCodes.Ldc_I4_1);
            beside.Emit(OpCodes.Ret);
            CallNext(user, Next(user));
            return [number, user];
        }, isLoaded: true);
}
