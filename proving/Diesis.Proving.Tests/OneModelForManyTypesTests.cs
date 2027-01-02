// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using System.Reflection.Emit;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// A list, an array, a span, a memory and the interfaces of collections have one type in a model. In CIL, one can stand where another belongs, and .NET takes the bytes of the one for the other. No compiler writes that, so the code is
/// written here. What .NET gives without a question, as an array for an <c>IReadOnlyCollection&lt;T&gt;</c>, has a model.
/// </summary>
public class OneModelForManyTypesTests
{
    private const string Other = "a value of another type than its variable", OtherDepth = "ways that bring different numbers of values", ThroughReadOnly = "a change through a ReadOnlySpan";

    private static readonly Type Seen = typeof(ReadOnlySpan<byte>), Part = typeof(Span<int>), Kept = typeof(Memory<int>), Numbers = typeof(int[]), Listed = typeof(List<int>), Read = typeof(IReadOnlyList<int>), Counted = typeof(IReadOnlyCollection<int>);

    private static MethodInfo Count(Type type) => type == Read ? Count(Counted) : type.GetProperty(type == Part || type == Kept ? "Length" : "Count")!.GetMethod!;

    private static ConstructorInfo Whole(Type type) => type.GetConstructor([type == typeof(ReadOnlySpan<char>) ? typeof(char[]) : Numbers])!;

    /// <summary>Checks a static method <c>Use</c>, which gives an <c>int</c>.</summary>
    /// <param name="construct">What is refused, or null when there is a model.</param>
    /// <param name="parameters">The types of its parameters.</param>
    /// <param name="emit">Writes its code, without the last <c>ret</c>.</param>
    private static void Check(string? construct, Type[] parameters, Action<ILGenerator, TypeBuilder> emit)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), parameters).GetILGenerator();
            emit(code, user);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    public static TheoryData<string, string, bool> Assigned => new()
    {
        // From, to, and whether .NET gives the one for the other.
        { "int[]", "List", false }, { "IReadOnlyList", "List", false }, { "IReadOnlyCollection", "List", false }, { "IReadOnlyCollection", "IReadOnlyList", false }, { "List", "int[]", false }, { "IReadOnlyList", "int[]", false },
        { "List", "Memory", false }, { "Memory", "List", false }, { "Memory", "IReadOnlyCollection", false }, { "object", "List", false }, { "object", "IReadOnlyCollection", false },
        { "int[]", "IReadOnlyCollection", true }, { "int[]", "IReadOnlyList", true }, { "List", "IReadOnlyCollection", true }, { "List", "IReadOnlyList", true }, { "IReadOnlyList", "IReadOnlyCollection", true }, { "List", "List", true },
    };

    private static Type Named(string name) => name switch { "int[]" => Numbers, "List" => Listed, "Memory" => Kept, "IReadOnlyList" => Read, "IReadOnlyCollection" => Counted, _ => typeof(object) };

    /// <summary>Into a variable, a parameter of a called method, a field, the result of a method, and the object of a call.</summary>
    [Theory]
    [MemberData(nameof(Assigned))]
    public void An_array_goes_only_where_dotnet_gives_it(string from, string to, bool isGiven)
    {
        (Type given, Type wanted) = (Named(from), Named(to));
        string? construct = isGiven ? null : Other;
        // .NET calls a method of an interface on whatever object there is, and looks then.
        Check(construct, [given], (code, _) =>
        {
            LocalBuilder variable = code.DeclareLocal(wanted);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Stloc, variable);
            CountOf(code, wanted, () => code.Emit(OpCodes.Ldloc, variable), () => code.Emit(OpCodes.Ldloca, variable));
        });
        Check(construct, [given], (code, user) =>
        {
            MethodBuilder helper = user.DefineMethod("CountOf", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [wanted]);
            ILGenerator inside = helper.GetILGenerator();
            CountOf(inside, wanted, () => inside.Emit(OpCodes.Ldarg_0), () => inside.Emit(OpCodes.Ldarga_S, (byte)0));
            inside.Emit(OpCodes.Ret);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, helper);
        });
        Check(construct, [given], (code, user) =>
        {
            MethodBuilder helper = user.DefineMethod("Same", MethodAttributes.Public | MethodAttributes.Static, wanted, [given]);
            ILGenerator inside = helper.GetILGenerator();
            inside.Emit(OpCodes.Ldarg_0);
            inside.Emit(OpCodes.Ret);
            LocalBuilder variable = code.DeclareLocal(wanted);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, helper);
            code.Emit(OpCodes.Stloc, variable);
            CountOf(code, wanted, () => code.Emit(OpCodes.Ldloc, variable), () => code.Emit(OpCodes.Ldloca, variable));
        });
        // The count of an `IReadOnlyList<T>` is a method of the other interface.
        if (wanted != Kept && wanted != Read) Check(construct, [given], (code, _) => CountOf(code, wanted, () => code.Emit(OpCodes.Ldarg_0), () => { }));
    }

    private static void CountOf(ILGenerator code, Type type, Action load, Action loadPlace)
    {
        if (type == Kept) loadPlace();
        else load();
        if (type != Numbers)
        {
            code.Emit(type == Kept ? OpCodes.Call : OpCodes.Callvirt, Count(type));
            return;
        }
        code.Emit(OpCodes.Ldlen);
        code.Emit(OpCodes.Conv_I4);
    }

    /// <summary>Also through a property that does nothing but write to the field or give what is in it: a caller looks at its code and not at its model.</summary>
    [Theory]
    [InlineData("the code", typeof(int[]), Other)]
    [InlineData("the code", typeof(List<int>), null)]
    [InlineData("set", typeof(int[]), Other)]
    [InlineData("set", typeof(List<int>), null)]
    [InlineData("get", typeof(int[]), Other)]
    [InlineData("get", typeof(List<int>), null)]
    public void A_field_for_a_list_gets_no_array(string by, Type given, string? construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder box = KeptDelegateTests.Class(module, "Box", false), user = KeptDelegateTests.Class(module, "User", false);
            FieldBuilder items = box.DefineField("Items", by == "get" ? given : Listed, FieldAttributes.Public);
            MethodBuilder set = box.DefineMethod("set_All", MethodAttributes.Public, typeof(void), [given]), get = box.DefineMethod("get_All", MethodAttributes.Public, Listed, Type.EmptyTypes);
            ILGenerator code = set.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Stfld, items);
            code.Emit(OpCodes.Ret);
            code = get.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldfld, items);
            code.Emit(OpCodes.Ret);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [box, given]).GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_1);
            if (by == "set") code.Emit(OpCodes.Call, set);
            else code.Emit(OpCodes.Stfld, items);
            code.Emit(OpCodes.Ldarg_0);
            if (by == "get") code.Emit(OpCodes.Call, get);
            else code.Emit(OpCodes.Ldfld, items);
            code.Emit(OpCodes.Callvirt, Count(Listed));
            code.Emit(OpCodes.Ret);
            return [box, user];
        });

    /// <summary>What two ways bring has to fit from both of them.</summary>
    [Theory]
    [InlineData("List", "int[]", "IReadOnlyCollection", null)]
    [InlineData("List", "null", "List", null)]
    [InlineData("List", "int[]", "List", Other)]
    [InlineData("int[]", "List", "List", Other)]
    [InlineData("List", "int[]", "int[]", Other)]
    [InlineData("object", "List", "List", Other)]
    [InlineData("object", "List", "IReadOnlyCollection", Other)]
    [InlineData("Memory", "null", "Memory", Other)]
    public void What_two_ways_bring_fits_from_both(string first, string second, string to, string? construct)
        => Check(construct, [Named(first), Named(second), typeof(bool)], (code, _) =>
        {
            Label other = code.DefineLabel(), end = code.DefineLabel();
            LocalBuilder variable = code.DeclareLocal(Named(to));
            code.Emit(OpCodes.Ldarg_2);
            code.Emit(OpCodes.Brtrue, other);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Br, end);
            code.MarkLabel(other);
            code.Emit(second == "null" ? OpCodes.Ldnull : OpCodes.Ldarg_1);
            code.MarkLabel(end);
            code.Emit(OpCodes.Stloc, variable);
            if (second == "null") code.Emit(OpCodes.Ldc_I4_1);
            else CountOf(code, Named(to), () => code.Emit(OpCodes.Ldloc, variable), () => code.Emit(OpCodes.Ldloca, variable));
        });

    /// <summary>One way is never taken. .NET does not look at it, and the type that the other one brings must not be forgotten.</summary>
    [Fact]
    public void Two_ways_bring_the_same_number_of_values()
        => Check(OtherDepth, [Numbers], static (code, _) =>
        {
            Label live = code.DefineLabel(), end = code.DefineLabel();
            LocalBuilder array = code.DeclareLocal(Numbers);
            code.Emit(OpCodes.Ldc_I4_0);
            code.Emit(OpCodes.Brfalse, live);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Br, end);
            code.MarkLabel(live);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Newobj, Whole(Part));
            code.MarkLabel(end);
            code.Emit(OpCodes.Stloc, array);
            code.Emit(OpCodes.Ldloc, array);
            code.Emit(OpCodes.Ldlen);
            code.Emit(OpCodes.Conv_I4);
        });

    /// <summary>The same where nothing is given back, so that nobody counts at the end how many values are left.</summary>
    [Fact]
    public void Two_ways_to_an_exception_bring_the_same_number_of_values()
        => Check(OtherDepth, [Numbers], static (code, _) =>
        {
            Label live = code.DefineLabel(), end = code.DefineLabel(), empty = code.DefineLabel();
            LocalBuilder array = code.DeclareLocal(Numbers);
            code.Emit(OpCodes.Ldc_I4_0);
            code.Emit(OpCodes.Brfalse, live);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Br, end);
            code.MarkLabel(live);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Newobj, Whole(Part));
            code.MarkLabel(end);
            code.Emit(OpCodes.Stloc, array);
            code.Emit(OpCodes.Ldloc, array);
            code.Emit(OpCodes.Ldlen);
            code.Emit(OpCodes.Brfalse, empty);
            code.Emit(OpCodes.Newobj, typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!);
            code.Emit(OpCodes.Throw);
            code.MarkLabel(empty);
            code.Emit(OpCodes.Newobj, typeof(NotSupportedException).GetConstructor(Type.EmptyTypes)!);
            code.Emit(OpCodes.Throw);
        });

    /// <summary>What an instruction names is what is in the array, or at the place.</summary>
    [Theory]
    [InlineData("ldelem", typeof(Memory<int>[]), typeof(Span<int>), Other)]
    [InlineData("ldelem", typeof(int[][]), typeof(Memory<int>), Other)]
    [InlineData("ldelem", typeof(Memory<int>[]), typeof(int[]), Other)]
    [InlineData("ldelem", typeof(List<int>[]), typeof(int[]), Other)]
    [InlineData("ldelem", typeof(int[][]), typeof(List<int>), Other)]
    [InlineData("ldelem", typeof(int[][]), typeof(IReadOnlyCollection<int>), Other)]
    [InlineData("ldelem", typeof(int[][]), typeof(int[]), null)]
    [InlineData("ldelem", typeof(int[]), typeof(uint), null)]
    [InlineData("ldelem.ref", typeof(Memory<int>[]), typeof(int[]), Other)]
    [InlineData("ldelem.ref", typeof(int[][]), typeof(List<int>), Other)]
    [InlineData("ldelem.ref", typeof(int[][]), typeof(IReadOnlyCollection<int>), null)]
    [InlineData("ldelem.i4", typeof(int[][]), typeof(int), Other)]
    [InlineData("ldelema", typeof(int[][]), typeof(Memory<int>), Other)]
    [InlineData("ldobj", typeof(int[]), typeof(Memory<int>), Other)]
    [InlineData("ldobj", typeof(Memory<int>), typeof(int[]), Other)]
    [InlineData("ldobj", typeof(Memory<int>), typeof(Memory<int>), "a reference to a Memory")]
    [InlineData("ldobj", typeof(int), typeof(uint), null)]
    [InlineData("initobj", typeof(int[]), typeof(Memory<int>), Other)]
    [InlineData("initobj", typeof(Memory<int>), typeof(int[]), Other)]
    [InlineData("stobj", typeof(int[]), typeof(Memory<int>), Other)]
    [InlineData("stobj", typeof(Memory<int>), typeof(Memory<int>), "a reference to a Memory")]
    [InlineData("stobj", typeof(int), typeof(int), null)]
    public void An_instruction_names_what_is_there(string instruction, Type there, Type named, string? construct)
        => Check(construct, [there, named], (code, _) =>
        {
            LocalBuilder variable = code.DeclareLocal(named);
            bool isInArray = instruction.StartsWith("ldelem", StringComparison.Ordinal);
            if (isInArray)
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_0);
            }
            else code.Emit(OpCodes.Ldarga_S, (byte)0);
            switch (instruction)
            {
                case "ldelem": code.Emit(OpCodes.Ldelem, named); break;
                case "ldelem.ref": code.Emit(OpCodes.Ldelem_Ref); break;
                case "ldelem.i4": code.Emit(OpCodes.Ldelem_I4); break;
                case "ldelema":
                    code.Emit(OpCodes.Ldelema, named);
                    code.Emit(OpCodes.Ldobj, named);
                    break;
                case "ldobj": code.Emit(OpCodes.Ldobj, named); break;
                case "initobj": code.Emit(OpCodes.Initobj, named); break;
                default:
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Stobj, named);
                    break;
            }
            if (instruction is not ("initobj" or "stobj")) code.Emit(OpCodes.Stloc, variable);
            code.Emit(OpCodes.Ldc_I4_1);
        });

    [Theory]
    [InlineData(typeof(Memory<int>[]), typeof(int[]), typeof(int[]), Other)]
    [InlineData(typeof(List<int>[]), typeof(List<int>), typeof(int[]), Other)]
    [InlineData(typeof(int[][]), typeof(List<int>), typeof(List<int>), Other)]
    [InlineData(typeof(List<int>[]), null, typeof(int[]), Other)]
    public void An_array_is_given_only_what_belongs_in_it(Type array, Type? named, Type given, string construct)
        => Check(construct, [array, given], (code, _) =>
        {
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4_0);
            code.Emit(OpCodes.Ldarg_1);
            if (named is null) code.Emit(OpCodes.Stelem_Ref);
            else code.Emit(OpCodes.Stelem, named);
            code.Emit(OpCodes.Ldc_I4_1);
        });

    /// <summary>.NET calls the method on the place that it is given, whatever the place is of.</summary>
    [Theory]
    [InlineData("a memory")]
    [InlineData("a span that is only read")]
    [InlineData("an array")]
    [InlineData("a span")]
    public void A_type_before_a_call_is_that_of_the_place(string what)
        => Check(Other, [Numbers, typeof(char[])], (code, _) =>
        {
            Type type = what switch { "a memory" => Kept, "a span" => Part, "an array" => Numbers, _ => typeof(ReadOnlySpan<char>) }, named = type == typeof(ReadOnlySpan<char>) ? typeof(Span<char>) : Part;
            LocalBuilder variable = code.DeclareLocal(type);
            code.Emit(named == Part ? OpCodes.Ldarg_0 : OpCodes.Ldarg_1);
            if (type != Numbers) code.Emit(OpCodes.Newobj, Whole(type));
            code.Emit(OpCodes.Stloc, variable);
            code.Emit(OpCodes.Ldloca, variable);
            code.Emit(OpCodes.Constrained, named);
            code.Emit(OpCodes.Callvirt, named.GetProperty("Length")!.GetMethod!);
        });

    /// <summary>A static constructor can be followed field by field. Each part of it ends with the instruction that writes the field.</summary>
    [Theory]
    [InlineData("Span", "a type with a static constructor")]
    [InlineData("Memory", "a static constructor with a value of another type than its variable")]
    [InlineData("int[]", null)]
    public void A_static_field_for_an_array_gets_one(string what, string? construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            FieldBuilder table = user.DefineField("Table", Numbers, FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            ILGenerator code = user.DefineTypeInitializer().GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_4);
            code.Emit(OpCodes.Newarr, typeof(int));
            if (what != "int[]") code.Emit(OpCodes.Newobj, Whole(what == "Span" ? Part : Kept));
            code.Emit(OpCodes.Stsfld, table);
            code.Emit(OpCodes.Ret);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), Type.EmptyTypes).GetILGenerator();
            code.Emit(OpCodes.Ldsfld, table);
            code.Emit(OpCodes.Ldlen);
            code.Emit(OpCodes.Conv_I4);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>A static constructor with a loop is followed step by step, and there each value has its own type. What the field says is asked all the same.</summary>
    [Theory]
    [InlineData(typeof(int[]), null)]
    [InlineData(typeof(byte[]), "a static constructor with a type with a static constructor")]
    [InlineData(typeof(long[]), "a static constructor with a type with a static constructor")]
    public void A_static_field_that_is_made_in_a_loop_gets_what_belongs_there(Type field, string? construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            FieldBuilder table = user.DefineField("Table", field, FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            MethodBuilder made = user.DefineMethod("Made", MethodAttributes.Private | MethodAttributes.Static, field, Type.EmptyTypes);
            ILGenerator code = made.GetILGenerator();
            LocalBuilder at = code.DeclareLocal(typeof(int)), values = code.DeclareLocal(Numbers);
            Label next = code.DefineLabel();
            code.Emit(OpCodes.Ldc_I4_4);
            code.Emit(OpCodes.Newarr, typeof(int));
            code.Emit(OpCodes.Stloc, values);
            code.MarkLabel(next);
            code.Emit(OpCodes.Ldloc, values);
            code.Emit(OpCodes.Ldloc, at);
            code.Emit(OpCodes.Ldloc, at);
            code.Emit(OpCodes.Stelem_I4);
            code.Emit(OpCodes.Ldloc, at);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Add);
            code.Emit(OpCodes.Stloc, at);
            code.Emit(OpCodes.Ldloc, at);
            code.Emit(OpCodes.Ldc_I4_4);
            code.Emit(OpCodes.Blt, next);
            code.Emit(OpCodes.Ldloc, values);
            code.Emit(OpCodes.Ret);
            code = user.DefineTypeInitializer().GetILGenerator();
            code.Emit(OpCodes.Call, made);
            code.Emit(OpCodes.Stsfld, table);
            code.Emit(OpCodes.Ret);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), Type.EmptyTypes).GetILGenerator();
            code.Emit(OpCodes.Ldsfld, table);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(field == typeof(byte[]) ? OpCodes.Ldelem_U1 : field == typeof(long[]) ? OpCodes.Ldelem_I8 : OpCodes.Ldelem_I4);
            code.Emit(OpCodes.Conv_I4);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>A span is no object, and .NET takes its first bytes for a reference to one.</summary>
    [Theory]
    [InlineData("castclass")]
    [InlineData("isinst")]
    [InlineData("unbox.any")]
    public void A_span_is_no_object(string instruction)
        => KeptDelegateTests.Check(Other, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            MethodBuilder helper = user.DefineMethod("LengthOf", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [Part]);
            ILGenerator code = helper.GetILGenerator();
            LocalBuilder variable = code.DeclareLocal(Part);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(instruction switch { "castclass" => OpCodes.Castclass, "isinst" => OpCodes.Isinst, _ => OpCodes.Unbox_Any }, Part);
            code.Emit(OpCodes.Stloc, variable);
            code.Emit(OpCodes.Ldloca, variable);
            code.Emit(OpCodes.Call, Count(Part));
            code.Emit(OpCodes.Ret);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [Numbers]).GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Newobj, Whole(Part));
            code.Emit(OpCodes.Call, helper);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>
    /// What is behind a <c>ReadOnlySpan&lt;T&gt;</c> may be a text or a table in the file of the program, where .NET ends the process, and only the one who made it knows. In C#, only <c>Unsafe</c> and <c>MemoryMarshal</c> can write there,
    /// and no model has these calls.
    /// </summary>
    [Theory]
    [InlineData("a number")]
    [InlineData("a number, in a loop")]
    [InlineData("all of an element")]
    [InlineData("nothing in an element")]
    [InlineData("in a called method")]
    [InlineData("in a called method that fails")]
    [InlineData("through a variable")]
    [InlineData("after its array has gone into an object")]
    public void Nothing_is_written_through_a_span_that_can_only_be_read(string way)
        => KeptDelegateTests.Check(ThroughReadOnly, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            MethodBuilder helper = user.DefineMethod("Put", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(byte).MakeByRefType()]);
            ILGenerator code = helper.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
            code.Emit(OpCodes.Stind_I1);
            if (way == "in a called method that fails")
            {
                code.Emit(OpCodes.Newobj, typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!);
                code.Emit(OpCodes.Throw);
            }
            else code.Emit(OpCodes.Ret);

            bool isMade = way == "after its array has gone into an object";
            TypeBuilder box = KeptDelegateTests.Class(module, "Box", false);
            FieldBuilder content = box.DefineField("Content", typeof(byte[]), FieldAttributes.Public);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [isMade ? box : Seen]).GetILGenerator();
            Label again = code.DefineLabel();
            LocalBuilder place = code.DeclareLocal(typeof(byte).MakeByRefType()), made = code.DeclareLocal(typeof(byte[])), seen = code.DeclareLocal(Seen);
            if (isMade) HandWrittenCodeTests.Write(code, [OpCodes.Ldc_I4_2, (OpCodes.Newarr, typeof(byte)), (OpCodes.Stloc, made), (OpCodes.Ldloc, made), (OpCodes.Newobj, Seen.GetConstructor([typeof(byte[])])!), (OpCodes.Stloc, seen)]);
            code.MarkLabel(again);
            if (isMade) code.Emit(OpCodes.Ldloca, seen);
            else code.Emit(OpCodes.Ldarga_S, (byte)0);
            code.Emit(OpCodes.Ldc_I4_0);
            code.Emit(OpCodes.Call, Seen.GetProperty("Item")!.GetMethod!);
            switch (way)
            {
                case "a number":
                    code.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
                    code.Emit(OpCodes.Stind_I1);
                    break;
                case "a number, in a loop":
                    code.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
                    code.Emit(OpCodes.Stind_I1);
                    code.Emit(OpCodes.Ldarga_S, (byte)0);
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Call, Seen.GetProperty("Item")!.GetMethod!);
                    code.Emit(OpCodes.Ldind_U1);
                    code.Emit(OpCodes.Brtrue, again);
                    break;
                case "all of an element":
                    code.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
                    code.Emit(OpCodes.Stobj, typeof(byte));
                    break;
                case "nothing in an element":
                    code.Emit(OpCodes.Initobj, typeof(byte));
                    break;
                case "after its array has gone into an object":
                    HandWrittenCodeTests.Write(code, [(OpCodes.Stloc, place), OpCodes.Ldarg_0, (OpCodes.Ldloc, made), (OpCodes.Stfld, content), (OpCodes.Ldloc, place), (OpCodes.Ldc_I4, 9), OpCodes.Stind_I1]);
                    break;
                case "through a variable":
                    code.Emit(OpCodes.Stloc, place);
                    code.Emit(OpCodes.Ldloc, place);
                    code.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
                    code.Emit(OpCodes.Stind_I1);
                    break;
                default:
                    code.Emit(OpCodes.Call, helper);
                    break;
            }
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Ret);
            return [box, user];
        });
}
