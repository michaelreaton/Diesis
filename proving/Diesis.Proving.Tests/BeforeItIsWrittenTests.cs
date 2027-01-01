// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using System.Text;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// What a constructor of a struct, or a method that .NET clears no variables for, does with an object that nobody has put there yet. Nobody knows which object that is: with <c>new</c> it is null, and where another struct was before it is
/// that one's. C# allows none of this, so the code is written here.
/// </summary>
public class BeforeItIsWrittenTests
{
    private static int _marked;

    /// <summary>The first use of a method of this struct counts.</summary>
    private readonly struct Marked(int[] marks)
    {
        static Marked() => _marked++;

        public int[] Marks { get; } = marks;
    }

    private static int MarksOf(Marked marked) => marked.Marks.Length;

    /// <summary>A property that only gives a field is read as the field itself. But its call can be what runs the static constructor of the struct, and then it is more than that.</summary>
    [Fact]
    public void A_property_that_can_run_a_static_constructor_is_not_read_as_its_field()
        => Assert.Equal("a type with a static constructor", Assert.Throws<NotModeledException>(static () => CompiledCodeTests.ModelsOf(typeof(BeforeItIsWrittenTests).Assembly.Location, $"{typeof(BeforeItIsWrittenTests).FullName}.{nameof(MarksOf)}")).Construct);

    private const string Unwritten = "a variable that is read before it is written", CopyOfText = "a copy of an interpolated text";
    private const TypeAttributes Struct = TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout;
    private static readonly Type Text = typeof(DefaultInterpolatedStringHandler);

    /// <summary>The constructor does something with the object in the field <c>Kept</c>, and then it puts a new one there. Only what comes after that has a model.</summary>
    [Theory]
    [InlineData("its field is written")]
    [InlineData("its struct is cleared")]
    [InlineData("its field is for out")]
    [InlineData("it is kept in a variable")]
    [InlineData("a property gives it")]
    [InlineData("a property gives it through a variable")]
    [InlineData("a property gives it after a static constructor")]
    [InlineData("a property of an interface gives it after a static constructor")]
    [InlineData("its struct is loaded and dropped")]
    [InlineData("its struct is loaded from its place and dropped")]
    [InlineData("its field is written through a reference")]
    [InlineData("its struct is made by a constructor")]
    [InlineData("its field is written", true)]
    [InlineData("a property gives it", true)]
    [InlineData("a property gives it through a variable", true)]
    [InlineData("a property gives it after a static constructor", true)]
    [InlineData("its struct is made by a constructor", true)]
    public void An_object_that_nobody_has_put_into_a_struct_is_not_used(string what, bool isAfter = false)
        => KeptDelegateTests.Check(isAfter ? null : Unwritten, "Use", module =>
        {
            TypeBuilder inner = module.DefineType("Written.Inner", Struct, typeof(ValueType)), box = KeptDelegateTests.Class(module, "Box", false), holder = module.DefineType("Written.Holder", Struct, typeof(ValueType)),
                user = KeptDelegateTests.Class(module, "User", false), giver = module.DefineType("Written.IGiver", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
            MethodBuilder asked = giver.DefineMethod("get_Given", MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.HideBySig, box, Type.EmptyTypes);
            FieldBuilder number = inner.DefineField("Number", typeof(int), FieldAttributes.Public), count = box.DefineField("Count", typeof(int), FieldAttributes.Public), part = box.DefineField("Part", inner, FieldAttributes.Public),
                kept = holder.DefineField("Kept", box, FieldAttributes.Public);
            ConstructorBuilder made = box.DefineDefaultConstructor(MethodAttributes.Public), ofInner = inner.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            ILGenerator code = ofInner.GetILGenerator();
            HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, number), OpCodes.Ret]);
            // Then the call of the property can be what runs it, so it is a call.
            if (what.EndsWith("after a static constructor", StringComparison.Ordinal)) holder.DefineTypeInitializer().GetILGenerator().Emit(OpCodes.Ret);
            bool isOfInterface = what.StartsWith("a property of an interface", StringComparison.Ordinal);
            if (isOfInterface) holder.AddInterfaceImplementation(giver);
            MethodBuilder give = holder.DefineMethod("get_Given", MethodAttributes.Public | (isOfInterface ? MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot | MethodAttributes.HideBySig : 0), box, Type.EmptyTypes), set = user.DefineMethod("Set", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(int).MakeByRefType()]);
            code = give.GetILGenerator();
            HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept)]);
            if (what == "a property gives it through a variable")
            {
                LocalBuilder result = code.DeclareLocal(box);
                Label end = code.DefineLabel();
                HandWrittenCodeTests.Write(code, [(OpCodes.Stloc, result), (OpCodes.Br_S, end)]);
                code.MarkLabel(end);
                HandWrittenCodeTests.Write(code, [(OpCodes.Ldloc, result)]);
            }
            code.Emit(OpCodes.Ret);
            set.DefineParameter(1, ParameterAttributes.Out, "to");
            HandWrittenCodeTests.Write(set.GetILGenerator(), [OpCodes.Ldarg_0, OpCodes.Ldc_I4_7, OpCodes.Stind_I4, OpCodes.Ret]);

            ConstructorBuilder constructor = holder.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            code = constructor.GetILGenerator();
            LocalBuilder before = code.DeclareLocal(box);
            object[] keep = [OpCodes.Ldarg_0, (OpCodes.Newobj, made), (OpCodes.Stfld, kept)];
            if (isAfter) HandWrittenCodeTests.Write(code, keep);
            HandWrittenCodeTests.Write(code, what switch
            {
                "its field is written" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), OpCodes.Ldarg_1, (OpCodes.Stfld, count)],
                "its struct is cleared" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), (OpCodes.Ldflda, part), (OpCodes.Initobj, inner)],
                "its field is for out" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), (OpCodes.Ldflda, count), (OpCodes.Call, set)],
                "it is kept in a variable" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), (OpCodes.Stloc, before)],
                "its struct is loaded and dropped" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), (OpCodes.Ldfld, part), OpCodes.Pop],
                "its struct is loaded from its place and dropped" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), (OpCodes.Ldflda, part), (OpCodes.Ldobj, inner), OpCodes.Pop],
                "its field is written through a reference" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), (OpCodes.Ldflda, count), OpCodes.Ldarg_1, OpCodes.Stind_I4],
                "its struct is made by a constructor" => [OpCodes.Ldarg_0, (OpCodes.Ldfld, kept), (OpCodes.Ldflda, part), OpCodes.Ldarg_1, (OpCodes.Call, ofInner)],
                "a property of an interface gives it after a static constructor" => [OpCodes.Ldarg_0, (OpCodes.Constrained, holder), (OpCodes.Callvirt, asked), OpCodes.Ldarg_1, (OpCodes.Stfld, count)],
                _ => [OpCodes.Ldarg_0, (OpCodes.Call, give), OpCodes.Ldarg_1, (OpCodes.Stfld, count)],
            });
            if (!isAfter) HandWrittenCodeTests.Write(code, keep);
            if (what == "it is kept in a variable") HandWrittenCodeTests.Write(code, [(OpCodes.Ldloc, before), OpCodes.Ldarg_1, (OpCodes.Stfld, count)]);
            code.Emit(OpCodes.Ret);
            code = KeptDelegateTests.Method(user, "Use", out _);
            LocalBuilder whole = code.DeclareLocal(holder);
            HandWrittenCodeTests.Write(code, [(OpCodes.Ldloca, whole), OpCodes.Ldarg_0, (OpCodes.Call, constructor), (OpCodes.Ldloca, whole), (OpCodes.Ldfld, kept), (OpCodes.Ldfld, count), OpCodes.Ret]);
            return [inner, box, giver, holder, user];
        });

    /// <summary>The constructor calls a property for a number that is there. Without optimization its result goes through a variable, and that changes nothing.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_property_gives_a_field_that_is_written_while_another_one_is_not(bool throughAVariable)
        => KeptDelegateTests.Check(null, "Use", module =>
        {
            TypeBuilder pair = module.DefineType("Written.Pair", Struct, typeof(ValueType)), user = KeptDelegateTests.Class(module, "User", false);
            FieldBuilder first = pair.DefineField("First", typeof(int), FieldAttributes.Public), second = pair.DefineField("Second", typeof(int), FieldAttributes.Public);
            MethodBuilder give = pair.DefineMethod("get_Given", MethodAttributes.Public, typeof(int), Type.EmptyTypes);
            ILGenerator code = give.GetILGenerator();
            HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Ldfld, first)]);
            if (throughAVariable)
            {
                LocalBuilder result = code.DeclareLocal(typeof(int));
                Label end = code.DefineLabel();
                HandWrittenCodeTests.Write(code, [(OpCodes.Stloc, result), (OpCodes.Br_S, end)]);
                code.MarkLabel(end);
                HandWrittenCodeTests.Write(code, [(OpCodes.Ldloc, result)]);
            }
            code.Emit(OpCodes.Ret);
            ConstructorBuilder constructor = pair.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            HandWrittenCodeTests.Write(constructor.GetILGenerator(), [OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, first), OpCodes.Ldarg_0, OpCodes.Ldarg_0, (OpCodes.Call, give), (OpCodes.Stfld, second), OpCodes.Ret]);
            HandWrittenCodeTests.Write(KeptDelegateTests.Method(user, "Use", out _), [OpCodes.Ldarg_0, (OpCodes.Newobj, constructor), (OpCodes.Ldfld, second), OpCodes.Ret]);
            return [pair, user];
        });

    /// <summary>With the jump at its end, a property can also go back to where it began. Then it gives nothing, and never ends.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_property_gives_its_field_only_when_it_ends(bool isBack)
        => KeptDelegateTests.Check(null, isBack ? "Dotnet.loop (fun (_ : Unit) =>" : ".value (BitVec.ofNat 32 x1.Numbers.size)", module =>
        {
            TypeBuilder shelf = KeptDelegateTests.Class(module, "Shelf", false), user = KeptDelegateTests.Class(module, "User", false);
            // As C# writes it where `#nullable` is switched on and no type has a `?`.
            shelf.SetCustomAttribute(new CustomAttributeBuilder(typeof(NullableContextAttribute).GetConstructor([typeof(byte)])!, [(byte)1]));
            FieldBuilder numbers = shelf.DefineField("Numbers", typeof(int[]), FieldAttributes.Public);
            MethodBuilder give = shelf.DefineMethod("get_Given", MethodAttributes.Public, typeof(int[]), Type.EmptyTypes);
            ILGenerator code = give.GetILGenerator();
            LocalBuilder result = code.DeclareLocal(typeof(int[]));
            Label start = code.DefineLabel(), end = code.DefineLabel();
            HandWrittenCodeTests.Write(code, [start, OpCodes.Ldarg_0, (OpCodes.Ldfld, numbers), (OpCodes.Stloc, result), (OpCodes.Br_S, isBack ? start : end), end, (OpCodes.Ldloc, result), OpCodes.Ret]);
            HandWrittenCodeTests.Write(user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [shelf]).GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Call, give), OpCodes.Ldlen, OpCodes.Conv_I4, OpCodes.Ret]);
            return [shelf, user];
        });

    /// <summary>The variable in which C# puts an interpolated text together has references in it. Before the constructor has run, they lead anywhere.</summary>
    [Theory]
    [InlineData("end", Unwritten)]
    [InlineData("literal", Unwritten)]
    [InlineData("value", Unwritten)]
    [InlineData("create", Unwritten)]
    [InlineData("for an exception", Unwritten)]
    [InlineData("begun on one way", Unwritten)]
    [InlineData("begun on one way to an exception", Unwritten)]
    [InlineData("begun on two of three ways", Unwritten)]
    [InlineData("begun on two of three ways, and used behind a question", Unwritten)]
    [InlineData("begun between two questions", Unwritten)]
    [InlineData("begun and doubled", CopyOfText)]
    [InlineData("begun and stored again", CopyOfText)]
    [InlineData("begun and loaded from its place", CopyOfText)]
    [InlineData("begun as a value", null)]
    [InlineData("begun at the end of a round", Unwritten)]
    [InlineData("begun", null)]
    [InlineData("begun for an exception", null)]
    [InlineData("begun on both ways", null)]
    [InlineData("begun on all three ways", null)]
    [InlineData("begun in each round", null)]
    [InlineData("begun before the rounds", null)]
    public void A_text_is_put_together_only_after_its_constructor(string way, string? construct)
    {
        foreach (bool isCleared in (bool[])[false, true])
            KeptDelegateTests.Check(construct, "Use", module =>
            {
                TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
                ILGenerator code = KeptDelegateTests.Method(user, "Use", out MethodBuilder method);
                method.InitLocals = isCleared;
                LocalBuilder text = code.DeclareLocal(Text), left = code.DeclareLocal(typeof(int)), copy = code.DeclareLocal(Text);
                Label other = code.DefineLabel(), end = code.DefineLabel(), again = code.DefineLabel(), later = code.DefineLabel();
                object[] begin = [(OpCodes.Ldloca, text), OpCodes.Ldc_I4_2, OpCodes.Ldc_I4_0, (OpCodes.Call, Text.GetConstructor([typeof(int), typeof(int)])!)],
                    literal = [(OpCodes.Ldloca, text), (OpCodes.Ldstr, "ab"), (OpCodes.Call, Text.GetMethod("AppendLiteral", [typeof(string)])!)], finish = [(OpCodes.Ldloca, text), (OpCodes.Call, Text.GetMethod("ToStringAndClear", Type.EmptyTypes)!)],
                    fail = [(OpCodes.Newobj, typeof(ArgumentException).GetConstructor([typeof(string)])!), OpCodes.Throw], result = [OpCodes.Ldarg_0, OpCodes.Ret],
                    next = [(OpCodes.Ldloc, left), OpCodes.Ldc_I4_1, OpCodes.Sub, (OpCodes.Stloc, left), (OpCodes.Ldloc, left), (OpCodes.Brtrue, again)];
                object[] made = [OpCodes.Ldc_I4_2, OpCodes.Ldc_I4_0, (OpCodes.Newobj, Text.GetConstructor([typeof(int), typeof(int)])!)], finishCopy = [(OpCodes.Ldloca, copy), (OpCodes.Call, Text.GetMethod("ToStringAndClear", Type.EmptyTypes)!)];
                switch (way)
                {
                    case "begun between two questions":
                        // Both lead to the same block. On the way around the second one, nothing has begun.
                        HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Brfalse, end), .. begin, OpCodes.Ldarg_0, OpCodes.Ldc_I4_1, (OpCodes.Beq, other), end, .. finish, OpCodes.Pop, .. result, other, .. result]);
                        break;
                    case "begun and doubled":
                        HandWrittenCodeTests.Write(code, [.. made, OpCodes.Dup, (OpCodes.Stloc, text), (OpCodes.Stloc, copy), .. finish, OpCodes.Pop, .. finishCopy, OpCodes.Pop, .. result]);
                        break;
                    case "begun and stored again":
                        HandWrittenCodeTests.Write(code, [.. begin, (OpCodes.Ldloc, text), (OpCodes.Stloc, copy), .. finish, OpCodes.Pop, .. finishCopy, OpCodes.Pop, .. result]);
                        break;
                    case "begun and loaded from its place":
                        HandWrittenCodeTests.Write(code, [.. begin, (OpCodes.Ldloca, text), (OpCodes.Ldobj, Text), (OpCodes.Stloc, copy), .. finish, OpCodes.Pop, .. finishCopy, OpCodes.Pop, .. result]);
                        break;
                    case "begun as a value":
                        HandWrittenCodeTests.Write(code, [.. made, (OpCodes.Stloc, text), .. finish, OpCodes.Pop, .. result]);
                        break;
                    case "end":
                        HandWrittenCodeTests.Write(code, [.. finish, OpCodes.Pop, .. result]);
                        break;
                    case "literal":
                        HandWrittenCodeTests.Write(code, [.. literal, .. begin, .. finish, OpCodes.Pop, .. result]);
                        break;
                    case "value":
                        MethodInfo append = Array.Find(Text.GetMethods(), static m => m is { Name: "AppendFormatted", IsGenericMethodDefinition: true } && m.GetParameters().Length == 1)!.MakeGenericMethod(typeof(int));
                        HandWrittenCodeTests.Write(code, [(OpCodes.Ldloca, text), OpCodes.Ldarg_0, (OpCodes.Call, append), .. begin, .. finish, OpCodes.Pop, .. result]);
                        break;
                    case "create":
                        HandWrittenCodeTests.Write(code, [(OpCodes.Call, typeof(CultureInfo).GetProperty("InvariantCulture")!.GetMethod!), (OpCodes.Ldloca, text), (OpCodes.Call, typeof(string).GetMethod("Create", [typeof(IFormatProvider), Text.MakeByRefType()])!), OpCodes.Pop, .. result]);
                        break;
                    case "for an exception":
                        HandWrittenCodeTests.Write(code, [.. finish, .. fail]);
                        break;
                    case "begun":
                        HandWrittenCodeTests.Write(code, [.. begin, .. literal, .. finish, OpCodes.Pop, .. result]);
                        break;
                    case "begun for an exception":
                        HandWrittenCodeTests.Write(code, [.. begin, .. literal, .. finish, .. fail]);
                        break;
                    case "begun on one way" or "begun on one way to an exception" or "begun on both ways":
                        HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Brfalse, other), .. begin, (OpCodes.Br, end)]);
                        code.MarkLabel(other);
                        if (way == "begun on both ways") HandWrittenCodeTests.Write(code, begin);
                        code.MarkLabel(end);
                        HandWrittenCodeTests.Write(code, way == "begun on one way to an exception" ? [.. finish, .. fail] : [.. finish, OpCodes.Pop, .. result]);
                        break;
                    case "begun on two of three ways" or "begun on two of three ways, and used behind a question" or "begun on all three ways":
                        // A call that can fail on each way keeps them apart until they meet.
                        object[] ask = [OpCodes.Ldarg_0, (OpCodes.Call, typeof(Math).GetMethod("Abs", [typeof(int)])!), OpCodes.Pop];
                        HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Brfalse, other), OpCodes.Ldarg_0, OpCodes.Ldc_I4_1, (OpCodes.Beq, again), .. begin, .. ask, (OpCodes.Br, end), other, .. begin, .. ask, (OpCodes.Br, end), again, .. ask]);
                        if (way == "begun on all three ways") HandWrittenCodeTests.Write(code, begin);
                        HandWrittenCodeTests.Write(code, way.EndsWith("question", StringComparison.Ordinal) ? [end, OpCodes.Ldarg_0, (OpCodes.Brfalse, later), .. ask, later, .. finish, OpCodes.Pop, .. result] : [end, .. finish, OpCodes.Pop, .. result]);
                        break;
                    default:
                        HandWrittenCodeTests.Write(code, [OpCodes.Ldc_I4_3, (OpCodes.Stloc, left)]);
                        if (way == "begun before the rounds") HandWrittenCodeTests.Write(code, begin);
                        code.MarkLabel(again);
                        if (way == "begun in each round") HandWrittenCodeTests.Write(code, begin);
                        HandWrittenCodeTests.Write(code, [.. literal]);
                        if (way == "begun at the end of a round") HandWrittenCodeTests.Write(code, begin);
                        HandWrittenCodeTests.Write(code, [.. next, .. result]);
                        break;
                }
                return [user];
            });
    }

    /// <summary>The same in the constructor of an exception of your own, which has no model: its code is asked whether it does nothing but write a text.</summary>
    [Theory]
    [InlineData("begun", true)]
    [InlineData("begun on both ways", true)]
    [InlineData("not begun", false)]
    [InlineData("begun on one way", false)]
    [InlineData("a copy of one that has begun", false)]
    [InlineData("a copy of one that has not begun", false)]
    [InlineData("a copy of one that has begun on one way", false)]
    [InlineData("a copy of one that has begun on the other way", false)]
    public void The_constructor_of_an_exception_puts_its_text_together_only_after_it_has_begun(string way, bool hasBegun)
        => KeptDelegateTests.Check(hasBegun ? null : "an exception with a type of its own", "Use", module =>
        {
            TypeBuilder fault = module.DefineType("Written.Fault", TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Sealed, typeof(Exception)), user = KeptDelegateTests.Class(module, "User", false);
            ConstructorBuilder constructor = fault.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            constructor.InitLocals = false;
            ILGenerator code = constructor.GetILGenerator();
            LocalBuilder text = code.DeclareLocal(Text), other = code.DeclareLocal(Text);
            Label otherwise = code.DefineLabel(), end = code.DefineLabel();
            object[] begin = [(OpCodes.Ldloca, text), OpCodes.Ldc_I4_2, OpCodes.Ldc_I4_0, (OpCodes.Call, Text.GetConstructor([typeof(int), typeof(int)])!)];
            HandWrittenCodeTests.Write(code, way switch
            {
                "begun" => begin,
                "begun on both ways" => [OpCodes.Ldarg_1, (OpCodes.Brfalse, otherwise), .. begin, (OpCodes.Br, end), otherwise, .. begin, end],
                "begun on one way" => [OpCodes.Ldarg_1, (OpCodes.Brfalse, end), .. begin, end],
                "a copy of one that has begun" => [.. begin, (OpCodes.Ldloc, text), (OpCodes.Stloc, other)],
                "a copy of one that has not begun" => [(OpCodes.Ldloc, other), (OpCodes.Stloc, text)],
                "a copy of one that has begun on one way" => [OpCodes.Ldarg_1, (OpCodes.Brfalse, otherwise), .. begin, (OpCodes.Ldloc, text), (OpCodes.Br, end), otherwise, (OpCodes.Ldloc, other), end, (OpCodes.Stloc, text)],
                "a copy of one that has begun on the other way" => [OpCodes.Ldarg_1, (OpCodes.Brfalse, otherwise), (OpCodes.Ldloc, other), (OpCodes.Br, end), otherwise, .. begin, (OpCodes.Ldloc, text), end, (OpCodes.Stloc, text)],
                _ => [],
            });
            HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Ldloca, text), (OpCodes.Ldstr, "ab"), (OpCodes.Call, Text.GetMethod("AppendLiteral", [typeof(string)])!), (OpCodes.Ldloca, text), (OpCodes.Call, Text.GetMethod("ToStringAndClear", Type.EmptyTypes)!),
                (OpCodes.Call, typeof(Exception).GetConstructor([typeof(string)])!), OpCodes.Ret]);
            HandWrittenCodeTests.Write(KeptDelegateTests.Method(user, "Use", out _), [OpCodes.Ldarg_0, (OpCodes.Newobj, constructor), OpCodes.Throw]);
            return [fault, user];
        });

    /// <summary>The comparison with .NET gives each <c>out</c> parameter something else than zeros first. A model that takes what was there for zeros would not be noticed otherwise.</summary>
    [Theory]
    [InlineData(typeof(int?))]
    [InlineData(typeof((int?, bool?)))]
    [InlineData(typeof(KeyValuePair<int, long?>))]
    [InlineData(typeof(DateTimeOffset))]
    [InlineData(typeof(Int128))]
    [InlineData(typeof(UInt128))]
    [InlineData(typeof(Half))]
    [InlineData(typeof(Guid))]
    [InlineData(typeof(DateOnly))]
    [InlineData(typeof(TimeOnly))]
    [InlineData(typeof(Rune))]
    [InlineData(typeof(Index))]
    [InlineData(typeof(Range))]
    [InlineData(typeof(Vector3))]
    [InlineData(typeof(Matrix4x4))]
    [InlineData(typeof(Complex))]
    public void What_was_there_before_is_not_zero(Type type)
    {
        object before = SameObjects.Before(type)!;
        // A `T?` with a value comes as that value.
        Assert.Equal(Nullable.GetUnderlyingType(type) ?? type, before.GetType());
        Assert.NotEqual(Nullable.GetUnderlyingType(type) is null ? RuntimeHelpers.GetUninitializedObject(type) : null, before);
        foreach (FieldInfo field in type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic))
            if (Nullable.GetUnderlyingType(type) is null && type.IsGenericType) Assert.NotEqual(Nullable.GetUnderlyingType(field.FieldType) is null ? RuntimeHelpers.GetUninitializedObject(field.FieldType) : null, field.GetValue(before));
    }
}
