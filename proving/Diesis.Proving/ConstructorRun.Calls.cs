// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// The methods of a program are followed, and so are those of .NET that have code of their own. For the few that end in the runtime itself, or whose code is long and whose answer is plain, the answer is
/// written down here.
/// </remarks>
internal sealed partial class ConstructorRun
{
    /// <summary>The functions of <c>Math</c> for <c>double</c> that give a number for every number, and never an exception.</summary>
    private static readonly HashSet<string> NeverFailingFunctions =
    [
        "Abs", "Acos", "Asin", "Atan", "Atan2", "Cbrt", "Ceiling", "Cos", "Cosh", "Exp", "Floor", "Log", "Log10", "Log2", "Pow", "Round", "Sin", "Sinh", "Sqrt", "Tan", "Tanh", "Truncate",
    ];

    /// <summary>Makes an object or struct.</summary>
    private object? New(CodeAssembly from, CilMethod called, object?[] given)
    {
        CilType declared = TypeOf(called);
        if (CodeTypes.IsDelegate(called.Assembly, called.DeclaringType))
        {
            // .NET refuses to make a delegate that would call a method of an object on null. A static method needs no object.
            if (given is not [var target, Code { Method: var method }] || (target is null && !method.IsStatic)) throw Refuse("a delegate that may have no object");
            GiveAway(target);
            return Made(new Other(KnownType.TryFrom(from, declared)));
        }
        if (NewOfNet(from, called, declared, given) is { } known) return known;
        RequireReady(called);
        KnownType made = KnownType.TryFrom(from, declared) ?? throw Refuse($"an object of the type {declared.Text}");
        if (CodeTypes.IsStruct(called.Assembly, called.DeclaringType))
        {
            object? value = NewThing(made, isObject: false);
            Follow(called, [new Place(declared, () => value, v => value = Written(value, v), null), .. given]);
            return value;
        }
        if (made.IsAbstract) throw Refuse("an object of an abstract class");
        Thing thing = NewThing(made, isObject: true);
        Follow(called, [thing, .. given]);
        return thing;
    }

    private object Made(object made)
    {
        _made.Add(made);
        return made;
    }

    private static CilType TypeOf(CilMethod called)
    {
        CilType type = CodeTypes.AsInSignature(called.Assembly.Types.GetTypeFromDefinition(called.Assembly.Metadata, called.DeclaringType, 0));
        return called.Context.OfType.Count == 0 ? type : called.Assembly.Types.GetGenericInstantiation(type, [.. called.Context.OfType]);
    }

    /// <summary>The name of a method of .NET, without its types. Null for one of anybody else: what a program puts in the place of a name of .NET is not .NET's.</summary>
    private static string? NameOf(CilMethod called)
        => called.Assembly.Name is "System.Private.CoreLib" or "System.Runtime.Numerics" or "System.Collections" or "System.Collections.Concurrent"
            ? $"{CodeTypes.WithoutNumbers(called.Assembly.NameOf(called.DeclaringType))}.{(called.IsConstructor ? "new" : called.Name)}" : null;

    private object? NewOfNet(CodeAssembly from, CilMethod called, CilType declared, object?[] given)
    {
        if (NameOf(called) is not { } name) return null;
        if (NumberOf(called, given) is { } number) return number;
        switch (name)
        {
            case "System.Collections.Generic.Dictionary.new" when IsPlainKey(called.Context.OfType[0]):
                if (given is [] or [int and >= 0 and <= MostSteps]) return Made(new Keys(KnownType.TryFrom(from, declared)!, Plain(called.Context.OfType[0]), false));
                if (given is [OfTexts same] && called.Context.OfType[0].Is(PrimitiveTypeCode.String)) return Made(new Keys(KnownType.TryFrom(from, declared)!, called.Context.OfType[0], same.IgnoresCase));
                break;
            case "System.Collections.Generic.List.new" or "System.Collections.Generic.HashSet.new" when given is [int and >= 0 and <= MostSteps]:
                return Made(new Other(KnownType.TryFrom(from, declared)));
        }
        object?[] seen = AsForNet(given);
        return StaticFields.NeverFails(from, called, seen) ? Made(new Other(KnownType.TryFrom(from, declared)) { Comparing = StaticFields.ComparingOf(called, seen) }) : null;
    }

    /// <summary>What is given to a method of .NET, as <see cref="StaticFields.NeverFails(CodeAssembly, CilMethod, object?[])"/> asks for it. Whatever is an array may be kept there.</summary>
    private static object?[] AsForNet(object?[] given)
    {
        foreach (object? one in given) GiveAway(one);
        return [.. given.Select(static g => g is null or int or string ? g : g is OfTexts ? StaticFields.Comparing.AsDotnet : g is Other { Comparing: { } how } ? how : new object())];
    }

    /// <summary>Whether a dictionary with such keys asks nobody but .NET whether two of them are one.</summary>
    private static bool IsPlainKey(CilType type) => Plain(type) is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.String or (>= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.UInt64) };

    /// <summary>Runs a method that a call names.</summary>
    /// <returns>What it gives, or anything when it gives nothing.</returns>
    private object? Call(CodeAssembly from, CilInstruction instruction, CilContext context, CilMethod called, object?[] given, CilType? constrained)
    {
        if (constrained is not null)
        {
            if (called.IsStatic) throw Refuse("a static method of an interface");
            if (given[0] is not Place place) throw Refuse("a place that is not known");
            if (IsForObjects(constrained)) given[0] = Known(place.Read());
            else return Run(CilMethod.ResolveIn(constrained, from, CilStack.TokenOf(instruction), context), given);
        }
        // `base..ctor` calls it without an object being asked for.
        if (!called.IsStatic && given[0] is null) throw Refuse("a call on null");
        if (OfNet(from, called, given, out object? answer)) return answer;
        if (instruction.Operation == ILOpCode.Callvirt && called.IsVirtual)
        {
            if (given[0] is not Thing { IsObject: true } self) throw Refuse($"the method {called.Display} of an object that is not known");
            called = CodeTypes.IsInterface(called.Assembly, called.DeclaringType)
                ? CilMethod.ResolveIn(self.Type.ToCilType(), from, CilStack.TokenOf(instruction), context, isExactly: true)
                : VirtualMethods.On(self.Type.Assembly!, self.Type.Handle, [.. self.Type.Arguments.Select(static a => a.ToCilType())], called) ?? throw Refuse("a virtual method that the class does not have");
        }
        return Run(called, given);
    }

    private object? Run(CilMethod called, object?[] given)
    {
        // With an object, the static constructor of its class has run before.
        if (called.IsStatic || called.IsConstructor || CodeTypes.IsStruct(called.Assembly, called.DeclaringType)) RequireReady(called);
        return Follow(called, given);
    }

    /// <summary>Without this mark, a call runs the static constructor of the type first.</summary>
    private void RequireReady(CilMethod called)
    {
        TypeDefinition definition = called.Assembly.Metadata.GetTypeDefinition(called.DeclaringType);
        if ((definition.Attributes & TypeAttributes.BeforeFieldInit) == 0 && !IsOwn(called.Assembly, called.DeclaringType, called.Context.OfType)) RunOf(called.Assembly, called.DeclaringType, called.Context.OfType);
    }

    /// <summary>What a method of .NET gives whose code is not followed.</summary>
    /// <returns>Whether there is an answer.</returns>
    private bool OfNet(CodeAssembly from, CilMethod called, object?[] given, out object? answer)
    {
        answer = null;
        if (NameOf(called) is not { } name) return false;
        // Of a base class, for an object that is there already. That is no new object, and its fields are known.
        if (called.IsConstructor) return name == "System.Object.new";
        if (NumberOf(called, given) is { } number)
        {
            answer = number;
            return true;
        }
        switch (name)
        {
            case "System.Runtime.CompilerServices.RuntimeHelpers.InitializeArray" when given is [Items filled, EntityHandle { Kind: HandleKind.FieldDefinition } data] && _made.Contains(filled):
                Fill(from, filled, (FieldDefinitionHandle)data);
                NoteChange(filled);
                return true;
            case "System.ArgumentNullException.ThrowIfNull" when given.Length == 2 && given[0] is not Place && IsTrue(given[0]):
                return true;
            case "System.Array.get_Length" when given is [Items items]:
                answer = items.All.Length;
                return true;
            // Everybody has the same one for a type, in this field. Nobody can change it.
            case "System.Array.Empty" when called.Assembly.TryFindType("System.Array.EmptyArray`1", out TypeDefinitionHandle keeper):
                FieldDefinitionHandle kept = called.Assembly.Metadata.GetTypeDefinition(keeper).GetFields().Single();
                answer = RunOf(called.Assembly, keeper, called.TypeArguments).StaticOf(called.Assembly, kept, called.TypeArguments).Value;
                return true;
            case "System.String.get_Length" when given is [string text]:
                answer = text.Length;
                return true;
            case "System.String.get_Chars" when given is [string letters, int at] && at >= 0 && at < letters.Length:
                answer = (int)letters[at];
                return true;
            case "System.String.op_Equality" or "System.String.op_Inequality" when given is [null or string, null or string]:
                answer = ((string?)given[0] == (string?)given[1]) == (called.Name == "op_Equality") ? 1 : 0;
                return true;
            // Two texts, letter by letter. With a third thing given it is another question.
            case "System.String.Equals" when given is [null or string, null or string] && called.Signature.ParameterTypes[^1].Is(PrimitiveTypeCode.String):
                answer = (string?)given[0] == (string?)given[1] ? 1 : 0;
                return true;
            case "System.Math.Min" or "System.Math.Max":
                answer = LeastOrMost(called, given);
                return answer is not null;
            case "System.Type.GetTypeFromHandle" when given is [OfType one]:
                answer = one;
                return true;
            case "System.Type.op_Equality" when given is [OfType a, OfType b]:
                answer = a.Type.Equals(b.Type) ? 1 : 0;
                return true;
            case "System.Type.op_Inequality" when given is [OfType a, OfType b]:
                answer = a.Type.Equals(b.Type) ? 0 : 1;
                return true;
            case "System.Type.get_IsValueType" when given is [OfType one]:
                answer = one.Type.IsValueType ? 1 : 0;
                return true;
            // They ask the type for its own way to compare only when somebody compares.
            case "System.Collections.Generic.EqualityComparer.get_Default" or "System.Collections.Generic.Comparer.get_Default":
                answer = new Other(null) { Comparing = StaticFields.Comparing.AsDotnet };
                return true;
            case "System.StringComparer.get_Ordinal" or "System.StringComparer.get_OrdinalIgnoreCase":
                answer = new OfTexts(called.Name == "get_OrdinalIgnoreCase");
                return true;
            // A key that is there already ends `Add` with an exception.
            case "System.Collections.Generic.Dictionary.Add" or "System.Collections.Generic.IDictionary.Add" when given is [Keys keys, var key, var value]:
                RequireMine(keys);
                GiveAway(value);
                return keys.Add(key) ?? false ? true : throw Refuse("a key that may be there already");
            case "System.Collections.Generic.Dictionary.set_Item" or "System.Collections.Generic.IDictionary.set_Item" when given is [Keys keys, var key, var value]:
                RequireMine(keys);
                GiveAway(value);
                return keys.Add(key) is not null ? true : throw Refuse("a key that is not known");
            case "System.Collections.Generic.List.Add" when given is [Other list, var added]:
                RequireMine(list);
                GiveAway(added);
                return true;
            case "System.Numerics.BitOperations.PopCount" or "System.Numerics.BitOperations.LeadingZeroCount" or "System.Numerics.BitOperations.TrailingZeroCount" or "System.Numerics.BitOperations.Log2"
                or "System.Numerics.BitOperations.RotateLeft" or "System.Numerics.BitOperations.RotateRight":
                answer = OfBits(called.Name, given);
                return answer is not null;
        }
        if (name.StartsWith("System.Math.", StringComparison.Ordinal) && NeverFailingFunctions.Contains(called.Name) && given.All(static g => KindOf(g) == NumberKind.Double))
        {
            answer = new SomeNumber(NumberKind.Double);
            return true;
        }
        // Of an object whose fields are known, the code is followed: what it does to them is not known here. A class of the program that is a list has them, and so has a set that was made in another way than those above.
        if (!called.IsStatic && given[0] is Thing) return false;
        // To put something into a collection that another type has would change it.
        if (!called.IsStatic && given[0] is Other of) RequireMine(of);
        object?[] seen = AsForNet(given);
        if (!StaticFields.NeverFails(from, called, seen)) return false;
        answer = called.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean) ? new SomeNumber(NumberKind.Int) : new Other(null) { Comparing = StaticFields.ComparingOf(called, seen) };
        return true;
    }

    /// <summary>The smaller or the larger one of two whole numbers. A number without a sign has the same bits here as one with it.</summary>
    private static object? LeastOrMost(CilMethod called, object?[] given)
    {
        bool isLeast = called.Name == "Min";
        switch (called.Signature.ParameterTypes[0].Primitive, given)
        {
            case (PrimitiveTypeCode.UInt32, [int a, int b]): return (uint)a < (uint)b == isLeast ? a : b;
            case (PrimitiveTypeCode.UInt64, [long a, long b]): return (ulong)a < (ulong)b == isLeast ? a : b;
            case (>= PrimitiveTypeCode.SByte and <= PrimitiveTypeCode.Int32, [int a, int b]): return a < b == isLeast ? a : b;
            case (PrimitiveTypeCode.Int64, [long a, long b]): return a < b == isLeast ? a : b;
            default: return null;
        }
    }

    private static object? OfBits(string name, object?[] given) => (name, given) switch
    {
        ("PopCount", [int n]) => (object)BitOperations.PopCount((uint)n),
        ("PopCount", [long n]) => BitOperations.PopCount((ulong)n),
        ("LeadingZeroCount", [int n]) => BitOperations.LeadingZeroCount((uint)n),
        ("LeadingZeroCount", [long n]) => BitOperations.LeadingZeroCount((ulong)n),
        ("TrailingZeroCount", [int n]) => BitOperations.TrailingZeroCount(n),
        ("TrailingZeroCount", [long n]) => BitOperations.TrailingZeroCount(n),
        ("Log2", [int n]) => BitOperations.Log2((uint)n),
        ("Log2", [long n]) => BitOperations.Log2((ulong)n),
        ("RotateLeft", [int n, int by]) => (int)BitOperations.RotateLeft((uint)n, by),
        ("RotateLeft", [long n, int by]) => (long)BitOperations.RotateLeft((ulong)n, by),
        ("RotateRight", [int n, int by]) => (int)BitOperations.RotateRight((uint)n, by),
        ("RotateRight", [long n, int by]) => (long)BitOperations.RotateRight((ulong)n, by),
        _ => null,
    };

    /// <summary>A <c>decimal</c> or <c>BigInteger</c> that is made of what is known.</summary>
    private Exactly? NumberOf(CilMethod called, object?[] given)
    {
        string[] types = [.. called.Signature.ParameterTypes.Select(static p => p.Text)];
        if (called is { TypeName: "System.Decimal", IsConstructor: true, Assembly.Name: "System.Private.CoreLib" })
        {
            decimal? made = (types, given) switch
            {
                (["int"], [int n]) => n,
                (["uint"], [int n]) => (uint)n,
                (["long"], [long n]) => n,
                (["ulong"], [long n]) => (ulong)n,
                (["int", "int", "int", "bool", "byte"], [int low, int middle, int high, int isNegative, int scale and >= 0 and <= 28]) => new decimal(low, middle, high, isNegative != 0, (byte)scale),
                _ => null,
            };
            return made is { } exact ? new Exactly(fields.ConstantOf(ModelType.Decimal, exact)) : null;
        }
        if (called.TypeName != "System.Numerics.BigInteger" || called.Assembly.Name != "System.Runtime.Numerics") return null;
        BigInteger? big = (called.Name, types, given) switch
        {
            ("get_Zero", _, _) => BigInteger.Zero,
            ("get_One", _, _) => BigInteger.One,
            ("get_MinusOne", _, _) => BigInteger.MinusOne,
            (".ctor" or "op_Implicit", ["int" or "sbyte" or "short" or "byte" or "ushort"], [int n]) => n,
            (".ctor" or "op_Implicit", ["uint"], [int n]) => (uint)n,
            (".ctor" or "op_Implicit", ["long"], [long n]) => n,
            (".ctor" or "op_Implicit", ["ulong"], [long n]) => (ulong)n,
            (".ctor", ["System.Decimal"], [Exactly { Value: var known }]) when ModelRunner.OfConstant(known) is decimal real => new BigInteger(real),
            _ => null,
        };
        return big is { } number ? new Exactly(fields.ConstantOf(ModelType.BigInteger, number)) : null;
    }

    // ---- types ----------------------------------------------------------------------------

    /// <summary>Whether something that is there has a type. Null when that is not known.</summary>
    private bool? Is(object value, KnownType wanted)
    {
        // There is no object of the type `int?`: what has a value is an `int` in an object, and .NET says yes to it.
        if (wanted is { IsNullable: true, Arguments: [var some] }) wanted = some;
        if (wanted.IsCore("System.Object")) return true;
        KnownType? type = value switch
        {
            Thing { IsObject: true } thing => thing.Type,
            Boxed boxed => boxed.Type,
            Other other => other.Type,
            Keys keys => keys.Type,
            string => KnownType.TryFrom(home, new CilType(CilTypeKind.Primitive, "string") { Primitive = PrimitiveTypeCode.String }),
            Items items => KnownType.TryFrom(home, new CilType(CilTypeKind.Array, items.Element.Text + "[]") { Element = items.Element }),
            _ => null,
        };
        if (type is null) return null;
        if (type.Equals(wanted)) return true;
        // An array can be one of other types, too, and a type with `in` or `out` can stand for another one.
        if (type.IsArray || wanted.IsArray) return null;
        var seen = new HashSet<KnownType>();
        var open = new Stack<KnownType>([type]);
        while (open.TryPop(out KnownType? one))
        {
            if (one.Equals(wanted)) return true;
            if (!seen.Add(one)) continue;
            if (BaseOf(one) is { } below) open.Push(below);
            var context = new CilContext([.. one.Arguments.Select(static a => a.ToCilType())], []);
            foreach (InterfaceImplementationHandle handle in one.Definition.GetInterfaceImplementations())
            {
                if (KnownType.TryFrom(one.Assembly!, CilMethod.TypeAt(one.Assembly!, one.Assembly!.Metadata.GetInterfaceImplementation(handle).Interface, context)) is not { } listed) return null;
                open.Push(listed);
            }
        }
        return wanted.IsInterface && wanted.IsGenericType ? null : false;
    }
}
