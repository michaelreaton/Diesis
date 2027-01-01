// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

internal sealed partial class ClassesGiven
{
    /// <summary>Where an object can come from.</summary>
    private enum From
    {
        /// <summary>From anywhere.</summary>
        Anywhere,

        /// <summary>It is null.</summary>
        Null,

        /// <summary>It is made here: <see cref="Shape.Made"/>.</summary>
        Made,

        /// <summary>What an argument has when the method begins.</summary>
        Argument,

        /// <summary>What was written to a variable, the arguments first: <see cref="Shape.Variables"/>.</summary>
        Variable,

        /// <summary>What a call gives: <see cref="Shape.Calls"/>.</summary>
        Result,

        /// <summary>What stands in a field: <see cref="Shape.Fields"/>.</summary>
        Field,

        /// <summary>No object, but the place of a field.</summary>
        PlaceOfField,

        /// <summary>No object, but the place of a variable.</summary>
        PlaceOfVariable,

        /// <summary>No object, but the code of a method: <see cref="Shape.Codes"/>.</summary>
        Code,

        /// <summary>What stands in an array for a type parameter. Who chooses the type has put it there.</summary>
        OfParameter,
    }

    private readonly record struct Origin(From Kind, int Number = 0);

    /// <summary>A call with where each thing that it is given comes from.</summary>
    private sealed record Site(int Offset, ILOpCode Operation, EntityHandle Method, EntityHandle? Constrained, Origin[][] Given);

    /// <summary>What the code of a method says of the objects that go through it. Types are as the file names them, so one shape is enough for all types that stand for the type parameters.</summary>
    /// <param name="Returned">What it returns.</param>
    /// <param name="Variables">What is written to each argument and then to each local. The order of the writes is not looked at.</param>
    /// <param name="Made">The instructions that make an object, and what they name.</param>
    /// <param name="Calls">The calls.</param>
    /// <param name="Fields">The fields that it names.</param>
    /// <param name="Stores">What is written to which field.</param>
    /// <param name="Codes">The methods whose code is given to a delegate.</param>
    private sealed record Shape(Origin[] Returned, Origin[][] Variables, (ILOpCode Operation, EntityHandle Type, Origin[] From)[] Made, Site[] Calls, EntityHandle[] Fields, (EntityHandle Field, Origin[] Value)[] Stores, EntityHandle[] Codes);

    private static readonly Origin[] s_anywhere = [new Origin(From.Anywhere)];

    /// <summary>Goes through the code of a method once, from the top to the end.</summary>
    /// <exception cref="NotModeledException">The code cannot be read.</exception>
    private static Shape ShapeOf(CodeAssembly assembly, CilMethod method)
    {
        MethodBodyBlock body = assembly.BodyAt(method.Address);
        List<CilInstruction> code = CilCode.Read(body.GetILReader(), method.Display);
        int arguments = method.Signature.ParameterTypes.Length + (method.IsStatic ? 0 : 1);
        int locals = code.Select(static i => i.Operation is ILOpCode.Ldloc_s or ILOpCode.Ldloc or ILOpCode.Ldloca_s or ILOpCode.Ldloca or ILOpCode.Stloc_s or ILOpCode.Stloc ? (int)i.Operand + 1 : 4).DefaultIfEmpty(0).Max();
        var variables = new HashSet<Origin>[arguments + locals];
        for (int i = 0; i < variables.Length; i++) variables[i] = i < arguments ? [new Origin(From.Argument, i)] : [];
        var returned = new HashSet<Origin>();
        var made = new List<(ILOpCode, EntityHandle, Origin[])>();
        var calls = new List<Site>();
        var fields = new List<EntityHandle>();
        var stores = new List<(EntityHandle, Origin[])>();
        var codes = new List<EntityHandle>();
        // With which stack a jump comes to an instruction.
        var at = new Dictionary<int, Origin[][]>();
        foreach (ExceptionRegion region in body.ExceptionRegions)
        {
            at[region.HandlerOffset] = region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter ? [s_anywhere] : [];
            if (region.Kind == ExceptionRegionKind.Filter) at[region.FilterOffset] = [s_anywhere];
        }
        var depths = new Dictionary<int, int>();
        var stack = new List<Origin[]>();
        bool isReached = true;
        for (int i = 0; i < code.Count; i++)
        {
            CilInstruction now = code[i];
            if (at.TryGetValue(now.Offset, out Origin[][]? comes)) stack = !isReached ? [.. comes] : comes.Length == stack.Count ? [.. stack.Zip(comes, Both)] : throw Damaged(method);
            else if (!isReached) stack = [];
            depths[now.Offset] = stack.Count;
            Step(now, i);
            foreach (int target in now.IsBranch ? [(int)now.Operand] : now.Targets)
            {
                Origin[][] goes = now.Operation is ILOpCode.Leave or ILOpCode.Leave_s ? [] : [.. stack];
                // No compiler goes back with something on the stack. What stands there would have to be looked at again.
                if (target <= now.Offset)
                {
                    if (goes.Length > 0 || depths.GetValueOrDefault(target) > 0) throw Damaged(method);
                }
                else at[target] = at.TryGetValue(target, out Origin[][]? before) ? before.Length == goes.Length ? [.. before.Zip(goes, Both)] : throw Damaged(method) : goes;
            }
            isReached = now.FallsThrough;
        }
        return new Shape([.. returned], [.. variables.Select(static v => v.ToArray())], [.. made], [.. calls], [.. fields], [.. stores], [.. codes]);

        void Step(CilInstruction now, int i)
        {
            switch (now.Operation)
            {
                case ILOpCode.Dup:
                    Push(stack.Count > 0 ? stack[^1] : throw Damaged(method));
                    return;
                case ILOpCode.Ldnull:
                    Push([new Origin(From.Null)]);
                    return;
                case ILOpCode.Ldstr:
                    Push([Make(now, default)]);
                    return;
                case ILOpCode.Ldftn:
                    codes.Add(CilStack.TokenOf(now));
                    Push([new Origin(From.Code, codes.Count - 1)]);
                    return;
                case ILOpCode.Ldelem when IsParameter(CilStack.TokenOf(now)):
                    Pop();
                    PopObject();
                    Push([new Origin(From.OfParameter)]);
                    return;
                case ILOpCode.Newarr:
                    Pop();
                    Push([Make(now, CilStack.TokenOf(now))]);
                    return;
                case ILOpCode.Box:
                {
                    Origin[] of = PopObject();
                    Push([Make(now, CilStack.TokenOf(now), of)]);
                    return;
                }
                case ILOpCode.Castclass or ILOpCode.Unbox_any:
                {
                    Origin[] of = PopObject();
                    Push([Make(now, CilStack.TokenOf(now), of)]);
                    return;
                }
                case ILOpCode.Isinst:
                {
                    Origin[] of = PopObject();
                    Push([Make(now, CilStack.TokenOf(now), of), new Origin(From.Null)]);
                    return;
                }
                case ILOpCode.Ldfld:
                    PopPlace();
                    Push([Field(now, From.Field)]);
                    return;
                case ILOpCode.Ldflda:
                    PopPlace();
                    Push([Field(now, From.PlaceOfField)]);
                    return;
                case ILOpCode.Ldsfld:
                    Push([Field(now, From.Field)]);
                    return;
                case ILOpCode.Ldsflda:
                    Push([Field(now, From.PlaceOfField)]);
                    return;
                case ILOpCode.Stfld or ILOpCode.Stsfld:
                    stores.Add((CilStack.TokenOf(now), PopObject()));
                    if (now.Operation == ILOpCode.Stfld) PopPlace();
                    return;
                case ILOpCode.Ldtoken:
                    // Whoever has the name of a field can write there.
                    if (FieldNamedBy(assembly, now) is not null) stores.Add((CilStack.TokenOf(now), s_anywhere));
                    Push(s_anywhere);
                    return;
                case ILOpCode.Initobj:
                    foreach (Origin to in Pop()) Store(to, [new Origin(From.Null)]);
                    return;
                case ILOpCode.Ldind_ref or ILOpCode.Ldobj:
                    Push(Pop() is [{ Kind: From.PlaceOfField or From.PlaceOfVariable } from] ? [At(from)] : s_anywhere);
                    return;
                case ILOpCode.Stind_ref or ILOpCode.Stobj:
                {
                    Origin[] value = PopObject();
                    foreach (Origin to in Pop()) Store(to, value);
                    return;
                }
                case ILOpCode.Ret:
                    if (stack.Count > 0) returned.UnionWith(PopObject());
                    return;
                case ILOpCode.Calli or ILOpCode.Jmp:
                    throw Damaged(method);
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    Call(now, i);
                    return;
            }
            if (CilStack.LocalOf(now) is { } local) Variable(arguments + local, now);
            else if (CilStack.ArgumentOf(now) is { } argument) Variable(argument, now);
            else
            {
                (int takes, int puts) = CilStack.Of(assembly, now);
                for (int k = 0; k < takes; k++) PopObject();
                for (int k = 0; k < puts; k++) Push(s_anywhere);
            }
        }

        void Variable(int number, CilInstruction now)
        {
            if (number >= variables.Length) throw Damaged(method);
            if (CilStack.IsStore(now.Operation)) variables[number].UnionWith(PopObject());
            else if (now.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s)
            {
                Push([new Origin(From.PlaceOfVariable, number)]);
            }
            else Push([new Origin(From.Variable, number)]);
        }

        void Call(CilInstruction now, int i)
        {
            (int takes, int puts) = CilStack.Of(assembly, now);
            EntityHandle token = CilStack.TokenOf(now);
            var given = new Origin[takes][];
            for (int k = takes - 1; k >= 0; k--) given[k] = Pop();
            // Some methods do with the place of a field nothing but what an instruction does.
            if (given.Length > 0 && given[0] is [{ Kind: From.PlaceOfField or From.PlaceOfVariable } of] && WhatIsDoneTo(assembly, token) is { } done)
            {
                for (int k = 1; k < given.Length; k++) GiveAway(given[k]);
                if (done != Access.Reads) Store(of, given[1]);
                if (puts > 0) Push([At(of)]);
                return;
            }
            if (given is [[{ Kind: From.PlaceOfField or From.PlaceOfVariable } resized], _] && IsResize(assembly, token))
            {
                Store(resized, [Make(now with { Operation = ILOpCode.Newarr }, token)]);
                calls.Add(new Site(now.Offset, now.Operation, token, null, given));
                return;
            }
            foreach (Origin[] one in given) GiveAway(one);
            if (now.Operation == ILOpCode.Newobj) Push([Make(now, token, given is [_, [{ Kind: From.Code }] code] ? code : null)]);
            else if (puts > 0) Push([new Origin(From.Result, calls.Count)]);
            calls.Add(new Site(now.Offset, now.Operation, token, CilStack.TypeBefore(code, i) is { } type ? CilStack.TokenOf(type) : null, given));
        }

        bool IsParameter(EntityHandle type) => type.Kind == HandleKind.TypeSpecification && CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, type, CilContext.None)) is { Kind: CilTypeKind.Other, Element: null };

        Origin Make(CilInstruction now, EntityHandle type, Origin[]? from = null)
        {
            made.Add((now.Operation, type, from ?? []));
            return new Origin(From.Made, made.Count - 1);
        }

        Origin Field(CilInstruction now, From kind)
        {
            fields.Add(CilStack.TokenOf(now));
            return new Origin(kind, fields.Count - 1);
        }

        void Push(Origin[] one) => stack.Add(one);

        Origin[] Pop()
        {
            if (stack.Count == 0) throw Damaged(method);
            Origin[] top = stack[^1];
            stack.RemoveAt(stack.Count - 1);
            return top;
        }

        // What is no place. A place that goes anywhere else than to the instructions above can be written to by anybody.
        Origin[] PopObject()
        {
            Origin[] top = Pop();
            GiveAway(top);
            return Array.Exists(top, static o => o.Kind is From.PlaceOfField or From.PlaceOfVariable) ? s_anywhere : top;
        }

        // The place of a struct, of which one field is named. Each field of it is looked at by itself.
        void PopPlace() => Pop();

        void GiveAway(Origin[] one)
        {
            foreach (Origin to in one) Store(to, s_anywhere);
        }

        void Store(Origin to, Origin[] value)
        {
            if (to.Kind == From.PlaceOfField) stores.Add((fields[to.Number], value));
            else if (to.Kind == From.PlaceOfVariable) variables[to.Number].UnionWith(value);
        }

        static Origin At(Origin place) => new(place.Kind == From.PlaceOfField ? From.Field : From.Variable, place.Number);
    }

    private static Origin[] Both(Origin[] a, Origin[] b) => ReferenceEquals(a, b) ? a : [.. a.Union(b)];

    private static NotModeledException Damaged(CilMethod method) => new("code of which the stack cannot be followed", method.Display);

    private enum Access { Reads, Writes, ReadsAndWrites }

    /// <summary>What a method of <c>Interlocked</c> or <c>Volatile</c> does to the place that it is given first. It writes only what it is given second.</summary>
    private static Access? WhatIsDoneTo(CodeAssembly assembly, EntityHandle token)
    {
        return NameInNet(assembly, token) switch
        {
            ("System.Threading.Volatile", "Read") => Access.Reads,
            ("System.Threading.Volatile", "Write") => Access.Writes,
            ("System.Threading.Interlocked", "Exchange" or "CompareExchange") => Access.ReadsAndWrites,
            _ => null,
        };
    }

    /// <summary>Whether a call is <c>Array.Resize</c>. It writes a new array of the same type to the place that it is given first, or leaves the one that is there.</summary>
    private static bool IsResize(CodeAssembly assembly, EntityHandle token) => token.Kind == HandleKind.MethodSpecification && NameInNet(assembly, token) is ("System.Array", "Resize");

    /// <summary>The type and the name of a method when it is one of the core library of .NET, and its type has no type arguments.</summary>
    private static (string Type, string Name)? NameInNet(CodeAssembly assembly, EntityHandle token)
    {
        if (token.Kind == HandleKind.MethodSpecification) token = assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method;
        StringHandle name;
        EntityHandle type;
        if (token.Kind == HandleKind.MemberReference)
        {
            MemberReference reference = assembly.Metadata.GetMemberReference((MemberReferenceHandle)token);
            (name, type) = (reference.Name, reference.Parent);
        }
        else
        {
            MethodDefinition definition = assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)token);
            (name, type) = (definition.Name, definition.GetDeclaringType());
        }
        if (type.Kind == HandleKind.TypeSpecification || !assembly.IsOfCoreLib(type)) return null;
        return (assembly.NameOf(type), assembly.Metadata.GetString(name));
    }
}
