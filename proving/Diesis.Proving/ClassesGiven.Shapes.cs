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

        /// <summary>No object, but the name of a type, a method or a field that the code has.</summary>
        Token,

        /// <summary>What stands in an element of an array: <see cref="Shape.Arrays"/>.</summary>
        Element,

        /// <summary>No object, but the place of an element.</summary>
        PlaceOfElement,

        /// <summary>What stands at a place that is not known by its name alone: <see cref="Shape.Behind"/>.</summary>
        Behind,

        /// <summary>What a call has written to a place that it was given: <see cref="Shape.Lent"/>.</summary>
        Written,
    }

    /// <summary>
    /// What else is done with an object than to read and to write what is in it. Then there can be others who do that. What is none of these is no use, as when it is compared with null.
    /// </summary>
    [Flags]
    private enum Uses
    {
        None = 0,

        /// <summary>The method returns it.</summary>
        Returned = 1,

        /// <summary>It is written to a field: <see cref="Shape.Stores"/>.</summary>
        Stored = 2,

        /// <summary>Anything else, and all that is done with the place where it stands.</summary>
        Other = 4,

        /// <summary>A call is given it: <see cref="Shape.Calls"/>.</summary>
        Called = 8,

        /// <summary>It gets another type: <see cref="Shape.Made"/>.</summary>
        Cast = 16,

        /// <summary>It is written to an element of an array: <see cref="Shape.Elements"/>.</summary>
        InArray = 32,

        /// <summary>A call writes the elements of another array to it: <see cref="Shape.Copies"/>.</summary>
        Filled = 64,
    }

    private readonly record struct Origin(From Kind, int Number = 0);

    /// <summary>A call with where each thing that it is given comes from.</summary>
    private sealed record Site(int Number, int Offset, ILOpCode Operation, EntityHandle Method, EntityHandle? Constrained, Origin[][] Given);

    /// <summary>What the code of a method says of the objects that go through it. Types are as the file names them, so one shape is enough for all types that stand for the type parameters.</summary>
    /// <param name="Returned">What it returns.</param>
    /// <param name="Variables">What is written to each argument and then to each local. The order of the writes is not looked at.</param>
    /// <param name="Made">The instructions that make an object, what they name, and where they are.</param>
    /// <param name="Calls">The calls.</param>
    /// <param name="Fields">The fields that it names, and in what. A static field is in nothing.</param>
    /// <param name="Stores">What is written to which field, and in what.</param>
    /// <param name="Codes">The methods whose code is given to a delegate. For a static one of an interface also the type whose own method it is.</param>
    /// <param name="Arrays">The arrays of which an element is read or named.</param>
    /// <param name="Elements">What is written to an element of which array.</param>
    /// <param name="Behind">What can stand at a place that came from somewhere.</param>
    /// <param name="Lent">The calls that are given a place, and as which argument.</param>
    /// <param name="Through">What is written to the place that an argument is, for each of them.</param>
    /// <param name="Used">What else is done with what comes from somewhere.</param>
    /// <param name="Empty">Which of the objects that it makes are arrays without an element.</param>
    /// <param name="Copies">From which array a call writes elements to which other one. They stand in <paramref name="Elements"/> as well.</param>
    private sealed record Shape(Origin[] Returned, Origin[][] Variables, (ILOpCode Operation, EntityHandle Type, Origin[] From, int Offset)[] Made, Site[] Calls, (EntityHandle Token, Origin[] On)[] Fields, (EntityHandle Field, Origin[] On, Origin[] Value)[] Stores, (EntityHandle Method, EntityHandle? Constrained)[] Codes,
        Origin[][] Arrays, (Origin[] Array, Origin[] Value)[] Elements, Origin[][] Behind, (int Call, int Argument)[] Lent, Origin[][] Through, Dictionary<Origin, Uses> Used, HashSet<int> Empty, (Origin[] From, Origin[] To)[] Copies)
    {
        /// <summary>What comes from some places, without the variables and the places between them.</summary>
        public Origin[] Ends(Origin[] of)
        {
            if (!Array.Exists(of, static o => o.Kind is From.Variable or From.Behind)) return of;
            var found = new HashSet<Origin>();
            var open = new Stack<Origin>(of);
            while (open.TryPop(out Origin one)) if (found.Add(one)) foreach (Origin next in one.Kind switch { From.Variable => Variables[one.Number], From.Behind => Behind[one.Number], _ => [] }) open.Push(next);
            return [.. found.Where(static o => o.Kind is not (From.Variable or From.Behind))];
        }
    }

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
        var made = new List<(ILOpCode, EntityHandle, Origin[], int)>();
        var calls = new List<Site>();
        var fields = new List<(EntityHandle, Origin[])>();
        var stores = new List<(EntityHandle, Origin[], Origin[])>();
        var codes = new List<(EntityHandle Method, EntityHandle? Constrained)>();
        var arrays = new List<Origin[]>();
        var elements = new List<(Origin[], Origin[])>();
        var behind = new List<Origin[]>();
        var lent = new List<(int, int)>();
        var empty = new HashSet<int>();
        var copies = new List<(Origin[], Origin[])>();
        // What is written to a place that is in a variable, which can have more places in it before the end.
        var later = new List<(Origin[] To, Origin[] Value)>();
        HashSet<Origin>[] through = [.. Enumerable.Range(0, arguments).Select(static _ => new HashSet<Origin>())];
        var used = new Dictionary<Origin, Uses>();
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
        foreach ((Origin[] to, Origin[] value) in later) foreach (Origin place in EndsOf(to, variables)) Store(place, value);
        // Who has a variable has what is in it, and who has a place what stands there.
        var open = new Stack<(Origin, Uses)>(used.Where(static u => u.Key.Kind is From.Variable or From.Behind).Select(static u => (u.Key, u.Value)));
        while (open.TryPop(out (Origin One, Uses How) next))
        {
            foreach (Origin one in next.One.Kind == From.Behind ? EndsOf(behind[next.One.Number], variables).Select(At) : EndsOf([next.One], variables).Select(static o => IsPlace(o) ? At(o) : o))
            {
                if ((used.GetValueOrDefault(one) & next.How) == next.How) continue;
                Use(one, next.How);
                if (one.Kind is From.Variable or From.Behind) open.Push((one, next.How));
            }
        }
        return new Shape([.. returned], [.. variables.Select(static v => v.ToArray())], [.. made], [.. calls], [.. fields], [.. stores], [.. codes],
            [.. arrays], [.. elements], [.. behind.Select(b => EndsOf(b, variables).Select(At).Distinct().ToArray())], [.. lent], [.. through.Select(static t => t.ToArray())], used, empty, [.. copies]);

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
                    codes.Add((CilStack.TokenOf(now), CilStack.TypeBefore(code, i) is { } whose ? CilStack.TokenOf(whose) : null));
                    Push([new Origin(From.Code, codes.Count - 1)]);
                    return;
                case ILOpCode.Ldelem or ILOpCode.Ldelem_ref or ILOpCode.Ldelema:
                    Pop();
                    arrays.Add(Pop());
                    Push([new Origin(now.Operation == ILOpCode.Ldelema ? From.PlaceOfElement : From.Element, arrays.Count - 1)]);
                    return;
                case ILOpCode.Stelem or ILOpCode.Stelem_ref:
                {
                    Origin[] value = PopObject(Uses.InArray);
                    Pop();
                    elements.Add((Pop(), value));
                    return;
                }
                case ILOpCode.Pop or ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                    Pop();
                    return;
                case ILOpCode.Ldlen or ILOpCode.Ceq or ILOpCode.Cgt_un:
                    if (now.Operation != ILOpCode.Ldlen) Pop();
                    Pop();
                    Push(s_anywhere);
                    return;
                case ILOpCode.Newarr:
                    Pop();
                    // Nobody jumps there with another length.
                    if (i > 0 && code[i - 1] is { Operation: ILOpCode.Ldc_i4_0 } or { Operation: ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s, Operand: 0 } && !code.Exists(c => (c.IsBranch && c.Operand == now.Offset) || c.Targets.Contains(now.Offset))) empty.Add(made.Count);
                    Push([Make(now, CilStack.TokenOf(now))]);
                    return;
                case ILOpCode.Box:
                {
                    Origin[] of = PopObject(Uses.Cast);
                    Push([Make(now, CilStack.TokenOf(now), of)]);
                    return;
                }
                case ILOpCode.Castclass or ILOpCode.Unbox_any:
                {
                    Origin[] of = PopObject(Uses.Cast);
                    Push([Make(now, CilStack.TokenOf(now), of)]);
                    return;
                }
                case ILOpCode.Isinst:
                {
                    Origin[] of = PopObject(Uses.Cast);
                    Push([Make(now, CilStack.TokenOf(now), of), new Origin(From.Null)]);
                    return;
                }
                case ILOpCode.Ldfld:
                    Push([Field(now, From.Field, PopPlace())]);
                    return;
                case ILOpCode.Ldflda:
                    Push([Field(now, From.PlaceOfField, PopPlace())]);
                    return;
                case ILOpCode.Ldsfld:
                    Push([Field(now, From.Field, [])]);
                    return;
                case ILOpCode.Ldsflda:
                    Push([Field(now, From.PlaceOfField, [])]);
                    return;
                case ILOpCode.Stfld or ILOpCode.Stsfld:
                {
                    Origin[] value = PopObject(Uses.Stored);
                    stores.Add((CilStack.TokenOf(now), now.Operation == ILOpCode.Stfld ? PopPlace() : [], value));
                    return;
                }
                case ILOpCode.Ldtoken:
                    // Whoever has the name of a field can write there.
                    if (FieldNamedBy(assembly, now) is not null) stores.Add((CilStack.TokenOf(now), s_anywhere, s_anywhere));
                    Push([new Origin(From.Token)]);
                    return;
                case ILOpCode.Initobj:
                    Write(Pop(), [new Origin(From.Null)]);
                    return;
                case ILOpCode.Ldind_ref or ILOpCode.Ldobj:
                    Push(StandsAt(Pop()));
                    return;
                case ILOpCode.Stind_ref or ILOpCode.Stobj:
                {
                    Origin[] value = PopObject();
                    Write(Pop(), value);
                    return;
                }
                case ILOpCode.Ret:
                    if (stack.Count > 0) returned.UnionWith(PopObject(Uses.Returned));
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
            // A variable can have a place in it. What is written there is looked for at the end.
            if (CilStack.IsStore(now.Operation)) variables[number].UnionWith(Pop());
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
            // Some methods do with a place nothing but what an instruction does.
            if (given.Length > 0 && WhatIsDoneTo(assembly, token) is { } done)
            {
                // Where the place is the one of a field, this is the same as to write to the field.
                for (int k = 1; k < given.Length; k++) GiveAway(given[k], k == 1 && Array.TrueForAll(given[0], static o => o.Kind == From.PlaceOfField) ? Uses.Stored : Uses.Other);
                if (done != Access.Reads) Write(given[0], given[1]);
                if (puts > 0) Push(StandsAt(given[0]));
                return;
            }
            if (given is [[{ Kind: From.PlaceOfField or From.PlaceOfVariable } resized], _] && IsResize(assembly, token))
            {
                Store(resized, [Make(now with { Operation = ILOpCode.Newarr }, token)]);
                calls.Add(new Site(calls.Count, now.Offset, now.Operation, token, null, given));
                return;
            }
            EntityHandle? constrained = CilStack.TypeBefore(code, i) is { } type ? CilStack.TokenOf(type) : null;
            Uses[] how = WhatIsDoneToArrays(assembly, token, given.Length);
            if (how is [_, Uses.InArray, ..]) elements.Add((given[0], given[1]));
            if (Array.IndexOf(how, Uses.Filled) is >= 0 and var filled)
            {
                arrays.Add(given[0]);
                elements.Add((given[filled], [new Origin(From.Element, arrays.Count - 1)]));
                copies.Add((given[0], given[filled]));
            }
            for (int k = 0; k < given.Length; k++)
            {
                // The object that stands there is called, and nobody puts another one there.
                if (k == 0 && constrained is not null) given[0] = StandsAt(given[0]);
                foreach (Origin one in given[k]) Use(one, how[k]);
                if (!Array.Exists(given[k], static o => IsPlace(o) || o.Kind == From.Variable)) continue;
                lent.Add((calls.Count, k + (now.Operation == ILOpCode.Newobj ? 1 : 0)));
                Write(given[k], [new Origin(From.Written, lent.Count - 1)]);
            }
            if (now.Operation == ILOpCode.Newobj) Push([Make(now, token, given is [_, [{ Kind: From.Code }] code] ? code : null)]);
            else if (puts > 0) Push([new Origin(From.Result, calls.Count)]);
            calls.Add(new Site(calls.Count, now.Offset, now.Operation, token, constrained, given));
        }

        Origin Make(CilInstruction now, EntityHandle type, Origin[]? from = null)
        {
            made.Add((now.Operation, type, from ?? [], now.Offset));
            return new Origin(From.Made, made.Count - 1);
        }

        Origin Field(CilInstruction now, From kind, Origin[] on)
        {
            fields.Add((CilStack.TokenOf(now), on));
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
        Origin[] PopObject(Uses how = Uses.Other)
        {
            Origin[] top = Pop();
            GiveAway(top, how);
            return Array.Exists(top, IsPlace) ? s_anywhere : top;
        }

        // The place of a struct, of which one field is named. Each field of it is looked at by itself.
        Origin[] PopPlace() => Pop();

        void GiveAway(Origin[] one, Uses how = Uses.Other)
        {
            foreach (Origin to in one) Use(to, how);
            Write(one, s_anywhere);
        }

        void Use(Origin one, Uses how)
        {
            if (IsPlace(one)) (one, how) = (At(one), Uses.Other);
            if (one.Kind is From.Made or From.Result or From.Field or From.Argument or From.Variable or From.Behind) used[one] = used.GetValueOrDefault(one) | how;
        }

        void Write(Origin[] to, Origin[] value)
        {
            if (Array.Exists(to, static o => o.Kind == From.Variable)) later.Add((to, value));
            else foreach (Origin one in to) Store(one, value);
        }

        void Store(Origin to, Origin[] value)
        {
            if (to.Kind == From.PlaceOfField) stores.Add((fields[to.Number].Item1, fields[to.Number].Item2, value));
            else if (to.Kind == From.PlaceOfVariable) variables[to.Number].UnionWith(value);
            else if (to.Kind == From.PlaceOfElement) elements.Add((arrays[to.Number], value));
            else if (to.Kind == From.Argument) through[to.Number].UnionWith(value);
        }

        Origin[] StandsAt(Origin[] places)
        {
            if (places is [var only] && IsPlace(only)) return [At(only)];
            behind.Add(places);
            return [new Origin(From.Behind, behind.Count - 1)];
        }
    }

    private static bool IsPlace(Origin one) => one.Kind is From.PlaceOfField or From.PlaceOfVariable or From.PlaceOfElement;

    /// <summary>What stands at a place.</summary>
    private static Origin At(Origin place) => place.Kind switch
    {
        From.PlaceOfField => new Origin(From.Field, place.Number),
        From.PlaceOfVariable => new Origin(From.Variable, place.Number),
        From.PlaceOfElement => new Origin(From.Element, place.Number),
        _ => new Origin(From.Anywhere),
    };

    /// <summary>What can be in some variables, as a place.</summary>
    private static Origin[] EndsOf(Origin[] of, IReadOnlyList<IReadOnlyCollection<Origin>> variables)
    {
        if (!Array.Exists(of, static o => o.Kind == From.Variable)) return of;
        var found = new HashSet<Origin>();
        var open = new Stack<Origin>(of);
        while (open.TryPop(out Origin one)) if (found.Add(one) && one.Kind == From.Variable) foreach (Origin next in variables[one.Number]) open.Push(next);
        return [.. found.Where(static o => o.Kind != From.Variable)];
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

    /// <summary>
    /// What a call does with each thing that it is given. Some methods of <c>Array</c> only read an array, or put its elements in another order. What they call gets elements, and never the array. Others write one value to all elements, or those of the
    /// first array to another one.
    /// </summary>
    private static Uses[] WhatIsDoneToArrays(CodeAssembly assembly, EntityHandle token, int count)
    {
        var how = new Uses[count];
        Array.Fill(how, Uses.Called);
        if (NameInNet(assembly, token) is not ("System.Array", var name)) return how;
        switch (name)
        {
            case "Clear" or "IndexOf" or "LastIndexOf" or "BinarySearch" or "Reverse" or "Sort" or "Exists" or "Find" or "FindAll" or "FindIndex" or "FindLast" or "FindLastIndex" or "ForEach" or "TrueForAll" or "ConvertAll"
                or "GetLength" or "GetLongLength" or "GetLowerBound" or "GetUpperBound" or "get_Length" or "get_LongLength" or "get_Rank":
                how[0] = Uses.None;
                break;
            case "Fill":
                (how[0], how[1]) = (Uses.None, Uses.InArray);
                break;
            case "Copy" or "ConstrainedCopy" or "CopyTo":
                (how[0], how[count == 5 ? 2 : 1]) = (Uses.None, Uses.Filled);
                break;
        }
        return how;
    }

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
