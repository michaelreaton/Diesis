// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Says whether it is certain that a <c>NullReferenceException</c> comes where the code uses an object that is null, when something behind it can fail in another way.</summary>
/// <remarks>
/// <para>
/// By C#, <c>o.Count += values[i]</c> reads <c>o.Count</c> first. When <c>o</c> is null and <c>i</c> is outside, both can fail. On x64, .NET may throw the exception of the right side first: its compiler puts the read and the
/// write together, and the read comes late (reported as dotnet/runtime#140140). It does not matter whether both stand in one statement. With the place of a field, as in <c>o.Position.X = values[i]</c> and <c>ref o.Count</c>, .NET 10 does it, too
/// (dotnet/runtime#125124 and #125343, repaired in .NET 11). A model has to hold wherever the method runs, so which of the two exceptions comes is not certain.
/// </para>
/// <para>
/// So this follows the code from the use of null on. It says yes when nothing can fail in another way before the object is looked at for certain: where a place in it was taken, that is the first read or write there; where a
/// field was read, it is at once, unless what was read comes back into the same field, and something between can fail. An earlier use of the object does not make a later one certain, so each of them is looked at. Methods
/// that are called are followed, too. Behind a question whether a value is null, as in <c>o?.Count</c> and <c>if (o != null)</c>, it is known on each way what the answer was. What is not known here is taken as what can fail.
/// </para>
/// </remarks>
internal sealed class NullBesideOthers
{
    /// <summary>What the code has done with the object that is null.</summary>
    private enum Stage
    {
        /// <summary>Nothing.</summary>
        Before,

        /// <summary>It has used the object, by a call of one of its methods or for a field, and the next use counts as well.</summary>
        Asked,

        /// <summary>It has the place of a field, and has not read or written there.</summary>
        HasPlace,

        /// <summary>It has read a field.</summary>
        HasRead,

        /// <summary>It has read a field, and then something could fail in another way.</summary>
        CouldFail,
    }

    [Flags]
    private enum Kinds
    {
        None = 0,

        /// <summary>It may be null.</summary>
        Null = 1,

        /// <summary>It may be something else than null, and than a place in the object that is null.</summary>
        Other = 2,

        /// <summary>It may be a place in the object that is null.</summary>
        Place = 4,

        /// <summary>It may come from what was read there.</summary>
        WasRead = 8,

        /// <summary>It is a number above 0, and not too large for the length of an array.</summary>
        IsPositive = 16,

        /// <summary>It may be a place in any field.</summary>
        Anywhere = 32,

        /// <summary>It is 0, false or <c>null</c>, and stands in the code.</summary>
        IsZero = 64,

        /// <summary>It is the object of the method, or null in its place.</summary>
        IsThis = 128,

        /// <summary>It is a <c>float</c> or a <c>double</c>. A division of such never fails.</summary>
        IsFloat = 256,

        /// <summary>It is an object that the code has made, or a place in it. So it is never the one that is null.</summary>
        IsNew = 512,
    }

    /// <summary>What is said of a value only when it is so on all ways.</summary>
    private const Kinds OnAllWays = Kinds.IsPositive | Kinds.IsZero | Kinds.IsThis | Kinds.IsFloat | Kinds.IsNew;

    private readonly record struct Field(CodeAssembly Assembly, FieldDefinitionHandle Handle);

    /// <summary>What is known of a value.</summary>
    /// <param name="Is">What it may be.</param>
    /// <param name="In">For a place: the field of an object in which it is.</param>
    /// <param name="Variable">For the place of a variable of this method: its number. Else -1.</param>
    /// <param name="Id">Two with the same number are the same value. 0 when nothing is known about that.</param>
    /// <param name="Asks">For a number that is true exactly when a value is null: the <paramref name="Id"/> of that value. For one that is true exactly when it is not null: the same below 0. Else 0.</param>
    private readonly record struct Value(Kinds Is, Field? In = null, int Variable = -1, int Id = 0, int Asks = 0)
    {
        public bool Has(Kinds kinds) => (Is & kinds) != 0;

        public bool IsOnlyNull => (Is & (Kinds.Null | Kinds.Other | Kinds.Place)) == Kinds.Null;

        /// <summary>Whether it is null or a place in the object that is null, whatever way the code has taken.</summary>
        public bool IsOfNull => Has(Kinds.Null | Kinds.Place) && !Has(Kinds.Other);
    }

    private static readonly Value Other = new(Kinds.Other);

    private sealed record State(Value[] Stack, Value[] Variables)
    {
        public bool HasWhatWasRead => Stack.Any(static v => v.Has(Kinds.WasRead)) || Variables.Any(static v => v.Has(Kinds.WasRead));

        /// <summary>The same, when a number stands for a new value from now on.</summary>
        public State Without(int id) => Changed(v => v.Id == id || Math.Abs(v.Asks) == id, v => v with { Id = v.Id == id ? 0 : v.Id, Asks = Math.Abs(v.Asks) == id ? 0 : v.Asks });

        /// <summary>The same with a number for the topmost value, when it may be null and has none.</summary>
        public State WithNumber(int id) => Stack is [.., { Id: 0 } top] && top.Has(Kinds.Null) ? this with { Stack = [.. Stack[..^1], top with { Id = id }] } : this;

        /// <summary>The same, when it is known whether a value is null.</summary>
        public State Where(int id, bool isNull)
            => Changed(v => v.Id == id && v.Has(Kinds.Null) && v.Has(Kinds.Other), v => v with { Is = v.Is & ~(isNull ? Kinds.Other | Kinds.Place : Kinds.Null) });

        private State Changed(Func<Value, bool> which, Func<Value, Value> how)
            => Stack.Any(which) || Variables.Any(which) ? new State([.. Stack.Select(v => which(v) ? how(v) : v)], [.. Variables.Select(v => which(v) ? how(v) : v)]) : this;
    }

    private sealed record Code(CilMethod Method, CilInstruction[] Instructions, Dictionary<int, int> At, int Variables, HashSet<int> HavePlaces);

    private const int StepsOfOneThing = 500, MostCalls = 8;

    private readonly Dictionary<CilMethod, Code?> _codes = [];
    private readonly List<(CilMethod Method, Stage Stage, Value[] Arguments)> _running = [];
    private readonly Dictionary<Field, bool> _mayBeNull = [];
    private readonly CodeAssembly _assembly;
    private readonly HashSet<Field> _read = [], _written = [];
    private readonly bool _isFromWithin;
    private readonly CilMethod? _callee;
    private CilMethod? _reached;
    private bool _isUncertain, _nullIsInMemory, _readIsInMemory, _mayBeStatic, _readsAny;
    private int _steps, _mostSteps = 20_000;

    private NullBesideOthers(CodeAssembly assembly, bool isFromWithin, CilMethod? callee) => (_assembly, _isFromWithin, _callee) = (assembly, isFromWithin, callee);

    /// <param name="method">The method with the use of null.</param>
    /// <param name="code">Its instructions.</param>
    /// <param name="locals">The types of its local variables.</param>
    /// <param name="offset">Where the use is: a field of the object, or a call that gets it.</param>
    /// <param name="stack">What is known of the values on the stack there: whether each is null (true), may be null (false), or is something else (null).</param>
    /// <param name="variables">The same of the parameters and then of the local variables.</param>
    /// <param name="isFromWithin">Whether the use is a call of a method that finds the null itself, in a field.</param>
    /// <param name="callee">When the use is a call and it is known which method runs: that one. Else null.</param>
    public static bool IsCertain(CilMethod method, IReadOnlyList<CilInstruction> code, IReadOnlyList<CilType> locals, int offset, IEnumerable<bool?> stack, IEnumerable<bool?> variables, bool isFromWithin, CilMethod? callee)
    {
        var order = new NullBesideOthers(method.Assembly, isFromWithin, callee);
        try
        {
            Code read = CodeOf(method, [.. code]);
            order._mayBeStatic = code.Any(static i => i.Operation is ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld);
            Value[] known = [.. variables.Select(Known).Concat(Enumerable.Repeat(Other, read.Variables)).Take(read.Variables)];
            if (known.Length > 0 && IsOfClass(method) && !code.Any(static i => CilStack.IsStore(i.Operation) && CilStack.ArgumentOf(i) == 0)) known[0] = known[0] with { Is = known[0].Is | Kinds.IsThis };
            CilType[] types = [.. method.Signature.ParameterTypes, .. locals];
            int first = ArgumentsOf(method) - method.Signature.ParameterTypes.Length;
            for (int i = 0; i < types.Length && first + i < known.Length; i++)
                if (IsFloat(types[i])) known[first + i] = AsFloat(known[first + i]);
            bool nullIsInMemory, readIsInMemory, mayBeStatic;
            do
            {
                (nullIsInMemory, readIsInMemory, mayBeStatic) = (order._nullIsInMemory, order._readIsInMemory, order._mayBeStatic);
                order.Follow(read, read.At[offset], new State([.. stack.Select(Known)], Numbered(read, known)), Stage.Before, true);
            }
            while (!order._isUncertain && (nullIsInMemory, readIsInMemory, mayBeStatic) != (order._nullIsInMemory, order._readIsInMemory, order._mayBeStatic));
        }
        catch (BadImageFormatException)
        {
            return false;
        }
        return !order._isUncertain && !order._written.Any(w => order._readsAny || order._read.Any(r => MayBeOne(w, r)));

        static Value Known(bool? isNull) => isNull is not { } isOnlyNull ? Other : new Value(isOnlyNull ? Kinds.Null : Kinds.Null | Kinds.Other);
    }

    /// <summary>Whether two fields can have the same place in an object.</summary>
    private static bool MayBeOne(Field one, Field other)
    {
        if (one == other) return true;
        if (one.Assembly != other.Assembly) return false;
        MetadataReader metadata = one.Assembly.Metadata;
        TypeDefinitionHandle type = metadata.GetFieldDefinition(one.Handle).GetDeclaringType();
        return type == metadata.GetFieldDefinition(other.Handle).GetDeclaringType() && (metadata.GetTypeDefinition(type).Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
    }

    private static Code CodeOf(CilMethod method, CilInstruction[] code)
    {
        var at = new Dictionary<int, int>();
        for (int i = 0; i < code.Length; i++) at.Add(code[i].Offset, i);
        int arguments = ArgumentsOf(method);
        int variables = code.Length == 0 ? 0 : Math.Max(arguments, code.Max(i => NumberOf(i, arguments) ?? -1) + 1);
        return new Code(method, code, at, variables, [.. code.Where(static i => i.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s).Select(i => NumberOf(i, arguments)!.Value)]);
    }

    /// <summary>The variables of a method with a number for each value. Who has the place of a variable can change it, so such a one has none.</summary>
    private static Value[] Numbered(Code code, Value[] variables) => [.. variables.Select((v, i) => v with { Id = code.HavePlaces.Contains(i) ? 0 : i + 1, Asks = 0 })];

    private static int ArgumentsOf(CilMethod method) => method.Signature.ParameterTypes.Length + (method.IsStatic ? 0 : 1);

    /// <summary>The variable that an instruction names. The parameters come first.</summary>
    private static int? NumberOf(CilInstruction instruction, int arguments) => CilStack.ArgumentOf(instruction) ?? (arguments + CilStack.LocalOf(instruction));

    private bool HasNoCode(CilMethod method)
        => method.Address == 0 || (method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.Unmanaged | MethodImplAttributes.InternalCall)) != 0 || IsStandIn(method);

    /// <summary>
    /// Whether the code of a method of .NET is not the one that runs. For some, such as <c>Unsafe.Add</c>, the compiler of the runtime writes its own, and what stands in the file only throws. From that it would seem that nothing
    /// behind the call ever runs. One that gives something and never returns is taken for such a method, too.
    /// </summary>
    private bool IsStandIn(CilMethod method)
        => method.Assembly.IsPartOfDotnet && CodeOf(method) is { } code && !code.Instructions.Any(static i => i.Operation == ILOpCode.Ret)
            && (!method.Signature.ReturnType.Is(PrimitiveTypeCode.Void) || method.Assembly.HasAttribute(method.Definition.GetCustomAttributes(), "System.Runtime.CompilerServices.IntrinsicAttribute"));

    /// <summary>The code of a method, or null when it cannot be read.</summary>
    private Code? CodeOf(CilMethod method)
    {
        if (_codes.TryGetValue(method, out Code? known)) return known;
        Code? code = null;
        try
        {
            code = CodeOf(method, [.. CilCode.Read(method.BodyToFollow().GetILReader(), method.Display)]);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // Who asks takes it as what can do anything.
        }
        _codes.Add(method, code);
        return code;
    }

    /// <summary>Follows the code from an instruction on.</summary>
    /// <returns>With what the method ends. A way on which the object was looked at for certain is not there.</returns>
    private Dictionary<Stage, Value> Follow(Code code, int first, State begin, Stage stage, bool isWhole)
    {
        var ends = new Dictionary<Stage, Value>();
        var before = new Dictionary<(int At, Stage Stage), State>();
        var open = new Stack<(int At, Stage Stage)>();
        Come(first, stage, begin);
        bool isFirst = isWhole;
        while (!_isUncertain && open.TryPop(out (int At, Stage Stage) next))
        {
            if (++_steps > _mostSteps)
            {
                _isUncertain = true;
                break;
            }
            CilInstruction instruction = code.Instructions[next.At];
            int id = code.Variables + next.At + 1;
            State state = before[next].Without(id);
            if (instruction.Operation == ILOpCode.Ret)
            {
                Value given = state.Stack.Length > 0 ? state.Stack[^1] : Other;
                ends[next.Stage] = ends.TryGetValue(next.Stage, out Value known) ? Both(known, given) : given;
                continue;
            }
            _reached = isFirst ? _callee : null;
            foreach ((Stage after, State found) in Step(code, instruction, state, next.Stage))
            {
                State then = found.WithNumber(id);
                // Each use of null is asked about by itself. Here only the first instruction counts.
                if (isFirst && after == Stage.Before) continue;
                // Once nothing has what was read, it cannot be written back.
                if (after == Stage.CouldFail && !_readIsInMemory && !then.HasWhatWasRead)
                {
                    if (!isWhole) ends[after] = ends.TryGetValue(after, out Value known) ? Both(known, Other) : Other;
                    continue;
                }
                if (isWhole && after == Stage.HasRead && !_readIsInMemory && !then.HasWhatWasRead) continue;
                foreach (int target in instruction.IsBranch ? [(int)instruction.Operand] : instruction.Targets)
                    if (OnWay(instruction, state, then, true) is { } there) Come(code.At.TryGetValue(target, out int to) ? to : throw new BadImageFormatException(), after, there);
                if (instruction.FallsThrough && OnWay(instruction, state, then, false) is { } behind) Come(next.At + 1, after, behind);
            }
            isFirst = false;
        }
        // A place that nobody has read or written may never be looked at.
        if (isWhole && ends.ContainsKey(Stage.HasPlace)) _isUncertain = true;
        return ends;

        void Come(int at, Stage then, State state)
        {
            if (at >= code.Instructions.Length) throw new BadImageFormatException();
            if (before.TryGetValue((at, then), out State? known))
            {
                if (known.Stack.Length != state.Stack.Length) throw new BadImageFormatException();
                var both = new State([.. known.Stack.Zip(state.Stack, Both)], [.. known.Variables.Zip(state.Variables, Both)]);
                if (both.Stack.SequenceEqual(known.Stack) && both.Variables.SequenceEqual(known.Variables)) return;
                state = both;
            }
            before[(at, then)] = state;
            if (!open.Contains((at, then))) open.Push((at, then));
        }
    }

    /// <summary>What is known on one way behind a question, or null when the code never goes there.</summary>
    /// <param name="instruction">The question, or another instruction. Behind that nothing more is known.</param>
    /// <param name="before">What was there before it.</param>
    /// <param name="after">What is there behind it.</param>
    /// <param name="isTaken">Whether it is the way to the place that the instruction names.</param>
    private static State? OnWay(CilInstruction instruction, State before, State after, bool isTaken)
    {
        if (instruction.Operation is not (ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s)) return after;
        bool isTrue = isTaken == instruction.Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s;
        Value asked = before.Stack[^1];
        if (Answer(asked) is { } answer) return answer == isTrue ? after : null;
        return asked.Asks != 0 ? after.Where(Math.Abs(asked.Asks), isTrue == asked.Asks > 0) : asked.Id != 0 ? after.Where(asked.Id, !isTrue) : after;
    }

    /// <summary>Whether a value counts as true in a question, when that is known.</summary>
    private static bool? Answer(Value value) => value.IsOnlyNull || value.Has(Kinds.IsZero) ? false : value.Has(Kinds.IsPositive) ? true : null;

    /// <summary>What a comparison with null or 0 gives.</summary>
    /// <param name="value">What is compared.</param>
    /// <param name="saysNull">Whether it is true when the value is null. Else it is true when it is not.</param>
    private static Value Compared(Value value, bool saysNull)
    {
        if (Answer(value) is { } answer) return new Value(Kinds.Other | (answer != saysNull ? Kinds.IsPositive : Kinds.IsZero));
        int asks = value.Asks != 0 ? -value.Asks : value.Id;
        return Made(value, Other) with { Asks = saysNull ? asks : -asks };
    }

    private static Value Both(Value one, Value other)
    {
        Kinds kinds = ((one.Is | other.Is) & ~OnAllWays) | (one.Is & other.Is & OnAllWays);
        // The place of a variable is not known any more, and then what is written there can be anywhere.
        return one.In == other.In && one.Variable == other.Variable ? one with { Is = kinds, Id = one.Id == other.Id ? one.Id : 0, Asks = one.Asks == other.Asks ? one.Asks : 0 } : new Value(kinds | Kinds.Anywhere);
    }

    private IEnumerable<(Stage Stage, State State)> Step(Code code, CilInstruction instruction, State state, Stage stage)
    {
        var stack = new List<Value>(state.Stack);
        Value[] variables = state.Variables;
        int arguments = ArgumentsOf(code.Method);
        ILOpCode operation = instruction.Operation;
        switch (operation)
        {
            case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                return Call(code, instruction, state, stage);
            case ILOpCode.Dup:
                stack.Add(Pop());
                stack.Add(stack[^1]);
                return Go(stage);
            case ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                return Push(new Value(Kinds.Other, null, NumberOf(instruction, arguments)!.Value), stage);
            case var store when CilStack.IsStore(store):
                variables = [.. variables];
                variables[NumberOf(instruction, arguments)!.Value] = code.HavePlaces.Contains(NumberOf(instruction, arguments)!.Value) ? Pop() with { Id = 0, Asks = 0 } : Pop();
                return Go(stage);
            case var _ when NumberOf(instruction, arguments) is { } number:
                return Push(code.HavePlaces.Contains(number) ? Both(variables[number], FromMemory(stage)) : variables[number], stage);
            case ILOpCode.Ldnull when _isFromWithin:
                // This may be the null that the method finds.
                return Push(new Value(Kinds.Null | Kinds.IsZero), stage);
            case ILOpCode.Ldnull or ILOpCode.Ldc_i4_0:
                return Push(new Value(Kinds.Other | Kinds.IsZero), stage);
            case >= ILOpCode.Ldc_i4_1 and <= ILOpCode.Ldc_i4_8:
            // No array can have more elements than that.
            case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s or ILOpCode.Ldc_i8 when instruction.Operand is > 0 and <= 0x7FFFFFC7:
                return Push(new Value(Kinds.Other | Kinds.IsPositive), stage);
            case ILOpCode.Ldobj or ILOpCode.Ldind_ref or (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_r8):
                return Read(Pop(), null);
            case ILOpCode.Ldfld:
                return Read(Pop(), FieldOf(code, instruction));
            case ILOpCode.Ldflda:
            {
                Value source = Pop();
                if (source.Variable >= 0) return Push(source, stage);
                Field? field = source.In ?? FieldOf(code, instruction);
                if (!source.Has(Kinds.Null | Kinds.Place)) return Push(source with { In = field, Is = source.Is & ~Kinds.IsThis }, stage);
                if (field is { } taken) _read.Add(taken);
                var place = new Value((source.Is & ~(Kinds.Null | Kinds.IsThis)) | Kinds.Place, field);
                return stage is not (Stage.Before or Stage.Asked) ? Push(place, stage) : source.IsOfNull ? Push(place, Stage.HasPlace) : Push(place, Stage.HasPlace).Concat(Push(Other with { In = field }, stage));
            }
            case ILOpCode.Stfld:
            {
                Value value = Pop();
                return Write(Pop(), FieldOf(code, instruction), value);
            }
            case ILOpCode.Stobj or ILOpCode.Stind_i or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8):
            {
                Value value = Pop();
                return Write(Pop(), null, value);
            }
            case ILOpCode.Initobj:
                return Write(Pop(), null, Other);
            case ILOpCode.Ldlen:
                return Pop() is { IsOnlyNull: true } ? [] : Push(Other, stage);
            case ILOpCode.Ldelema or ILOpCode.Ldelem or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref):
                // For an array that is null it is certain.
                Pop();
                return Pop() is { IsOnlyNull: true } ? [] : Fail(operation switch { ILOpCode.Ldelema => Other, ILOpCode.Ldelem_r4 or ILOpCode.Ldelem_r8 => AsFloat(FromMemory(stage)), _ => FromMemory(stage) });
            case ILOpCode.Stelem or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref):
                Keep(Pop());
                Pop();
                return Pop() is { IsOnlyNull: true } ? [] : Fail(null);
            case ILOpCode.Div or ILOpCode.Div_un or ILOpCode.Rem or ILOpCode.Rem_un:
            {
                Value by = Pop(), gives = Calculated(by, Pop());
                return by.Has(Kinds.IsPositive) || gives.Has(Kinds.IsFloat) ? Push(gives, stage) : Fail(gives);
            }
            case ILOpCode.Ceq or ILOpCode.Cgt_un when stack is [.., _, { } zero] && zero.Has(Kinds.IsZero):
                Pop();
                return Push(Compared(Pop(), operation == ILOpCode.Ceq), stage);
            case ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul:
                return Push(Calculated(Pop(), Pop()), stage);
            case ILOpCode.Neg:
                return Push(Calculated(Pop(), Other), stage);
            case ILOpCode.Conv_r4 or ILOpCode.Conv_r8 or ILOpCode.Conv_r_un:
                return Push(AsFloat(Made(Pop(), Other)), stage);
            case ILOpCode.Ldc_r4 or ILOpCode.Ldc_r8:
                return Push(AsFloat(Other), stage);
            case ILOpCode.And or ILOpCode.Or or ILOpCode.Xor or ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un
                or ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un:
                return Push(Made(Pop(), Pop()), stage);
            case ILOpCode.Conv_i8 or ILOpCode.Conv_u8 when stack is [.., { } whole] && whole.Has(Kinds.IsPositive):
                return Go(stage);
            case ILOpCode.Not or ILOpCode.Conv_i or ILOpCode.Conv_u or (>= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8) or ILOpCode.Conv_u1 or ILOpCode.Conv_u2:
                return Push(Made(Pop(), Other), stage);
            case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8 or ILOpCode.Ldstr or ILOpCode.Ldtoken or ILOpCode.Ldftn or ILOpCode.Sizeof:
                return Push(Other, stage);
            case ILOpCode.Ldsfld or ILOpCode.Ldsflda:
            {
                _mayBeStatic = true;
                Field? field = FieldOf(code, instruction);
                Value there = FromMemory(stage, field);
                if (operation == ILOpCode.Ldsfld && IsOfFloat(field)) there = AsFloat(there);
                return MayBegin(code.Method, field) ? Fail(there) : Push(there, stage);
            }
            case ILOpCode.Stsfld:
                _mayBeStatic = true;
                Keep(Pop());
                return MayBegin(code.Method, FieldOf(code, instruction)) ? Fail(null) : Show();
            case ILOpCode.Nop or ILOpCode.Break or ILOpCode.Br or ILOpCode.Br_s or ILOpCode.Constrained or ILOpCode.Readonly or ILOpCode.Tail or ILOpCode.Unaligned or ILOpCode.Volatile:
                return Go(stage);
            case ILOpCode.Pop or ILOpCode.Switch or ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                Pop();
                return Go(stage);
            case (>= ILOpCode.Beq_s and <= ILOpCode.Blt_un_s) or (>= ILOpCode.Beq and <= ILOpCode.Blt_un):
                Pop();
                Pop();
                return Go(stage);
            // Of an object that is null it makes null, and of another one, too, when that is of another class.
            case ILOpCode.Isinst:
                return Push(Pop() with { Id = 0, Asks = 0 }, stage);
            // It makes nothing else of an object.
            case ILOpCode.Box:
                return Go(stage);
            case ILOpCode.Castclass:
                return Fail(Pop());
            case ILOpCode.Leave or ILOpCode.Leave_s:
                // What a `finally` does comes between.
                stack.Clear();
                return Fail(null);
            case ILOpCode.Throw or ILOpCode.Rethrow when stage != Stage.HasPlace:
                return [];
            case ILOpCode.Endfinally or ILOpCode.Endfilter when stage is Stage.Before or Stage.Asked || (stage != Stage.HasPlace && !_readIsInMemory && !state.HasWhatWasRead):
                return [];
            case ILOpCode.Newarr:
                return Pop().Has(Kinds.IsPositive) ? Push(Other, stage) : Fail(Other);
            case ILOpCode.Unbox or ILOpCode.Unbox_any or ILOpCode.Ldvirtftn or ILOpCode.Ckfinite or (>= ILOpCode.Conv_ovf_i1_un and <= ILOpCode.Conv_ovf_u_un) or ILOpCode.Conv_ovf_i or ILOpCode.Conv_ovf_u
                or ILOpCode.Conv_ovf_i1 or ILOpCode.Conv_ovf_u1 or ILOpCode.Conv_ovf_i2 or ILOpCode.Conv_ovf_u2 or ILOpCode.Conv_ovf_i4 or ILOpCode.Conv_ovf_u4 or ILOpCode.Conv_ovf_i8 or ILOpCode.Conv_ovf_u8:
                return Fail(Made(Pop(), Other));
            case >= ILOpCode.Add_ovf and <= ILOpCode.Sub_ovf_un:
                return Fail(Made(Pop(), Pop()));
            default:
                _isUncertain = true;
                return [];
        }

        Value Pop()
        {
            if (stack.Count == 0) throw new BadImageFormatException();
            Value top = stack[^1];
            stack.RemoveAt(stack.Count - 1);
            return top;
        }

        IEnumerable<(Stage, State)> Go(Stage then) => [(then, new State([.. stack], variables))];

        IEnumerable<(Stage, State)> Push(Value value, Stage then) => [(then, new State([.. stack, value], variables))];

        // Something that can fail in another way.
        IEnumerable<(Stage, State)> Fail(Value? gives) => AfterFailing(stage) is { } then ? gives is { } value ? Push(value, then) : Go(then) : [];

        // Something that others can see.
        IEnumerable<(Stage, State)> Show()
        {
            if (stage == Stage.HasPlace) _isUncertain = true;
            return stage == Stage.HasPlace ? [] : Go(stage);
        }

        IEnumerable<(Stage, State)> Read(Value source, Field? field)
        {
            if (source.Variable >= 0) return Push(Typed(Both(variables[source.Variable], FromMemory(stage))), stage);
            Value there = Typed(new Value((source.Is & Kinds.WasRead) | FromMemory(stage, source.In ?? field).Is));
            if (!source.Has(Kinds.Null | Kinds.Place) || stage is Stage.HasRead or Stage.CouldFail) return Push(there, stage);
            if ((source.In ?? field) is { } read) _read.Add(read);
            var first = Push(there with { Is = there.Is | Kinds.WasRead }, Stage.HasRead).Concat(Push(there, Stage.Asked));
            return source.IsOfNull ? first : first.Concat(Push(there, stage));

            Value Typed(Value value) => operation is ILOpCode.Ldind_r4 or ILOpCode.Ldind_r8 || IsOfFloat(field) ? AsFloat(value) : value;
        }

        IEnumerable<(Stage, State)> Write(Value to, Field? field, Value value)
        {
            // Who has the place from there on is not known.
            if (value.Has(Kinds.Place)) _isUncertain = true;
            if (to.Variable >= 0)
            {
                variables = [.. variables];
                variables[to.Variable] = Both(variables[to.Variable], value) with { In = null, Variable = -1, Id = 0, Asks = 0 };
                return Go(stage);
            }
            // Nothing could fail since the object was used for the first time. So the write fails, if nothing has before.
            if (to.IsOfNull && stage != Stage.CouldFail) return [];
            if (value.Has(Kinds.WasRead) && stage == Stage.CouldFail && !to.Has(Kinds.IsNew))
            {
                if (to.Has(Kinds.Anywhere)) _isUncertain = true;
                if ((to.In ?? field) is { } written) _written.Add(written);
            }
            Keep(value);
            return Show();
        }

        void Keep(Value value)
        {
            if (value.Has(Kinds.Place)) _isUncertain = true;
            _readIsInMemory |= value.Has(Kinds.WasRead);
            _nullIsInMemory |= value.Has(Kinds.Null);
        }
    }

    /// <summary>What is known of a value that was in an object, an array or a static field. It may be the same object that was there before, and that is null.</summary>
    /// <param name="stage">What the code has done up to there.</param>
    /// <param name="field">The field that it was in, when that is known.</param>
    private Value FromMemory(Stage stage, Field? field = null)
        => new(Kinds.Other | (_readIsInMemory ? Kinds.WasRead : 0) | ((_nullIsInMemory || _isFromWithin || stage == Stage.Asked) && (field is not { } known || MayBeNull(known)) ? Kinds.Null : 0));

    /// <summary>Whether a field may have an object in a model, or null in its place. About a field that C# says is never null, a model speaks only when something is in it. A text or an array counts as in <see cref="AsType"/>.</summary>
    private bool MayBeNull(Field field)
    {
        if (_mayBeNull.TryGetValue(field, out bool may)) return may;
        FieldDefinition definition = field.Assembly.Metadata.GetFieldDefinition(field.Handle);
        BlobReader signature = field.Assembly.Metadata.GetBlobReader(definition.Signature);
        signature.ReadSignatureHeader();
        // To find out more about a field of .NET without a mark would lead through all of its code. It may be null then.
        may = signature.ReadSignatureTypeCode() is not ((>= SignatureTypeCode.Boolean and <= SignatureTypeCode.String) or SignatureTypeCode.SZArray or SignatureTypeCode.IntPtr or SignatureTypeCode.UIntPtr)
            && ((definition.Attributes & FieldAttributes.Static) != 0 || (field.Assembly.IsPartOfDotnet ? field.Assembly.SaidOfNull(field.Handle) != 1 : field.Assembly.NullMarkOf(field.Handle) == 2));
        _mayBeNull.Add(field, may);
        return may;
    }

    private static bool IsOfFloat(Field? field)
    {
        if (field is not { } known) return false;
        BlobReader signature = known.Assembly.Metadata.GetBlobReader(known.Assembly.Metadata.GetFieldDefinition(known.Handle).Signature);
        signature.ReadSignatureHeader();
        return signature.ReadSignatureTypeCode() is SignatureTypeCode.Single or SignatureTypeCode.Double;
    }

    private static Value Made(Value one, Value other) => new(Kinds.Other | ((one.Is | other.Is) & Kinds.WasRead));

    /// <summary>What a calculation gives. Both numbers of one have the same type.</summary>
    private static Value Calculated(Value one, Value other) => new(Made(one, other).Is | ((one.Is | other.Is) & Kinds.IsFloat));

    private static Value AsFloat(Value value) => value with { Is = value.Is | Kinds.IsFloat };

    /// <summary>Where the code stands behind something that can fail in another way. Null when the object was looked at before that.</summary>
    private Stage? AfterFailing(Stage stage)
    {
        switch (stage)
        {
            case Stage.Before or Stage.Asked:
                return stage;
            case Stage.HasRead or Stage.CouldFail:
                return Stage.CouldFail;
            default:
                _isUncertain = true;
                return null;
        }
    }

    /// <summary>
    /// Whether the static constructor of the class can begin at a use of a static field. When it fails, .NET throws a <c>TypeInitializationException</c> there. C# writes one for each class with a value behind a static field. It has begun
    /// for certain before a static method or a constructor of the same class does, when somebody wrote <c>static C()</c>. Else .NET runs it at a time that it chooses.
    /// </summary>
    private static bool MayBegin(CilMethod method, Field? field)
        => field is not { } known || MayBegin(method, known.Assembly, known.Assembly.Metadata.GetFieldDefinition(known.Handle).GetDeclaringType());

    private static bool MayBegin(CilMethod method, CodeAssembly assembly, TypeDefinitionHandle type)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        // That of the hidden class for lambdas makes one object and cannot fail.
        if (!MethodTranslator.HasStaticConstructor(assembly, definition) || LambdaClass.ObjectIn(assembly, type) is not null) return false;
        return method.Assembly != assembly || method.DeclaringType != type || !(method.IsStatic || method.IsConstructor) || (definition.Attributes & TypeAttributes.BeforeFieldInit) != 0 || definition.GetGenericParameters().Count > 0;
    }

    private static Field? FieldOf(Code code, CilInstruction instruction)
    {
        try
        {
            (CodeAssembly assembly, FieldDefinitionHandle field) = CodeTypes.FieldOf(code.Method.Assembly, CilStack.TokenOf(instruction));
            return new Field(assembly, field);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    private List<(Stage Stage, State State)> Call(Code code, CilInstruction instruction, State state, Stage stage)
    {
        (int takes, int puts) = CilStack.Of(code.Method.Assembly, instruction);
        if (takes > state.Stack.Length) throw new BadImageFormatException();
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        Value[] rest = state.Stack[..^takes];
        // Who has the place of a variable can read and write what is in it.
        Value[] given = [.. state.Stack[^takes..].Select(v => v.Variable < 0 ? v : Both(state.Variables[v.Variable], Other) with { In = null, Variable = -1 })];
        if (state.Stack[^takes..].Any(v => v.Variable >= 0 && state.Variables[v.Variable].Has(Kinds.Place)))
        {
            _isUncertain = true;
            return [];
        }
        if (isNew) given = [Other with { Is = Kinds.Other | Kinds.IsNew }, .. given];
        bool isOnThis = given is [var on, ..] && on.Has(Kinds.IsThis);
        given = [.. given.Select(static v => v with { Is = v.Is & ~Kinds.IsThis })];
        CilMethod? named = _reached ?? MethodOf(code, instruction);
        bool isVirtual = _reached is null && instruction.Operation == ILOpCode.Callvirt && named is { IsOverridable: true } && !IsOfDelegate(named);
        if (named is not null && ArgumentsOf(named) == given.Length)
            for (int i = 1; i <= named.Signature.ParameterTypes.Length; i++) given[^i] = AsType(given[^i], named.Signature.ParameterTypes[^i]);
        if (named is not null && instruction.Operation == ILOpCode.Callvirt && given is [var asked, ..] && asked.Has(Kinds.Null) && LooksAtObjectFirst(named))
        {
            if (asked.IsOnlyNull) return [];
            given[0] = asked with { Is = asked.Is & ~Kinds.Null };
        }
        var after = new List<(Stage, State)>();
        // The first call of a static method or of a constructor runs the static constructor of the class, and that can fail.
        if (named is not null && MethodTranslator.MayRunStaticConstructor(named) && MayBegin(code.Method, named.Assembly, named.DeclaringType))
        {
            if (AfterFailing(stage) is not { } begun) return after;
            stage = begun;
        }
        bool isRead = given.Any(static v => v.Has(Kinds.WasRead)), matters = stage switch
        {
            Stage.Before => given.Any(static v => v.Has(Kinds.Null | Kinds.Place)) || _nullIsInMemory || _isFromWithin,
            Stage.HasRead or Stage.CouldFail => isRead || _readIsInMemory,
            _ => true,
        };
        // Then the call is one thing that can fail, and nothing more. Where it is important whether it can, its code may say that it cannot.
        bool isOneThing = !matters || (named is not null && IsApart(named, isNew, isRead));
        if (named is not null && (AlwaysGives(named) || AsksOneEnum(code, instruction, named)))
        {
            Add(stage, new Value(Kinds.Other | (isRead ? Kinds.WasRead : 0)));
            return after;
        }
        if (isOneThing && (named is null || stage is Stage.Before or Stage.Asked or Stage.CouldFail)) return AsOneThing();
        if (named is null)
        {
            _isUncertain = true;
            return after;
        }
        int most = _mostSteps;
        if (isOneThing) _mostSteps = Math.Min(most, _steps + StepsOfOneThing);
        List<CilMethod> callees = isVirtual ? [named, .. InTheirOwnWay(named).Where(m => !isOnThis || AreOfOneObject(m, code.Method))] : [named];
        bool asksFirst = instruction.Operation == ILOpCode.Callvirt && given.Length > 0 && given[0].Has(Kinds.Null) && stage == Stage.Before;
        if (!asksFirst || given[0].Has(Kinds.Other)) Run(stage, given);
        if (asksFirst) Run(Stage.Asked, [given[0] with { Is = Kinds.Null }, .. given[1..]]);
        _mostSteps = most;
        if (!isOneThing || !_isUncertain) return after;
        _isUncertain = false;
        return AsOneThing();

        List<(Stage, State)> AsOneThing()
        {
            after.Clear();
            if (AfterFailing(stage) is { } then) Add(then, new Value(Kinds.Other | (isRead ? Kinds.WasRead : 0) | (isNew ? Kinds.IsNew : 0)));
            return after;
        }

        void Run(Stage begin, Value[] arguments)
        {
            Value unknown = new(Kinds.Other | Kinds.Null | (isRead ? Kinds.WasRead : 0));
            bool isFollowed = false;
            foreach (CilMethod callee in callees)
            {
                if (_isUncertain) return;
                if (IsOfDelegate(callee))
                {
                    // The code behind a delegate is not known here. It can use the object, and give what it has read.
                    (isFollowed, _readsAny) = (true, true);
                    unknown = new Value(Kinds.Other | Kinds.Null | Kinds.WasRead);
                    if (AfterFailing(begin) is { } then) Add(then, unknown);
                    Add(Stage.Asked, unknown);
                    Add(Stage.CouldFail, unknown);
                    continue;
                }
                // One without code is a single thing that can fail.
                if (HasNoCode(callee)) continue;
                if (!callee.Signature.ReturnType.IsPlace && _running.Any(m => m.Method.Equals(callee) && IsCovered(m.Stage, m.Arguments, begin, arguments)))
                {
                    // What it does with the object is looked at already. So this is one more thing that can fail, and what it gives may be what was read.
                    isFollowed = true;
                    unknown = new Value(Kinds.Other | Kinds.Null | Kinds.WasRead);
                    Add(Stage.CouldFail, unknown);
                    if (AfterFailing(begin) is { } end) Add(end, unknown);
                    continue;
                }
                if (_running.Count >= MostCalls || CodeOf(callee) is not { } called || called.Instructions.Length == 0 || ArgumentsOf(callee) != arguments.Length)
                {
                    _isUncertain = true;
                    return;
                }
                isFollowed = true;
                _running.Add((callee, begin, arguments));
                var variables = new Value[called.Variables];
                Array.Fill(variables, Other);
                for (int i = 0; i < arguments.Length; i++) variables[i] = arguments[i];
                if (IsOfClass(callee)) variables[0] = variables[0] with { Is = variables[0].Is | Kinds.IsThis };
                // A constructor gives nothing, and the new object may have in it what it was given.
                var made = new Value(Kinds.Other | Kinds.IsNew | ((unknown.Is | FromMemory(stage).Is) & Kinds.WasRead));
                foreach ((Stage then, Value gives) in Follow(called, 0, new State([], Numbered(called, variables)), begin, false)) Add(then, isNew ? made : gives);
                _running.RemoveAt(_running.Count - 1);
            }
            // A method without code that could be followed.
            if ((!isFollowed || isVirtual) && AfterFailing(begin) is { } last) Add(last, unknown);
        }

        // The numbers of values are those of one method.
        void Add(Stage then, Value gives)
        {
            if (!isNew && named is not null) gives = AsType(gives, named.Signature.ReturnType);
            after.Add((then, new State(puts == 0 ? rest : [.. rest, gives with { Is = gives.Is & ~Kinds.IsThis, Id = 0, Asks = 0 }], state.Variables)));
        }
    }

    /// <summary>
    /// The methods of <c>Math</c> and <c>MathF</c> that give something for all that they can be given, when that is only <c>float</c>s or only <c>double</c>s: they calculate as IEEE 754 says, and give NaN where nothing else fits.
    /// Everything that is not in this list can fail. <c>Clamp</c> does for limits in the wrong order.
    /// </summary>
    internal static readonly HashSet<string> Calculating =
    [
        "Abs", "Acos", "Acosh", "Asin", "Asinh", "Atan", "Atan2", "Atanh", "BitDecrement", "BitIncrement", "Cbrt", "Ceiling", "CopySign", "Cos", "Cosh", "Exp", "Floor", "FusedMultiplyAdd", "IEEERemainder", "Log", "Log10", "Log2",
        "Max", "MaxMagnitude", "Min", "MinMagnitude", "Pow", "ReciprocalEstimate", "ReciprocalSqrtEstimate", "Round", "Sin", "Sinh", "Sqrt", "Tan", "Tanh", "Truncate",
    ];

    private static bool AlwaysGives(CilMethod method)
        => method is { IsStatic: true, TypeName: "System.Math" or "System.MathF", Assembly.IsPartOfDotnet: true } && Calculating.Contains(method.Name) && IsFloat(method.Signature.ReturnType) && method.Signature.ParameterTypes.All(IsFloat);

    /// <summary>
    /// Whether a call is <c>value.HasFlag(flag)</c> with two values of one enum, and so cannot fail. It throws for null and for a value of another enum. Here both are boxed as the same enum right before the call, with nothing between but a
    /// number or a variable, and no way leads into the middle of that.
    /// </summary>
    private static bool AsksOneEnum(Code code, CilInstruction instruction, CilMethod called)
    {
        int at = code.At[instruction.Offset];
        if (called is not { IsStatic: false, TypeName: "System.Enum", Name: "HasFlag", Assembly.IsPartOfDotnet: true } || at < 3 || instruction.Operation != ILOpCode.Call) return false;
        if (code.Instructions[(at - 3)..at] is not [{ Operation: ILOpCode.Box } value, var load, { Operation: ILOpCode.Box } flag] || !(load.Operation is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8 || IsLoadOfVariable(load))) return false;
        if (code.Instructions.Any(i => (i.IsBranch ? [(int)i.Operand] : i.Targets ?? []).Any(t => t > value.Offset && t <= instruction.Offset))) return false;
        return EnumAt(value) is { } one && one.Equals(EnumAt(flag));

        static bool IsLoadOfVariable(CilInstruction one) => !CilStack.IsStore(one.Operation) && one.Operation is not (ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s) && (CilStack.ArgumentOf(one) ?? CilStack.LocalOf(one)) is not null;

        KnownType? EnumAt(CilInstruction box)
        {
            try
            {
                return KnownType.TryFrom(code.Method.Assembly, CilMethod.TypeAt(code.Method.Assembly, CilStack.TokenOf(box), code.Method.Context)) is { IsEnum: true } type ? type : null;
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }

    private static bool IsFloat(CilType type) => type.Is(PrimitiveTypeCode.Single) || type.Is(PrimitiveTypeCode.Double);

    private static bool IsOfDelegate(CilMethod method) => method is { Name: "Invoke", IsStatic: false } && CodeTypes.IsDelegate(method.Assembly, method.DeclaringType);

    /// <summary>Whether one call of a method does nothing with the object that another one does not do, too.</summary>
    private static bool IsCovered(Stage stage, Value[] arguments, Stage begin, Value[] given)
        => (begin == stage || begin is Stage.HasRead or Stage.CouldFail) && arguments.Length == given.Length
            && arguments.Zip(given).All(static v => (v.Second.Is & ~v.First.Is & ~OnAllWays) == 0 && (v.First.Is & ~v.Second.Is & OnAllWays) == 0 && (v.Second.In is null || v.Second.In == v.First.In));

    /// <summary>
    /// Whether a method has no way to the object, because it gets only numbers and texts. One that is not of .NET itself can find it in a static field, and can write there. The question of a test framework cannot: its library does not
    /// know the class of the object.
    /// </summary>
    private bool IsApart(CilMethod method, bool isNew, bool isRead)
        => (method.IsStatic || isNew || (method.Assembly.IsPartOfDotnet && method.TypeName == "System.String"))
            && (method.Assembly.IsPartOfDotnet || (MethodTranslator.IsQuestionOfTest(method) && method.Assembly != _assembly && !method.Assembly.References.Contains(_assembly.Name)) || (!_mayBeStatic && !_isFromWithin && !isRead && !_readIsInMemory))
            && (method.Signature.ParameterTypes.All(static t => IsOfNumbers(t)) || method is { Name: "InitializeArray", TypeName: "System.Runtime.CompilerServices.RuntimeHelpers" });

    /// <summary>Whether a value is a number or a text, or has only such in it, as a <c>decimal</c> and an array of numbers have. No other object can be reached from it.</summary>
    /// <param name="type">The type of the value.</param>
    /// <param name="most">How many structs may be in one another. In a damaged file a struct can have itself in a field.</param>
    internal static bool IsOfNumbers(CilType type, int most = 8)
    {
        if (type.Kind == CilTypeKind.Primitive) return !type.Is(PrimitiveTypeCode.Object) && !type.Is(PrimitiveTypeCode.TypedReference);
        if (type.Kind == CilTypeKind.Array) return IsOfNumbers(type.Element!, most);
        if (most == 0 || (type.Kind == CilTypeKind.Generic ? type.Element : type) is not { Kind: CilTypeKind.Named, IsValueType: true, Assembly: { } from } named) return false;
        try
        {
            (CodeAssembly assembly, TypeDefinitionHandle handle) = from.Resolve(named.Handle);
            var context = new CilContext(type.Arguments, []);
            return assembly.Metadata.GetTypeDefinition(handle).GetFields().Select(assembly.Metadata.GetFieldDefinition)
                .All(f => (f.Attributes & FieldAttributes.Static) != 0 || IsOfNumbers(f.DecodeSignature(assembly.Types, context), most - 1));
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>
    /// Whether a call of an instance method looks at its object before anything else. Most methods of .NET are followed for that. In a <c>Type</c> this is not needed, and would lead through all of its reflection: the class and its
    /// base class have no field that could be read late. A virtual method is found by what the object itself says, and for another one .NET asks for null before the call. <c>Array.CopyTo</c> and <c>List.ToArray</c> lead to code that the
    /// runtime has in itself. They only read the object, and what was read never comes back into it.
    /// </summary>
    private bool LooksAtObjectFirst(CilMethod method)
        => !method.IsStatic && method.Assembly.IsPartOfDotnet
            && ((method.Assembly.NameOf(method.DeclaringType), method.Name) is ("System.Array", "CopyTo") or ("System.Collections.Generic.List`1", "ToArray")
                || (method.TypeName is "System.Type" or "System.Reflection.MemberInfo" && InTheirOwnWay(method).All(static m => m.Assembly.IsPartOfDotnet)));

    /// <summary>The method that a call names, or null when that cannot be told.</summary>
    private static CilMethod? MethodOf(Code code, CilInstruction instruction)
    {
        CilMethod method = code.Method;
        EntityHandle token = CilStack.TokenOf(instruction);
        try
        {
            return CilStack.TypeBefore(code.Instructions, code.At[instruction.Offset]) is { } type
                ? CilMethod.ResolveIn(CilMethod.TypeAt(method.Assembly, CilStack.TokenOf(type), method.Context), method.Assembly, token, method.Context) : CilMethod.Resolve(method.Assembly, token, method.Context);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>The methods of that name that classes of the program have. One of them may run in the place of a virtual method.</summary>
    private IEnumerable<CilMethod> InTheirOwnWay(CilMethod method)
    {
        // A class can have another type than an interface asks for, as with <c>IComparer&lt;object&gt;</c> in the place of <c>IComparer&lt;string&gt;</c>. In the place of a method of a class there is one with the same types.
        bool isOfInterface = CodeTypes.IsInterface(method.Assembly, method.DeclaringType);
        return _assembly.Library.Program.Append(_assembly).Append(method.Assembly).Distinct().SelectMany(a => a.VirtualMethodsNamed(method.Name).Where(h => a != method.Assembly || h != method.Handle).Select(a.Declared))
            .Where(m => m.Signature.ParameterTypes.Length == method.Signature.ParameterTypes.Length && m.Signature.ParameterTypes.Zip(method.Signature.ParameterTypes).All(p => MayBeSame(p.First, p.Second, isOfInterface)))
            .Where(m => isOfInterface || AreOfOneObject(m, method));
    }

    /// <summary>Whether one object can have both methods, because the class of one of them is that of the other or derived from it.</summary>
    private static bool AreOfOneObject(CilMethod one, CilMethod other)
    {
        (CodeAssembly, TypeDefinitionHandle) first = (one.Assembly, one.DeclaringType), second = (other.Assembly, other.DeclaringType);
        try
        {
            return first == second || CodeTypes.Derives(first, second) || CodeTypes.Derives(second, first);
        }
        catch (NotModeledException)
        {
            // A base class that is not there.
            return true;
        }
    }

    private static bool IsOfClass(CilMethod method) => !method.IsStatic && !CodeTypes.IsStruct(method.Assembly, method.DeclaringType);

    /// <summary>Whether two parameters can have the same type, or with <paramref name="isOfInterface"/> two types of objects.</summary>
    private static bool MayBeSame(CilType one, CilType other, bool isOfInterface)
        => one.Kind == CilTypeKind.Other || other.Kind == CilTypeKind.Other || (isOfInterface && !IsValue(one) && !IsValue(other))
            || (one.Kind == other.Kind && (one.Kind is CilTypeKind.Generic or CilTypeKind.Array || one.Text == other.Text));

    private static bool IsValue(CilType type) => type.Kind switch
    {
        CilTypeKind.Primitive => !type.Is(PrimitiveTypeCode.String) && !type.Is(PrimitiveTypeCode.Object),
        CilTypeKind.Generic => type.Element!.IsValueType,
        _ => type.IsValueType,
    };

    /// <summary>A text or an array that is null is not looked for: there it is certain which exception comes.</summary>
    private static Value AsType(Value value, CilType type)
        => IsFloat(type) ? AsFloat(value with { Is = value.Is & ~Kinds.Null })
            : type.Kind == CilTypeKind.Array || (type.Kind == CilTypeKind.Primitive && !type.Is(PrimitiveTypeCode.Object)) ? value with { Is = value.Is & ~Kinds.Null } : value;
}
