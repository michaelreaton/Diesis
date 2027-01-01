// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Which own fields of an assembly are null at some time, as its code shows: it asks whether they are, it puts null there, or a constructor can end without having written to them. For code that was compiled
/// without <c>#nullable</c> nothing else says so. Each method is followed along all of its ways, with what is known of the values on the stack and in the variables. A parameter has null when another method
/// of the assembly hands it over, and what a call gives has it when that method of the assembly gives it back. What only goes through such a method, as in <c>Same(x) => x</c>, is the same before and after it. Null that comes out of an
/// array, another field, a delegate, an override, an <c>out</c> or <c>ref</c>, <c>as</c>, <c>default</c> of a type parameter or another assembly is not seen.
/// </summary>
/// <remarks>It can be too many: a helper of the constructor may fill the field. Then a model has a case that never comes.</remarks>
internal sealed class NullsInOldCode
{
    private readonly CodeAssembly _assembly;
    private readonly MetadataReader _metadata;
    private readonly HashSet<FieldDefinitionHandle> _found = [];
    private readonly Dictionary<MethodDefinitionHandle, HashSet<int>> _given = [];
    private readonly Dictionary<MethodDefinitionHandle, HashSet<MethodDefinitionHandle>> _callers = [];
    private readonly HashSet<MethodDefinitionHandle> _giveNull = [];

    /// <summary>The arguments that a method gives back, as <see cref="Value.Arguments"/> has them.</summary>
    private readonly Dictionary<MethodDefinitionHandle, ulong> _giveArguments = [];
    private readonly Queue<MethodDefinitionHandle> _open = new();
    private readonly HashSet<MethodDefinitionHandle> _isOpen = [];
    private readonly Dictionary<EntityHandle, FieldDefinitionHandle?> _fields = [];
    private readonly Dictionary<EntityHandle, CalledMethod> _called = [];

    [Flags]
    private enum Kinds { None = 0, Null = 1, Other = 2, This = 4, Place = 8, OfThis = 16, NullOfItsOwn = 32 }

    /// <summary>What a value can be.</summary>
    /// <param name="Is">
    /// Null, something else or both, and whether a null can come from somewhere else than from an argument; whether it is certainly the object of the method; whether it is the place of a field and not what is in it, and whether that is a
    /// field of this object.
    /// </param>
    /// <param name="Fields">The fields that it can come from.</param>
    /// <param name="Arguments">The arguments that it can be, one bit for each. The last bit stands for all from the 64th on.</param>
    private readonly record struct Value(Kinds Is, ImmutableHashSet<FieldDefinitionHandle> Fields, ulong Arguments = 0)
    {
        public bool HasNull => (Is & Kinds.Null) != 0;
        public bool IsOnlyNull => (Is & (Kinds.Null | Kinds.Other)) == Kinds.Null;
        public bool IsThis => (Is & Kinds.This) != 0;
        public bool IsPlace => (Is & Kinds.Place) != 0;
    }

    private static readonly Value Other = new(Kinds.Other, []);
    private static readonly Value Null = new(Kinds.Null | Kinds.NullOfItsOwn, []);

    private static ulong BitOf(int argument) => 1UL << Math.Min(argument, 63);

    /// <summary>What is known before an instruction.</summary>
    /// <param name="Stack">The values on the stack.</param>
    /// <param name="Variables">The arguments, and behind them the local variables.</param>
    /// <param name="Written">In a constructor, the fields of its object that it has written on every way up to there.</param>
    private sealed record State(List<Value> Stack, Value[] Variables, ImmutableHashSet<FieldDefinitionHandle> Written);

    /// <param name="Own">The method, when it is one of the assembly.</param>
    /// <param name="Gives">The field that it only gives.</param>
    /// <param name="AsksForNull">Whether it asks whether its first argument is null.</param>
    private sealed record CalledMethod(MethodDefinitionHandle? Own, FieldDefinitionHandle? Gives, bool AsksForNull);

    private NullsInOldCode(CodeAssembly assembly) => (_assembly, _metadata) = (assembly, assembly.Metadata);

    /// <summary>The fields of an assembly that are null at some time.</summary>
    public static HashSet<FieldDefinitionHandle> FieldsOf(CodeAssembly assembly)
    {
        var nulls = new NullsInOldCode(assembly);
        foreach (MethodDefinitionHandle method in assembly.Metadata.MethodDefinitions) nulls.Open(method);
        while (nulls._open.TryDequeue(out MethodDefinitionHandle method))
        {
            nulls._isOpen.Remove(method);
            try
            {
                new Walk(nulls, method).Run();
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                // Code that cannot be read shows nothing, and says nothing about the rest of the assembly.
            }
        }
        // One type argument with null says nothing about the others: a `Pair<Item>` has none because there is a `Pair<Item?>`.
        nulls._found.RemoveWhere(nulls.IsOfATypeParameter);
        return nulls._found;
    }

    private bool IsOfATypeParameter(FieldDefinitionHandle field)
    {
        BlobReader signature = _metadata.GetBlobReader(_metadata.GetFieldDefinition(field).Signature);
        signature.ReadSignatureHeader();
        return signature.ReadSignatureTypeCode() == SignatureTypeCode.GenericTypeParameter;
    }

    private void Open(MethodDefinitionHandle method)
    {
        if (_isOpen.Add(method)) _open.Enqueue(method);
    }

    /// <summary>Notes that an argument of a method is null at some time. Then the method is looked at again.</summary>
    private void Give(MethodDefinitionHandle method, int argument)
    {
        if (!_given.TryGetValue(method, out HashSet<int>? arguments)) _given.Add(method, arguments = []);
        if (arguments.Add(argument)) Open(method);
    }

    /// <summary>Notes what a method gives back at some time: a null of its own, or an argument. Then those that call it are looked at again.</summary>
    private void GiveBack(MethodDefinitionHandle method, Value result)
    {
        ulong known = _giveArguments.GetValueOrDefault(method);
        bool isNew = (result.Is & Kinds.NullOfItsOwn) != 0 && _giveNull.Add(method);
        if ((result.Arguments & ~known) != 0) _giveArguments[method] = known | result.Arguments;
        else if (!isNew) return;
        foreach (MethodDefinitionHandle caller in _callers.GetValueOrDefault(method) ?? []) Open(caller);
    }

    /// <summary>Whether a method can give back an array or object that it was given.</summary>
    private bool CanGiveArgument(MethodDefinition method)
    {
        BlobReader signature = _metadata.GetBlobReader(method.Signature);
        SignatureHeader header = signature.ReadSignatureHeader();
        if (header.IsGeneric) signature.ReadCompressedInteger();
        if (signature.ReadCompressedInteger() == 0) return false;
        SignatureTypeCode result = signature.ReadSignatureTypeCode();
        for (; result is SignatureTypeCode.OptionalModifier or SignatureTypeCode.RequiredModifier; result = signature.ReadSignatureTypeCode()) signature.ReadTypeHandle();
        return result is SignatureTypeCode.String or SignatureTypeCode.Object or SignatureTypeCode.SZArray or SignatureTypeCode.Array or SignatureTypeCode.TypeHandle or SignatureTypeCode.GenericTypeInstance
            or SignatureTypeCode.GenericTypeParameter or SignatureTypeCode.GenericMethodParameter;
    }

    private void NoteCall(MethodDefinitionHandle method, MethodDefinitionHandle caller)
    {
        if (!_callers.TryGetValue(method, out HashSet<MethodDefinitionHandle>? callers)) _callers.Add(method, callers = []);
        callers.Add(caller);
    }

    private FieldDefinitionHandle? FieldAt(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        if (_fields.TryGetValue(token, out FieldDefinitionHandle? known)) return known;
        FieldDefinitionHandle? field = null;
        try
        {
            field = CodeTypes.OwnFieldOf(_assembly, token);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // It names nothing, or one of several.
        }
        _fields.Add(token, field);
        return field;
    }

    private CalledMethod MethodAt(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        if (_called.TryGetValue(token, out CalledMethod? known)) return known;
        MethodDefinitionHandle? own = null;
        FieldDefinitionHandle? gives = null;
        try
        {
            own = OwnMethodOf(token);
            if (own is { } one) gives = _assembly.FieldGivenBy(one);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // As above.
        }
        CalledMethod called = new(own, gives, AsksForNull(token));
        _called.Add(token, called);
        return called;
    }

    /// <summary>The method of this assembly that a token names. One of a generic type has the type with its arguments in front of it.</summary>
    private MethodDefinitionHandle? OwnMethodOf(EntityHandle token)
    {
        if (token.Kind == HandleKind.MethodSpecification) token = _metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method;
        if (token.Kind == HandleKind.MethodDefinition) return (MethodDefinitionHandle)token;
        if (token.Kind != HandleKind.MemberReference || _metadata.GetMemberReference((MemberReferenceHandle)token).Parent is not { Kind: HandleKind.TypeSpecification } parent) return null;
        if (CilMethod.TypeAt(_assembly, parent, CilContext.None) is not { Kind: CilTypeKind.Generic, Element: { Kind: CilTypeKind.Named } type } || type.Assembly != _assembly || type.Handle.Kind != HandleKind.TypeDefinition) return null;
        return CilMethod.Resolve(_assembly, token, CilContext.None).Handle;
    }

    private bool AsksForNull(EntityHandle token)
    {
        (StringHandle name, EntityHandle type) = token.Kind switch
        {
            HandleKind.MemberReference when _metadata.GetMemberReference((MemberReferenceHandle)token) is var member => (member.Name, member.Parent),
            HandleKind.MethodDefinition when _metadata.GetMethodDefinition((MethodDefinitionHandle)token) is var method => (method.Name, method.GetDeclaringType()),
            _ => default,
        };
        // A type of the program can have the name of one of .NET, and its method can ask for something else.
        if (name.IsNil || type.Kind is not (HandleKind.TypeReference or HandleKind.TypeDefinition) || !_assembly.IsOfCoreLib(type)) return false;
        return _metadata.GetString(name) switch
        {
            "IsNullOrEmpty" or "IsNullOrWhiteSpace" => _assembly.NameOf(type) == "System.String",
            "ThrowIfNull" => _assembly.NameOf(type) == "System.ArgumentNullException",
            "ThrowIfNullOrEmpty" or "ThrowIfNullOrWhiteSpace" => _assembly.NameOf(type) == "System.ArgumentException",
            _ => false,
        };
    }

    /// <summary>One walk through a method.</summary>
    private sealed class Walk(NullsInOldCode nulls, MethodDefinitionHandle handle)
    {
        private readonly MethodDefinition _method = nulls._metadata.GetMethodDefinition(handle);

        /// <summary>The arguments that are null at some time.</summary>
        private readonly HashSet<int> _given = [.. nulls._given.GetValueOrDefault(handle) ?? []];
        private readonly Dictionary<int, int> _at = [];
        private readonly HashSet<int> _meets = [];
        private readonly Dictionary<int, State> _before = [];
        private readonly Stack<int> _ways = new();

        /// <summary>For each <c>finally</c> and each place to which a way goes behind it: the fields that are written before it on all of these ways.</summary>
        private readonly Dictionary<(int Region, int Target), ImmutableHashSet<FieldDefinitionHandle>> _left = [];

        /// <summary>What is known at the end of each <c>finally</c>.</summary>
        private readonly Dictionary<int, State> _finished = [];
        private List<CilInstruction> _code = [];
        private ImmutableArray<ExceptionRegion> _regions = [];
        private int _arguments;
        private bool _canGiveArgument;

        /// <summary>For a constructor, the fields that its object has. Null for every other method.</summary>
        private ImmutableHashSet<FieldDefinitionHandle>? _toWrite;

        public void Run()
        {
            if (_method.RelativeVirtualAddress == 0) return;
            MethodBodyBlock body = nulls._assembly.BodyAt(_method.RelativeVirtualAddress);
            (_code, _regions) = (CilCode.Read(body.GetILReader(), ""), body.ExceptionRegions);
            // Nobody can run a method without code. No compiler makes one.
            if (_code.Count == 0) return;
            bool isStatic = (_method.Attributes & MethodAttributes.Static) != 0;
            // The object with the variables of a lambda gets them from the method that makes it, right behind its constructor.
            if (!isStatic && CilMethod.IsNamedByTheRuntime(_method) && !nulls._assembly.HasHiddenName(_method.GetDeclaringType()))
                _toWrite = [.. nulls._metadata.GetTypeDefinition(_method.GetDeclaringType()).GetFields().Where(f => (nulls._metadata.GetFieldDefinition(f).Attributes & FieldAttributes.Static) == 0)];
            foreach (CilInstruction call in _code.Where(static i => i.Operation is ILOpCode.Call or ILOpCode.Callvirt))
                if (nulls.MethodAt(call).Own is { } own) nulls.NoteCall(own, handle);
            _canGiveArgument = nulls.CanGiveArgument(_method);
            if (_toWrite is null && !_code.Any(Shows)) return;

            for (int i = 0; i < _code.Count; i++)
            {
                _at.Add(_code[i].Offset, i);
                if (_code[i].IsBranch) _meets.Add((int)_code[i].Operand);
                _meets.UnionWith(_code[i].Targets ?? []);
            }
            foreach (ExceptionRegion region in _regions) _meets.Add(region.TryOffset);
            _arguments = _code.Max(static i => CilStack.ArgumentOf(i) ?? -1) + 1;
            var variables = new Value[_arguments + _code.Max(static i => CilStack.LocalOf(i) ?? -1) + 1];
            for (int i = 0; i < variables.Length; i++)
                variables[i] = i == 0 && _arguments > 0 && !isStatic ? Other with { Is = Kinds.Other | Kinds.This } : i < _arguments ? Other with { Is = _given.Contains(i) ? Kinds.Null | Kinds.Other : Kinds.Other, Arguments = BitOf(i) } : Other;
            Come(_code[0].Offset, new State([], variables, []));
            while (_ways.TryPop(out int at)) Follow(at);
        }

        /// <summary>Whether an instruction can say something about null. In most methods none does.</summary>
        private bool Shows(CilInstruction instruction) => instruction.Operation switch
        {
            >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3 or ILOpCode.Ldarg or ILOpCode.Ldarg_s => _canGiveArgument && (CilStack.ArgumentOf(instruction) != 0 || (_method.Attributes & MethodAttributes.Static) != 0),
            ILOpCode.Ldnull or ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s => true,
            ILOpCode.Stfld or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj when _given.Count > 0 => true,
            ILOpCode.Call or ILOpCode.Callvirt => nulls.MethodAt(instruction) is var called && (called.AsksForNull || (called.Own is { } own && (nulls._giveNull.Contains(own) || nulls._giveArguments.ContainsKey(own)))),
            _ => false,
        };

        /// <summary>What another way brings to an instruction is put together with what was there.</summary>
        private void Come(int offset, State state)
        {
            if (!_at.ContainsKey(offset)) return;
            if (_before.TryGetValue(offset, out State? known))
            {
                if (known.Stack.Count != state.Stack.Count) throw new BadImageFormatException();
                bool hasChanged = false;
                for (int i = 0; i < known.Stack.Count; i++) known.Stack[i] = Both(known.Stack[i], state.Stack[i], ref hasChanged);
                for (int i = 0; i < known.Variables.Length; i++) known.Variables[i] = Both(known.Variables[i], state.Variables[i], ref hasChanged);
                ImmutableHashSet<FieldDefinitionHandle> written = known.Written.Intersect(state.Written);
                if (written.Count != known.Written.Count) hasChanged = true;
                if (!hasChanged) return;
                _before[offset] = state = known with { Written = written };
            }
            else
            {
                _before.Add(offset, state = new State([.. state.Stack], [.. state.Variables], state.Written));
            }
            _ways.Push(offset);
        }

        /// <summary>An exception can come at each instruction of a <c>try</c> block. So a handler gets the variables as they are at any of them.</summary>
        private void Handle(int offset, State state)
        {
            foreach (ExceptionRegion region in _regions)
            {
                bool isCondition = region.Kind == ExceptionRegionKind.Filter && offset >= region.FilterOffset && offset < region.HandlerOffset;
                if (!isCondition && !IsIn(offset, region.TryOffset, region.TryLength)) continue;
                int handler = region.Kind == ExceptionRegionKind.Filter && !isCondition ? region.FilterOffset : region.HandlerOffset;
                if (handler != offset) Come(handler, new State(region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter ? [Other] : [], state.Variables, state.Written));
            }
        }

        /// <summary>Whether a <c>finally</c> runs when a way leaves a <c>try</c>. Then the way goes on where the last one of them ends, with what they have put into the variables.</summary>
        private bool LeavesByFinally(int offset, int target, State state)
        {
            int last = -1;
            for (int i = 0; i < _regions.Length; i++)
                if (_regions[i].Kind == ExceptionRegionKind.Finally && IsIn(offset, _regions[i].TryOffset, _regions[i].TryLength) && !IsIn(target, _regions[i].TryOffset, _regions[i].TryLength)) last = i;
            if (last < 0) return false;
            _left[(last, target)] = _left.TryGetValue((last, target), out ImmutableHashSet<FieldDefinitionHandle>? written) ? written.Intersect(state.Written) : state.Written;
            if (_finished.TryGetValue(last, out State? end)) Come(target, end with { Written = end.Written.Union(state.Written) });
            return true;
        }

        private void Finish(int offset, State state)
        {
            for (int i = 0; i < _regions.Length; i++)
            {
                if (_regions[i].Kind != ExceptionRegionKind.Finally || !IsIn(offset, _regions[i].HandlerOffset, _regions[i].HandlerLength)) continue;
                var end = new State([], [.. state.Variables], state.Written);
                bool hasChanged = false;
                if (_finished.TryGetValue(i, out State? known))
                    for (int k = 0; k < end.Variables.Length; k++) end.Variables[k] = Both(known.Variables[k], end.Variables[k], ref hasChanged);
                _finished[i] = end;
                foreach (((int region, int target), ImmutableHashSet<FieldDefinitionHandle> written) in _left.ToArray())
                    if (region == i) Come(target, end with { Written = end.Written.Union(written) });
                // The first one is the innermost.
                return;
            }
        }

        private static bool IsIn(int offset, int first, int length) => offset >= first && offset < first + length;

        private static Value Both(Value one, Value other, ref bool hasChanged)
        {
            Kinds kinds = ((one.Is | other.Is) & (Kinds.Null | Kinds.Other | Kinds.NullOfItsOwn)) | (one.Is & other.Is & (Kinds.This | Kinds.Place | Kinds.OfThis));
            // The place of a field is not what is in a field.
            ImmutableHashSet<FieldDefinitionHandle> fields = one.IsPlace == other.IsPlace ? one.Fields.Union(other.Fields) : [];
            ulong arguments = one.Arguments | other.Arguments;
            if (kinds == one.Is && fields.Count == one.Fields.Count && arguments == one.Arguments) return one;
            hasChanged = true;
            return new Value(kinds, fields, arguments);
        }

        private void Follow(int offset)
        {
            State before = _before[offset];
            var state = new State([.. before.Stack], [.. before.Variables], before.Written);
            for (int i = _at[offset]; i < _code.Count; i++)
            {
                CilInstruction instruction = _code[i];
                if (instruction.Offset != offset && _meets.Contains(instruction.Offset))
                {
                    Come(instruction.Offset, state);
                    return;
                }
                if (instruction.Operation == ILOpCode.Ret && _toWrite is not null) nulls._found.UnionWith(_toWrite.Except(state.Written));
                // What `calli` takes is not known here.
                if (instruction.Operation == ILOpCode.Ret && state.Stack is [.., var result]) nulls.GiveBack(handle, result);
                if (instruction.Operation is ILOpCode.Ret or ILOpCode.Calli or ILOpCode.Jmp) return;
                if (_regions.Length > 0) Handle(instruction.Offset, state);
                Step(instruction, ref state);
                if (instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s)
                {
                    state.Stack.Clear();
                    if (LeavesByFinally(instruction.Offset, (int)instruction.Operand, state)) return;
                }
                if (instruction.Operation == ILOpCode.Endfinally) Finish(instruction.Offset, state);
                if (instruction.IsBranch) Come((int)instruction.Operand, state);
                foreach (int target in instruction.Targets ?? []) Come(target, state);
                if (!instruction.FallsThrough) return;
            }
        }

        private void Step(CilInstruction instruction, ref State state)
        {
            List<Value> stack = state.Stack;
            switch (instruction.Operation)
            {
                case ILOpCode.Ldnull:
                    stack.Add(Null);
                    return;
                case ILOpCode.Dup:
                    stack.Add(Pop());
                    stack.Add(stack[^1]);
                    return;
                case ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                    // Whoever has the place can write there.
                    state.Variables[Variable()] = Other;
                    stack.Add(Other);
                    return;
                case var store when CilStack.IsStore(store):
                    state.Variables[Variable()] = Pop();
                    return;
                case var load when CilStack.LocalOf(instruction) is not null || CilStack.ArgumentOf(instruction) is not null:
                    stack.Add(state.Variables[Variable()]);
                    return;
                // Neither makes something else of null, or of an object.
                case ILOpCode.Castclass or ILOpCode.Box:
                    return;
                case ILOpCode.Ldfld:
                    Pop();
                    stack.Add(nulls.FieldAt(instruction) is { } read ? Other with { Fields = [read] } : Other);
                    return;
                case ILOpCode.Ldflda:
                {
                    Kinds owner = Pop().IsThis ? Kinds.OfThis : Kinds.None;
                    stack.Add(nulls.FieldAt(instruction) is { } there ? new Value(Kinds.Other | Kinds.Place | owner, [there]) : Other);
                    return;
                }
                case ILOpCode.Stfld:
                {
                    Value value = Pop(), into = Pop();
                    if (nulls.FieldAt(instruction) is not { } field) return;
                    if (value.HasNull) nulls._found.Add(field);
                    if (into.IsThis && _toWrite is not null) state = state with { Written = state.Written.Add(field) };
                    return;
                }
                case ILOpCode.Stobj:
                    Pop();
                    if (Pop().IsThis && _toWrite is not null) state = state with { Written = _toWrite };
                    return;
                case ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                    Ask(Pop());
                    return;
                case ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Bne_un or ILOpCode.Bne_un_s or ILOpCode.Ceq or ILOpCode.Cgt_un or ILOpCode.Clt_un:
                {
                    Value right = Pop(), left = Pop();
                    if (right.IsOnlyNull) Ask(left);
                    if (left.IsOnlyNull) Ask(right);
                    if (!instruction.IsBranch) stack.Add(Other);
                    return;
                }
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    Call(instruction, ref state);
                    return;
            }
            (int takes, int puts) = CilStack.Of(nulls._assembly, instruction);
            for (int i = 0; i < takes; i++) Pop();
            for (int i = 0; i < puts; i++) stack.Add(Other);

            Value Pop()
            {
                if (stack.Count == 0) throw new BadImageFormatException();
                Value top = stack[^1];
                stack.RemoveAt(stack.Count - 1);
                return top;
            }

            int Variable() => CilStack.ArgumentOf(instruction) ?? (_arguments + CilStack.LocalOf(instruction)!.Value);
        }

        private void Ask(Value value)
        {
            if (!value.IsPlace) nulls._found.UnionWith(value.Fields);
        }

        private void Call(CilInstruction instruction, ref State state)
        {
            bool isNew = instruction.Operation == ILOpCode.Newobj;
            (int takes, int puts) = CilStack.Of(nulls._assembly, instruction);
            if (takes > state.Stack.Count) throw new BadImageFormatException();
            CalledMethod called = nulls.MethodAt(instruction);
            List<Value> given = state.Stack[^takes..];
            state.Stack.RemoveRange(state.Stack.Count - takes, takes);
            if (called.AsksForNull && given.Count > 0) Ask(given[0]);
            // A new object is not on the stack, and is the first argument all the same.
            int first = isNew ? 1 : 0;
            for (int i = 0; i < given.Count; i++)
            {
                if (called.Own is { } own && given[i].HasNull) nulls.Give(own, i + first);
                // A field that goes out by `out` is written then. Of a method of another assembly that is not known, and `ref` is there to write, too.
                if (_toWrite is not null && (given[i].Is & Kinds.OfThis) != 0 && (called.Own is not { } to || IsOut(to, i + first))) state = state with { Written = state.Written.Union(given[i].Fields) };
            }
            // The other constructor is looked at by itself.
            if (_toWrite is not null && !isNew && called.Own is { } next && given is [{ IsThis: true }, ..] && nulls._metadata.GetMethodDefinition(next) is var other && other.GetDeclaringType() == _method.GetDeclaringType()
                && CilMethod.IsNamedByTheRuntime(other)) state = state with { Written = _toWrite };
            if (puts == 0) return;
            var result = new Value(Kinds.Other, called.Gives is { } gives ? [gives] : []);
            if (!isNew && called.Own is { } giver)
            {
                if (nulls._giveNull.Contains(giver)) result = result with { Is = result.Is | Null.Is };
                ulong back = nulls._giveArguments.GetValueOrDefault(giver);
                bool hasMore = false;
                // What is given back as it was is no place, even if it was one: then it is a reference, and no model has a method that gives one.
                for (int i = 0; i < given.Count; i++)
                    if ((back & BitOf(i)) != 0 && !given[i].IsPlace) result = Both(result, given[i], ref hasMore);
            }
            state.Stack.Add(result);
        }

        private bool IsOut(MethodDefinitionHandle called, int argument)
        {
            MethodDefinition method = nulls._metadata.GetMethodDefinition(called);
            int number = argument + ((method.Attributes & MethodAttributes.Static) != 0 ? 1 : 0);
            return method.GetParameters().Select(nulls._metadata.GetParameter).Any(p => p.SequenceNumber == number && (p.Attributes & ParameterAttributes.Out) != 0);
        }
    }
}
