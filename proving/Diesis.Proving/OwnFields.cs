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
/// Which private fields have an array or object of their own: one that was made for this field, and that nobody else has. Such an array is in no other field and in no array, and only methods whose code was read have it
/// while they run.
/// </summary>
/// <remarks>
/// A copy of the whole object, as <c>MemberwiseClone</c> and a base class make it, has the same array in the same field. So two objects have different ones only when each is known to be no copy of the other. An object in
/// a field of its own is no copy, and has none: whoever copies an object has it, and what .NET's method for that is handed counts as given away.
/// <para>
/// A field counts only when there is a reason for every instruction of the assembly that names it. Each method that names it is followed, and with it each method that is handed what is in it. What becomes of the array is
/// known for a few instructions. All others give it away.
/// </para>
/// <para>
/// The address of an element or of a field leads to the array or object as well, so it counts as the same thing: <c>new Span&lt;int&gt;(ref _values[0])</c> gives <c>_values</c> away as <c>new Span&lt;int&gt;(_values)</c> does.
/// Only what reads or writes there and forgets the address leaves it alone.
/// </para>
/// </remarks>
internal sealed class OwnFields(CodeAssembly assembly)
{
    private readonly Dictionary<TypeDefinitionHandle, Facts> _types = [];

    /// <summary>For each field that has its name in front of that of its class, what it is.</summary>
    private readonly Dictionary<EntityHandle, FieldDefinitionHandle?> _others = [];

    /// <summary>For each own field, the methods with an instruction that names it. Null when there is code that was not understood, and it may be about any field.</summary>
    private Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>>? _names;
    private bool _hasLooked;

    /// <summary>Whether nobody has what is in a field but the object with the field.</summary>
    public bool IsOwn(FieldDefinitionHandle field) => CodeTypes.IsHidden(assembly, field) && FactsOf(field).Own.Contains(field);

    /// <summary>Whether a call can hand to a method what is in a field.</summary>
    /// <param name="field">A field for which <see cref="IsOwn"/> is true.</param>
    /// <param name="method">A method of the same assembly.</param>
    /// <param name="parameter">The number of its parameter, <c>this</c> first.</param>
    public bool MayBeHanded(FieldDefinitionHandle field, MethodDefinitionHandle method, int parameter) => FactsOf(field).IsHanded(field, new Argument(method, parameter));

    private Facts FactsOf(FieldDefinitionHandle field)
    {
        TypeDefinitionHandle type = assembly.Metadata.GetFieldDefinition(field).GetDeclaringType();
        if (_types.TryGetValue(type, out Facts? known)) return known;
        known = new Facts();
        try
        {
            known.Own.UnionWith(MayOwn(type));
            if (known.Own.Count > 0) Follow(known);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // There is code that nobody can follow, so nothing is known.
            known.Own.Clear();
        }
        _types.Add(type, known);
        return known;
    }

    // ---- which fields are asked about -----------------------------------------------------

    /// <summary>The fields of a type that could have something of their own, as far as their declarations say.</summary>
    private IEnumerable<FieldDefinitionHandle> MayOwn(TypeDefinitionHandle type)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        // Every variable with a struct has a copy of it, with the same arrays. With a layout of its own two fields can be one place.
        if (CodeTypes.IsStruct(assembly, type) || (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout) yield break;
        if ((definition.Attributes & Serializable) != 0 || TellsOthers(assembly, definition.GetCustomAttributes())) yield break;
        foreach (FieldDefinitionHandle handle in definition.GetFields())
        {
            FieldDefinition field = assembly.Metadata.GetFieldDefinition(handle);
            if (TellsOthers(assembly, field.GetCustomAttributes())) continue;
            if ((field.Attributes & (FieldAttributes.FieldAccessMask | FieldAttributes.Static)) != FieldAttributes.Private) continue;
            CilType content = field.DecodeSignature(assembly.Types, CilContext.None);
            if (content.Kind == CilTypeKind.Array || (content is { Kind: CilTypeKind.Named, IsValueType: false } && content.Handle.Kind == HandleKind.TypeDefinition)) yield return handle;
        }
    }

    /// <summary>
    /// Whether an attribute tells other code about a field, or about all fields of a type. A serializer, for one, puts there what it likes, such as one array into two fields. The attributes of the compiler and those for the
    /// programmer's tools do not.
    /// </summary>
    public static bool TellsOthers(CodeAssembly assembly, CustomAttributeHandleCollection attributes) => attributes.Any(a =>
        assembly.AttributeName(a) is var name && !name.StartsWith("System.Runtime.CompilerServices.", StringComparison.Ordinal) && !name.StartsWith("System.Diagnostics.", StringComparison.Ordinal) && !ForTools.Contains(name));

    /// <summary>What the compiler makes of <c>[Serializable]</c>. .NET has a name for it that is not to be used any more.</summary>
    public const TypeAttributes Serializable = (TypeAttributes)0x2000;

    private static readonly HashSet<string> ForTools =
    [
        "System.ObsoleteAttribute", "System.CLSCompliantAttribute", "System.Reflection.DefaultMemberAttribute", "System.ComponentModel.EditorBrowsableAttribute", "System.ComponentModel.BrowsableAttribute",
        "System.ComponentModel.DescriptionAttribute", "System.Runtime.Versioning.SupportedOSPlatformAttribute", "System.Runtime.Versioning.UnsupportedOSPlatformAttribute",
        "System.CodeDom.Compiler.GeneratedCodeAttribute", "System.Runtime.InteropServices.ComVisibleAttribute", "Microsoft.CodeAnalysis.EmbeddedAttribute",
    ];

    private Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>> FindNames()
    {
        var fields = new Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>>();
        foreach (MethodDefinitionHandle handle in assembly.Metadata.MethodDefinitions)
        {
            MethodDefinition method = assembly.Metadata.GetMethodDefinition(handle);
            if (method.RelativeVirtualAddress == 0)
            {
                // Such a method gives a reference to a private field.
                if (assembly.HasAttributeOfDotnet(method.GetCustomAttributes(), "System.Runtime.CompilerServices.UnsafeAccessorAttribute")) throw new NotModeledException("a method that reaches private fields");
                continue;
            }
            foreach (CilInstruction instruction in CilCode.Read(assembly.BodyAt(method.RelativeVirtualAddress).GetILReader(), ""))
            {
                if (OwnFieldAt(instruction) is not { } field) continue;
                if (!fields.TryGetValue(field, out HashSet<MethodDefinitionHandle>? methods)) fields.Add(field, methods = []);
                methods.Add(handle);
            }
        }
        return fields;
    }

    /// <summary>The field of this assembly that an instruction names.</summary>
    private FieldDefinitionHandle? OwnFieldAt(CilInstruction instruction)
    {
        if (instruction.Operation is not (ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldtoken)) return null;
        EntityHandle token = CilStack.TokenOf(instruction);
        if (token.Kind == HandleKind.FieldDefinition) return (FieldDefinitionHandle)token;
        if (token.Kind != HandleKind.MemberReference || assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() != MemberReferenceKind.Field) return null;
        if (_others.TryGetValue(token, out FieldDefinitionHandle? known)) return known;
        known = CodeTypes.OwnFieldOf(assembly, token);
        _others.Add(token, known);
        return known;
    }

    // ---- what becomes of what is in them --------------------------------------------------

    /// <summary>Goes through the methods until nothing more comes to light. Each round begins with what is still believed, and only takes away from it.</summary>
    private void Follow(Facts facts)
    {
        if (!_hasLooked)
        {
            _hasLooked = true;
            _names = FindNames();
        }
        if (_names is null)
        {
            facts.Own.Clear();
            return;
        }
        foreach (FieldDefinitionHandle field in facts.Own)
            foreach (MethodDefinitionHandle method in _names.GetValueOrDefault(field) ?? [])
                facts.Follow(method);
        do
        {
            facts.HasChanged = false;
            // More methods can come while these are read.
            for (int i = 0; i < facts.Methods.Count && facts.Own.Count > 0; i++) new Walk(this, facts, facts.Methods[i]).Run();
        }
        while (facts.HasChanged && facts.Own.Count > 0);
    }

    /// <summary>The method that a call runs, when it is one of this assembly whose code can be read. Null when it may be any other.</summary>
    private CilMethod? Followed(CilInstruction call)
    {
        try
        {
            CilMethod method = CilMethod.Resolve(assembly, CilStack.TokenOf(call), CilContext.None);
            if (method.Assembly != assembly || method.Address == 0 || (method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.Unmanaged)) != 0) return null;
            if (method.Signature.Header.CallingConvention == SignatureCallingConvention.VarArgs) return null;
            // A call of a virtual method can run that of a derived class, and one of an interface that of any class. A static one is called for a type parameter, and runs that of the type which stands for it.
            if (method.IsVirtual && (method.IsStatic
                || (call.Operation == ILOpCode.Callvirt && (method.IsOverridable || (assembly.Metadata.GetTypeDefinition(method.DeclaringType).Attributes & TypeAttributes.Interface) != 0)))) return null;
            return method;
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>What a method of .NET does with the arrays that it is handed, for the few of which that is known: nothing but to read and write their elements.</summary>
    private Outside OutsideMethod(CilInstruction call)
    {
        EntityHandle token = CilStack.TokenOf(call);
        if (token.Kind == HandleKind.MethodSpecification) token = assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method;
        if (token.Kind != HandleKind.MemberReference) return Outside.Unknown;
        MemberReference reference = assembly.Metadata.GetMemberReference((MemberReferenceHandle)token);
        if (reference.Parent.Kind != HandleKind.TypeReference) return Outside.Unknown;
        Outside known = (assembly.NameOf(reference.Parent), assembly.Metadata.GetString(reference.Name)) switch
        {
            ("System.Object", ".ctor") => Outside.Harmless,
            ("System.Array", "get_Length" or "Copy" or "Clear") => Outside.Harmless,
            ("System.Runtime.CompilerServices.RuntimeHelpers", "InitializeArray") => Outside.Harmless,
            // It gives the same array each time, but nobody can write to an array without elements.
            ("System.Array", "Empty") => Outside.GivesEmpty,
            _ => Outside.Unknown,
        };
        try
        {
            return known != Outside.Unknown && CilMethod.Resolve(assembly, token, CilContext.None).Assembly.Name == "System.Private.CoreLib" ? known : Outside.Unknown;
        }
        catch (NotModeledException)
        {
            return Outside.Unknown;
        }
    }

    /// <summary>Whether what a constructor makes is only known to whoever called it, if the constructor does not give it away. A finalizer has the object when nobody else has it any more.</summary>
    private bool HasNoFinalizer(TypeDefinitionHandle type)
    {
        if (assembly.HasFinalizer(type)) return false;
        while (true)
        {
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
            if (definition.BaseType.Kind != HandleKind.TypeDefinition) return CodeTypes.IsPlainClass(assembly, type);
            type = (TypeDefinitionHandle)definition.BaseType;
        }
    }

    /// <summary>Whether a variable of some type can have an array or an object. A struct can have one in a field, but what is put there is given away.</summary>
    private static bool CanHave(CilType type) => type.Kind switch
    {
        CilTypeKind.Primitive => type.Primitive == PrimitiveTypeCode.Object,
        CilTypeKind.Named or CilTypeKind.Generic => !(type.Element ?? type).IsValueType,
        CilTypeKind.Array => true,
        // A type parameter can be any type. A reference is no array, and what is read through it is unknown.
        _ => !type.IsPlace,
    };

    /// <summary>Whether what a method does with an argument is seen in its code: an array, an object, or the address of something in one. Null stands for <c>this</c>.</summary>
    private static bool IsFollowed(CilType? type) => type is null || type.IsPlace || CanHave(type);

    /// <summary>
    /// Whether a call hands the address of a struct to a method of .NET that only asks the struct for something. An address is never kept in an array or object, so the method could only give it back. It does not when its result
    /// is a plain value, a text or another object, and no reference, pointer or value of a type parameter. With the types here nobody else's code runs who could be handed it.
    /// </summary>
    private bool OnlyAsksStruct(CilInstruction call)
    {
        if (call.Operation != ILOpCode.Call || CilStack.TokenOf(call) is not { Kind: HandleKind.MemberReference } token) return false;
        try
        {
            CilMethod method = CilMethod.Resolve(assembly, token, CilContext.None);
            if (method.IsStatic || method.IsConstructor || method.Assembly.Name != "System.Private.CoreLib" || !CodeTypes.IsStruct(method.Assembly, method.DeclaringType)) return false;
            return PlainStructs.Contains(method.TypeName) && method.Signature.ReturnType.Kind != CilTypeKind.Other;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>Structs of .NET that have numbers only, and whose methods give no reference and no span to what is in them. The tests ask .NET whether that is so.</summary>
    internal static readonly IReadOnlySet<string> PlainStructs = new HashSet<string>
    {
        "System.Boolean", "System.Char", "System.SByte", "System.Byte", "System.Int16", "System.UInt16", "System.Int32", "System.UInt32", "System.Int64", "System.UInt64", "System.Int128", "System.UInt128", "System.IntPtr",
        "System.UIntPtr", "System.Half", "System.Single", "System.Double", "System.Decimal", "System.DateTime", "System.DateTimeOffset", "System.DateOnly", "System.TimeOnly", "System.TimeSpan", "System.Guid",
    };

    private enum Outside
    {
        Unknown,
        Harmless,
        GivesEmpty,
    }

    private enum OriginKind
    {
        /// <summary>Anything. Others may have it.</summary>
        Other,

        /// <summary>Made by an instruction of this method, and only in the variables of this method that say so.</summary>
        Made,

        /// <summary>What is or was in a field.</summary>
        Field,

        /// <summary>What the caller handed over.</summary>
        Argument,
    }

    /// <summary>Where a value may come from.</summary>
    /// <param name="Kind">What <paramref name="Number"/> is.</param>
    /// <param name="Number">An offset in the code, the row of a field, or the number of an argument.</param>
    private readonly record struct Origin(OriginKind Kind, int Number);

    private readonly record struct Argument(MethodDefinitionHandle Method, int Number);

    /// <summary>What is believed about the fields of one type.</summary>
    private sealed class Facts
    {
        private readonly HashSet<MethodDefinitionHandle> _followed = [];
        private readonly HashSet<Argument> _givenAway = [];
        private readonly HashSet<MethodDefinitionHandle> _notNew = [];
        private readonly Dictionary<Argument, HashSet<FieldDefinitionHandle>> _fieldsIn = [];
        private readonly HashSet<(Argument From, Argument To)> _handed = [];

        public HashSet<FieldDefinitionHandle> Own { get; } = [];

        public List<MethodDefinitionHandle> Methods { get; } = [];

        public bool HasChanged { get; set; }

        public void Follow(MethodDefinitionHandle method)
        {
            if (!_followed.Add(method)) return;
            Methods.Add(method);
            HasChanged = true;
        }

        public void GiveAway(FieldDefinitionHandle field) => HasChanged |= Own.Remove(field);

        public void GiveAway(Argument argument) => HasChanged |= _givenAway.Add(argument);

        public bool IsGivenAway(Argument argument) => _givenAway.Contains(argument);

        /// <summary>Says that a method gives something that is not only its caller's.</summary>
        public void GivesOther(MethodDefinitionHandle method) => HasChanged |= _notNew.Add(method);

        public bool GivesNew(MethodDefinitionHandle method) => !_notNew.Contains(method);

        public void Hand(FieldDefinitionHandle field, Argument to)
        {
            if (!_fieldsIn.TryGetValue(to, out HashSet<FieldDefinitionHandle>? fields)) _fieldsIn.Add(to, fields = []);
            HasChanged |= fields.Add(field);
        }

        public void Hand(Argument from, Argument to) => HasChanged |= _handed.Add((from, to));

        public bool IsHanded(FieldDefinitionHandle field, Argument to)
        {
            var seen = new HashSet<Argument>();
            var open = new Stack<Argument>([to]);
            while (open.TryPop(out Argument next))
            {
                if (!seen.Add(next)) continue;
                if (_fieldsIn.TryGetValue(next, out HashSet<FieldDefinitionHandle>? fields) && fields.Contains(field)) return true;
                foreach ((Argument before, Argument after) in _handed)
                    if (after == next) open.Push(before);
            }
            return false;
        }
    }

    /// <summary>What the variables of a method and its evaluation stack can have at some instruction.</summary>
    private sealed class State(ImmutableHashSet<Origin>[] variables, List<ImmutableHashSet<Origin>> stack)
    {
        public ImmutableHashSet<Origin>[] Variables { get; } = variables;

        public List<ImmutableHashSet<Origin>> Stack { get; } = stack;

        public State With(IEnumerable<ImmutableHashSet<Origin>> stack) => new([.. Variables], [.. stack]);

        public ImmutableHashSet<Origin> Pop()
        {
            if (Stack.Count == 0) throw new BadImageFormatException("The evaluation stack is empty.");
            ImmutableHashSet<Origin> top = Stack[^1];
            Stack.RemoveAt(Stack.Count - 1);
            return top;
        }

        /// <summary>Adds what the variables can have on another way to the same instruction.</summary>
        public bool Join(State other)
        {
            if (Stack.Count != other.Stack.Count) throw new BadImageFormatException("Two ways to one instruction have different stacks.");
            bool hasChanged = false;
            for (int i = 0; i < Variables.Length; i++) hasChanged |= Add(Variables[i], other.Variables[i], out Variables[i]);
            for (int i = 0; i < Stack.Count; i++)
            {
                hasChanged |= Add(Stack[i], other.Stack[i], out ImmutableHashSet<Origin> both);
                Stack[i] = both;
            }
            return hasChanged;
        }

        private static bool Add(ImmutableHashSet<Origin> one, ImmutableHashSet<Origin> other, out ImmutableHashSet<Origin> both)
        {
            both = ReferenceEquals(one, other) ? one : one.Union(other);
            return both.Count != one.Count;
        }

        /// <summary>Puts another origin wherever one is.</summary>
        public void Replace(Origin before, Origin after)
        {
            for (int i = 0; i < Variables.Length; i++) Variables[i] = In(Variables[i]);
            for (int i = 0; i < Stack.Count; i++) Stack[i] = In(Stack[i]);

            ImmutableHashSet<Origin> In(ImmutableHashSet<Origin> value) => value.Remove(before) is var without && ReferenceEquals(without, value) ? value : without.Add(after);
        }
    }

    /// <summary>One way through the code of a method, with everything that each variable can have.</summary>
    private sealed class Walk
    {
        private static readonly ImmutableHashSet<Origin> Other = [new Origin(OriginKind.Other, 0)];

        private readonly OwnFields _around;
        private readonly Facts _facts;
        private readonly CilMethod _method;
        private readonly List<CilInstruction> _code;
        private readonly Dictionary<int, int> _numbers = [];
        private readonly ImmutableArray<ExceptionRegion> _regions;
        private readonly int _arguments;
        private readonly int _locals;

        /// <summary>The variables to which the method has a reference. What is in them is read and written in other ways as well.</summary>
        private readonly HashSet<int> _referred = [];

        /// <summary>The instructions to which control can come from elsewhere than the one before, each with what the variables have there.</summary>
        private readonly Dictionary<int, State?> _entries = [];

        private readonly HashSet<int> _open = [];

        /// <summary>Where control goes when it leaves a <c>try</c>. A <c>finally</c> runs before, and which way goes through which is not asked.</summary>
        private readonly HashSet<int> _left = [];

        public Walk(OwnFields around, Facts facts, MethodDefinitionHandle method)
        {
            (_around, _facts) = (around, facts);
            CodeAssembly assembly = around.Assembly;
            _method = new CilMethod(assembly, method);
            MethodBodyBlock body = assembly.BodyAt(_method.Address);
            _code = CilCode.Read(body.GetILReader(), _method.Display);
            for (int i = 0; i < _code.Count; i++) _numbers.Add(_code[i].Offset, i);
            _regions = body.ExceptionRegions;
            _arguments = _method.Signature.ParameterTypes.Length + (_method.IsStatic ? 0 : 1);
            _locals = body.LocalSignature.IsNil ? 0 : assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(assembly.Types, CilContext.None).Length;
            foreach (CilInstruction instruction in _code)
            {
                if (instruction.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s) _referred.Add(VariableOf(instruction)!.Value);
                if (instruction.IsBranch) _entries[(int)instruction.Operand] = null;
                foreach (int target in instruction.Targets) _entries[target] = null;
                if (instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s) _left.Add((int)instruction.Operand);
            }
            foreach (ExceptionRegion region in _regions)
            {
                _entries[region.TryOffset] = _entries[region.HandlerOffset] = null;
                if (region.Kind == ExceptionRegionKind.Filter) _entries[region.FilterOffset] = null;
            }
        }

        public void Run()
        {
            if (_code.Count == 0) return;
            var first = new ImmutableHashSet<Origin>[_arguments + _locals];
            for (int i = 0; i < first.Length; i++)
            {
                bool isHanded = i < _arguments && IsFollowed(TypeOfArgument(i, _method));
                // Whoever has a reference to the variable can take out what the caller has put there, and that is known to nobody here.
                if (isHanded && _referred.Contains(i)) _facts.GiveAway(new Argument(_method.Handle, i));
                // A local variable begins with null, which nobody can write to.
                first[i] = _referred.Contains(i) ? Other : i >= _arguments ? [] : isHanded ? [new Origin(OriginKind.Argument, i)] : Other;
            }
            Enter(_code[0].Offset, new State(first, []));
            while (_open.Count > 0)
            {
                int start = _open.First();
                _open.Remove(start);
                From(start);
            }
        }

        private static CilType? TypeOfArgument(int number, CilMethod method) => method.IsStatic ? method.Signature.ParameterTypes[number] : number == 0 ? null : method.Signature.ParameterTypes[number - 1];

        private void Enter(int offset, State state)
        {
            if (!_numbers.ContainsKey(offset)) throw new BadImageFormatException("A jump goes into an instruction.");
            if (_entries.GetValueOrDefault(offset) is { } known)
            {
                if (known.Join(state)) _open.Add(offset);
                return;
            }
            _entries[offset] = state.With(state.Stack);
            _open.Add(offset);
        }

        /// <summary>Goes on from an instruction up to the next one to which there are more ways.</summary>
        private void From(int start)
        {
            State state = _entries[start]!.With(_entries[start]!.Stack);
            for (int i = _numbers[start]; ; i++)
            {
                if (i == _code.Count) throw new BadImageFormatException("Control goes behind the end of a method.");
                CilInstruction instruction = _code[i];
                if (instruction.Offset != start && _entries.ContainsKey(instruction.Offset))
                {
                    Enter(instruction.Offset, state);
                    return;
                }
                // An exception can come before the instruction has done anything, and when it has done all. In whole code the next instruction of the block says the second as well.
                EnterHandlers(instruction, state);
                Do(instruction, state);
                EnterHandlers(instruction, state);
                if (instruction.IsBranch) Enter((int)instruction.Operand, instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s ? state.With([]) : state);
                foreach (int target in instruction.Targets) Enter(target, state);
                if (instruction.Operation == ILOpCode.Endfinally)
                    foreach (int target in _left) Enter(target, state.With([]));
                if (instruction.Operation == ILOpCode.Endfilter)
                    foreach (ExceptionRegion region in _regions.Where(static r => r.Kind == ExceptionRegionKind.Filter)) Enter(region.HandlerOffset, state.With([Other]));
                if (!instruction.FallsThrough) return;
            }
        }

        private void EnterHandlers(CilInstruction instruction, State state)
        {
            foreach (ExceptionRegion region in _regions)
            {
                if (!IsIn(instruction.Offset, region) && !_regions.Any(r => IsInCondition(instruction.Offset, r) && (IsAround(region, r) || (IsAlwaysRun(region) && IsAround(r, region))))) continue;
                bool hasException = region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter;
                Enter(region.HandlerOffset, state.With(hasException ? [Other] : []));
                if (region.Kind == ExceptionRegionKind.Filter) Enter(region.FilterOffset, state.With([Other]));
            }

            static bool IsIn(int offset, ExceptionRegion region) => offset >= region.TryOffset && offset < region.TryOffset + region.TryLength;

            // A condition that says no, or fails, leads to the blocks that are asked after it for the same exception. They have what it wrote. So have the finally and fault blocks further in: .NET asks
            // the conditions, up to the first that says yes, before it runs one of these.
            static bool IsInCondition(int offset, ExceptionRegion region) => region.Kind == ExceptionRegionKind.Filter && offset >= region.FilterOffset && offset < region.HandlerOffset;

            static bool IsAlwaysRun(ExceptionRegion region) => region.Kind is ExceptionRegionKind.Finally or ExceptionRegionKind.Fault;

            static bool IsAround(ExceptionRegion outer, ExceptionRegion inner) => outer.TryOffset <= inner.TryOffset && outer.TryOffset + outer.TryLength >= inner.TryOffset + inner.TryLength;
        }

        private int? VariableOf(CilInstruction instruction)
        {
            int? variable = CilStack.ArgumentOf(instruction) ?? CilStack.LocalOf(instruction) + _arguments;
            return variable is null || (variable < _arguments + _locals && (CilStack.LocalOf(instruction) is not null || variable < _arguments)) ? variable : throw new BadImageFormatException("There is no such variable.");
        }

        private void Do(CilInstruction instruction, State state)
        {
            switch (instruction.Operation)
            {
                case ILOpCode.Dup:
                    state.Stack.Add(state.Stack.Count > 0 ? state.Stack[^1] : throw new BadImageFormatException("The evaluation stack is empty."));
                    return;
                case ILOpCode.Ldnull:
                    state.Stack.Add([]);
                    return;
                case ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                    state.Stack.Add(Other);
                    return;
                case (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldloc_3) or ILOpCode.Ldarg or ILOpCode.Ldarg_s or ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                    state.Stack.Add(state.Variables[VariableOf(instruction)!.Value]);
                    return;
                case var store when CilStack.IsStore(store):
                    int variable = VariableOf(instruction)!.Value;
                    if (_referred.Contains(variable)) GiveAway(state.Pop(), state);
                    else state.Variables[variable] = state.Pop();
                    return;
                case ILOpCode.Newarr:
                    state.Pop();
                    state.Stack.Add([new Origin(OriginKind.Made, instruction.Offset)]);
                    return;
                case ILOpCode.Castclass or ILOpCode.Isinst:
                    return;
                case ILOpCode.Ldfld:
                    state.Pop();
                    state.Stack.Add(_around.OwnFieldAt(instruction) is { } read && _facts.Own.Contains(read) ? [OriginOf(read)] : Other);
                    return;
                case ILOpCode.Stfld:
                    Put(state.Pop(), _around.OwnFieldAt(instruction), state);
                    state.Pop();
                    return;
                case ILOpCode.Ldflda or ILOpCode.Ldtoken:
                    // Whoever has a reference to a field can put anything there.
                    if (_around.OwnFieldAt(instruction) is { } referred) _facts.GiveAway(referred);
                    // And whoever has a reference into an object can change it.
                    state.Stack.Add(instruction.Operation == ILOpCode.Ldflda ? state.Pop() : Other);
                    return;
                case ILOpCode.Ldelema:
                    state.Pop();
                    state.Stack.Add(state.Pop());
                    return;
                case ILOpCode.Stobj or ILOpCode.Stind_i or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8):
                    GiveAway(state.Pop(), state);
                    state.Pop();
                    return;
                case ILOpCode.Stelem or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref):
                    GiveAway(state.Pop(), state);
                    state.Pop();
                    state.Pop();
                    return;
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    Call(instruction, state);
                    return;
                case ILOpCode.Ret:
                    if (_method.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) return;
                    ImmutableHashSet<Origin> result = state.Pop();
                    if (IsOnlyNew(result)) return;
                    _facts.GivesOther(_method.Handle);
                    GiveAway(result, state);
                    return;
                case ILOpCode.Calli or ILOpCode.Jmp or ILOpCode.Arglist:
                    throw new NotModeledException("a call that does not say what it calls");
            }
            (int takes, int puts) = CilStack.Of(_around.Assembly, instruction);
            for (int i = 0; i < takes; i++)
            {
                ImmutableHashSet<Origin> value = state.Pop();
                if (!OnlyLooks(instruction)) GiveAway(value, state);
            }
            for (int i = 0; i < puts; i++) state.Stack.Add(Other);
        }

        /// <summary>
        /// Whether an instruction only asks for the length, for an element, for what is at an address, whether it is null or whether two are the same one, or puts zeros at an address. What these give is a number or a copy of what
        /// was there, and never an address: <c>ldelema</c> and <c>ldflda</c> are no instructions of this kind.
        /// </summary>
        private static bool OnlyLooks(CilInstruction instruction) => instruction.IsBranch || instruction.Operation is ILOpCode.Pop or ILOpCode.Ldlen or ILOpCode.Ldelem
            or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref) or ILOpCode.Ldobj or (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_ref) or ILOpCode.Initobj or ILOpCode.Ceq or ILOpCode.Cgt_un;

        private static Origin OriginOf(FieldDefinitionHandle field) => new(OriginKind.Field, System.Reflection.Metadata.Ecma335.MetadataTokens.GetRowNumber(field));

        private static FieldDefinitionHandle FieldOf(Origin origin) => System.Reflection.Metadata.Ecma335.MetadataTokens.FieldDefinitionHandle(origin.Number);

        /// <summary>Whether nobody has it but the variables that say so. Null is no array.</summary>
        private static bool IsOnlyNew(ImmutableHashSet<Origin> value) => value.All(static o => o.Kind == OriginKind.Made);

        private void Put(ImmutableHashSet<Origin> value, FieldDefinitionHandle? field, State state)
        {
            if (field is not { } own || !_facts.Own.Contains(own))
            {
                GiveAway(value, state);
                return;
            }
            if (!IsOnlyNew(value))
            {
                _facts.GiveAway(own);
                GiveAway(value, state);
                return;
            }
            // From now on the field has it, so no variable can put it into another one.
            foreach (Origin made in value) state.Replace(made, OriginOf(own));
        }

        private void GiveAway(ImmutableHashSet<Origin> value, State state)
        {
            foreach (Origin origin in value)
            {
                switch (origin.Kind)
                {
                    case OriginKind.Made:
                        state.Replace(origin, new Origin(OriginKind.Other, 0));
                        break;
                    case OriginKind.Field:
                        _facts.GiveAway(FieldOf(origin));
                        break;
                    case OriginKind.Argument:
                        _facts.GiveAway(new Argument(_method.Handle, origin.Number));
                        break;
                }
            }
        }

        private void Call(CilInstruction instruction, State state)
        {
            (int takes, int puts) = CilStack.Of(_around.Assembly, instruction);
            var given = new ImmutableHashSet<Origin>[takes];
            for (int i = takes - 1; i >= 0; i--) given[i] = state.Pop();
            bool isNew = instruction.Operation == ILOpCode.Newobj;
            Outside outside = isNew ? Outside.Unknown : _around.OutsideMethod(instruction);
            if (outside != Outside.Unknown)
            {
                for (int i = 0; i < puts; i++) state.Stack.Add(outside == Outside.GivesEmpty ? [] : Other);
                return;
            }

            CilMethod? called = _around.Followed(instruction);
            int first = isNew ? 1 : 0;
            if (called is not null && given.Length + first != called.Signature.ParameterTypes.Length + (called.IsStatic ? 0 : 1)) throw new BadImageFormatException("A call has another number of arguments than its method.");
            for (int i = 0; i < given.Length; i++)
            {
                if (called is null)
                {
                    if (i > 0 || isNew || !_around.OnlyAsksStruct(instruction)) GiveAway(given[i], state);
                    continue;
                }
                var to = new Argument(called.Handle, i + first);
                bool isKnown = false;
                foreach (Origin origin in given[i])
                {
                    if (origin.Kind == OriginKind.Field) _facts.Hand(FieldOf(origin), to);
                    if (origin.Kind == OriginKind.Argument) _facts.Hand(new Argument(_method.Handle, origin.Number), to);
                    isKnown |= origin.Kind != OriginKind.Other;
                }
                if (isKnown) _facts.Follow(called.Handle);
                if (_facts.IsGivenAway(to) || !IsFollowed(TypeOfArgument(to.Number, called))) GiveAway(given[i], state);
            }
            if (puts == 0) return;
            bool givesNew = called is not null && (isNew
                ? !CodeTypes.IsStruct(_around.Assembly, called.DeclaringType) && _around.HasNoFinalizer(called.DeclaringType)
                : CanHave(called.Signature.ReturnType));
            if (givesNew)
            {
                _facts.Follow(called!.Handle);
                givesNew = isNew ? !_facts.IsGivenAway(new Argument(called.Handle, 0)) : _facts.GivesNew(called.Handle);
            }
            state.Stack.Add(givesNew ? [new Origin(OriginKind.Made, instruction.Offset)] : Other);
        }
    }

    private CodeAssembly Assembly => assembly;
}
