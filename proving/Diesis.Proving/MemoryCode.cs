// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>A variable of the code: a parameter, a local, or one that stands for the parameter or local of a method that was put into this one.</summary>
/// <param name="Name">Its name, if the file has one.</param>
/// <param name="Type">Its type.</param>
/// <param name="IsZero">Whether .NET clears it before the method begins.</param>
internal sealed record MemoryVariable(string? Name, CilType Type, bool IsZero)
{
    /// <summary>Whether what the variable leads to stays where it is, as long as the variable has it: C# makes such a one for each <c>fixed</c>.</summary>
    public bool IsHeld => Type.Text.StartsWith("pinned ", System.StringComparison.Ordinal);
}

/// <summary>Where an instruction comes from: the method that has it, and its place there.</summary>
internal readonly record struct CodeOrigin(CilMethod Method, int Offset);

/// <summary>
/// The instructions of a method for a model with one memory. Small methods stand in the place of their calls, so a <c>Span</c>, a property or a struct of one number leaves no trace in a model.
/// </summary>
/// <remarks>
/// What is put in does the same as the call: the arguments are put into new variables first, the last one first, as they lie on the stack. A return goes on behind the call.
/// </remarks>
internal sealed partial class MemoryCode
{
    /// <summary>A method of the program with more bytes stays a call, so that a theorem about it is of use in its callers.</summary>
    private const int MostOwnBytes = 24;

    /// <summary>The same for a method of .NET.</summary>
    private const int MostBytesOfNet = 100;

    private const int MostDepth = 16, MostInstructions = 30_000;

    /// <summary>How many methods can stand in one another in the place of their calls. In a method that becomes too long with them, fewer do, and at last none: then it has its own instructions, and no more.</summary>
    private int Depth { get; init; } = MostDepth;

    private readonly Func<CilMethod, bool> _hasMeaning;

    /// <summary>Which objects come to the calls, as far as who uses the method says it.</summary>
    public Arrivals? Arrivals { get; }
    private readonly List<CilInstruction> _code = [];
    private readonly Dictionary<int, CodeOrigin> _origins = [];
    private readonly List<MemoryVariable> _variables = [];
    private readonly Dictionary<int, CilType> _typesAt = [];
    private readonly Dictionary<int, CilMethod> _methodsAt = [];

    /// <summary>The instructions behind <c>readonly.</c>.</summary>
    private readonly HashSet<int> _readOnly = [];
    private int _next;

    private MemoryCode(CilMethod method, Func<CilMethod, bool> hasMeaning)
    {
        _hasMeaning = hasMeaning;
        Arrivals = method.Arrivals;
        // Its code is the same for each use.
        Method = method.With(null);
    }

    public CilMethod Method { get; }

    public List<CilInstruction> Instructions => _code;

    /// <summary>The parameters with <c>this</c>, then all locals.</summary>
    public IReadOnlyList<MemoryVariable> Variables => _variables;

    public int Parameters { get; private set; }

    /// <summary>How many variables the method itself has. Behind them are those of the methods in the place of their calls.</summary>
    public int OwnVariables { get; private set; }

    public CodeOrigin OriginOf(CilInstruction instruction) => _origins[instruction.Offset];

    /// <summary>The type for an instruction that was written here and names none in a file.</summary>
    public CilType? TypeAt(CilInstruction instruction) => _typesAt.GetValueOrDefault(instruction.Offset);

    /// <summary>The method that a call runs, when it is known here.</summary>
    public CilMethod? MethodAt(CilInstruction instruction) => _methodsAt.GetValueOrDefault(instruction.Offset);

    /// <summary>Whether <c>readonly.</c> stands before an instruction that gives the place of an element.</summary>
    public bool IsReadOnly(CilInstruction instruction) => _readOnly.Contains(instruction.Offset);

    /// <summary>Is told which instructions are copies of others.</summary>
    public void Copied(Dictionary<int, int> copiedFrom)
    {
        foreach ((int copy, int from) in copiedFrom)
        {
            _origins.Add(copy, _origins[from]);
            if (_typesAt.TryGetValue(from, out CilType? type)) _typesAt.Add(copy, type);
            if (_methodsAt.TryGetValue(from, out CilMethod? method)) _methodsAt.Add(copy, method);
            if (_forOneClass.Contains(from)) _forOneClass.Add(copy);
            if (_classes.TryGetValue(from, out CilType? of)) _classes.Add(copy, of);
            if (_codes.TryGetValue(from, out CilMethod? code)) _codes.Add(copy, code);
            if (_asked.TryGetValue(from, out AskedFor? asked)) _asked.Add(copy, asked);
            if (_refusals.TryGetValue(from, out NotModeledException? refusal)) _refusals.Add(copy, refusal);
            if (_ofDimensions.TryGetValue(from, out ArrayMethod? ofDimensions)) _ofDimensions.Add(copy, ofDimensions);
            if (_readOnly.Contains(from)) _readOnly.Add(copy);
            if (_unknown.TryGetValue(from, out (bool, CilType?) unknown)) _unknown.Add(copy, unknown);
            if (_places.TryGetValue(from, out Place place)) _places.Add(copy, place);
            if (_given.TryGetValue(from, out CilType[]? given)) _given.Add(copy, given);
        }
        CopyOrder(copiedFrom);
    }

    /// <param name="method">The method.</param>
    /// <param name="hasMeaning">Whether a call of a method has a meaning of its own in a model, so that its code is of no interest.</param>
    /// <exception cref="NotModeledException">The method has no code that could be followed.</exception>
    public static MemoryCode Read(CilMethod method, Func<CilMethod, bool> hasMeaning)
    {
        foreach (int depth in (int[])[MostDepth, 2])
        {
            try
            {
                return Read(method, hasMeaning, depth);
            }
            catch (NotModeledException problem) when (problem.Construct == TooLong)
            {
            }
        }
        return Read(method, hasMeaning, 0);
    }

    private const string TooLong = "a method with too many instructions";

    private static MemoryCode Read(CilMethod method, Func<CilMethod, bool> hasMeaning, int depth)
    {
        var code = new MemoryCode(method, hasMeaning) { Depth = depth };
        method = code.Method;
        code._variables.AddRange(ParametersOf(method));
        code.Parameters = code._variables.Count;
        code.Add(method, 0, code.Parameters, null, [method]);
        return code;
    }

    /// <summary>The parameters of a method, <c>this</c> first. That of a struct is a reference to it.</summary>
    public static IEnumerable<MemoryVariable> ParametersOf(CilMethod method)
    {
        if (!method.IsStatic) yield return new MemoryVariable("this", ThisOf(method), false);
        string?[] names = method.ParameterNames();
        for (int i = 0; i < names.Length; i++) yield return new MemoryVariable(names[i], method.Signature.ParameterTypes[i], false);
    }

    /// <summary>The type that a method is declared in.</summary>
    public static CilType TypeOf(CilMethod method)
    {
        CodeAssembly assembly = method.Assembly;
        CilType declared = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, method.DeclaringType, 0));
        return method.Context.OfType.Count == 0 ? declared : assembly.Types.GetGenericInstantiation(declared, [.. method.Context.OfType]);
    }

    private static CilType ThisOf(CilMethod method)
    {
        CilType type = TypeOf(method);
        return CodeTypes.IsStruct(method.Assembly, method.DeclaringType) ? method.Assembly.Types.GetByReferenceType(type) : type;
    }

    /// <summary>The body of a method that says what the method does.</summary>
    public static MethodBodyBlock BodyOf(CilMethod method)
    {
        if (method.IsOpen) throw new NotModeledException("a generic method or type without its type arguments", method.Display);
        if (method.IsAbstract) throw new NotModeledException("a call of a method without code", method.Display);
        if ((method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged)) != 0 || method.Address == 0)
            throw new NotModeledException("a method without code of its own", method.Display);
        if (TakesLock(method) && !method.IsStatic && CodeTypes.IsStruct(method.Assembly, method.DeclaringType)) throw new NotModeledException("a method that takes a lock on a struct", method.Display);
        if (IsMadeIntoTask(method)) throw new NotModeledException("a method that the runtime makes into a task", method.Display);
        if (IsReplaced(method)) throw new NotModeledException("a method that the runtime replaces", method.Display);
        MethodBodyBlock body = method.Assembly.BodyAt(method.Address);
        // Methods that the runtime replaces are often written as a call of themselves.
        if (method.Assembly.IsPartOfDotnet && CallsOnlyItself(method, body)) throw new NotModeledException("a method that the runtime replaces", method.Display);
        return body;
    }

    /// <summary>Whether a method has code, and .NET runs this and nothing else.</summary>
    public static bool SaysWhatItDoes(CilMethod method)
        => method.Address != 0 && (method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged)) == 0 && !IsReplaced(method)
            && !(method.Assembly.IsPartOfDotnet && CallsOnlyItself(method, method.Assembly.BodyAt(method.Address))) && !IsMadeIntoTask(method);

    /// <summary>Whether the runtime makes the task that the method gives back (<c>MethodImplAttributes.Async</c>, from .NET 11 on). The code gives back what the task has in the end, and a call comes back when the code waits for the first time.</summary>
    private static bool IsMadeIntoTask(CilMethod method) => ((int)method.Implementation & 0x2000) != 0;

    /// <summary>Whether .NET takes the lock of the object, or of the type for a static method, before the first instruction, and leaves it at the end.</summary>
    public static bool TakesLock(CilMethod method) => (method.Implementation & MethodImplAttributes.Synchronized) != 0;

    /// <summary>Whether the runtime may put something else in the place of a method, of which its code says nothing.</summary>
    public static bool IsReplaced(CilMethod method) => (method.IsIntrinsic || IsOfReplacedType(method)) && !KnownIntrinsics.HasOwnCode(method);

    /// <summary>Whether the runtime may replace every method of the type that a method stands in, or of one around it.</summary>
    private static bool IsOfReplacedType(CilMethod method)
    {
        MetadataReader metadata = method.Assembly.Metadata;
        for (TypeDefinitionHandle type = method.DeclaringType; !type.IsNil; type = metadata.GetTypeDefinition(type).GetDeclaringType())
            if (method.Assembly.HasAttribute(metadata.GetTypeDefinition(type).GetCustomAttributes(), "System.Runtime.CompilerServices.IntrinsicAttribute")) return true;
        return false;
    }

    private static bool CallsOnlyItself(CilMethod method, MethodBodyBlock body)
    {
        foreach (CilInstruction instruction in CilCode.Read(body.GetILReader(), method.Display))
        {
            if (instruction.Operation is ILOpCode.Nop or ILOpCode.Ldarg_s or ILOpCode.Ldarg or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3)) continue;
            return instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt && CilMethod.Resolve(method.Assembly, CilStack.TokenOf(instruction), method.Context).Handle == method.Handle;
        }
        return false;
    }

    // ---- writing --------------------------------------------------------------------------

    /// <summary>A method whose code is written here, and which variables it has here.</summary>
    /// <param name="Method">The method.</param>
    /// <param name="Code">Its instructions.</param>
    /// <param name="Arguments">Which variable has its first parameter.</param>
    /// <param name="Locals">Which variable has its first local.</param>
    /// <param name="Regions">Its <c>try</c> blocks with what catches there, an inner one before the one around it.</param>
    /// <param name="Exceptions">For each of these, the variable that has the exception.</param>
    /// <param name="Conditions">For each of these, what is known of its condition. Null for one without, and for one that only looks at the exception.</param>
    /// <param name="Answers">For each of these, the variable that keeps the answer of its condition while a <c>finally</c> runs, or -1.</param>
    /// <param name="Around">The methods that this one was put into, the outer one first, with itself.</param>
    private sealed record Body(CilMethod Method, List<CilInstruction> Code, int Arguments, int Locals, IReadOnlyList<ExceptionRegion> Regions, int[] Exceptions, Condition?[] Conditions, int[] Answers, List<CilMethod> Around);

    /// <summary>A part of a method that is written once more, with where everything stands in it. The first one is the whole method.</summary>
    private sealed class Copy(Copy? around, int region, Asked? asked = null)
    {
        /// <summary>The number of the <c>finally</c> that is copied, or of the <c>catch</c> whose condition is, or -1.</summary>
        public int Region { get; } = region;

        /// <summary>For the copy of a condition, when it is asked.</summary>
        public Asked? Asked { get; } = asked;

        /// <summary>For the copy of a condition, where its code goes on after an exception.</summary>
        public int Fails { get; set; }

        /// <summary>Where each instruction stands now. A call that is replaced begins with the first instruction that stands for it.</summary>
        public Dictionary<int, int> At { get; } = [];

        /// <summary>Where the code begins that takes an exception of a <c>try</c> block. It can begin at different places for the times at which a condition is asked.</summary>
        public Dictionary<(int Region, Asked Asked), int> Takes { get; } = [];

        /// <summary>The jumps to the end of the copy.</summary>
        public List<int> Ends { get; } = [];

        public int Of(int offset) => At.TryGetValue(offset, out int there) ? there : around!.Of(offset);

        public int TakesOf(int one, Asked asked) => Takes.TryGetValue((one, asked), out int there) ? there : around!.TakesOf(one, asked);

        public void TakesAlways(int one, int there)
        {
            foreach (Asked asked in Enum.GetValues<Asked>()) Takes.Add((one, asked), there);
        }
    }

    /// <summary>What is still to be written of a way out of <c>try</c> blocks: their <c>finally</c> blocks, and then a jump.</summary>
    private sealed record Way(Copy From, int[] Through, int Target)
    {
        public int At { get; set; }
    }

    /// <summary>For each instruction in a method with <c>try</c> blocks, the part that it is in and where it comes from. Both decide what takes its exceptions, and the number of the first block that can do so.</summary>
    private readonly Dictionary<int, Place> _places = [];

    /// <param name="Copy">The part.</param>
    /// <param name="Offset">Where it comes from.</param>
    /// <param name="From">The number of the first block that can take its exceptions.</param>
    /// <param name="Asked">For an exception that is thrown again, when the conditions of these blocks are asked.</param>
    private readonly record struct Place(Copy Copy, int Offset, int From, Asked? Asked = null);

    private Place? _place;
    private List<(CilType? Type, int From, int To)> _caught = [];

    /// <summary>What takes an exception of an instruction, the nearest first: the type that it takes, or null for everything, and where its code begins.</summary>
    /// <param name="offset">The instruction.</param>
    /// <param name="isOfCall">Whether the exception comes out of the method that the instruction calls.</param>
    public IEnumerable<(CilType? Type, int Start)> HandlersAt(int offset, bool isOfCall)
    {
        if (!_places.TryGetValue(offset, out Place place)) yield break;
        // A condition that throws says no.
        if (place.Copy.Asked is not null)
        {
            yield return (null, place.Copy.Fails);
            yield break;
        }
        Asked asked = place.Asked ?? (isOfCall ? AskedAfter(offset) : Asked.AtOnce);
        for (int i = place.From; i < _caught.Count; i++)
            if (place.Offset >= _caught[i].From && place.Offset < _caught[i].To) yield return (_caught[i].Type, place.Copy.TakesOf(i, asked));
    }

    /// <summary>Everywhere an exception of an instruction can come to.</summary>
    public IEnumerable<int> StartsAt(int offset) => HandlersAt(offset, isOfCall: false).Concat(HandlersAt(offset, isOfCall: true)).Select(static h => h.Start).Distinct();

    public bool HasHandlers => _caught.Count > 0;

    /// <summary>Writes the code of a method behind what is there.</summary>
    /// <param name="method">The method.</param>
    /// <param name="arguments">Which variable has its first parameter.</param>
    /// <param name="locals">Which variable is to have its first local.</param>
    /// <param name="end">Is told the jumps for its returns, or null for the method itself.</param>
    /// <param name="around">The methods that this one was put into, the outer one first, with itself.</param>
    private void Add(CilMethod method, int arguments, int locals, List<int>? end, List<CilMethod> around)
    {
        MethodBodyBlock body = BodyOf(method);
        CodeAssembly assembly = method.Assembly;
        if (locals != _variables.Count) throw new InvalidOperationException("The variables of a method stand behind those that are there.");
        CilType[] types = body.LocalSignature.IsNil ? [] : [.. assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(assembly.Types, method.Context)];
        IReadOnlyDictionary<int, string> names = assembly.LocalNames(method.Handle);
        for (int i = 0; i < types.Length; i++) _variables.Add(new MemoryVariable(names.GetValueOrDefault(i), types[i], body.LocalVariablesInitialized));
        if (end is null) OwnVariables = _variables.Count;

        List<CilInstruction> code = CilCode.Read(body.GetILReader(), method.Display);
        assembly.Library.LoadedTypes.Require(method, body, code, types);
        int parameters = method.Signature.ParameterTypes.Length + (method.IsStatic ? 0 : 1);
        if (code.Exists(i => CilStack.LocalOf(i) >= types.Length || CilStack.ArgumentOf(i) >= parameters)) throw new NotModeledException("a variable that does not exist", method.Display);
        if (end is not null)
        {
            // The method may be called in a loop. Its variables begin anew each time.
            for (int i = 0; i < types.Length; i++)
            {
                _typesAt.Add(_next, types[i]);
                Write(new CodeOrigin(method, 0), ILOpCode.Arglist, body.LocalVariablesInitialized ? 0 : 1);
                Write(new CodeOrigin(method, 0), ILOpCode.Stloc, locals + i);
            }
        }

        int[] exceptions = new int[body.ExceptionRegions.Length], answers = new int[body.ExceptionRegions.Length];
        var conditions = new Condition?[body.ExceptionRegions.Length];
        if (body.ExceptionRegions.Length > 0)
        {
            if (end is not null) throw new InvalidOperationException("A method with a try block stays a call.");
            var caught = new List<(CilType?, int, int)>();
            for (int i = 0; i < exceptions.Length; i++)
            {
                ExceptionRegion region = body.ExceptionRegions[i];
                if (region.Kind == ExceptionRegionKind.Filter) conditions[i] = ConditionOf(method, code, body.ExceptionRegions, region);
                CilType? type = region.Kind == ExceptionRegionKind.Catch ? CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, region.CatchType, method.Context)) : null;
                caught.Add((type, region.TryOffset, region.TryOffset + region.TryLength));
                exceptions[i] = _variables.Count;
                _variables.Add(new MemoryVariable(null, type ?? assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object), true));
            }
            _hasConditions = conditions.Any(static c => c is not null);
            for (int i = 0; i < answers.Length; i++)
            {
                // Whether such a condition is asked depends on all that are asked before it.
                if (_hasConditions && body.ExceptionRegions[i].Kind == ExceptionRegionKind.Filter) conditions[i] ??= new Condition(int.MaxValue, false, true);
                answers[i] = -1;
                if (conditions[i] is null || !body.ExceptionRegions.Any(r => IsLast(r) && IsInTry(r.HandlerOffset, body.ExceptionRegions[i]))) continue;
                answers[i] = _variables.Count;
                _variables.Add(new MemoryVariable(null, assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Boolean), true));
            }
            _caught = caught;
        }

        var whole = new Copy(null, -1);
        var own = new Body(method, code, arguments, locals, body.ExceptionRegions, exceptions, conditions, answers, around);
        var jumps = new List<(int Index, Copy Copy)>();
        var ways = new List<Way>();
        var jumpsToWays = new List<(int Index, Way Way)>();
        WritePart(own, 0, int.MaxValue, whole, end, jumps, ways, jumpsToWays);
        for (int i = 0; i < ways.Count; i++)
        {
            Way way = ways[i];
            way.At = _next;
            foreach (int region in way.Through)
            {
                ExceptionRegion last = own.Regions[region];
                var copy = new Copy(way.From, region);
                WritePart(own, last.HandlerOffset, last.HandlerOffset + last.HandlerLength, copy, end, jumps, ways, jumpsToWays);
                foreach (int jump in copy.Ends) _code[jump] = _code[jump] with { Operand = _next };
            }
            _place = null;
            jumps.Add((_code.Count, way.From));
            Write(new CodeOrigin(method, way.Target), ILOpCode.Br, way.Target);
        }
        if (exceptions.Length > 0) _place = null;
        foreach ((int index, Copy copy) in jumps)
        {
            CilInstruction instruction = _code[index];
            _code[index] = instruction with { Operand = instruction.IsBranch ? copy.Of((int)instruction.Operand) : instruction.Operand, Targets = [.. instruction.Targets.Select(copy.Of)] };
        }
        foreach ((int index, Way way) in jumpsToWays) _code[index] = _code[index] with { Operand = way.At };
    }

    /// <summary>Writes some instructions of a method.</summary>
    private void WritePart(Body body, int from, int to, Copy copy, List<int>? end, List<(int Index, Copy Copy)> jumps, List<Way> ways, List<(int Index, Way Way)> jumpsToWays)
    {
        CilMethod method = body.Method;
        CilType? constrained = null;
        for (int k = 0; k < body.Code.Count; k++)
        {
            CilInstruction instruction = body.Code[k];
            if (instruction.Offset < from || instruction.Offset >= to) continue;
            if (_code.Count > MostInstructions && Depth > 0) throw new NotModeledException(TooLong, Method.Display);
            if (body.Regions.Count > 0) _place = new Place(copy, instruction.Offset, 0);
            bool isWritten = copy.Asked is not null && WriteUnknownPart(body, instruction, copy);
            for (int region = 0; region < body.Regions.Count && copy.Asked is null; region++)
            {
                ExceptionRegion of = body.Regions[region];
                bool hasCondition = of.Kind == ExceptionRegionKind.Filter;
                if (body.Conditions[region] is not null)
                {
                    // The condition is written for each time at which it can be asked.
                    isWritten |= IsIn(instruction.Offset, of.FilterOffset, of.HandlerOffset - of.FilterOffset);
                    if (of.HandlerOffset != instruction.Offset) continue;
                    WriteQuestions(body, region, copy);
                    _place = new Place(copy, instruction.Offset, 0);
                    Write(instruction, ILOpCode.Ldloc, body.Exceptions[region]);
                    continue;
                }
                // Here an exception comes in. A `finally` that is written for a way out of its block is entered without one.
                if ((hasCondition ? of.FilterOffset : of.HandlerOffset) == instruction.Offset && region != copy.Region)
                {
                    if (IsLast(of) && AsksBefore(body, region))
                    {
                        WriteQuestionsBefore(body, region, copy);
                        _place = new Place(copy, instruction.Offset, 0);
                        continue;
                    }
                    copy.TakesAlways(region, _next);
                    Write(instruction, ILOpCode.Stloc, body.Exceptions[region]);
                    if (of.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter) Write(instruction, ILOpCode.Ldloc, body.Exceptions[region]);
                }
                // The block of a `catch` whose condition holds stands behind the condition.
                if (hasCondition && of.HandlerOffset == instruction.Offset) Write(instruction, ILOpCode.Ldloc, body.Exceptions[region]);
            }
            if (isWritten) continue;
            copy.At.Add(instruction.Offset, _next);
            if (_made is not [.., var last] || last.Count != _variables.Count) _made.Add((_next, _variables.Count));
            if (CilStack.ArgumentOf(instruction) is { } argument) Write(instruction, Renamed(instruction.Operation), body.Arguments + argument);
            else if (CilStack.LocalOf(instruction) is { } local) Write(instruction, Renamed(instruction.Operation), body.Locals + local);
            else if (instruction.Operation == ILOpCode.Ret && end is not null)
            {
                end.Add(_code.Count);
                Write(instruction, ILOpCode.Br, 0);
            }
            else if (instruction.Operation == ILOpCode.Constrained)
            {
                constrained = CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, CilStack.TokenOf(instruction), method.Context));
                continue;
            }
            else if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj)
            {
                if (instruction.Operation != ILOpCode.Newobj) NoteOrder(body, k, copy, constrained);
                Call(method, instruction, constrained, constrained is null && k > 0 ? LoadedBy(body, k - 1) : null, body.Around);
                constrained = null;
            }
            else if (instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s)
            {
                int target = (int)instruction.Operand;
                int[] through = [.. Enumerable.Range(0, body.Regions.Count).Where(r => body.Regions[r] is { Kind: ExceptionRegionKind.Finally } last && IsIn(instruction.Offset, last.TryOffset, last.TryLength) && !IsIn(target, last.TryOffset, last.TryLength))];
                if (through.Length == 0) jumps.Add((_code.Count, copy));
                else
                {
                    Way? way = ways.Find(w => w.From == copy && w.Target == target && w.Through.SequenceEqual(through));
                    if (way is null) ways.Add(way = new Way(copy, through, target));
                    jumpsToWays.Add((_code.Count, way));
                }
                Write(instruction, ILOpCode.Leave, target);
            }
            else if (instruction.Operation == ILOpCode.Endfinally)
            {
                int region = HandlerAround(body, instruction.Offset, isCatch: false);
                if (region == copy.Region)
                {
                    copy.Ends.Add(_code.Count);
                    Write(instruction, ILOpCode.Br, 0);
                }
                else
                {
                    // Whoever is next has been asked before this block ran.
                    _place = new Place(copy, instruction.Offset, 0, Asked.Before);
                    ThrowAgain(instruction, body.Exceptions[region]);
                }
            }
            else if (instruction.Operation == ILOpCode.Endfilter && copy.Asked is not null)
            {
                copy.Ends.Add(_code.Count);
                Write(instruction, ILOpCode.Br, 0);
            }
            else if (instruction.Operation == ILOpCode.Endfilter)
            {
                int region = Enumerable.Range(0, body.Regions.Count).First(r => body.Regions[r].Kind == ExceptionRegionKind.Filter && body.Regions[r].HandlerOffset == instruction.Next);
                Write(instruction, ILOpCode.Brtrue, _next + 3);
                // The next `catch` of the same block is asked, and then those around it.
                _place = new Place(copy, body.Regions[region].TryOffset, region + 1);
                ThrowAgain(instruction, body.Exceptions[region]);
            }
            else if (instruction.Operation == ILOpCode.Rethrow) ThrowAgain(instruction, body.Exceptions[HandlerAround(body, instruction.Offset, isCatch: true)]);
            else if (instruction.Operation == ILOpCode.Ldftn && constrained is not null)
            {
                _methodsAt.Add(_next, CilMethod.ResolveForDelegate(constrained, method.Assembly, CilStack.TokenOf(instruction), method.Context));
                constrained = null;
                Write(instruction, instruction.Operation, instruction.Operand);
            }
            else if (instruction.Operation == ILOpCode.Ldvirtftn && constrained is null && k + 1 < body.Code.Count && body.Code[k + 1] is { Operation: ILOpCode.Newobj } making && !IsJumpedTo(body, making.Offset) && WriteVirtualDelegate(method, instruction, making)) k++;
            else if (NullableAt(method, instruction) is { } maybe) WriteNullable(maybe, instruction.Operation, new CodeOrigin(method, instruction.Offset), body.Around);
            else if (instruction.Operation == ILOpCode.Box && k + 1 < body.Code.Count && body.Code[k + 1].Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s && IsNeverNull(method, instruction))
            {
                // C# asks whether a value of a type parameter is null, and a number or struct never is.
                Write(instruction, ILOpCode.Pop, 0);
                Write(instruction, ILOpCode.Ldc_i4_1, 0);
            }
            else
            {
                if (instruction.IsBranch || instruction.Targets.Length > 0) jumps.Add((_code.Count, copy));
                if (k > 0 && body.Code[k - 1].Operation == ILOpCode.Readonly) _readOnly.Add(_next);
                Write(instruction, instruction.Operation, instruction.Operand);
            }
        }

        void Write(CilInstruction from, ILOpCode operation, long operand) => this.Write(new CodeOrigin(method, from.Offset), operation, operand, from.Targets);

        void ThrowAgain(CilInstruction instruction, int variable) => this.ThrowAgain(new CodeOrigin(method, instruction.Offset), variable);

        static int HandlerAround(Body body, int offset, bool isCatch)
        {
            for (int i = 0; i < body.Regions.Count; i++)
                if (body.Regions[i].Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter == isCatch && IsIn(offset, body.Regions[i].HandlerOffset, body.Regions[i].HandlerLength)) return i;
            throw new NotModeledException("a damaged try block", body.Method.Display, offset);
        }
    }

    private static bool IsIn(int offset, int from, int length) => offset >= from && offset < from + length;

    private void ThrowAgain(CodeOrigin origin, int variable)
    {
        Write(origin, ILOpCode.Ldloc, variable);
        Write(origin, ILOpCode.Throw, IsThrownAgain);
    }

    /// <summary>The type of the variable that an instruction loads for the one behind it, when no object of a class below it can be there.</summary>
    private CilType? LoadedBy(Body body, int index)
    {
        CilInstruction load = body.Code[index];
        if (load.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s || IsStore(load.Operation)) return null;
        int? variable = CilStack.ArgumentOf(load) is { } argument ? body.Arguments + argument : CilStack.LocalOf(load) is { } local ? body.Locals + local : null;
        // Somebody may jump to the second instruction with another object.
        if (variable is not { } number || IsJumpedTo(body, load.Next)) return null;
        CilType type = _variables[number].Type;
        return !type.IsPlace && !CodeTypes.IsStruct(type) && MemoryTranslator.IsSealed(type) ? type : null;
    }

    private static bool IsJumpedTo(Body body, int offset) => body.Code.Exists(i => (i.IsBranch && i.Operand == offset) || i.Targets.Contains(offset));

    /// <summary>The operand of a <c>throw</c> of an exception that was thrown before.</summary>
    public const long IsThrownAgain = 1;

    private static bool IsNeverNull(CilMethod method, CilInstruction box)
    {
        CilType type = CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, CilStack.TokenOf(box), method.Context));
        return CodeTypes.IsStruct(type) && type.Element?.Text != "System.Nullable`1";
    }

    private void Write(CodeOrigin origin, ILOpCode operation, long operand, int[]? targets = null)
    {
        _origins.Add(_next, origin);
        if (_place is { } place) _places.Add(_next, place);
        _code.Add(new CilInstruction(_next, _next + 1, operation, operand, targets ?? []));
        _next++;
    }

    /// <summary>All variables are locals to the code that is written here, but the parameters keep their numbers.</summary>
    private static ILOpCode Renamed(ILOpCode operation) => operation switch
    {
        ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s => ILOpCode.Ldloca,
        ILOpCode.Starg or ILOpCode.Starg_s or ILOpCode.Stloc or ILOpCode.Stloc_s or (>= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3) => ILOpCode.Stloc,
        _ => ILOpCode.Ldloc,
    };

    /// <summary>What stops a model at some instructions. Code that .NET never comes to does not matter.</summary>
    private readonly Dictionary<int, NotModeledException> _refusals = [];

    /// <summary>The end of a model, where it is reached.</summary>
    public const long IsRefused = -11;

    public NotModeledException RefusalAt(CilInstruction instruction) => _refusals[instruction.Offset];

    /// <summary>Ends every way that leads to an instruction.</summary>
    public void EndAt(int offset, NotModeledException why)
    {
        int at = _code.FindIndex(i => i.Offset == offset);
        _next = Math.Max(_next, _code.Max(static i => i.Next));
        _code[at] = new CilInstruction(offset, _code[at].Next, ILOpCode.Br, _next, []);
        _place = null;
        _refusals.Add(_next, why);
        Write(_origins[offset], ILOpCode.Ckfinite, IsRefused);
        Write(_origins[offset], ILOpCode.Ret, 0);
    }

    private void Call(CilMethod method, CilInstruction instruction, CilType? constrained, CilType? loaded, List<CilMethod> around)
    {
        int before = _next, depth = around.Count;
        try
        {
            CallMethod(method, instruction, constrained, loaded, around);
        }
        catch (NotModeledException problem) when (_next == before)
        {
            around.RemoveRange(depth, around.Count - depth);
            _refusals.Add(_next, problem);
            Write(new CodeOrigin(method, instruction.Offset), ILOpCode.Ckfinite, IsRefused);
        }
    }

    private void CallMethod(CilMethod method, CilInstruction instruction, CilType? constrained, CilType? loaded, List<CilMethod> around)
    {
        var origin = new CodeOrigin(method, instruction.Offset);
        if (ArrayMethod.At(method, instruction) is { } ofDimensions)
        {
            _ofDimensions.Add(_next, ofDimensions);
            Write(origin, ILOpCode.Ckfinite, OfDimensions);
            return;
        }
        CilMethod called = Named(method, instruction);
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        bool isVirtual = instruction.Operation == ILOpCode.Callvirt && called.IsVirtual;
        if (constrained is { Kind: CilTypeKind.AnyClass } && called.IsStatic)
        {
            // Each class has its own.
            WriteUnknown(called, ILOpCode.Call, isOfAnyClass: true, origin, constrained);
            return;
        }
        if (constrained is not null && (called.IsStatic || CodeTypes.IsStruct(constrained)) && MissingLibrary.Has(constrained))
        {
            // Which methods the type has, only its file says.
            WriteUnknown(called, ILOpCode.Call, isOfAnyClass: true, origin, constrained);
            return;
        }
        if (constrained is not null)
        {
            // The method that a type has for a call of an interface or of a virtual method. For a class it is asked for at the call.
            if (!called.IsStatic && CodeTypes.IsStruct(constrained) && (called.IsVirtual || called.TypeName is "System.Object" or "System.ValueType" or "System.Enum") && MethodOf(called, constrained) is null)
            {
                CallBoxed(called, constrained, origin);
                return;
            }
            if (called.IsStatic || CodeTypes.IsStruct(constrained)) (called, isVirtual) = (Constrained(called, constrained, origin), false);
        }
        if (!isNew && called.Name == "Invoke" && CodeTypes.IsDelegate(called.Assembly, called.DeclaringType))
        {
            CallDelegate(called, origin);
            return;
        }
        if (isVirtual && called.IsOverridable && (!_hasMeaning(called) || MemoryTranslator.IsForOneClass(called)))
        {
            CallVirtual(called, constrained, called.Signature.ParameterTypes.Length == 0 ? loaded : null, origin, around);
            return;
        }
        if (constrained is not null && !CodeTypes.IsStruct(constrained) && !called.IsStatic)
        {
            LoadObject(called, constrained, origin);
            constrained = null;
        }
        if (isNew && called.Assembly.Name == "System.Private.CoreLib" && called.TypeName == "System.String") (called, isNew, instruction) = (MakerOfText(called, origin), false, instruction with { Operation = ILOpCode.Call });
        // A delegate and an exception of .NET are made here.
        if (!(isNew && (CodeTypes.IsDelegate(called.Assembly, called.DeclaringType) || MemoryTranslator.IsExceptionOfNet(TypeOf(called)))) && IsUnknown(called))
        {
            WriteUnknown(called, constrained is not null && !isNew ? ILOpCode.Call : instruction.Operation, isOfAnyClass: false, origin);
            return;
        }
        bool isStruct = isNew && CodeTypes.IsStruct(called.Assembly, called.DeclaringType);
        bool isPutIn = !isVirtual && (!isNew || isStruct) && !_hasMeaning(called) && IsSmall(called, around);
        if (isPutIn && !isStruct)
        {
            PutIn(called, instruction.Operation, origin, around);
            return;
        }
        if (!isStruct)
        {
            _methodsAt.Add(_next, called);
            // The object of a struct is a reference to it.
            Write(origin, constrained is not null && !isNew ? ILOpCode.Call : instruction.Operation, instruction.Operand);
            return;
        }
        NewStruct(called, isPutIn, origin, around);
    }

    /// <summary>A call on a variable of a type parameter is given the place of the object. Takes the object from there, below the arguments on the stack.</summary>
    private void LoadObject(CilMethod called, CilType type, CodeOrigin origin)
    {
        int first = _variables.Count, count = called.Signature.ParameterTypes.Length;
        _variables.AddRange(called.Signature.ParameterTypes.Select(static p => new MemoryVariable(null, p, false)));
        for (int i = count - 1; i >= 0; i--) Write(origin, ILOpCode.Stloc, first + i);
        _typesAt.Add(_next, type);
        Write(origin, ILOpCode.Ldobj, 0);
        for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
    }

    private void NewStruct(CilMethod called, bool isPutIn, CodeOrigin origin, List<CilMethod> around)
    {
        // The new struct stands in a variable, and the constructor is given its place.
        int first = TakeArguments(called, 1, origin), made = _variables.Count;
        CilType type = TypeOf(called);
        _variables.Add(new MemoryVariable(null, type, true));
        Write(origin, ILOpCode.Ldloca, made);
        _typesAt.Add(_next, type);
        Write(origin, ILOpCode.Initobj, 0);
        Write(origin, ILOpCode.Ldloca, made);
        Write(origin, ILOpCode.Stloc, first);
        if (isPutIn) PutBody(called, first, origin, around);
        else
        {
            for (int i = 0; i <= called.Signature.ParameterTypes.Length; i++) Write(origin, ILOpCode.Ldloc, first + i);
            _methodsAt.Add(_next, called);
            Write(origin, ILOpCode.Call, 0);
        }
        Write(origin, ILOpCode.Ldloc, made);
    }

    /// <summary>The constructors of <c>string</c> have no code. For each the runtime calls a method that gives the text.</summary>
    private static CilMethod MakerOfText(CilMethod constructor, CodeOrigin origin)
        => CilMethod.OfType(constructor.Assembly, constructor.DeclaringType).FirstOrDefault(m => m.Name == "Ctor" && m.IsStatic && m.Signature.ParameterTypes.Select(static p => p.Text).SequenceEqual(constructor.Signature.ParameterTypes.Select(static p => p.Text)))
            ?? throw new NotModeledException("new string", origin.Method.Display, origin.Offset);

    /// <summary>Writes a method in the place of its call.</summary>
    private void PutIn(CilMethod called, ILOpCode call, CodeOrigin origin, List<CilMethod> around)
    {
        int first = TakeArguments(called, 0, origin);
        // The call asks whether there is an object, before anything of the method runs.
        if (call == ILOpCode.Callvirt && !called.IsStatic && !CodeTypes.IsStruct(called.Assembly, called.DeclaringType))
        {
            Write(origin, ILOpCode.Ldloc, first);
            Write(origin, ILOpCode.Ckfinite, AskForObject);
        }
        PutBody(called, first, origin, around);
    }

    /// <summary>Puts each argument from the stack into a variable of its own, the last one first.</summary>
    /// <param name="called">The method.</param>
    /// <param name="given">The number of the first parameter that is on the stack.</param>
    /// <param name="origin">Where the call is.</param>
    /// <returns>The number of the first of these variables.</returns>
    private int TakeArguments(CilMethod called, int given, CodeOrigin origin)
    {
        MemoryVariable[] parameters = [.. ParametersOf(called)];
        int first = _variables.Count;
        _variables.AddRange(parameters.Select(static p => p with { IsZero = false }));
        for (int i = parameters.Length - 1; i >= given; i--) Write(origin, ILOpCode.Stloc, first + i);
        return first;
    }

    private void PutBody(CilMethod called, int first, CodeOrigin origin, List<CilMethod> around)
    {
        var ends = new List<int>();
        int own = _variables.Count;
        around.Add(called);
        Add(called, first, own, ends, around);
        around.RemoveAt(around.Count - 1);
        // A return goes on behind the last instruction. There is always one more, so that something stands there.
        foreach (int jump in ends) _code[jump] = _code[jump] with { Operand = _next };
        if (MakesText(called)) Write(origin, ILOpCode.Ckfinite, GivesText);
        else Write(origin, ILOpCode.Nop, 0);
        // With the method, its `fixed` ends. C# lets go of the object there itself, but not where a `return` stands in it.
        for (int i = own; i < _variables.Count; i++)
        {
            if (!_variables[i].IsHeld) continue;
            if (MemoryLayouts.Unmarked(_variables[i].Type).IsPlace)
            {
                Write(origin, ILOpCode.Ldc_i4_0, 0);
                Write(origin, ILOpCode.Conv_u, 0);
            }
            else Write(origin, ILOpCode.Ldnull, 0);
            Write(origin, ILOpCode.Stloc, i);
        }
    }

    /// <summary>The operand with which <c>ckfinite</c> stands for the end of a method of .NET in the place of its call, when it gives back a text that it has made.</summary>
    public const long GivesText = -31;

    /// <summary>
    /// Whether a method of .NET makes a text by writing into a new one, and gives it back. Until then others can write into it as well: <c>string.Create</c> gives it to a method of the program, and that can give its address to anybody.
    /// </summary>
    public static bool MakesText(CilMethod method)
    {
        if (method.Assembly.Name != RunMemory.CoreLibrary || method.Address == 0 || method.IsOpen || !method.Signature.ReturnType.Is(PrimitiveTypeCode.String)) return false;
        return CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display).Exists(i => i.Operation == ILOpCode.Call && CilStack.TokenOf(i) is { Kind: HandleKind.MethodDefinition } token && IsMaker((MethodDefinitionHandle)token));

        bool IsMaker(MethodDefinitionHandle called)
        {
            MetadataReader metadata = method.Assembly.Metadata;
            return metadata.StringComparer.Equals(metadata.GetMethodDefinition(called).Name, "FastAllocateString");
        }
    }

    /// <summary>The operand with which <c>ckfinite</c> stands for a call of a method that the runtime gives an array with several dimensions.</summary>
    public const long OfDimensions = -17;

    private readonly Dictionary<int, ArrayMethod> _ofDimensions = [];

    public ArrayMethod ArrayMethodAt(CilInstruction instruction) => _ofDimensions[instruction.Offset];

    /// <summary>The operand with which <c>ckfinite</c>, which C# never writes, stands for the question whether the value on the stack is null.</summary>
    public const long AskForObject = -7;

    private static CilMethod Named(CilMethod method, CilInstruction instruction)
    {
        try
        {
            CilMethod called = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(instruction), method.Context);
            // Inside of a generic type, a method of the same type can be named without its arguments.
            return called.IsOpen && called.Assembly == method.Assembly && called.DeclaringType == method.DeclaringType && called.Context.OfType.Count == 0
                ? new CilMethod(called.Assembly, called.Handle, called.Context with { OfType = method.Context.OfType }) : called;
        }
        catch (NotModeledException problem)
        {
            throw new NotModeledException(problem.Construct, method.Display, instruction.Offset);
        }
        catch (BadImageFormatException)
        {
            throw new NotModeledException("a damaged token", method.Display, instruction.Offset);
        }
    }

    /// <summary>The method of a struct that a call names by the method of an interface or of <c>object</c>.</summary>
    private static CilMethod Constrained(CilMethod called, CilType on, CodeOrigin origin)
        => MethodOf(called, on) ?? (called.IsStatic ? CilMethod.OfInterfaceFor(called, on) : null) ?? throw new NotModeledException("a call on a type parameter", origin.Method.Display, origin.Offset);

    // An enum has the hash code of its number.
    private static CilMethod? MethodOf(CilMethod called, CilType on) => CilMethod.InsteadOf(called, called.Name == "GetHashCode" && !called.IsStatic ? CodeTypes.Underlying(on) : on);

    /// <summary>Whether a method is short and simple enough to stand in the place of its call.</summary>
    private bool IsSmall(CilMethod method, List<CilMethod> around) => around.Count <= Depth && IsSmallIn(method, around);

    private static bool IsSmallIn(CilMethod method, List<CilMethod> around)
    {
        if (method.IsOpen || method.Address == 0 || method.IsAbstract || around.Contains(method)) return false;
        // A method that calls itself with a longer type each time has one model for all of these.
        if (AnyClass.IsIn(method) && around.Exists(m => m.Handle == method.Handle && m.Assembly == method.Assembly)) return false;
        if ((method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged | MethodImplAttributes.Synchronized)) != 0) return false;
        if (IsReplaced(method)) return false;
        MethodBodyBlock body = method.Assembly.BodyAt(method.Address);
        if (body.ExceptionRegions.Length > 0 || body.GetILBytes() is not { } bytes || bytes.Length > (method.Assembly.IsPartOfDotnet ? MostBytesOfNet : MostOwnBytes)) return false;
        // In its caller a variable gets its first value anew by way of the stack, and this one never stands there.
        if (VariablesOf(method).Any(method.Assembly.Library.MemoryLayouts.IsOnlyPlace)) return false;
        // A loop has a definition of its own, and is better proved once.
        // What it reserves on the stack is gone when it returns.
        return !CilCode.Read(body.GetILReader(), method.Display).Exists(static i => (i.IsBranch && i.Operand <= i.Offset) || i.Operation == ILOpCode.Localloc);
    }
}
