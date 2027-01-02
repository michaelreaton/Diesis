// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;

namespace Diesis.Proving;

/// <summary>The part of a static constructor that gives one static field its value, read as a method without parameters that returns this value.</summary>
/// <param name="Field">The field.</param>
/// <param name="From">Where the part begins in the code.</param>
/// <param name="To">Where the instruction stands that writes the field.</param>
internal sealed record StaticInitializer(FieldDefinitionHandle Field, int From, int To)
{
    /// <summary>For a value that no single part gives: the static constructor as a whole does, see <see cref="ConstructorRun"/>. There is no model of it.</summary>
    public static StaticInitializer Whole(FieldDefinitionHandle field) => new(field, 0, -1);

    public bool IsWhole => To < 0;
}

/// <summary>
/// What the <c>static readonly</c> fields have. Such a field is written once, by the static constructor of its type, before anybody can read it. So it has a value that is known, as long as the whole
/// static constructor does nothing but calculate: it is followed here from its first instruction to its last, with every number known.
/// </summary>
/// <remarks>
/// If any part of it could fail, every use of the type would fail, too, whatever part that is. So a type is refused unless each part is followed to its end, or consists of calls that never fail.
/// </remarks>
internal sealed partial class StaticFields
{
    private const string Unknown = "a static field whose value takes more than a calculation";

    /// <summary>More steps than any table of numbers needs.</summary>
    private const int MostSteps = 20_000;

    /// <summary>A longer array would be a longer text than anybody wants to read or to prove something about.</summary>
    public const int MostElements = 1024;

    private readonly Dictionary<(CodeAssembly Assembly, TypeDefinitionHandle Type), TypeFields> _types = [];
    private readonly Dictionary<(CodeAssembly, FieldDefinitionHandle, bool, bool), bool> _onlyRead = [];
    private readonly ModelValues _values = new();

    private sealed class TypeFields
    {
        public Dictionary<FieldDefinitionHandle, (ModelValue Value, CilMethod? Initializer)> Values { get; } = [];

        /// <summary>Why a field has no value here, although the static constructor writes it.</summary>
        public Dictionary<FieldDefinitionHandle, string> Problems { get; } = [];

        public bool IsReady { get; set; }

        /// <summary>What the parts that have been followed say, while a constructor that is known to end is followed in parts once more.</summary>
        public Dictionary<FieldDefinitionHandle, (ModelValue Value, CilMethod? Initializer)>? OfParts { get; set; }

        public string? Problem { get; set; }

        /// <summary>Why the static constructor is not a row of calculations, when it was followed as a whole after that. A field that has no value all the same is refused with this.</summary>
        public string? NoRow { get; set; }
    }

    /// <summary>What a field has, and the part of the static constructor that says so. Without one it has the zeros with which every field begins.</summary>
    /// <param name="home">The assembly with the field.</param>
    /// <param name="field">The field.</param>
    /// <param name="reader">The method that reads it.</param>
    /// <param name="models">Gives the model of a method.</param>
    /// <exception cref="NotModeledException">It can change, or its value is not known.</exception>
    public (ModelValue Value, CilMethod? Initializer) ValueOf(CodeAssembly home, FieldDefinitionHandle field, CilMethod reader, Func<CilMethod, MethodModel> models)
    {
        using CodeLibrary.StrictUse strict = home.Library.Strict();
        FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
        if ((definition.Attributes & FieldAttributes.Static) == 0) throw new NotModeledException("a damaged token");
        if ((definition.Attributes & FieldAttributes.InitOnly) == 0) throw new NotModeledException("a static field that can change");
        TypeDefinitionHandle type = definition.GetDeclaringType();
        if (home.Metadata.GetTypeDefinition(type).GetGenericParameters().Count > 0) throw new NotModeledException("a static field of a generic type");
        // One of them begins with bytes of the file, and the other has a value of its own in every thread.
        if ((definition.Attributes & FieldAttributes.HasFieldRVA) != 0 || home.HasAttributeOfDotnet(definition.GetCustomAttributes(), "System.ThreadStaticAttribute")) throw new NotModeledException(Unknown);

        // A part of the static constructor finds what the parts before it have written.
        bool isOwn = reader.Initializer is not null && reader.Assembly == home && reader.DeclaringType == type;
        TypeFields fields = isOwn ? _types[(home, type)] : FieldsOf(home, type, models);
        if ((isOwn && fields.OfParts is { } parts ? parts : fields.Values).TryGetValue(field, out (ModelValue Value, CilMethod? Initializer) known))
        {
            if (MayBeWritten(home, field)) throw new NotModeledException("a static field that is written through a reference");
            if (known.Value.Type.Kind == ModelTypeKind.Array && !IsOnlyRead(home, field, known.Initializer?.Initializer is { IsWhole: true })) throw new NotModeledException("a static field for an array that other code can change");
            return known;
        }
        string? problem = fields.Problems.GetValueOrDefault(field);
        throw new NotModeledException(isOwn ? problem ?? "a static field that is read before it is written" : problem == ConstructorRun.ReadEarly ? problem : fields.NoRow ?? Unknown);
    }

    /// <summary>Makes sure that the static constructor of a type ends, and does nothing of which a model would have to speak.</summary>
    /// <param name="home">The assembly with the type.</param>
    /// <param name="type">The type.</param>
    /// <param name="models">Gives the model of a method.</param>
    /// <exception cref="NotModeledException">It may do something else.</exception>
    public void RequireNoEffect(CodeAssembly home, TypeDefinitionHandle type, Func<CilMethod, MethodModel> models) => FieldsOf(home, type, models);

    private TypeFields FieldsOf(CodeAssembly home, TypeDefinitionHandle type, Func<CilMethod, MethodModel> models)
    {
        using CodeLibrary.StrictUse strict = home.Library.Strict();
        if (_types.TryGetValue((home, type), out TypeFields? fields))
        {
            // Who asks while the static constructor runs may find the field without its value.
            if (!fields.IsReady) throw new NotModeledException("a static constructor that needs its own type");
            return fields.Problem is { } known ? throw new NotModeledException(known) : fields;
        }
        _types.Add((home, type), fields = new TypeFields());
        try
        {
            try
            {
                Follow(home, type, fields, models);
                if (fields.Problems.Count > 0) TryRun(home, type, fields, models, isKnownToEnd: true);
            }
            catch (NotModeledException problem)
            {
                // One that is not a row of calculations may be known all the same, when it is followed as a whole.
                if (!TryRun(home, type, fields, models, isKnownToEnd: false)) throw;
                fields.NoRow = problem.Construct;
            }
        }
        catch (NotModeledException problem)
        {
            fields.Problem = problem.Construct;
            throw;
        }
        catch (BadImageFormatException)
        {
            fields.Problem = "code that cannot be read";
            throw;
        }
        finally
        {
            fields.IsReady = true;
        }
        return fields;
    }

    private void Follow(CodeAssembly home, TypeDefinitionHandle type, TypeFields fields, Func<CilMethod, MethodModel> models, bool isKnownToEnd = false)
    {
        MetadataReader metadata = home.Metadata;
        TypeDefinition definition = metadata.GetTypeDefinition(type);
        MethodDefinitionHandle constructor = CilMethod.StaticConstructorOf(home, type);
        FieldDefinitionHandle[] fixedFields = [.. definition.GetFields().Where(f => (metadata.GetFieldDefinition(f).Attributes & (FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRVA)) == (FieldAttributes.Static | FieldAttributes.InitOnly))];
        List<CilInstruction> code = [];
        if (!constructor.IsNil)
        {
            MethodBodyBlock body = home.BodyAt(metadata.GetMethodDefinition(constructor).RelativeVirtualAddress);
            if (body.ExceptionRegions.Length > 0) throw new NotModeledException(Unknown);
            code = CilCode.Read(body.GetILReader(), home.NameOf(type));
            // A part that is only known to end has no model that would ask for it.
            home.Library.LoadedTypes.Require(home.Declared(constructor));
        }
        FieldDefinitionHandle?[] written = [.. code.Select(i => i.Operation is ILOpCode.Stsfld or ILOpCode.Ldsflda ? OwnField(i) : null)];
        // What is not written has the zeros with which every field begins.
        foreach (FieldDefinitionHandle field in fixedFields)
            if (!isKnownToEnd && !written.Contains(field) && ZeroOf(home, field) is { } zero) fields.Values.Add(field, (zero, null));

        var before = new HashSet<int>();
        int first = 0;
        foreach (int last in EndsOf(home, code))
        {
            CilInstruction[] part = [.. code.GetRange(first, last - first + 1)];
            first = last + 1;
            // What a part writes on the way to its end, on a way that it never goes, still has its zeros. The whole constructor says so.
            foreach (CilInstruction inside in part[..^1])
                if (!isKnownToEnd && inside.Operation == ILOpCode.Stsfld && OwnField(inside) is { } passed) fields.Problems.TryAdd(passed, Unknown);
            // A variable that another part has used does not begin with zero. It has to be written before it is read.
            bool sharesVariables = VariablesOf(part).Any(v => before.Contains(v) && !IsWrittenFirst(part, v));
            before.UnionWith(VariablesOf(part));
            FieldDefinitionHandle field = written[last]!.Value;
            try
            {
                if (sharesVariables) throw new NotModeledException(Unknown);
                var initializer = new CilMethod(home, constructor, initializer: new StaticInitializer(field, part[0].Offset, part[^1].Offset));
                ModelValue value = part.Where(static i => i.Operation != ILOpCode.Nop).ToArray() is [{ Operation: ILOpCode.Ldstr } text, _]
                    ? _values.Characters(metadata.GetUserString(MetadataTokens.UserStringHandle((int)text.Operand & 0xffffff))) : ValueOf(initializer, models);
                // A field that is written twice is left out. The other writes are parts, too, and are looked at in their turn. A later part that is given the place of the field may only read there,
                // or it has no model, and with it the type.
                if (fixedFields.Contains(field) && code.Where((c, k) => c.Operation == ILOpCode.Stsfld && written[k] == field).Count() == 1)
                {
                    if (!isKnownToEnd) fields.Values.Add(field, (value, initializer));
                    // What another part has changed since then, or somebody else who was given the place, is not what the field has.
                    else if (!value.Type.CanBeNull && !value.Type.HasReferences && !home.ReferredFields.Contains(field)) fields.OfParts!.Add(field, (value, initializer));
                }
                else if (!isKnownToEnd) fields.Problems.TryAdd(field, Unknown);
            }
            catch (NotModeledException problem)
            {
                if (isKnownToEnd) continue;
                if (!NeverFails(home, type, part, models)) throw new NotModeledException(problem.Construct == Unknown ? Unknown : $"a static constructor with {problem.Construct}");
                fields.Problems.TryAdd(field, problem.Construct);
            }
        }
        if (!isKnownToEnd && code.Skip(first).Any(static i => i.Operation is not (ILOpCode.Nop or ILOpCode.Ret))) throw new NotModeledException("a type with a static constructor");

        FieldDefinitionHandle? OwnField(CilInstruction instruction)
        {
            (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(home, CilStack.TokenOf(instruction));
            return owner == home && metadata.GetFieldDefinition(field).GetDeclaringType() == type ? field : null;
        }

        // Where a field of the type itself is written and nothing else is left on the stack. No branch leads from one part into another.
        IEnumerable<int> EndsOf(CodeAssembly assembly, List<CilInstruction> all)
        {
            int[] depths = CilStack.DepthsBefore(assembly, all);
            int begin = 0;
            for (int i = 0; i < all.Count; i++)
            {
                // Whether what comes after it ever runs depends on what was decided before.
                if (all[i].Operation == ILOpCode.Ret) yield break;
                if (all[i].Operation != ILOpCode.Stsfld || depths[i] != 1 || written[i] is null) continue;
                (int from, int to) = (all[begin].Offset, all[i].Offset);
                if (all.Where((_, k) => k >= begin && k <= i).Any(k => TargetsOf(k).Any(t => t < from || t > to)) || all.Where((_, k) => k < begin || k > i).Any(k => TargetsOf(k).Any(t => (t > from || (isKnownToEnd && t == from)) && t <= to))) continue;
                begin = i + 1;
                yield return i;
            }
        }

        static IEnumerable<int> TargetsOf(CilInstruction instruction) => instruction.IsBranch ? [(int)instruction.Operand] : instruction.Targets;
    }

    private ModelValue? ZeroOf(CodeAssembly home, FieldDefinitionHandle field)
    {
        try
        {
            CilType type = home.Metadata.GetFieldDefinition(field).DecodeSignature(home.Types, CilContext.None);
            ModelType of = CodeTypes.Of(type);
            return type.IsReference || of.CanBeNull || of.HasReferences || of.BeginsWithNull ? null : _values.Zero(of);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    private static HashSet<int> VariablesOf(CilInstruction[] part)
        => [.. part.Where(static i => CilStack.LocalOf(i) is not null).Select(static i => CilStack.LocalOf(i)!.Value)];

    /// <summary>Whether every way through a part writes a variable before it does anything else with it: the first instruction that names it writes it, and nothing jumps before that.</summary>
    private static bool IsWrittenFirst(CilInstruction[] part, int variable)
    {
        for (int i = 0; i < part.Length; i++)
        {
            if (part[i].IsBranch || part[i].Targets.Length > 0 || !part[i].FallsThrough) return false;
            if (CilStack.LocalOf(part[i]) != variable) continue;
            return CilStack.IsStore(part[i].Operation) || (part[i].Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s && i + 1 < part.Length && part[i + 1].Operation == ILOpCode.Initobj);
        }
        return true;
    }

    // ---- calculating a value --------------------------------------------------------------

    /// <summary>What a method without parameters returns, whatever happens elsewhere.</summary>
    private ModelValue ValueOf(CilMethod initializer, Func<CilMethod, MethodModel> models)
    {
        int steps = 0;
        MethodModel model = models(initializer);
        // The array would have a second name.
        if (!model.GivesOwn) return ((Left)Run(model.Root, [])).Result ?? throw new NotModeledException(Unknown);
        throw new NotModeledException("an array or object that others have");

        object Run(StepPlace place, Dictionary<ModelValue, ModelValue> known)
        {
            while (true)
            {
                if (++steps > MostSteps) throw new NotModeledException(Unknown);
                switch (place.Step)
                {
                    case ReturnStep end:
                        return new Left(end.Result is null ? null : Of(end.Result, known));
                    case NextStep next:
                        return new Next(next.Loop, [.. next.Arguments.Select(a => Of(a, known))]);
                    case ChoiceStep choice:
                        place = Of(choice.Condition, known) == _values.True ? choice.First : Of(choice.Condition, known) == _values.False ? choice.Second : throw new NotModeledException(Unknown);
                        break;
                    case CallStep { Method: { } method } call:
                    {
                        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw new NotModeledException(Unknown);
                        MethodModel callee = models(method);
                        var given = new Dictionary<ModelValue, ModelValue>();
                        for (int i = 0; i < call.Arguments.Count; i++) given.Add(callee.Parameters[i], Of(call.Arguments[i], known));
                        if (((Left)Run(callee.Root, given)).Result is { } result) known[call.Result] = result;
                        place = call.Rest;
                        break;
                    }
                    case CallStep { Function: { } function } call:
                        known[call.Result] = Folded(_values, function, [.. call.Arguments.Select(a => Of(a, known))]) ?? throw new NotModeledException(Unknown);
                        place = call.Rest;
                        break;
                    case JoinStep join:
                        place = join.Rest;
                        break;
                    case GoStep go:
                    {
                        ModelValue[] given = [.. go.Arguments.Select(a => Of(a, known))];
                        for (int i = 0; i < given.Length; i++) known[go.Join.Parameters[i]] = given[i];
                        place = go.Join.Joined;
                        break;
                    }
                    case LoopStep loop:
                    {
                        var round = new Dictionary<ModelValue, ModelValue>();
                        foreach (LoopVariable variable in loop.Kept) round[variable.Variable] = Of(variable.Value, known);
                        ModelValue[] state = [.. loop.State.Select(v => Of(v.Value, known))];
                        while (true)
                        {
                            var inside = new Dictionary<ModelValue, ModelValue>(round);
                            for (int i = 0; i < state.Length; i++) inside[loop.State[i].Variable] = state[i];
                            object end = Run(loop.Round, inside);
                            if (end is not Next next || next.Loop != loop) return end;
                            state = next.State;
                        }
                    }
                    default:
                        // An exception.
                        throw new NotModeledException(Unknown);
                }
            }
        }

        // What was calculated once in a round is known until the round ends.
        ModelValue Of(ModelValue value, Dictionary<ModelValue, ModelValue> known)
        {
            if (known.TryGetValue(value, out ModelValue? there)) return there;
            if (++steps > MostSteps) throw new NotModeledException(Unknown);
            there = value.Operation switch
            {
                ModelOperation.Variable => throw new NotModeledException(Unknown),
                ModelOperation.Constant => value.Content!,
                // Only the one that is asked for, since the other may be about an element that is not there.
                ModelOperation.Select => Of(value.Arguments[0], known) is var which && which == _values.True ? Of(value.Arguments[1], known) : which == _values.False ? Of(value.Arguments[2], known) : throw new NotModeledException(Unknown),
                _ => Calculated(_values, value, [.. value.Arguments.Select(a => Of(a, known))]) ?? throw new NotModeledException(Unknown),
            };
            known.Add(value, there);
            return there;
        }
    }

    private sealed record Left(ModelValue? Result);

    private sealed record Next(LoopStep Loop, ModelValue[] State);

    /// <summary>What an operation gives for arguments that are numbers, texts, and arrays and structs of them. Null when that is not known.</summary>
    /// <param name="values">Makes the result.</param>
    /// <param name="value">Has the operation.</param>
    /// <param name="a">Its arguments.</param>
    public static ModelValue? Calculated(ModelValues values, ModelValue value, ModelValue[] a)
    {
        switch (value.Operation)
        {
            case ModelOperation.Literal: return values.Literal(value.Type.Width, value.Literal);
            case ModelOperation.True: return values.True;
            case ModelOperation.False: return values.False;
            case ModelOperation.Text: return values.Text(value.Type, value.Name);
            case ModelOperation.IsNull: return a[0].Operation is ModelOperation.Text or ModelOperation.TextOf ? values.IsNull(a[0]) : null;
            case ModelOperation.Units: return a[0] is { Operation: ModelOperation.Text } known ? values.Elements(ModelType.Bits16, [.. (known.Name ?? "").Select(c => values.Literal(16, c))]) : a[0].Operation == ModelOperation.TextOf ? a[0].Arguments[0] : null;
            // A text has one form, whatever made it, so that two of them can be compared.
            case ModelOperation.TextOf: return ElementsOf(a[0]) is { } letters && letters.All(static l => l.IsLiteral) ? values.Characters(new string([.. letters.Select(static l => (char)l.Literal)])) : null;
            case ModelOperation.Real when value.Type == ModelType.BigInteger: return values.Big(ModelValues.BigOf(value));
            case ModelOperation.Real: return values.Real(value.Type, a[1].Literal << 64 | a[0].Literal);
            // Which double it is, nobody asks. That it is always the same one is enough.
            case ModelOperation.Calculate:
                return Folded(values, RealFunction.All[(int)value.Literal], a) ?? values.Calculate(RealFunction.All[(int)value.Literal], a);
            case ModelOperation.None: return values.None(value.Type);
            case ModelOperation.Some: return values.Some(a[0]);
            case ModelOperation.IsNone: return a[0].Operation is ModelOperation.None or ModelOperation.Some ? values.IsNone(a[0]) : null;
            case ModelOperation.Lookup: return a[0].Operation is ModelOperation.Push or ModelOperation.EmptyArray && values.Lookup(a[0], a[1]) is { Operation: ModelOperation.Some or ModelOperation.None } found ? found : null;
            case ModelOperation.Content: return a[0].Operation == ModelOperation.Some ? a[0].Arguments[0] : a[0].Operation == ModelOperation.None ? a[1] : null;
            case ModelOperation.Whole: return values.Whole(value.Type, a);
            case ModelOperation.Part: return a[0].Operation == ModelOperation.Whole ? a[0].Arguments[(int)value.Literal] : null;
            case ModelOperation.BoolNot: return IsKnown(a[0]) ? values.Not(a[0]) : null;
            case ModelOperation.BoolAnd: return IsKnown(a[0]) && IsKnown(a[1]) ? values.And(a[0], a[1]) : null;
            case ModelOperation.BoolOr: return IsKnown(a[0]) && IsKnown(a[1]) ? values.Or(a[0], a[1]) : null;
            case ModelOperation.EmptyArray: return values.EmptyArray(value.Type.Element!);
            case ModelOperation.Elements: return values.Elements(value.Type.Element!, a);
            case ModelOperation.NewArray: return a[0].IsLiteral && a[0].Literal <= MostElements ? values.Elements(value.Type.Element!, [.. Enumerable.Repeat(a[1], (int)a[0].Literal)]) : null;
            case ModelOperation.Length: return ElementsOf(a[0]) is { } all ? values.Literal(32, (UInt128)all.Count) : null;
            case ModelOperation.InRange: return a[0].IsLiteral && ElementsOf(a[1]) is { } some ? values.Bool(a[0].Literal < (UInt128)some.Count) : null;
            case ModelOperation.Element: return a[1].IsLiteral && ElementsOf(a[0]) is { } from ? a[1].Literal < (UInt128)from.Count ? from[(int)a[1].Literal] : a[2] : null;
            case ModelOperation.SetElement:
            {
                if (!a[1].IsLiteral || ElementsOf(a[0]) is not { } old) return null;
                ModelValue[] changed = [.. old];
                if (a[1].Literal < (UInt128)changed.Length) changed[(int)a[1].Literal] = a[2];
                return values.Elements(value.Type.Element!, changed);
            }
            case ModelOperation.Equal when a[0].Type.IsBits ? a[0].IsLiteral && a[1].IsLiteral : IsKnown(a[0]) && IsKnown(a[1]):
                return values.Bool(a[0] == a[1]);
        }
        if (a.Length is 0 or > 2 || a.Any(static x => !x.IsLiteral)) return null;

        int width = a[0].Type.Width;
        BigInteger size = BigInteger.One << width;
        BigInteger x = a[0].Literal, y = a[^1].Literal;
        BigInteger signedX = Signed(x, width), signedY = Signed(y, a[^1].Type.Width);
        return value.Operation switch
        {
            ModelOperation.Add => Bits(x + y),
            ModelOperation.Subtract => Bits(x - y),
            ModelOperation.Multiply => Bits(x * y),
            // A division has its own test for zero before it. Lean gives a number then, too, but it is not asked for here.
            ModelOperation.SignedDivide when !y.IsZero => Bits(signedX / signedY),
            ModelOperation.UnsignedDivide when !y.IsZero => Bits(x / y),
            ModelOperation.SignedRemainder when !y.IsZero => Bits(signedX % signedY),
            ModelOperation.UnsignedRemainder when !y.IsZero => Bits(x % y),
            ModelOperation.And => Bits(x & y),
            ModelOperation.Or => Bits(x | y),
            ModelOperation.Xor => Bits(x ^ y),
            ModelOperation.Complement => Bits(-x - 1),
            ModelOperation.Negate => Bits(-x),
            ModelOperation.ShiftLeft when y < width => Bits(x << (int)y),
            ModelOperation.SignedShiftRight when y < width => Bits(signedX >> (int)y),
            ModelOperation.UnsignedShiftRight when y < width => Bits(x >> (int)y),
            ModelOperation.SignExtend => Bits(signedX),
            ModelOperation.ZeroExtend or ModelOperation.Truncate => Bits(x),
            ModelOperation.SignedLess => values.Bool(signedX < signedY),
            ModelOperation.UnsignedLess => values.Bool(x < y),
            ModelOperation.SignedAddOverflows => Leaves(signedX + signedY),
            ModelOperation.SignedSubtractOverflows => Leaves(signedX - signedY),
            ModelOperation.SignedMultiplyOverflows => Leaves(signedX * signedY),
            ModelOperation.SignedDivideOverflows when !y.IsZero => Leaves(signedX / signedY),
            ModelOperation.UnsignedAddOverflows => values.Bool(x + y >= size),
            ModelOperation.UnsignedSubtractOverflows => values.Bool(x < y),
            ModelOperation.UnsignedMultiplyOverflows => values.Bool(x * y >= size),
            _ => null,
        };

        ModelValue Bits(BigInteger number)
        {
            BigInteger all = BigInteger.One << value.Type.Width;
            BigInteger rest = number % all;
            return values.Literal(value.Type.Width, (UInt128)(rest.Sign < 0 ? rest + all : rest));
        }

        ModelValue Leaves(BigInteger number) => values.Bool(number < -(size >> 1) || number >= size >> 1);

        static BigInteger Signed(BigInteger number, int bits) => number >= BigInteger.One << (bits - 1) ? number - (BigInteger.One << bits) : number;

        static bool IsKnown(ModelValue question) => question.Operation is ModelOperation.True or ModelOperation.False;

        static IReadOnlyList<ModelValue>? ElementsOf(ModelValue array) => array.Operation is ModelOperation.Elements or ModelOperation.EmptyArray ? array.Arguments : null;
    }

    /// <summary>A <c>BigInteger</c> with more bits would be a longer text than anybody wants to read.</summary>
    private const int MostBits = 8192;

    /// <summary>
    /// What a calculation with constants gives. Only of those that the Lean library writes out, so that a proof finds the same number there. Null when one of them is not known, when it ends with an
    /// exception, and when the number is too long.
    /// </summary>
    private static ModelValue? Folded(ModelValues values, RealFunction function, ModelValue[] a)
    {
        if (!IsWrittenOut(function) || !a.All(IsConstant)) return null;
        object[] given = [.. a.Select(ModelRunner.OfConstant)];
        // How long the result can be is asked before it is calculated.
        if (function.Name is "Dotnet.BigInteger.pow" or "Dotnet.BigInteger.shl" or "Dotnet.BigInteger.shr")
        {
            long by = Math.Abs((long)(int)(uint)(UInt128)given[1]);
            if (by > MostBits || (function.Name == "Dotnet.BigInteger.pow" && ((BigInteger)given[0]).GetBitLength() * by > 2 * MostBits)) return null;
        }
        return ModelRunner.ResultOf(function, given) is { } result && (result is not BigInteger number || number.GetBitLength() <= MostBits) ? Constant(values, function.Result, result) : null;
    }

    private static bool IsWrittenOut(RealFunction function)
        => function.Name.StartsWith("Dotnet.BigInteger.", StringComparison.Ordinal) || (function.Name.StartsWith("Dotnet.Decimal.", StringComparison.Ordinal) && function.Name is not ("Dotnet.Decimal.div" or "Dotnet.Decimal.rem"));

    private static bool IsConstant(ModelValue value) => value.Operation switch
    {
        ModelOperation.Literal or ModelOperation.Real or ModelOperation.True or ModelOperation.False or ModelOperation.EmptyArray => true,
        ModelOperation.Elements => value.Arguments.All(IsConstant),
        ModelOperation.Calculate => IsWrittenOut(RealFunction.All[(int)value.Literal]) && value.Arguments.All(IsConstant),
        _ => false,
    };

    private static ModelValue Constant(ModelValues values, ModelType type, object known) => known switch
    {
        BigInteger number => values.Big(number),
        decimal number when decimal.GetBits(number) is [int low, int middle, int high, int flags]
            => values.Real(type, new UInt128((ulong)(uint)flags << 32 | (uint)high, (ulong)(uint)middle << 32 | (uint)low)),
        bool answer => values.Bool(answer),
        object[] elements => values.Elements(type.Element!, [.. elements.Select(e => Constant(values, type.Element!, e))]),
        _ => values.Literal(type.Width, (UInt128)known),
    };

    // ---- arrays that nobody changes -------------------------------------------------------

    /// <summary>The methods of the runtime that are given an array and neither write to it nor keep it for anybody who could.</summary>
    private static readonly HashSet<string> Readers =
    [
        "System.Array.get_Length", "System.Array.BinarySearch", "System.Array.IndexOf", "System.Array.LastIndexOf",
        "System.String.IndexOfAny", "System.String.LastIndexOfAny", "System.String.Trim", "System.String.TrimStart", "System.String.TrimEnd",
        "System.Linq.Enumerable.Sum", "System.Linq.Enumerable.Max", "System.Linq.Enumerable.Min", "System.Linq.Enumerable.Average", "System.Linq.Enumerable.Contains", "System.Linq.Enumerable.Any",
        "System.Linq.Enumerable.All", "System.Linq.Enumerable.Count", "System.Linq.Enumerable.First", "System.Linq.Enumerable.Last", "System.Linq.Enumerable.Select", "System.Linq.Enumerable.Where",
        "System.Linq.Enumerable.ToArray", "System.Linq.Enumerable.ToList", "System.Linq.Enumerable.SequenceEqual",
    ];

    /// <summary>Those among them that compare the elements. They call the method of a struct on the element where it stands, and such a method can write to the struct.</summary>
    private static readonly HashSet<string> Comparers =
    [
        "System.Array.BinarySearch", "System.Array.IndexOf", "System.Array.LastIndexOf", "System.Linq.Enumerable.Contains", "System.Linq.Enumerable.SequenceEqual", "System.Linq.Enumerable.Max", "System.Linq.Enumerable.Min",
    ];

    /// <summary>Methods of an object of .NET that take the letters out of a span and keep a copy of them.</summary>
    private static readonly HashSet<string> Copiers = ["System.String..ctor", "System.Text.StringBuilder.Append", "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler.AppendFormatted"];

    /// <summary>
    /// Whether a value stays as it is whatever .NET does with it where it stands. It calls the methods of a struct there, and a method can write to the struct, even to one that is <c>readonly</c>. So only that is let through of
    /// which it is known that nobody else is asked: numbers, texts, structs of .NET with nothing else in them, and a struct whose methods that .NET could call only read it.
    /// </summary>
    internal static bool StaysWhenAsked(CilType type)
    {
        type = CodeTypes.Underlying(type);
        if (type.Kind == CilTypeKind.Primitive) return type.Primitive is not (PrimitiveTypeCode.Object or PrimitiveTypeCode.TypedReference);
        if ((type.Kind == CilTypeKind.Generic ? type.Element! : type) is not { Kind: CilTypeKind.Named, Assembly: { } from } declared) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = from.Resolve(declared.Handle);
        if (!CodeTypes.IsStruct(assembly, handle)) return false;
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        if (assembly.IsPartOfDotnet)
            return type.Arguments.All(StaysWhenAsked)
                && (assembly.HasAttribute(definition.GetCustomAttributes(), "System.Runtime.CompilerServices.IsReadOnlyAttribute") || CodeTypes.WithoutNumbers(assembly.NameOf(handle)) is "System.ValueTuple" or "System.Nullable");
        if (assembly.StructsThatStay.TryGetValue(handle, out bool known)) return known;
        // Whoever asks on the way to the answer is told no.
        assembly.StructsThatStay[handle] = false;
        // Those that stand in for a method of `object` or of an interface.
        return assembly.StructsThatStay[handle] = CilMethod.OfType(assembly, handle).Where(static m => m.IsVirtual).All(static m => ArrayUses.OnlyReadsItsStruct(m));
    }

    /// <summary>
    /// Whether nothing ever writes to the array in a field: only code of its own assembly can reach the field, and wherever that code reads it, it only asks for the length or for elements.
    /// </summary>
    /// <param name="home">The assembly with the field.</param>
    /// <param name="field">The field.</param>
    /// <param name="isMadeByRun">Whether the array is known as the static constructor has left it. Then it does not matter what that one does with it.</param>
    /// <param name="isDeep">Whether the arrays in the array have to stay the same, too.</param>
    public bool IsOnlyRead(CodeAssembly home, FieldDefinitionHandle field, bool isMadeByRun = false, bool isDeep = false)
    {
        if (_onlyRead.TryGetValue((home, field, isMadeByRun, isDeep), out bool known)) return known;
        using CodeLibrary.StrictUse strict = home.Library.Strict();
        CilType? element = home.Metadata.GetFieldDefinition(field).DecodeSignature(home.Types, CilContext.None) switch
        {
            { Kind: CilTypeKind.Array } array => array.Element,
            // `IReadOnlyList<T>` and the like.
            { Kind: CilTypeKind.Generic, Arguments: [var one] } => one,
            _ => null,
        };
        bool isOnlyRead = CodeTypes.IsHidden(home, field) && (home.UsesOfStaticFields.GetValueOrDefault(field) ?? []).All(method => (isMadeByRun && IsStaticConstructor(home, method, home.Metadata.GetFieldDefinition(field).GetDeclaringType())) || ReadsOnly(method));
        _onlyRead.Add((home, field, isMadeByRun, isDeep), isOnlyRead);
        return isOnlyRead;

        bool ReadsOnly(MethodDefinitionHandle method)
        {
            List<CilInstruction> code = CilCode.Read(home.BodyAt(home.Metadata.GetMethodDefinition(method).RelativeVirtualAddress).GetILReader(), "");
            for (int i = 0; i < code.Count; i++)
            {
                if (home.StaticFieldAt(code[i]) != field) continue;
                if (code[i].Operation != ILOpCode.Ldsfld || !new ArrayUses(home, element, isDeep).IsOnlyRead(method, code, i)) return false;
            }
            return true;
        }
    }

    /// <summary>What leads to the elements of an array.</summary>
    private enum Lead
    {
        Array,

        /// <summary>The place of an element, or of a field in one.</summary>
        Place,

        /// <summary>A <c>ReadOnlySpan</c> over it. Nobody can write through one, but <c>MemoryMarshal</c> makes a reference of it through which anybody can.</summary>
        Span,

        /// <summary>The place of a variable with such a span, as each call of its methods has it.</summary>
        PlaceOfSpan,
    }

    /// <summary>Follows an array, or what leads to its elements, from the instruction that puts it on the stack to the one that takes it.</summary>
    /// <param name="home">The assembly with the code.</param>
    /// <param name="element">The type of the elements, or null when it is not known.</param>
    /// <param name="isDeep">Whether the arrays in the array have to stay the same, too.</param>
    /// <param name="mayWrite">Whether it may be written to, as a constructor may write to its fields while nobody else has the object. Then the question is whether anybody has what leads there when the method ends.</param>
    private sealed class ArrayUses(CodeAssembly home, CilType? element, bool isDeep, bool mayWrite = false)
    {
        private const string Span = "System.ReadOnlySpan";

        private HashSet<(CodeAssembly Assembly, MethodDefinitionHandle Method, bool IsArgument, int Number, Lead Lead)> Seen { get; init; } = [];
        private HashSet<(CodeAssembly Assembly, MethodDefinitionHandle Method, int From, int Over, Lead Lead)> Followed { get; init; } = [];

        /// <summary>Whether a method of a struct only reads the struct.</summary>
        public static bool OnlyReadsItsStruct(CilMethod method) => method.Address != 0 && new ArrayUses(method.Assembly, null, isDeep: false).IsOnlyReadIn(method, 0, Lead.Place);

        /// <param name="method">The method with the code.</param>
        /// <param name="code">The instructions.</param>
        /// <param name="from">The one after which it is on the stack.</param>
        /// <param name="over">How many values lie above it then.</param>
        /// <param name="lead">What it is.</param>
        public bool IsOnlyRead(MethodDefinitionHandle method, List<CilInstruction> code, int from, int over = 0, Lead lead = Lead.Array)
        {
            // The same question on the way to its own answer: a value that goes round in a loop.
            if (!Followed.Add((home, method, from, over, lead))) return true;
            return TakersOf(code, from, over) is { } takers && takers.All(t => IsTakenToRead(method, code, t.Key, t.Value, lead));
        }

        private bool IsTakenToRead(MethodDefinitionHandle method, List<CilInstruction> code, int at, int above, Lead lead)
        {
            CilInstruction taker = code[at];
            if (mayWrite && lead == Lead.Place && IsWrittenBy(taker.Operation, above)) return true;
            switch (taker.Operation)
            {
                // Now it is there twice.
                case ILOpCode.Dup:
                    return IsOnlyRead(method, code, at, 0, lead) && IsOnlyRead(method, code, at, 1, lead);
                case ILOpCode.Pop:
                    return true;
                // An array in the array, or an object. A generic method reads it with the other instruction.
                case ILOpCode.Ldelem_ref or ILOpCode.Ldelem when isDeep && lead == Lead.Array:
                    return IsOnlyRead(method, code, at);
                case ILOpCode.Ldelema when isDeep:
                    return false;
                case ILOpCode.Ldlen:
                case ILOpCode.Ldelem or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref):
                    return lead == Lead.Array;
                case ILOpCode.Ldelema:
                    return lead == Lead.Array && above == 1 && IsOnlyRead(method, code, at, 0, Lead.Place);
                case ILOpCode.Ldobj when lead == Lead.PlaceOfSpan:
                    return IsOnlyRead(method, code, at, 0, Lead.Span);
                // The variable has another span then, or none.
                case ILOpCode.Initobj:
                    return lead == Lead.PlaceOfSpan;
                case ILOpCode.Ldfld or ILOpCode.Ldobj or (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_ref):
                    return lead == Lead.Place;
                case ILOpCode.Ldflda:
                    return lead == Lead.Place && IsOnlyRead(method, code, at, 0, Lead.Place);
                case var stores when CilStack.IsStore(stores):
                    return CilStack.LocalOf(taker) is { } local ? IsVariableOnlyRead(method, code, false, local, lead) : IsVariableOnlyRead(method, code, true, CilStack.ArgumentOf(taker)!.Value, lead);
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    return IsArgumentOnlyRead(method, code, at, above, lead);
                default:
                    return false;
            }
        }

        /// <summary>Whether an instruction writes to a place that is so far down on the stack. What lies there can also be what it writes.</summary>
        private static bool IsWrittenBy(ILOpCode operation, int above) => above switch
        {
            0 => operation == ILOpCode.Initobj,
            1 => operation is ILOpCode.Stfld or ILOpCode.Stobj or ILOpCode.Cpobj or ILOpCode.Stind_i or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8),
            _ => false,
        };

        private static bool IsReference(CilInstruction instruction) => instruction.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s;

        private bool IsVariableOnlyRead(MethodDefinitionHandle method, List<CilInstruction> code, bool isArgument, int number, Lead lead)
        {
            // Whoever asks about it already has the answer in its hands.
            if (!Seen.Add((home, method, isArgument, number, lead))) return true;
            // It hands on every argument without naming one.
            if (isArgument && code.Any(static i => i.Operation == ILOpCode.Jmp)) return false;
            for (int i = 0; i < code.Count; i++)
            {
                if ((isArgument ? CilStack.ArgumentOf(code[i]) : CilStack.LocalOf(code[i])) != number || CilStack.IsStore(code[i].Operation)) continue;
                if (IsReference(code[i]) ? lead != Lead.Span || !IsOnlyRead(method, code, i, 0, Lead.PlaceOfSpan) : !IsOnlyRead(method, code, i, 0, lead)) return false;
            }
            return true;
        }

        /// <summary>Whether the variables in which a constructor makes a span are only read. They are those of which it is given the place.</summary>
        private bool IsMadeToRead(MethodDefinitionHandle method, List<CilInstruction> code, int at, int parameters)
        {
            bool isFound = false;
            for (int i = 0; i < code.Count; i++)
            {
                if (CilStack.Of(home, code[i]).Puts == 0 || TakersOf(code, i, 0) is not { } takers || !takers.TryGetValue(at, out int above) || above != parameters) continue;
                isFound = IsReference(code[i]) && (CilStack.LocalOf(code[i]) is { } local ? IsVariableOnlyRead(method, code, false, local, Lead.Span) : IsVariableOnlyRead(method, code, true, CilStack.ArgumentOf(code[i])!.Value, Lead.Span));
                if (!isFound) return false;
            }
            return isFound;
        }

        /// <summary>
        /// Whether a method of .NET that is handed a <c>ReadOnlySpan</c> only reads it. A span is kept in no object, so the method could only give it back, or hand it to code of a program. It gets nothing here that could be
        /// such code: each of its parameters is a number, a text, a span, a value like those in the spans or the place of a number, and what is in the spans stays as it is when it is compared. A comparer is given
        /// copies of two values and never the span, and who provides formats is only asked for them.
        /// </summary>
        private bool OnlyReadsSpan(MethodDefinitionHandle method, List<CilInstruction> code, int at, CilMethod called, int number)
        {
            ImmutableArray<CilType> types = called.Signature.ParameterTypes;
            if (!called.IsStatic && types is [var only] && IsSpan(only) && Copiers.Contains($"{called.TypeName}.{called.Name}")) return true;
            if (!called.IsStatic || !IsSpan(types[number]) || !types.All(p => IsSpan(p) || IsPlain(p.IsPlace ? p.Element! : p) || IsComparer(p) || types.Any(s => IsSpan(s) && s.Arguments[0].SameAs(p)))) return false;
            CilType result = called.Signature.ReturnType;
            return IsPlain(result) || (result.Kind == CilTypeKind.Array && IsPlain(result.Element!)) || (IsSpan(result) && result.Element!.Text.StartsWith(Span, StringComparison.Ordinal) && IsOnlyRead(method, code, at, 0, Lead.Span));

            static bool IsSpan(CilType type) => type is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1" or "System.Span`1", Arguments: [var shown] } && StaysWhenAsked(shown);
            static bool IsComparer(CilType type) => type is { Kind: CilTypeKind.Generic, Element.Text: "System.Collections.Generic.IEqualityComparer`1" or "System.Collections.Generic.IComparer`1" } or { Kind: CilTypeKind.Named, Text: "System.IFormatProvider" };
            static bool IsPlain(CilType type) => !type.IsPlace && CodeTypes.Underlying(type) is { Kind: CilTypeKind.Primitive, Primitive: not (PrimitiveTypeCode.Object or PrimitiveTypeCode.TypedReference) };
        }

        private bool IsArgumentOnlyRead(MethodDefinitionHandle method, List<CilInstruction> code, int at, int above, Lead lead)
        {
            CilInstruction call = code[at];
            CilMethod called;
            try
            {
                called = CilMethod.Resolve(home, CilStack.TokenOf(call), CilContext.None);
            }
            catch (NotModeledException)
            {
                return false;
            }
            int number = called.Signature.ParameterTypes.Length + (called.IsStatic ? 0 : 1) - 1 - above;
            string type = CodeTypes.WithoutNumbers(called.Assembly.NameOf(called.DeclaringType)), name = $"{type}.{called.Name}";
            if (mayWrite && LeavesNothing(called, call.Operation == ILOpCode.Newobj)) return true;
            CilInstruction? named = CilStack.TypeBefore(code, at);
            if (lead == Lead.Place && named is not null && !called.IsStatic) return number == 0 && IsAskedInPlace(CilStack.TokenOf(named.Value), CilStack.TokenOf(call));
            // The span writes itself down: its letters, or the name of its type and its length.
            if (lead == Lead.PlaceOfSpan && named is not null) return number == 0 && name == "System.Object.ToString";
            if (called.Assembly.Name is "System.Private.CoreLib" or "System.Linq")
            {
                if (lead == Lead.Span) return OnlyReadsSpan(method, code, at, called, number);
                if (lead == Lead.PlaceOfSpan)
                    return number == 0 && !called.IsStatic && type == Span && called.Name switch
                    {
                        // A constructor puts another span into the variable. What that one is over is asked where the array is handed to it.
                        "get_Length" or "get_IsEmpty" or "ToArray" or "CopyTo" or "TryCopyTo" or ".ctor" => true,
                        "get_Item" => IsOnlyRead(method, code, at, 0, Lead.Place),
                        "Slice" => IsOnlyRead(method, code, at, 0, Lead.Span),
                        _ => false,
                    };
                // A span over one element or field.
                if (lead == Lead.Place && name == "System.Runtime.InteropServices.MemoryMarshal.CreateReadOnlySpan" && number == 0) return IsOnlyRead(method, code, at, 0, Lead.Span);
                if (lead == Lead.Place && type != Span) return OnlyReadsPlace(called, number);
                if (name == Span + ".op_Implicit" || (type == Span && call.Operation == ILOpCode.Newobj)) return !isDeep && IsOnlyRead(method, code, at, 0, Lead.Span);
                if (type == Span && called.IsConstructor) return !isDeep && IsMadeToRead(method, code, at, called.Signature.ParameterTypes.Length);
                // These could hand on what is in the array.
                if (name == "System.Array.get_Length") return true;
                // The text on which a method of string is called comes before the array.
                if (isDeep || !(number == 0 || (number == 1 && (called.Name == "SequenceEqual" || type == "System.String")))) return false;
                if (name == "System.Array.Copy") return true;
                // With a method that says what to compare, that one is given copies of the elements.
                return Readers.Contains(name) && (!Comparers.Contains(name) || called.Signature.ParameterTypes.Any(static p => p is { Kind: CilTypeKind.Generic, Element.Text: "System.Func`2" }) || (element is not null && StaysWhenAsked(element)));
            }
            if (called.Assembly.IsPartOfDotnet) return lead == Lead.Place && OnlyReadsPlace(called, number);
            if (called.Address == 0 || (called.IsVirtual && (called.IsStatic || call.Operation == ILOpCode.Callvirt)) || (call.Operation == ILOpCode.Newobj && number == 0)) return false;
            return IsOnlyReadIn(called, number, lead);
        }

        // It can also be a method of another assembly of the program.
        private bool IsOnlyReadIn(CilMethod called, int number, Lead lead)
            => (called.Assembly == home ? this : new ArrayUses(called.Assembly, element, isDeep, mayWrite) { Seen = Seen, Followed = Followed })
                .IsVariableOnlyRead(called.Handle, CilCode.Read(called.Assembly.BodyAt(called.Address).GetILReader(), ""), true, number, lead);

        /// <summary>
        /// Whether nobody has a reference any more that a method was given, when the method has ended. References live on the stack: the method can leave one only in what it gives back, and in a <c>ref struct</c> of
        /// which it has the place. The class <c>Unsafe</c> can also say how far one place is from another, and make a reference of that again.
        /// </summary>
        private static bool LeavesNothing(CilMethod called, bool isNew)
        {
            try
            {
                CilType? result = isNew ? null : called.Signature.ReturnType;
                if (called.TypeName == "System.Runtime.CompilerServices.Unsafe" || result is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr }) return false;
                return (result is null || !MayLead(result)) && (called.IsStatic || !CodeTypes.IsRefStruct(called.Assembly, called.DeclaringType)) && called.Signature.ParameterTypes.All(static p => !p.IsPlace || !MayLead(p.Element!));
            }
            catch (NotModeledException)
            {
                return false;
            }

            static bool MayLead(CilType type)
            {
                if (type.IsPlace) return true;
                if (type.Kind == CilTypeKind.Array) return false;
                if (type.Kind == CilTypeKind.Primitive) return type.Primitive == PrimitiveTypeCode.TypedReference;
                // A type parameter can stand for a span, and a pointer leads everywhere.
                if ((type.Kind == CilTypeKind.Generic ? type.Element! : type) is not { Kind: CilTypeKind.Named, Assembly: { } from } declared) return true;
                (CodeAssembly assembly, TypeDefinitionHandle handle) = from.Resolve(declared.Handle);
                return CodeTypes.IsRefStruct(assembly, handle);
            }
        }

        /// <summary>
        /// Whether a constructor hands the object that it makes to nobody: it only reads and writes the fields, and gives it to the constructor of the base class, which does the same. Then nobody else can have it before the
        /// constructor ends, whatever it calls. Where the object goes in the other direction, into a static field, a delegate, another object or a call, somebody may have it from then on.
        /// </summary>
        public bool KeepsItsObject(CilMethod constructor)
        {
            if (constructor.Address == 0 || !Seen.Add((constructor.Assembly, constructor.Handle, true, 0, Lead.Place))) return false;
            CodeAssembly from = constructor.Assembly;
            List<CilInstruction> code = CilCode.Read(from.BodyAt(constructor.Address).GetILReader(), "");
            return HasOneThis(code) && Enumerable.Range(0, code.Count).All(i => CilStack.ArgumentOf(code[i]) != 0 || StaysHere(i, 0));

            bool StaysHere(int at, int above) => TakersOf(from, code, at, above) is { } takers && takers.All(t => code[t.Key].Operation switch
            {
                ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Ldobj or ILOpCode.Initobj or ILOpCode.Pop => true,
                // Not when it is what is written.
                ILOpCode.Stfld or ILOpCode.Stobj => t.Value == 1,
                ILOpCode.Dup => StaysHere(t.Key, 0) && StaysHere(t.Key, 1),
                ILOpCode.Call => IsGivenToKeeper(t.Key, t.Value),
                _ => false,
            });

            bool IsGivenToKeeper(int at, int above)
            {
                try
                {
                    CilMethod called = CilMethod.Resolve(from, CilStack.TokenOf(code[at]), CilContext.None);
                    return called.IsConstructor && above == called.Signature.ParameterTypes.Length && KeepsItsObject(called);
                }
                catch (NotModeledException)
                {
                    return false;
                }
            }
        }

        /// <summary>Whether an instruction that writes a field writes one of <c>this</c>, whatever way led to it. C# lets a constructor write to no other object, and other languages do.</summary>
        public bool IsWrittenToThis(List<CilInstruction> code, ImmutableArray<ExceptionRegion> regions, int at)
        {
            if (!HasOneThis(code)) return false;
            for (int i = at - 1; i >= 0; i--)
                if (CilStack.ArgumentOf(code[i]) == 0 && TakersOf(code, i, 0) is { } takers && takers.TryGetValue(at, out int above) && above == 1) return takers.Count == 1 && !IsEnteredWithin(code, regions, i, at);
            return false;
        }

        /// <summary>
        /// Whether a constructor of a class calls others only as compilers do: one of them on each way, for its own object, before it has done anything with that but to write to its fields. Then nobody has the object yet when
        /// the other constructor begins. No compiler writes such a call between <c>try</c> and the end of what handles the exceptions of that. What runs behind a <c>finally</c> or a filter is not worked out here.
        /// </summary>
        /// <param name="code">The code of the constructor.</param>
        /// <param name="regions">Where it handles exceptions.</param>
        /// <param name="calls">Where it calls the others. C# has one such place, and F# can have one for each way.</param>
        public bool BeginsItsObject(List<CilInstruction> code, ImmutableArray<ExceptionRegion> regions, int[] calls)
        {
            // F# writes `callvirt`, which first asks whether the object is there.
            if (!HasOneThis(code) || calls.Any(c => code[c].Operation is not (ILOpCode.Call or ILOpCode.Callvirt) || regions.Any(r => IsIn(r, code[c].Offset)))) return false;
            if (ReachedUntil(code, regions, calls) is not { } before || ReachedAfter(code, regions, calls) is not { } after || calls.Any(after.Contains)) return false;
            // A way without such a call gives back an object that is not finished.
            if (before.Any(i => code[i].Operation == ILOpCode.Ret)) return false;
            var given = new HashSet<int>();
            for (int i = 0; i < code.Count; i++)
            {
                if (CilStack.ArgumentOf(code[i]) != 0 || (after.Contains(i) && !before.Contains(i))) continue;
                if (TakersOf(code, i, 0) is not { } takers || !takers.All(t => calls.Contains(t.Key) ? t.Value == CilStack.Of(home, code[t.Key]).Takes - 1 : code[t.Key].Operation switch
                {
                    ILOpCode.Ldfld or ILOpCode.Ldflda => true,
                    ILOpCode.Stfld => t.Value == 1,
                    _ => false,
                })) return false;
                if (takers.Count == 1 && takers.Keys.Single() is var call && calls.Contains(call) && !IsEnteredWithin(code, regions, i, call)) given.Add(call);
            }
            return given.Count == calls.Length;

            static bool IsIn(ExceptionRegion region, int offset)
                => (offset >= region.TryOffset && offset < region.TryOffset + region.TryLength) || (offset >= region.HandlerOffset && offset < region.HandlerOffset + region.HandlerLength)
                    || (region.Kind == ExceptionRegionKind.Filter && offset >= region.FilterOffset && offset < region.HandlerOffset);
        }

        /// <summary>What can run before one of some calls has ended, the handlers of an exception in between with it. Null for damaged code.</summary>
        private static HashSet<int>? ReachedUntil(List<CilInstruction> code, ImmutableArray<ExceptionRegion> regions, int[] calls) => Reached(code, regions, [0], [], calls);

        /// <summary>What can run after one of some calls has begun.</summary>
        private static HashSet<int>? ReachedAfter(List<CilInstruction> code, ImmutableArray<ExceptionRegion> regions, int[] calls) => Reached(code, regions, [], calls, []);

        /// <param name="code">The code.</param>
        /// <param name="regions">Where it handles exceptions.</param>
        /// <param name="open">What runs first.</param>
        /// <param name="ended">What has run already. It counts only when it runs once more.</param>
        /// <param name="last">Behind these only what handles their exceptions is looked at.</param>
        private static HashSet<int>? Reached(List<CilInstruction> code, ImmutableArray<ExceptionRegion> regions, int[] open, int[] ended, int[] last)
        {
            var places = new Dictionary<int, int>();
            for (int i = 0; i < code.Count; i++) places.Add(code[i].Offset, i);
            var reached = new HashSet<int>();
            var next = new Stack<int>(open);
            foreach (int at in ended) GoOn(at);
            while (next.TryPop(out int at))
            {
                // Only damaged code runs past its end, or jumps to where nothing begins.
                if (at < 0 || at == code.Count) return null;
                if (reached.Add(at)) GoOn(at);
            }
            return reached;

            void GoOn(int at)
            {
                CilInstruction instruction = code[at];
                foreach (ExceptionRegion region in regions)
                {
                    if (instruction.Offset < region.TryOffset || instruction.Offset >= region.TryOffset + region.TryLength) continue;
                    GoTo(region.HandlerOffset);
                    if (region.Kind == ExceptionRegionKind.Filter) GoTo(region.FilterOffset);
                }
                if (last.Contains(at)) return;
                if (instruction.FallsThrough) next.Push(at + 1);
                if (instruction.IsBranch) GoTo((int)instruction.Operand);
                foreach (int target in instruction.Targets) GoTo(target);
            }

            void GoTo(int offset) => next.Push(places.GetValueOrDefault(offset, -1));
        }

        /// <summary>
        /// Whether a method of .NET only reads what is at a place: it says so of itself, of its struct or of the parameter. What it gives back must not lead there again. The class <c>Unsafe</c> makes a reference of it through
        /// which anybody can write.
        /// </summary>
        private static bool OnlyReadsPlace(CilMethod called, int number)
        {
            MetadataReader metadata = called.Assembly.Metadata;
            MethodDefinition definition = metadata.GetMethodDefinition(called.Handle);
            // It writes to all of it.
            if (called.IsConstructor) return false;
            if (!called.IsStatic && number == 0)
                return Says(definition.GetCustomAttributes(), "IsReadOnlyAttribute") || Says(metadata.GetTypeDefinition(called.DeclaringType).GetCustomAttributes(), "IsReadOnlyAttribute");
            if (called.IsVirtual || called.TypeName == "System.Runtime.CompilerServices.Unsafe" || !IsValue(called.Signature.ReturnType)) return false;
            int sequence = called.IsStatic ? number + 1 : number;
            return definition.GetParameters().Select(metadata.GetParameter).Any(p => p.SequenceNumber == sequence && (Says(p.GetCustomAttributes(), "IsReadOnlyAttribute") || Says(p.GetCustomAttributes(), "RequiresLocationAttribute")));

            bool Says(CustomAttributeHandleCollection attributes, string what) => called.Assembly.HasAttribute(attributes, "System.Runtime.CompilerServices." + what);

            // No reference, and nothing that could have one in it.
            static bool IsValue(CilType type) => !type.IsPlace && CodeTypes.Underlying(type) is { Kind: CilTypeKind.Primitive, Primitive: not PrimitiveTypeCode.TypedReference };
        }

        /// <summary>Whether a method that a struct is asked for where it stands only reads it.</summary>
        private bool IsAskedInPlace(EntityHandle type, EntityHandle method)
        {
            try
            {
                CilType asked = CilMethod.TypeAt(home, type, CilContext.None);
                if (StaysWhenAsked(asked)) return true;
                CilMethod called = CilMethod.ResolveIn(asked, home, method, CilContext.None);
                return !called.Assembly.IsPartOfDotnet && called.Address != 0 && IsOnlyReadIn(called, 0, Lead.Place);
            }
            catch (NotModeledException)
            {
                return false;
            }
        }

        /// <summary>The instructions that can take what another one has put on the stack, and how many values lie above it then. Code that branches on the way can have one for each way.</summary>
        /// <returns>Null for code that no compiler writes: two ways to one place with a different number of values.</returns>
        private Dictionary<int, int>? TakersOf(List<CilInstruction> code, int from, int above) => TakersOf(home, code, from, above);

        private static Dictionary<int, int>? TakersOf(CodeAssembly home, List<CilInstruction> code, int from, int above)
        {
            var takers = new Dictionary<int, int>();
            var before = new Dictionary<int, int>();
            var open = new Stack<(int At, int Above)>([(from + 1, above)]);
            while (open.TryPop(out (int At, int Above) now))
            {
                // Only damaged code runs past its end, or jumps to where nothing begins.
                if (now.At < 0 || now.At == code.Count) return null;
                if (!before.TryAdd(now.At, now.Above))
                {
                    if (before[now.At] != now.Above) return null;
                    continue;
                }
                CilInstruction instruction = code[now.At];
                (int takes, int puts) = CilStack.Of(home, instruction);
                if (takes > now.Above)
                {
                    takers.Add(now.At, now.Above);
                    continue;
                }
                // Whoever leaves a try block leaves all values behind.
                if (instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s) continue;
                int left = now.Above + puts - takes;
                if (instruction.FallsThrough) open.Push((now.At + 1, left));
                if (instruction.IsBranch) open.Push((code.FindIndex(i => i.Offset == instruction.Operand), left));
                foreach (int target in instruction.Targets) open.Push((code.FindIndex(i => i.Offset == target), left));
            }
            return takers;
        }
    }
}
