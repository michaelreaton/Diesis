// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;

namespace Diesis.Proving;

/// <summary>
/// Follows a static constructor instruction by instruction. It is given nothing, so all that it does is known from its code, as long as it asks for nothing outside. A run ends either with what every
/// static field of the type has then, or with a refusal: when something could fail, when something is asked of which the answer is not known, and when anything but the type itself and new objects
/// would change.
/// </summary>
/// <remarks>
/// An exception is never followed, not even to a <c>catch</c>: what a run accepts ends without one. That is also why it does not matter when .NET runs the constructor: nobody can see that it has run,
/// but for the values of its fields.
/// </remarks>
/// <param name="fields">Gives what the static constructors of other types have left behind.</param>
/// <param name="home">The assembly with the type.</param>
/// <param name="type">The type.</param>
/// <param name="arguments">What stands for its type parameters.</param>
internal sealed partial class ConstructorRun(StaticFields fields, CodeAssembly home, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments)
{
    /// <summary>More than any table needs that a program makes when it starts.</summary>
    private const int MostSteps = 1_000_000;

    /// <summary>Methods that call each other deeper than this could reach the end of the stack.</summary>
    private const int MostCalls = 200;

    private readonly Dictionary<(CodeAssembly, FieldDefinitionHandle, string), Slot> _statics = [];

    /// <summary>The objects and arrays that this run has made. Only these may it change.</summary>
    private readonly HashSet<object> _made = new(ReferenceEqualityComparer.Instance);

    /// <summary>The arrays of other types that nobody changes.</summary>
    private readonly HashSet<object> _unchanged = new(ReferenceEqualityComparer.Instance);

    /// <summary>When a static field, an object or an array was changed last, by the number of changes before it.</summary>
    private readonly Dictionary<object, int> _changed = new(ReferenceEqualityComparer.Instance);

    /// <summary>For each own field that a method has read while the constructor was still running: how many changes there had been.</summary>
    private readonly Dictionary<Slot, int> _readEarly = [];

    private int _changes;
    private int _steps;
    private int _depth;

    private static NotModeledException Refuse(string construct) => new(construct);

    /// <summary>Follows the static constructor from its first instruction to its last.</summary>
    /// <exception cref="NotModeledException">It is not known what it does, or that it ends.</exception>
    public void ToTheEnd(MethodDefinitionHandle constructor) => Follow(new CilMethod(home, constructor, new CilContext(arguments, [])), []);

    private object? Follow(CilMethod method, object?[] given)
    {
        if (method.IsOpen || method.Address == 0 || (method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged)) != 0) throw Refuse($"the method {method.Display} without code of its own");
        if ((method.Implementation & MethodImplAttributes.Synchronized) != 0) throw Refuse("a method that takes a lock");
        // The runtime may do something else than their code says.
        if (method.IsIntrinsic || MethodTranslator.IsSignedLogarithm(method)) throw Refuse($"the method {method.Display} that the runtime replaces");
        if (_depth == MostCalls || !RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw Refuse("many calls in each other");
        _depth++;
        object? result = new Frame(this, method, given).Run();
        _depth--;
        return result;
    }

    /// <summary>One call of a method, with its variables and its stack.</summary>
    private sealed class Frame
    {
        private readonly ConstructorRun _run;
        private readonly CilMethod _method;
        private readonly CodeAssembly _assembly;
        private readonly CilContext _context;
        private readonly List<CilInstruction> _code;
        private readonly Dictionary<int, int> _at = [];
        private readonly ImmutableArray<ExceptionRegion> _regions;
        private readonly bool _isConstructorItself;
        private readonly Slot[] _locals;
        private readonly Slot[] _arguments;
        private readonly Stack<object?> _stack = new();

        /// <summary>Where to go on when a finally block ends.</summary>
        private readonly Stack<int> _afterFinally = new();

        private int _next;

        /// <summary>How often something may have been written that another variable leads to, too.</summary>
        private int _writes;

        /// <summary>For so many values on the stack, how many <see cref="_writes"/> there were when an instruction last found them there.</summary>
        private readonly List<int> _begins = [];

        public Frame(ConstructorRun run, CilMethod method, object?[] given)
        {
            (_run, _method, _assembly, _context) = (run, method, method.Assembly, method.Context);
            _isConstructorItself = run._depth == 1;
            MethodBodyBlock body = _assembly.BodyAt(method.Address);
            _regions = body.ExceptionRegions;
            _code = CilCode.Read(body.GetILReader(), method.Display);
            for (int i = 0; i < _code.Count; i++) _at.Add(_code[i].Offset, i);
            ImmutableArray<CilType> locals = body.LocalSignature.IsNil ? [] : _assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(_assembly.Types, _context);
            _assembly.Library.LoadedTypes.Require(method, body, _code, locals);
            _locals = [.. locals.Select(t => new Slot(t, false) { Value = body.LocalVariablesInitialized ? run.ZeroOrUnset(t) : Unset.Value })];
            CilType self = new(CilTypeKind.Other, "this");
            _arguments = [.. (method.IsStatic ? Array.Empty<CilType>() : [self]).Concat(method.Signature.ParameterTypes).Select(static t => new Slot(t, false))];
            if (_arguments.Length != given.Length) throw Refuse("code that cannot be read");
            for (int i = 0; i < given.Length; i++) _arguments[i].Value = FittedInto(_arguments[i], given[i]);
        }

        /// <summary>A variable for a reference takes nothing else, and no other takes a reference.</summary>
        private static object? FittedInto(Slot slot, object? value)
        {
            if (slot.Type.Text == "this" && slot.Type.Kind == CilTypeKind.Other) return value;
            if (slot.Type.IsPlace != value is Place) throw Refuse("a reference in place of a value");
            return value is Place ? value : Fitted(value, slot.Type);
        }

        private object? Pop() => _stack.TryPop(out object? value) ? value : throw Refuse("code that cannot be read");

        private object? Peek() => _stack.TryPeek(out object? value) ? value : throw Refuse("code that cannot be read");

        private void Push(object? value) => _stack.Push(Known(value));

        private T Pop<T>(string wanted) => Pop() is T value ? value : throw Refuse(wanted);

        private void GoTo(long offset) => _next = _at.TryGetValue((int)offset, out int at) ? at : throw Refuse("code that cannot be read");

        private CilType TypeAt(CilInstruction instruction) => CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, CilStack.TokenOf(instruction), _context));

        public object? Run()
        {
            CilType? constrained = null;
            while (true)
            {
                if (++_run._steps > MostSteps) throw Refuse("a static constructor with more than a million steps");
                if (_next >= _code.Count) throw Refuse("code that cannot be read");
                CilInstruction now = _code[_next++];
                _begins.RemoveRange(_stack.Count, Math.Max(0, _begins.Count - _stack.Count));
                while (_begins.Count <= _stack.Count) _begins.Add(_writes);
                if (now.Operation is ILOpCode.Stfld or ILOpCode.Stsfld or ILOpCode.Newobj or ILOpCode.Initobj or ILOpCode.Stobj or ILOpCode.Stind_i or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8) or ILOpCode.Stelem
                    or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref)) _writes++;
                switch (now.Operation)
                {
                    case ILOpCode.Ret:
                        CilType result = _method.Signature.ReturnType;
                        if (_method.IsConstructor || result.Is(PrimitiveTypeCode.Void)) return null;
                        return FittedInto(new Slot(result, false), Pop());
                    case ILOpCode.Constrained:
                        constrained = TypeAt(now);
                        if (_next >= _code.Count || !CilStack.TakesType(_code[_next].Operation)) throw Refuse(CilStack.NothingTakesType);
                        break;
                    case ILOpCode.Call or ILOpCode.Callvirt:
                    {
                        CilMethod called = CilMethod.Resolve(_assembly, CilStack.TokenOf(now), _context);
                        object?[] given = Taken(called, called.IsStatic ? 0 : 1);
                        RequireInOrder(called);
                        // What is given only numbers and texts by .NET itself has nothing to write to.
                        if (called.Assembly.Name != "System.Private.CoreLib" || !given.All(static g => g is null or string or int or long or SomeNumber)) _writes++;
                        object? gives = _run.Call(_assembly, now, _context, called, given, constrained);
                        constrained = null;
                        if (!called.IsConstructor && !called.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) Push(gives);
                        break;
                    }
                    case ILOpCode.Ldftn:
                        _stack.Push(new Code(CilMethod.ResolveForDelegate(constrained, _assembly, CilStack.TokenOf(now), _context)));
                        constrained = null;
                        break;
                    case ILOpCode.Newobj:
                    {
                        CilMethod called = CilMethod.Resolve(_assembly, CilStack.TokenOf(now), _context);
                        // Damaged code: .NET does not run it.
                        if (!called.IsConstructor) throw Refuse("an object that is made without a constructor");
                        Push(_run.New(_assembly, called, Taken(called, 0)));
                        break;
                    }
                    default:
                        if (CilStack.LocalOf(now) is { } local) Variable(_locals, local, now.Operation, now.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s);
                        else if (CilStack.ArgumentOf(now) is { } argument) Variable(_arguments, argument, now.Operation, now.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s);
                        else if (!Jumps(now)) Do(now);
                        break;
                }
            }
        }

        /// <summary>
        /// .NET can run these before the operands that stand to their left, though the code has them in the order in which they are followed here: a comparison with a constant text, and on some processors a count
        /// of zeros, which shows with a variable that another operand changes through a reference. To be asked when the operands of the call itself are off the stack.
        /// </summary>
        private void RequireInOrder(CilMethod called)
        {
            if (_begins[_stack.Count] == _begins[0] || called.Assembly.Name != "System.Private.CoreLib") return;
            if (called is { TypeName: "System.String", Name: "Equals" or "StartsWith" or "EndsWith" } || (called.Name is "LeadingZeroCount" or "TrailingZeroCount"
                && _code.Any(static i => i.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s))) throw Refuse($"the method {called.Display} behind another operand");
        }

        /// <summary>What a method is given. It finds only the bits of a small number for which the type of its parameter has a place, also when it is one of .NET that is not followed. A number of another width is refused.</summary>
        private object?[] Taken(CilMethod called, int before)
        {
            ImmutableArray<CilType> types = called.Signature.ParameterTypes;
            var taken = new object?[before + types.Length];
            for (int i = taken.Length - 1; i >= 0; i--)
            {
                taken[i] = Pop();
                if (i < before || !IsNumber(taken[i])) continue;
                // A number of the size of an address is one there. Any other number is fitted to the type, or refused.
                if (taken[i] is not Size || Plain(types[i - before]) is not { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr }) taken[i] = Fitted(taken[i], types[i - before]);
            }
            return taken;
        }

        private void Variable(Slot[] all, int number, ILOpCode operation, bool isPlace)
        {
            if (number >= all.Length) throw Refuse("code that cannot be read");
            Slot slot = all[number];
            if (CilStack.IsStore(operation)) slot.Value = Written(slot.Value, FittedInto(slot, Pop()));
            else if (!isPlace) Push(Copied(slot.Value));
            else if (slot.Type.IsPlace || slot.Type.Text == "this") throw Refuse("a reference to a reference");
            else _stack.Push(new Place(slot.Type, () => slot.Value, v => slot.Value = Written(slot.Value, v), null));
        }

        // ---- the way ----------------------------------------------------------------------

        private bool Jumps(CilInstruction now)
        {
            switch (now.Operation)
            {
                case ILOpCode.Br or ILOpCode.Br_s:
                    GoTo(now.Operand);
                    return true;
                case ILOpCode.Brtrue or ILOpCode.Brtrue_s:
                    if (IsTrue(Pop())) GoTo(now.Operand);
                    return true;
                case ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                    if (!IsTrue(Pop())) GoTo(now.Operand);
                    return true;
                case (>= ILOpCode.Beq_s and <= ILOpCode.Blt_un_s) or (>= ILOpCode.Beq and <= ILOpCode.Blt_un):
                {
                    object? right = Pop(), left = Pop();
                    if (Compare((Comparison)(now.Operation >= ILOpCode.Beq ? now.Operation - ILOpCode.Beq : now.Operation - ILOpCode.Beq_s), left, right)) GoTo(now.Operand);
                    return true;
                }
                case ILOpCode.Switch:
                {
                    int which = Pop<int>("a question about a value that is not known");
                    if ((uint)which < (uint)now.Targets.Length) GoTo(now.Targets[which]);
                    return true;
                }
                // Nothing is thrown here. So only the finally blocks run on the way out, the innermost one first, and no other handler does.
                case ILOpCode.Leave or ILOpCode.Leave_s:
                    _stack.Clear();
                    _afterFinally.Push((int)now.Operand);
                    foreach (ExceptionRegion region in _regions.Reverse())
                        if (region.Kind == ExceptionRegionKind.Finally && IsIn(region, now.Offset) && !IsIn(region, now.Operand)) _afterFinally.Push(region.HandlerOffset);
                    GoTo(_afterFinally.Pop());
                    return true;
                case ILOpCode.Endfinally:
                    _stack.Clear();
                    GoTo(_afterFinally.TryPop(out int after) ? after : throw Refuse("code that cannot be read"));
                    return true;
                default:
                    return false;
            }

            static bool IsIn(ExceptionRegion region, long offset) => offset >= region.TryOffset && offset < region.TryOffset + region.TryLength;
        }

        // ---- everything else ---------------------------------------------------------------

        private void Do(CilInstruction now)
        {
            ILOpCode operation = now.Operation;
            switch (operation)
            {
                case ILOpCode.Nop or ILOpCode.Readonly or ILOpCode.Volatile: break;
                case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8: Push((int)operation - (int)ILOpCode.Ldc_i4_0); break;
                case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s: Push((int)now.Operand); break;
                case ILOpCode.Ldc_i8: Push(now.Operand); break;
                case ILOpCode.Ldc_r4: Push(OrSome(BitConverter.Int32BitsToSingle((int)now.Operand))); break;
                case ILOpCode.Ldc_r8: Push(OrSome(BitConverter.Int64BitsToDouble(now.Operand))); break;
                case ILOpCode.Ldstr: Push(_assembly.Metadata.GetUserString(MetadataTokens.UserStringHandle((int)now.Operand & 0xffffff))); break;
                case ILOpCode.Ldnull: Push(null); break;
                case ILOpCode.Dup: _stack.Push(Copied(Peek())); break;
                case ILOpCode.Pop: Pop(); break;
                case ILOpCode.Ceq: PushComparison(Comparison.Equal); break;
                case ILOpCode.Cgt: PushComparison(Comparison.Greater); break;
                case ILOpCode.Cgt_un: PushComparison(Comparison.GreaterUnsigned); break;
                case ILOpCode.Clt: PushComparison(Comparison.Less); break;
                case ILOpCode.Clt_un: PushComparison(Comparison.LessUnsigned); break;
                case (>= ILOpCode.Add and <= ILOpCode.Shr_un) or (>= ILOpCode.Add_ovf and <= ILOpCode.Sub_ovf_un):
                {
                    object? right = Pop(), left = Pop();
                    Push(Calculated(operation, left, right));
                    break;
                }
                case ILOpCode.Neg: Push(Negated(Pop())); break;
                case ILOpCode.Not: Push(Complement(Pop())); break;
                case (>= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8) or ILOpCode.Conv_r_un or (>= ILOpCode.Conv_ovf_i1_un and <= ILOpCode.Conv_ovf_u_un) or (>= ILOpCode.Conv_ovf_i1 and <= ILOpCode.Conv_ovf_u8)
                    or ILOpCode.Conv_u2 or ILOpCode.Conv_u1 or ILOpCode.Conv_i or ILOpCode.Conv_ovf_i or ILOpCode.Conv_ovf_u or ILOpCode.Conv_u:
                    Push(Converted(operation, Pop()));
                    break;
                case ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld: OfAField(now); break;
                case ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld: OfAStaticField(now); break;
                case ILOpCode.Newarr: NewArray(now); break;
                case ILOpCode.Ldlen: Push(new Size(Pop<Items>("the length of something that is not known").All.Length)); break;
                case ILOpCode.Ldelema or ILOpCode.Ldelem or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref): ReadElement(now); break;
                case ILOpCode.Stelem or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref): WriteElement(now); break;
                case ILOpCode.Initobj:
                {
                    Place place = Pop<Place>("a place that is not known");
                    RequireSame(TypeAt(now), place.Type);
                    _run.RequireMine(place.Owner);
                    place.Write(_run.ZeroOf(place.Type));
                    _run.NoteChange(place.Within);
                    break;
                }
                case ILOpCode.Ldobj or (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_ref):
                {
                    Place place = Pop<Place>("a place that is not known");
                    if (operation == ILOpCode.Ldobj) RequireSame(TypeAt(now), place.Type);
                    Push(Copied(ReadAs(operation, place.Read(), place.Type)));
                    break;
                }
                case ILOpCode.Stobj or ILOpCode.Stind_i or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8):
                {
                    object? value = Pop();
                    Place place = Pop<Place>("a place that is not known");
                    if (operation == ILOpCode.Stobj) RequireSame(TypeAt(now), place.Type);
                    else RequireWidth(operation, place.Type);
                    Put(place, value);
                    break;
                }
                case ILOpCode.Ldtoken:
                {
                    EntityHandle token = CilStack.TokenOf(now);
                    Push(token.Kind == HandleKind.FieldDefinition ? token : new OfType(KnownTypeAt(now)));
                    break;
                }
                case ILOpCode.Box:
                    // Of a class, it stays as it is.
                    if (IsForObjects(TypeAt(now))) break;
                    // Without a value there would be no object at all.
                    if (KnownTypeAt(now) is not { IsNullable: false } boxed) throw Refuse("a nullable value in an object");
                    object? whole = Pop();
                    var made = new Boxed(Fitted(whole, TypeAt(now)), boxed);
                    // When a cast takes the number out again right behind it, .NET leaves both out, and the number keeps the bits for which the type has no place.
                    if (whole is int ? !whole.Equals(made.Value) : whole is double or SomeNumber { Kind: NumberKind.Double } && made.Value is float or SomeNumber { Kind: NumberKind.Float }) throw Refuse("a number that does not fit its type");
                    _run._made.Add(made);
                    Push(made);
                    break;
                case ILOpCode.Unbox_any when !IsForObjects(TypeAt(now)):
                    if (Pop() is not Boxed box || !box.Type.Equals(KnownTypeAt(now))) throw Refuse("a cast that may fail");
                    // Whoever has the object can call a method of the struct in it, and that one can write to it.
                    if (!_run._made.Contains(box) && !StaticFields.StaysWhenAsked(box.Type.ToCilType())) throw Refuse("a struct in an object of another type, which can change");
                    Push(Copied(box.Value));
                    break;
                case ILOpCode.Unbox_any or ILOpCode.Castclass:
                    if (Peek() is { } one && _run.Is(one, KnownTypeAt(now)) != true) throw Refuse("a cast that may fail");
                    break;
                case ILOpCode.Isinst:
                    if (Peek() is not { } asked) break;
                    if (_run.Is(asked, KnownTypeAt(now)) is not { } isOne) throw Refuse("a question about a type that is not known");
                    if (!isOne)
                    {
                        Pop();
                        Push(null);
                    }
                    break;
                case ILOpCode.Sizeof when Plain(TypeAt(now)) is { Kind: CilTypeKind.Primitive } number:
                    Push(number.Primitive switch
                    {
                        PrimitiveTypeCode.Boolean or PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte => 1,
                        PrimitiveTypeCode.Char or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 => 2,
                        PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.Single => 4,
                        PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.Double => 8,
                        _ => throw Refuse("the size of a type"),
                    });
                    break;
                default: throw Refuse($"the instruction {now.Name}");
            }
        }

        private void PushComparison(Comparison question)
        {
            object? right = Pop(), left = Pop();
            Push(Compare(question, left, right) ? 1 : 0);
        }

        private KnownType KnownTypeAt(CilInstruction instruction) => KnownType.TryFrom(_assembly, TypeAt(instruction)) ?? throw Refuse("a type that is not known");

        private void RequireSame(CilType named, CilType there)
        {
            if (KnownType.TryFrom(_assembly, named) is not { } one || !one.Equals(KnownType.TryFrom(_assembly, there))) throw Refuse("bytes that are read as another type");
        }

        private static void RequireWidth(ILOpCode operation, CilType type)
            => ReadAs(operation switch
            {
                ILOpCode.Stind_i1 or ILOpCode.Stelem_i1 => ILOpCode.Ldind_u1,
                ILOpCode.Stind_i2 or ILOpCode.Stelem_i2 => ILOpCode.Ldind_u2,
                ILOpCode.Stind_i4 or ILOpCode.Stelem_i4 => ILOpCode.Ldind_i4,
                ILOpCode.Stind_i8 or ILOpCode.Stelem_i8 => ILOpCode.Ldind_i8,
                ILOpCode.Stind_r4 or ILOpCode.Stelem_r4 => ILOpCode.Ldind_r4,
                ILOpCode.Stind_r8 or ILOpCode.Stelem_r8 => ILOpCode.Ldind_r8,
                ILOpCode.Stind_ref or ILOpCode.Stelem_ref => ILOpCode.Ldind_ref,
                _ => throw Refuse("a number of the size of an address"),
            }, null, type);

        private void Put(Place place, object? value)
        {
            _run.RequireMine(place.Owner);
            object? fitted = Fitted(value, place.Type);
            _run.Hold(fitted);
            place.Write(fitted);
            _run.NoteChange(place.Within);
        }

        // ---- fields and elements -----------------------------------------------------------

        private void OfAField(CilInstruction now)
        {
            object? value = now.Operation == ILOpCode.Stfld ? Pop() : null;
            object? of = Pop();
            Place? around = of as Place;
            if ((around is null ? of : around.Read()) is not Thing thing || (around is not null && thing.IsObject)) throw Refuse("a field of something that is not known");
            if (!thing.Fields.TryGetValue(CodeTypes.FieldOf(_assembly, CilStack.TokenOf(now)), out Slot? slot)) throw Refuse("a field of another type");
            object? owner = around is null ? thing : around.Owner;
            // Another type could have changed it since then.
            if (thing.IsObject && !_run._made.Contains(thing) && !slot.IsFixed) throw Refuse("a field that can change of an object of another type");
            if (now.Operation == ILOpCode.Ldfld)
            {
                Push(Copied(slot.Value));
                return;
            }
            if (around is null && !thing.IsObject) throw Refuse("a place in a value");
            var place = new Place(slot.Type, () => slot.Value, v => slot.Value = Written(slot.Value, v), owner, around is null ? thing : around.Within);
            if (now.Operation == ILOpCode.Ldflda) _stack.Push(place);
            else Put(place, value);
        }

        private void OfAStaticField(CilInstruction now)
        {
            EntityHandle token = CilStack.TokenOf(now);
            (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(_assembly, token);
            FieldDefinition definition = owner.Metadata.GetFieldDefinition(field);
            TypeDefinitionHandle declaring = definition.GetDeclaringType();
            IReadOnlyList<CilType> with = [];
            if (owner.Metadata.GetTypeDefinition(declaring).GetGenericParameters().Count > 0)
            {
                if (token.Kind != HandleKind.MemberReference) throw Refuse("a static field of a generic type");
                with = CilMethod.TypeAt(_assembly, _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent, _context).Arguments;
            }
            bool isPlace = now.Operation == ILOpCode.Ldsflda;
            // The runtime writes this one itself.
            if (now.Operation != ILOpCode.Stsfld && owner.Library.StaticFields.IsEmptyText(owner, field))
            {
                if (isPlace) _stack.Push(new Place(definition.DecodeSignature(owner.Types, CilContext.None), static () => "", static _ => throw Refuse("a write to a field of another type"), definition));
                else Push("");
                return;
            }
            // One of them begins with bytes of the file, and the other has a value of its own in every thread.
            if ((definition.Attributes & FieldAttributes.HasFieldRVA) != 0 || owner.HasAttributeOfDotnet(definition.GetCustomAttributes(), "System.ThreadStaticAttribute")) throw Refuse("a static field that begins with bytes of the file or has a value for each thread");
            if (_run.IsOwn(owner, declaring, with) || IsForDelegate(owner, field, definition))
            {
                Slot slot = _run.StaticOf(owner, field, with);
                if (now.Operation != ILOpCode.Stsfld && !_isConstructorItself) _run._readEarly.TryAdd(slot, _run._changes);
                if (isPlace) _stack.Push(new Place(slot.Type, () => slot.Value, v => slot.Value = Written(slot.Value, v), null, slot));
                else if (now.Operation == ILOpCode.Ldsfld) Push(Copied(slot.Value));
                else
                {
                    object? value = Fitted(Pop(), slot.Type);
                    _run.Hold(value);
                    slot.Value = Written(slot.Value, value);
                    _run.NoteChange(slot);
                }
                return;
            }
            if (now.Operation == ILOpCode.Stsfld) throw Refuse("a write to a field of another type");
            if ((definition.Attributes & FieldAttributes.InitOnly) == 0 || owner.Library.StaticFields.MayBeWritten(owner, field)) throw Refuse("a static field that can change");
            Slot there = _run.RunOf(owner, declaring, with).StaticOf(owner, field, with);
            if (there.Value is Items items && with.Count == 0 && _run.IsUnchanged(owner, field, items)) _run.NoteUnchanged(items);
            if (isPlace) _stack.Push(new Place(there.Type, () => there.Value, static _ => throw Refuse("a write to a field of another type"), there));
            else Push(Copied(there.Value));
        }

        /// <summary>
        /// Whether the compiler keeps the delegate of a lambda in a field. Whether it is there already when this runs makes no difference: it is one that calls the same method.
        /// </summary>
        private bool IsForDelegate(CodeAssembly owner, FieldDefinitionHandle handle, FieldDefinition field)
            => owner == _assembly && owner.IsMadeByCompiler(field.GetDeclaringType()) && owner.KeptDelegates.Contains(handle) && owner.Metadata.GetString(field.Name).StartsWith('<')
                && owner.Metadata.GetString(owner.Metadata.GetTypeDefinition(field.GetDeclaringType()).Name).StartsWith("<>", StringComparison.Ordinal) && LambdaClass.CannotFail(owner, field.GetDeclaringType()) && CodeTypes.IsDelegate(field.DecodeSignature(owner.Types, CilContext.None));

        private void NewArray(CilInstruction now)
        {
            long length = Pop() switch { int n => n, Size n => n.Value, _ => throw Refuse("an array of a length that is not known") };
            // Every element is a step, so that the memory has a limit, too.
            if (length < 0 || (_run._steps += (int)Math.Min(length, MostSteps)) > MostSteps) throw Refuse("an array with a length below zero or a long one");
            CilType element = TypeAt(now);
            var all = new object?[length];
            object? zero = _run.ZeroOf(element);
            for (int i = 0; i < all.Length; i++) all[i] = zero is Thing ? _run.ZeroOf(element) : zero;
            var items = new Items(element, all);
            _run._made.Add(items);
            Push(items);
        }

        private (Items Items, int Index) ElementAt()
        {
            long index = Pop() switch { int n => n, Size n => n.Value, _ => throw Refuse("an element of which the number is not known") };
            Items items = Pop<Items>("an element of an array that is not known");
            return index >= 0 && index < items.All.Length ? (items, (int)index) : throw Refuse("an element that is not there");
        }

        private void ReadElement(CilInstruction now)
        {
            (Items items, int index) = ElementAt();
            if (!_run._made.Contains(items) && !_run._unchanged.Contains(items)) throw Refuse("an array of another type that can change");
            if (now.Operation is ILOpCode.Ldelem or ILOpCode.Ldelema) RequireSame(TypeAt(now), items.Element);
            if (now.Operation == ILOpCode.Ldelema) _stack.Push(new Place(items.Element, () => items.All[index], v => items.All[index] = Written(items.All[index], v), items, items));
            else Push(Copied(ReadAs(now.Operation, items.All[index], items.Element)));
        }

        private void WriteElement(CilInstruction now)
        {
            object? value = Pop();
            (Items items, int index) = ElementAt();
            if (now.Operation == ILOpCode.Stelem) RequireSame(TypeAt(now), items.Element);
            else RequireWidth(now.Operation, items.Element);
            // The runtime asks whether an object has the type of the elements.
            if (value is not null && IsForObjects(items.Element) && (KnownType.TryFrom(_assembly, items.Element) is not { } wanted || _run.Is(value, wanted) != true)) throw Refuse("an element that may have another type");
            Put(new Place(items.Element, () => items.All[index], v => items.All[index] = Written(items.All[index], v), items, items), value);
        }
    }

    private object? ZeroOrUnset(CilType type)
    {
        if (type.IsPlace) return Unset.Value;
        try
        {
            return ZeroOf(type);
        }
        catch (NotModeledException)
        {
            // Nobody may ever use it.
            return Unset.Value;
        }
    }

    // ---- what belongs to whom ---------------------------------------------------------------

    private bool IsOwn(CodeAssembly assembly, TypeDefinitionHandle declaring, IReadOnlyList<CilType> with) => assembly == home && declaring == type && CilContext.AreSame(with, arguments);

    /// <summary>A static field, as this run has left it. It begins with zeros.</summary>
    private Slot StaticOf(CodeAssembly owner, FieldDefinitionHandle field, IReadOnlyList<CilType> with)
    {
        (CodeAssembly, FieldDefinitionHandle, string) key = (owner, field, CilContext.KeyOf(with));
        if (_statics.TryGetValue(key, out Slot? known)) return known;
        FieldDefinition definition = owner.Metadata.GetFieldDefinition(field);
        CilType declared = definition.DecodeSignature(owner.Types, new CilContext(with, []));
        _statics.Add(key, known = new Slot(declared, (definition.Attributes & FieldAttributes.InitOnly) != 0) { Value = ZeroOf(declared) });
        return known;
    }

    /// <summary>What the static constructor of another type has left behind. When that one asks for this type, there is a ring, and it is refused.</summary>
    private ConstructorRun RunOf(CodeAssembly assembly, TypeDefinitionHandle declaring, IReadOnlyList<CilType> with) => fields.RunOf(assembly, declaring, with);

    private void RequireMine(object? owner)
    {
        if (owner is not null && !_made.Contains(owner)) throw Refuse("a write to an object of another type");
    }

    /// <summary>Notes that something of a static field, an object or an array is another value now. Null for a variable, of which nobody else has anything.</summary>
    private void NoteChange(object? within)
    {
        if (within is not null) _changed[within] = ++_changes;
    }

    /// <summary>Notes that an array is in one more field or element. Those of other types stay as they are: nobody has them but these types.</summary>
    private void Hold(object? value)
    {
        if (value is Items items && _made.Contains(items)) items.Holders++;
    }

    private static void GiveAway(object? value)
    {
        if (value is Items items) items.IsGivenAway = true;
    }

    private void NoteUnchanged(Items items)
    {
        _unchanged.Add(items);
        foreach (object? one in items.All) if (one is Items below) NoteUnchanged(below);
    }

    /// <summary>Whether an array that a static field had when the constructor of its type had ended is the same for ever, with the arrays in it.</summary>
    private bool IsUnchanged(CodeAssembly owner, FieldDefinitionHandle field, Items items) => items.HasOneHolder && fields.IsOnlyRead(owner, field, isMadeByRun: true, isDeep: items.All.Any(static i => i is Items));
}
