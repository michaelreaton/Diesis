// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

internal sealed partial class ObjectsInCode
{
    /// <summary>Goes through the code of a method that is called with some objects.</summary>
    private sealed class Walk(ObjectsInCode around, CilMethod method, Births[] begins) : CodeWalk<Birth>(method)
    {
        private readonly CodeAssembly _assembly = method.Assembly;
        private readonly Dictionary<int, Births[]> _calls = [];
        private readonly Dictionary<FieldDefinitionHandle, Births> _kept = [];

        /// <summary>What the tokens of the method say. Without type parameters it is the same for the whole assembly.</summary>
        private readonly Dictionary<EntityHandle, CilType> _types = method.Context == CilContext.None ? around._types : [];
        private readonly Dictionary<EntityHandle, (CilType? Owner, CilType Gives, MethodSignature<CilType> Signature)> _signatures = method.Context == CilContext.None ? around._signatures : [];

        /// <summary>For each array that only the variables of this method have, what it has put there. An element is null before.</summary>
        private readonly Dictionary<int, Births> _inArrays = [];

        /// <summary>The arrays that somebody else has as well, who can put anything there.</summary>
        private readonly HashSet<int> _givenAway = [];

        /// <summary>Whether the compiler has written the method for an array in a struct.</summary>
        private readonly bool _isOfCompiler = method.Assembly.IsForInlineArrays(method.DeclaringType);

        private CilType[] _ofVariables = [];
        private Births _result = [];
        private Births _made = [];
        private bool _hasChanged;

        public MethodObjects Run()
        {
            _ofVariables = [.. begins.Select((_, i) => i == 0 && !Method.IsStatic ? TypeOfThis(Method) : Method.Signature.ParameterTypes[Method.IsStatic ? i : i - 1]), .. Locals];
            for (int i = 0; i < _ofVariables.Length; i++) _ofVariables[i] = Plain(_ofVariables[i]);
            do
            {
                _hasChanged = false;
                // A local variable begins with null.
                Go([.. begins, .. Enumerable.Repeat<Births>([], Locals.Length)]);
            }
            // What is found for an array late can have been asked for before.
            while (_hasChanged);
            return new MethodObjects(_calls, _result, _kept, _made);
        }

        protected override bool ChangesVariables(CilInstruction instruction) => CilStack.IsStore(instruction.Operation);

        protected override Births ExceptionIn(ExceptionRegion region) => region.Kind == ExceptionRegionKind.Catch ? [Birth.Elsewhere(TypeAt(region.CatchType))] : Birth.Unknown;

        private CilType TypeAt(EntityHandle token)
        {
            if (!_types.TryGetValue(token, out CilType? type)) _types.Add(token, type = Plain(CilMethod.TypeAt(_assembly, token, Method.Context)));
            return type;
        }

        protected override void Do(CilInstruction instruction, int number, CodeState<Birth> state)
        {
            ILOpCode operation = instruction.Operation;
            switch (operation)
            {
                case ILOpCode.Dup:
                    state.Stack.Add(state.Stack.Count > 0 ? state.Stack[^1] : throw new BadImageFormatException("The evaluation stack is empty."));
                    return;
                case ILOpCode.Ldnull:
                    state.Stack.Add([]);
                    return;
                case ILOpCode.Ldstr:
                    state.Stack.Add([Birth.Made(_assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String))]);
                    return;
                case ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                    state.Stack.Add([Birth.Elsewhere(_assembly.Types.GetByReferenceType(_ofVariables[VariableOf(instruction)!.Value]))]);
                    return;
                case (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldloc_3) or ILOpCode.Ldarg or ILOpCode.Ldarg_s or ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                    int read = VariableOf(instruction)!.Value;
                    state.Stack.Add(Referred.Contains(read) || !IsObject(_ofVariables[read]) ? around.OfType(_ofVariables[read]).Elsewhere : state.Variables[read]);
                    return;
                case var store when CilStack.IsStore(store):
                    int written = VariableOf(instruction)!.Value;
                    // Whoever has a reference to the variable can take out what is there.
                    if (Referred.Contains(written)) GiveAway(state.Pop());
                    else state.Variables[written] = state.Pop();
                    return;
                case ILOpCode.Newarr:
                    state.Pop();
                    CilType ofElements = TypeAt(CilStack.TokenOf(instruction)), ofArray = _assembly.Types.GetSZArrayType(ofElements);
                    state.Stack.Add([_givenAway.Contains(instruction.Offset) || IsValue(ofElements) != false ? Birth.Made(ofArray) : Birth.Made(ofArray, instruction.Offset)]);
                    return;
                case ILOpCode.Ldelem_ref or ILOpCode.Ldelem:
                    state.Pop();
                    state.Stack.Add(ElementsOf(state.Pop(), operation == ILOpCode.Ldelem ? TypeAt(CilStack.TokenOf(instruction)) : null));
                    return;
                case ILOpCode.Stelem_ref or ILOpCode.Stelem:
                    Births element = GiveAway(state.Pop());
                    state.Pop();
                    foreach (Birth array in state.Pop())
                        if (array.At is { } at) Change(_inArrays, at, element);
                    return;
                case ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Unbox_any:
                    state.Stack.Add(As(state.Pop(), TypeAt(CilStack.TokenOf(instruction))));
                    return;
                case ILOpCode.Box:
                    state.Stack.Add(InABox(state.Pop(), TypeAt(CilStack.TokenOf(instruction))));
                    return;
                case ILOpCode.Ldobj:
                    CilType there = TypeAt(CilStack.TokenOf(instruction));
                    if (!state.Pop().All(static p => p.Type is { IsPlace: true }) && !_assembly.Library.LoadedTypes.HoldsNoObject(there)) throw new NotModeledException("an object at the address in a pointer", Method.Display, instruction.Offset);
                    state.Stack.Add(around.OfType(there).Elsewhere);
                    return;
                case ILOpCode.Ldind_ref:
                    state.Stack.Add([.. GiveAway(state.Pop()).Select(p => Birth.Elsewhere(p.Type is { IsPlace: true } place ? place.Element : throw new NotModeledException("an object at the address in a pointer", Method.Display, instruction.Offset)))]);
                    return;
                case ILOpCode.Unbox or ILOpCode.Refanyval:
                    GiveAway(state.Pop());
                    state.Stack.Add(PlaceOf(TypeAt(CilStack.TokenOf(instruction))));
                    return;
                case ILOpCode.Ldelema:
                    state.Pop();
                    GiveAway(state.Pop());
                    state.Stack.Add(PlaceOf(TypeAt(CilStack.TokenOf(instruction))));
                    return;
                case ILOpCode.Ldfld or ILOpCode.Ldflda:
                    GiveAway(state.Pop());
                    state.Stack.Add(InField(instruction, operation == ILOpCode.Ldflda));
                    return;
                case ILOpCode.Ldsfld or ILOpCode.Ldsflda:
                    state.Stack.Add(InField(instruction, operation == ILOpCode.Ldsflda));
                    return;
                case ILOpCode.Stfld or ILOpCode.Stsfld:
                    Births value = GiveAway(state.Pop());
                    if (operation == ILOpCode.Stfld) GiveAway(state.Pop());
                    if (CodeTypes.OwnFieldOf(_assembly, CilStack.TokenOf(instruction)) is { } field) Change(_kept, field, value);
                    return;
                case ILOpCode.Ldtoken:
                    state.Stack.Add(Birth.Unknown);
                    return;
                case ILOpCode.Ldftn:
                    state.Stack.Add(AddressOf(instruction, null));
                    return;
                case ILOpCode.Ldvirtftn:
                    Births asked = GiveAway(state.Pop());
                    Note(instruction, [asked]);
                    state.Stack.Add(AddressOf(instruction, asked));
                    return;
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    Call(instruction, state);
                    return;
                case ILOpCode.Jmp:
                    Note(instruction, [.. state.Variables.Take(Arguments).Select((v, i) => Referred.Contains(i) || !IsObject(_ofVariables[i]) ? [Birth.Elsewhere(_ofVariables[i])] : GiveAway(v))]);
                    return;
                case ILOpCode.Ret:
                    if (!Method.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) _result = _result.Union(GiveAway(state.Pop()));
                    return;
                case ILOpCode.Calli or ILOpCode.Arglist:
                    throw new NotModeledException("a call that does not say what it calls", Method.Display, instruction.Offset);
            }
            (int takes, int puts) = CilStack.Of(_assembly, instruction);
            for (int i = 0; i < takes; i++)
            {
                Births value = state.Pop();
                if (!OnlyLooks(instruction)) GiveAway(value);
            }
            for (int i = 0; i < puts; i++) state.Stack.Add(Birth.Unknown);
        }

        /// <summary>Whether an instruction only asks for the length, whether something is null, or whether two are the same.</summary>
        private static bool OnlyLooks(CilInstruction instruction)
            => instruction.IsBranch || instruction.Operation is ILOpCode.Pop or ILOpCode.Ldlen or ILOpCode.Ceq or ILOpCode.Cgt_un || (instruction.Operation is >= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_r8);

        private static Births PlaceOf(CilType type) => [Birth.Elsewhere(new CilType(CilTypeKind.Other, type.Text + "&") { Element = type, IsPlace = true })];

        // ---- arrays ---------------------------------------------------------------------------------

        /// <summary>Says that others have an object as well. What an array has is not known any more.</summary>
        private Births GiveAway(Births value)
        {
            if (!value.Any(static o => o.At is not null)) return value;
            foreach (Birth array in value)
                if (array.At is { } at) _hasChanged |= _givenAway.Add(at);
            return [.. value.Select(static o => o.At is null ? o : Birth.Made(o.Type!))];
        }

        private void Change<TKey>(Dictionary<TKey, Births> all, TKey key, Births value) where TKey : notnull
        {
            Births before = all.GetValueOrDefault(key) ?? [], after = before.Union(value);
            _hasChanged |= after.Count != before.Count;
            all[key] = after;
        }

        /// <param name="arrays">The arrays.</param>
        /// <param name="named">The type of the element, if the instruction says it.</param>
        private Births ElementsOf(Births arrays, CilType? named)
        {
            Births all = [];
            foreach (Birth array in arrays)
                all = all.Union(array.At is { } at && !_givenAway.Contains(at) ? _inArrays.GetValueOrDefault(at) ?? [] : [Birth.Elsewhere(named ?? (array.Type is { Kind: CilTypeKind.Array } type ? type.Element : null))]);
            return all;
        }

        // ---- types ----------------------------------------------------------------------------------

        /// <summary>The object that stands for a value of some type where an object has to be. What has a class already stays as it is.</summary>
        private Births InABox(Births value, CilType type)
        {
            if (IsValue(type) != true) return type.Kind == CilTypeKind.Other ? [Birth.Elsewhere(type)] : value;
            // .NET puts the value of an `int?` into a box of its own, or gives null.
            bool isNullable = type is { Kind: CilTypeKind.Generic, Element.Text: "System.Nullable`1" } && type.Element.Assembly!.IsOfCoreLib(type.Element.Handle);
            Births made = [Birth.Made(isNullable ? type.Arguments[0] : type)];
            _made = _made.Union(made);
            return made;
        }

        /// <summary>The same objects, after .NET has asked each whether it is of some type. Another one is null then, or an exception comes.</summary>
        private static Births As(Births value, CilType type)
        {
            if (IsValue(type) == true) return [Birth.Elsewhere(type)];
            return [.. value.Select(one => one.Kind switch
            {
                BirthKind.Made or BirthKind.OfDotnet => one,
                BirthKind.Kept => Birth.Kept(one.Field, type),
                // The type that says more about the object is the one to keep.
                _ => one.Type is { } known && TypesAbove.IsAtOrBelow(known, type) ? one : Birth.Elsewhere(type),
            })];
        }

        // ---- fields ---------------------------------------------------------------------------------

        private Births InField(CilInstruction instruction, bool isPlace)
        {
            EntityHandle token = CilStack.TokenOf(instruction);
            CilType type = Plain(token.Kind == HandleKind.FieldDefinition
                ? _assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)token).DecodeSignature(_assembly.Types, Method.Context)
                : OfMember((MemberReferenceHandle)token));
            if (IsObject(type) && around.CanOverlap(token)) throw new NotModeledException("an object in a type that says where its fields are", Method.Display, instruction.Offset);
            if (isPlace) return PlaceOf(type);
            if (!IsFollowed(type) || CodeTypes.OwnFieldOf(_assembly, token) is not { } field) return [Birth.Elsewhere(type)];
            // The compiler looks there first, and makes the delegate right after when there is none. So what follows says all that it can be.
            return _assembly.KeptDelegates.Contains(field) ? [] : [Birth.Kept(field, type)];

            CilType OfMember(MemberReferenceHandle handle)
            {
                MemberReference reference = _assembly.Metadata.GetMemberReference(handle);
                return reference.DecodeFieldSignature(_assembly.Types, new CilContext(TypeAt(reference.Parent).Arguments, []));
            }
        }

        // ---- calls ----------------------------------------------------------------------------------

        private void Call(CilInstruction instruction, CodeState<Birth> state)
        {
            EntityHandle token = CilStack.TokenOf(instruction);
            if (!_signatures.TryGetValue(token, out (CilType? Owner, CilType Gives, MethodSignature<CilType> Signature) known))
            {
                known.Owner = OwnerAt(token, Method.Context, [], out known.Signature);
                known.Gives = Plain(known.Signature.ReturnType);
                _signatures.Add(token, known);
            }
            (CilType? owner, CilType gives, MethodSignature<CilType> called) = known;
            if (token.Kind == HandleKind.MethodSpecification && !_isOfCompiler && _assembly.IsUncheckedCast((MethodSpecificationHandle)token, Method.Context))
                throw new NotModeledException("a call of Unsafe with the type of an object", Method.Display, instruction.Offset);
            bool isNew = instruction.Operation == ILOpCode.Newobj, hasThis = called.Header.IsInstance;
            var given = new Births[called.ParameterTypes.Length + (hasThis ? 1 : 0)];
            for (int i = given.Length - 1; i >= (isNew ? 1 : 0); i--) given[i] = GiveAway(state.Pop());
            if (isNew)
            {
                CilType type = owner ?? TypeOfThis(new CilMethod(_assembly, (MethodDefinitionHandle)token));
                bool isDelegate = given.Length == 3 && IsDelegate(type);
                Births made = isDelegate ? [.. given[2].Select(f => Birth.Delegate(type, f.Method))] : [IsValue(type) != false ? Birth.Elsewhere(type) : (type.Element ?? type) is { Handle: { Kind: HandleKind.TypeDefinition } named } && ObjectsOfDotnet.IsListInBrackets(_assembly, (TypeDefinitionHandle)named) ? Birth.OfDotnet : Birth.Made(type)];
                if (given.Length > 0) given[0] = made;
                if (!isDelegate) _made = _made.Union(made.Where(static o => o.Kind == BirthKind.Made));
                Note(instruction, given);
                state.Stack.Add(made);
                return;
            }
            Note(instruction, given);
            if (called.ReturnType.Is(PrimitiveTypeCode.Void)) return;
            (Births unknown, bool isFollowed) = around.OfType(gives);
            state.Stack.Add(isFollowed ? around.GivenBy(instruction, Method, given, gives) : unknown);
        }

        /// <summary>The address of the method that a delegate is going to run. Of an object it is the one that the class of that has, where the class is known.</summary>
        private Births AddressOf(CilInstruction instruction, Births? objects)
        {
            try
            {
                CilMethod named = around.Called(CilStack.TokenOf(instruction), Method.Context);
                if (objects is null || !named.IsOverridable) return [Birth.AddressOf(named)];
                Births all = [];
                foreach (Birth one in objects)
                {
                    if (one.Kind != BirthKind.Made || MethodsOfObjects.Certain(one.Type!, named) is not { Count: > 0 } runs) return Birth.Unknown;
                    all = all.Union(runs.Select(Birth.AddressOf));
                }
                return all.IsEmpty ? Birth.Unknown : all;
            }
            catch (NotModeledException)
            {
                return Birth.Unknown;
            }
        }

        /// <summary>The signature of a method that an instruction names, with what stands for the type parameters. It gives the type with the method, where the token says it.</summary>
        private CilType? OwnerAt(EntityHandle token, CilContext context, ImmutableArray<CilType> ofMethod, out MethodSignature<CilType> signature)
        {
            switch (token.Kind)
            {
                case HandleKind.MethodSpecification:
                    MethodSpecification generic = _assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
                    return OwnerAt(generic.Method, context, generic.DecodeSignature(_assembly.Types, context), out signature);
                case HandleKind.MethodDefinition:
                    signature = _assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)token).DecodeSignature(_assembly.Types, new CilContext(context.OfType, ofMethod));
                    return null;
                case HandleKind.MemberReference:
                    MemberReference reference = _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token);
                    CilType? owner = reference.Parent.Kind == HandleKind.MethodDefinition ? null : TypeAt(reference.Parent);
                    signature = reference.DecodeMethodSignature(_assembly.Types, new CilContext(owner?.Arguments ?? [], ofMethod));
                    return owner;
                default:
                    throw new BadImageFormatException("A call names no method.");
            }
        }

        private void Note(CilInstruction instruction, Births[] given)
        {
            if (!_calls.TryGetValue(instruction.Offset, out Births[]? before)) _calls.Add(instruction.Offset, given);
            else for (int i = 0; i < given.Length; i++) before[i] = before[i].Union(given[i]);
        }
    }
}
