// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// The equality that the compiler writes for a record class: whether two references are to one object, whether both are of one type, and then field by field.
/// </summary>
/// <remarks>
/// The compiler marks what it writes with <c>[CompilerGenerated]</c>, but anybody can write that attribute, and generators of code do. So the mark only says where to look. What is taken for true is read from the code,
/// except for null: as everywhere, an argument may be null only where its type has a <c>?</c>.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>What stands for the type object of a class. Only the equality of a record has them, and it only compares them.</summary>
    private readonly Dictionary<(CodeAssembly Assembly, TypeDefinitionHandle Type, string Arguments), ModelValue> _typeObjects = [];

    /// <summary>The variables of the parameters.</summary>
    private ModelValue?[] _given = [];

    /// <summary>Whether the method asked if two references are to one object, and was followed for two.</summary>
    private bool _tookAsTwo;

    /// <summary>The answer to that question.</summary>
    private bool _isOne;

    /// <summary>Whether a method is <c>==</c>, or <c>Equals</c> for its own type, as the compiler writes it for a record class.</summary>
    private static bool IsEqualityOfRecord(CilMethod method)
        => method.IsMadeByCompiler && method.Name == (method.IsStatic ? "op_Equality" : "Equals") && !CodeTypes.IsStruct(method.Assembly, method.DeclaringType)
            && method.Parameters is [var a, { IsTested: false } b] && a.Type.SameAs(b.Type);

    /// <summary>
    /// Whether two references are to one object, asked in a method that gives a <c>bool</c> for two objects of one type, such as <c>Equals</c>. A model does not know that. The method is
    /// followed for two objects, and in the end it is shown that for one the same steps give <c>true</c>, which is what the method gives after a yes.
    /// </summary>
    private bool AsksForOneObject(ModelValue a, ModelValue b)
    {
        // Two numbers are compared as numbers.
        if (a.Type.IsBits && b.Type.IsBits) return false;
        if (_given is not [{ } one, { } other] || !IsOneType(one, other) || !_method.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean)) return false;
        if (!(IsParameter(a, 0) && IsParameter(b, 1)) && !(IsParameter(a, 1) && IsParameter(b, 0))) return false;
        return _tookAsTwo = true;
    }

    private bool IsParameter(ModelValue value, int number)
        => _given[number] is { } given && (_parameters[number].IsPlace
            ? value.Place is { } place && place.Variable == _parameters.Count + _localTypes.Length + number && place.Path.AsSpan().SequenceEqual(PathToContent(given.Type).AsSpan())
            : given.Operation == ModelOperation.Variable && value == ContentOf(given));

    /// <summary>Whether two parameters have one type, apart from a <c>?</c>.</summary>
    private static bool IsOneType(ModelValue one, ModelValue other) => ContentOf(one.Type) == ContentOf(other.Type);

    /// <summary>The type of an object of which the real type is known, and the comparison of two such types.</summary>
    private bool? CallOfTypeObject(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (!IsEqualityOfRecord(_method)) return null;
        if (callee is { Name: "get_EqualityContract", IsStatic: false, IsMadeByCompiler: true })
        {
            // A class may be derived from this one, and has a type of its own then. That of a sealed record is not virtual.
            if (instruction.Operation == ILOpCode.Callvirt && callee.IsOverridable) callee = Overriding(callee, instruction, state);
            if (!GivesItsType(callee)) throw Refuse("a type that is not that of the record", instruction);
            if (!Exists(Pop(state, instruction), state, instruction)) throw Refuse("a reference that is null", instruction);
            (CodeAssembly, TypeDefinitionHandle, string) type = (callee.Assembly, callee.DeclaringType, CilContext.KeyOf(callee.Context.OfType));
            if (!_typeObjects.TryGetValue(type, out ModelValue? known)) _typeObjects.Add(type, known = _values.Variable(ModelType.Opaque, null));
            Push(state, known);
            return true;
        }
        if (callee is { TypeName: "System.Type", Name: "op_Equality", Assembly.Name: "System.Private.CoreLib" } && state.Stack.Count >= 2
            && _typeObjects.ContainsValue(state.Stack[^1]) && _typeObjects.ContainsValue(state.Stack[^2]))
        {
            Push(state, _values.FromBool(_values.Bool(Pop(state, instruction) == Pop(state, instruction))));
            return true;
        }
        return null;
    }

    /// <summary>Whether the code of a getter gives the type in which it stands, and does nothing else.</summary>
    private static bool GivesItsType(CilMethod getter)
    {
        if (getter.Address == 0) return false;
        return getter.CodeToFollow() is [{ Operation: ILOpCode.Ldtoken } type, { Operation: ILOpCode.Call } call, { Operation: ILOpCode.Ret }]
            && CilStack.TokenOf(type) is { Kind: HandleKind.TypeDefinition or HandleKind.TypeSpecification } token
            && CilMethod.Resolve(getter.Assembly, CilStack.TokenOf(call), getter.Context) is { TypeName: "System.Type", Name: "GetTypeFromHandle", Assembly.Name: "System.Private.CoreLib" }
            && CilMethod.TypeAt(getter.Assembly, token, getter.Context) is var given && (given.Element ?? given) is { Kind: CilTypeKind.Named, Assembly: { } named } own
            && named.Resolve(own.Handle) == (getter.Assembly, getter.DeclaringType) && CilContext.AreSame(given.Arguments, getter.Context.OfType);
    }

    /// <summary>A record class compared with <c>null</c>. The operator that the compiler writes gives the answer without a look at the fields.</summary>
    private bool? CallOfNullQuestion(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        // With null on both sides nobody has made an object yet, so the operator can be what runs the static constructor.
        if (callee is not { IsStatic: true, IsMadeByCompiler: true, Name: "op_Equality" or "op_Inequality" } || CodeTypes.IsStruct(callee.Assembly, callee.DeclaringType) || MayRunStaticConstructor(callee)
            || state.Stack.Count < 2 || (state.Stack[^1] != _null && state.Stack[^2] != _null)) return null;
        // With a value on the left, the operator asks the Equals of the class, and what the compiler writes there asks that of the base class first. A person may have written any of them, with an answer of its own.
        bool isLeft = state.Stack[^2] != _null;
        var ofNothing = new AnswerToNull();
        var ofOne = new AnswerToNull();
        if (ofNothing.Of(callee, false, false) is not { } both || ofOne.Of(callee, isLeft, !isLeft) is not { } one) return null;
        bool isThere = Exists(isLeft ? state.Stack[^2] : state.Stack[^1], state, instruction);
        // An object of a derived record has the Equals of that one, and a person may have written it.
        if (isThere && ofOne.Overridable.Any(asked => !Overriding(asked, instruction, state).Equals(asked))) throw Refuse(AnotherMethod, instruction);
        Pop(state, instruction);
        Pop(state, instruction);
        Push(state, _values.FromBool(_values.Bool(isThere ? one : both)));
        return true;
    }

    /// <summary>Follows the code of a comparison for an object and null, or for null twice. That is enough for an answer when the code asks for nothing but whether both are there.</summary>
    private sealed class AnswerToNull
    {
        private const int MostSteps = 200;

        private int _steps;

        /// <summary>The methods that another class can have in its own way, and that were asked all the same.</summary>
        public List<CilMethod> Overridable { get; } = [];

        /// <param name="method">A method with two references, or with one and the object that it is called on.</param>
        /// <param name="isFirst">Whether the first is to the object. Else it is null.</param>
        /// <param name="isSecond">The same for the second.</param>
        /// <returns>Null when the code asks for more, or does anything else than to give an answer.</returns>
        public bool? Of(CilMethod method, bool isFirst, bool isSecond)
        {
            if (method.Address == 0 || !method.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean) || CodeTypes.IsStruct(method.Assembly, method.DeclaringType)
                || method.Signature.ParameterTypes.Length != (method.IsStatic ? 2 : 1) || method.Signature.ParameterTypes.Any(static t => t.IsPlace || !t.IsReference)) return null;
            MethodBodyBlock body = method.BodyToFollow();
            if (!body.ExceptionRegions.IsEmpty) return null;
            Dictionary<int, CilInstruction> code = CilCode.Read(body.GetILReader(), method.Display).ToDictionary(static i => i.Offset);
            // A reference is 0 or the object, and an answer is 0 or 1. The two are never compared with each other in code that can be verified.
            var stack = new Stack<(bool IsReference, int Value)>();
            var locals = new Dictionary<long, (bool IsReference, int Value)>();
            for (int at = 0; _steps++ < MostSteps && code.TryGetValue(at, out CilInstruction now);)
            {
                at = now.Next;
                switch (now.Operation)
                {
                    case ILOpCode.Nop:
                        break;
                    case ILOpCode.Ldarg_0:
                        stack.Push((true, isFirst ? 1 : 0));
                        break;
                    case ILOpCode.Ldarg_1:
                        stack.Push((true, isSecond ? 1 : 0));
                        break;
                    case ILOpCode.Ldnull:
                        stack.Push((true, 0));
                        break;
                    case ILOpCode.Ldc_i4_0 or ILOpCode.Ldc_i4_1:
                        stack.Push((false, now.Operation == ILOpCode.Ldc_i4_1 ? 1 : 0));
                        break;
                    case ILOpCode.Stloc_0 when stack.Count > 0:
                        locals[0] = stack.Pop();
                        break;
                    case ILOpCode.Ldloc_0 when locals.TryGetValue(0, out (bool, int) kept):
                        stack.Push(kept);
                        break;
                    case ILOpCode.Ceq or ILOpCode.Cgt_un or ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Bne_un or ILOpCode.Bne_un_s when stack.Count > 1:
                    {
                        (bool IsReference, int Value) right = stack.Pop(), left = stack.Pop();
                        if (right.IsReference != left.IsReference) return null;
                        bool areEqual = left.Value == right.Value;
                        if (now.Operation == ILOpCode.Ceq) stack.Push((false, areEqual ? 1 : 0));
                        else if (now.Operation == ILOpCode.Cgt_un && right.Value == 0) stack.Push((false, left.Value));
                        else if (now.Operation == ILOpCode.Cgt_un) return null;
                        else if (areEqual == now.Operation is ILOpCode.Beq or ILOpCode.Beq_s) at = (int)now.Operand;
                        break;
                    }
                    case ILOpCode.Br or ILOpCode.Br_s:
                        at = (int)now.Operand;
                        break;
                    case ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s when stack.Count > 0:
                        if ((stack.Pop().Value != 0) == now.Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s) at = (int)now.Operand;
                        break;
                    case ILOpCode.Call or ILOpCode.Callvirt when stack.Count > 1:
                    {
                        CilMethod callee = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(now), method.Context);
                        (bool IsReference, int Value) right = stack.Pop(), left = stack.Pop();
                        if (!right.IsReference || !left.IsReference || (!callee.IsStatic && left.Value == 0) || MayRunStaticConstructor(callee)) return null;
                        if (now.Operation == ILOpCode.Callvirt && callee.IsOverridable) Overridable.Add(callee);
                        if (Of(callee, left.Value != 0, right.Value != 0) is not { } answer) return null;
                        stack.Push((false, answer ? 1 : 0));
                        break;
                    }
                    case ILOpCode.Ret when stack is { Count: 1 } && !stack.Peek().IsReference:
                        return stack.Pop().Value != 0;
                    default:
                        return null;
                }
            }
            return null;
        }
    }

    /// <summary>
    /// The model was made for two objects. One object that is given twice gets <c>true</c> from the code at once, which is looked at here. So the model has to give <c>true</c> for it as well.
    /// </summary>
    private void RequireTrueOfOneObject(MethodModel model)
    {
        if (!model.IsTrueOfOne) throw Refuse(IsEqualityOfRecord(_method) ? "a record that may not be equal to itself" : "a comparison of objects");
        MethodModel ofOne = new MethodTranslator(_method, new ModelValues(), _models) { _isOne = true, _roundsMeet = _roundsMeet, _asksForNull = _asksForNull, _partsArePlaces = _partsArePlaces }.Run();
        if (!ofOne.IsTrueOfOne) throw Refuse("a comparison of objects");
    }

    /// <summary>Whether a method with two parameters of one type gives <c>true</c>, and nothing else, whenever it is given one value twice. It may do so without being found here.</summary>
    private bool IsTrueOfOne()
    {
        if (!_method.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean) || _given is not [{ } one, { } other] || !IsOneType(one, other)) return false;
        return IsAlwaysTrue(_root, []);

        bool IsAlwaysTrue(StepPlace place, List<(ModelValue Question, bool Answer)> known)
        {
            switch (place.Step)
            {
                case ReturnStep { Result: { } result }:
                    return Decided(result, known, static (answer, _) => answer);
                case ChoiceStep choice:
                    return Decided(choice.Condition, known, (answer, all) => IsAlwaysTrue(answer ? choice.First : choice.Second, all));
                // Another such method, which was looked at in the same way.
                case CallStep { Method: { } method } call when call.Arguments is [var a, var b] && AreOne(a, b) && _models(method).IsTrueOfOne:
                    return IsAlwaysTrue(call.Rest, [.. known, (call.Result, true)]);
                case JoinStep join:
                    return IsAlwaysTrue(join.Rest, known);
                case GoStep go:
                    return IsAlwaysTrueWith(go, 0, known);
                default:
                    return false;
            }
        }

        // The steps after ways that meet, with the answers that this way brings along. Of other values nothing is known there.
        bool IsAlwaysTrueWith(GoStep go, int number, List<(ModelValue Question, bool Answer)> known)
        {
            if (number == go.Arguments.Count) return IsAlwaysTrue(go.Join.Joined, known);
            if (go.Join.Parameters[number] is not { } parameter || parameter.Type != ModelType.Bool) return IsAlwaysTrueWith(go, number + 1, known);
            return Decided(go.Arguments[number], known, (answer, all) => IsAlwaysTrueWith(go, number + 1, [.. all, (parameter, answer)]));
        }

        // What follows from the answer to a question. When it is not known, both answers are looked at.
        bool Decided(ModelValue question, List<(ModelValue Question, bool Answer)> known, Func<bool, List<(ModelValue Question, bool Answer)>, bool> follows)
        {
            if (Answer(question, known) is { } answer) return follows(answer, known);
            const int Most = 12;
            if (known.Count >= Most || Open(question, known) is not { } open) return false;
            return Decided(question, [.. known, (open, true)], follows) && Decided(question, [.. known, (open, false)], follows);
        }

        bool? Answer(ModelValue value, List<(ModelValue Question, bool Answer)> known)
        {
            switch (value.Operation)
            {
                case ModelOperation.True:
                    return true;
                case ModelOperation.False:
                    return false;
                case ModelOperation.BoolNot:
                    return !Answer(value.Arguments[0], known);
                case ModelOperation.BoolAnd or ModelOperation.BoolOr:
                    bool ends = value.Operation == ModelOperation.BoolOr;
                    bool? first = Answer(value.Arguments[0], known), second = Answer(value.Arguments[1], known);
                    return first == ends || second == ends ? ends : first is null || second is null ? null : !ends;
                case ModelOperation.Select:
                    return Answer(value.Arguments[0], known) is { } way ? Answer(value.Arguments[way ? 1 : 2], known) : null;
                // The one parameter is there, so the other one is.
                case ModelOperation.IsNone when (IsParameterItself(value.Arguments[0]) || IsContent(value.Arguments[0])) && !(one.Type.IsOptional && other.Type.IsOptional):
                    return false;
                case ModelOperation.Equal when AreSame(value.Arguments[0], value.Arguments[1]):
                // Of a decimal, which has no value that is not equal to itself. A double has one.
                case ModelOperation.Calculate when RealFunction.All[(int)value.Literal] == RealFunction.Of(ModelType.Decimal, "eq") && AreSame(value.Arguments[0], value.Arguments[1]):
                    return true;
                case ModelOperation.SignedLess or ModelOperation.UnsignedLess when AreSame(value.Arguments[0], value.Arguments[1]):
                    return false;
                default:
                    foreach ((ModelValue question, bool answer) in known)
                        if (AreSame(question, value)) return answer;
                    return null;
            }
        }

        // A question in this one that has no answer yet.
        ModelValue? Open(ModelValue value, List<(ModelValue Question, bool Answer)> known)
            => Answer(value, known) is not null ? null
                : value.Operation is ModelOperation.BoolNot or ModelOperation.BoolAnd or ModelOperation.BoolOr or ModelOperation.Select ? value.Arguments.Select(p => p.Type == ModelType.Bool ? Open(p, known) : null).FirstOrDefault(static p => p is not null)
                : value;

        bool IsParameterItself(ModelValue value) => value == one || value == other;

        bool IsContent(ModelValue value) => IsIn(one, value) || IsIn(other, value);

        bool IsIn(ModelValue whole, ModelValue value) => whole.Type.IsOptional && _values.Content(whole) is var content && (value == content || IsIn(content, value));

        // The same, for two parameters of which only one may be null: what is there is the same object.
        bool AreOne(ModelValue a, ModelValue b) => AreSame(ObjectIn(a), ObjectIn(b));

        ModelValue ObjectIn(ModelValue value) => ContentOf(value);

        // Whether two values are the same once both parameters are one object.
        bool AreSame(ModelValue a, ModelValue b)
            => a == b || (a.Type == b.Type && (IsParameterItself(a) || IsContent(a)) && (IsParameterItself(b) || IsContent(b)))
                || (a.Operation == b.Operation && a.Type == b.Type && a.Operation is not (ModelOperation.Variable or ModelOperation.Address) && a.Literal == b.Literal && a.Arguments.Count > 0
                    && a.Arguments.Count == b.Arguments.Count && a.Arguments.Zip(b.Arguments).All(p => AreSame(p.First, p.Second)));
    }
}
