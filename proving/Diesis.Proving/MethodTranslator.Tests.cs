// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>An old test as steps: what it draws by chance is unknown, and each question to its test framework is a branch.</summary>
/// <param name="Root">Its first step.</param>
/// <param name="Values">What made its values.</param>
/// <param name="Same">Variables of rounds that never change, with what they are.</param>
/// <param name="Open">What it does not calculate itself: its parameters, and numbers drawn by chance. Each with its type in the code.</param>
/// <param name="Types">The types of its variables, by number.</param>
/// <param name="Names">The names of its variables, by number, as far as they are known.</param>
/// <param name="DrawnIn">For each number drawn by chance, the first place of the round that draws it, or of the test.</param>
internal sealed record TestCode(StepPlace Root, ModelValues Values, IReadOnlyDictionary<ModelValue, ModelValue> Same, IReadOnlyDictionary<ModelValue, CilType> Open, IReadOnlyList<CilType> Types,
    IReadOnlyDictionary<int, string> Names, IReadOnlyDictionary<ModelValue, StepPlace> DrawnIn)
{
    /// <summary>What a test ends with when a question to its framework has the wrong answer.</summary>
    public const string Fails = "(the old test fails)";

    /// <summary>What it ends with for a number that cannot be drawn.</summary>
    public const string NeverDrawn = "(never drawn)";
}

/// <summary>
/// Reads an old test, so that a claim can be proposed. This is no model of the test, and no proof rests on it: the statement speaks about the methods that the test calls, and a person
/// compares it with the test.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>What the test does not calculate itself. Null while a method is read for a model.</summary>
    private Dictionary<ModelValue, CilType>? _open;
    private readonly Dictionary<ModelValue, StepPlace> _drawnIn = [];
    private IReadOnlyDictionary<int, string> _localNames = new Dictionary<int, string>();

    /// <param name="test">The test method.</param>
    /// <param name="models">Gives the model of a method that is called.</param>
    /// <exception cref="NotModeledException">It does something that cannot be read as a claim, and what.</exception>
    public static TestCode ReadTest(CilMethod test, Func<CilMethod, MethodModel> models)
        => new MethodTranslator(test, new ModelValues(), models) { _open = [], _localNames = test.Assembly.LocalNames(test.Handle) }.ReadTest();

    private TestCode ReadTest()
    {
        var arguments = new ModelValue?[_parameters.Count];
        var places = new ModelValue?[_parameters.Count + _madeAt.Count];
        for (int i = 0; i < arguments.Length; i++)
        {
            CodeParameter parameter = _parameters[i];
            // What the class of a test has in its fields was put there by code that is not read.
            if (parameter.IsThis || parameter.IsTested || parameter.Type.Is(PrimitiveTypeCode.Object))
            {
                arguments[i] = _unknown.OfAnyLength();
                continue;
            }
            ModelValue input = _values.Variable(TypeOfParameter(parameter), parameter.Name);
            _open!.Add(input, parameter.Type);
            HasObject(input);
            WholeBecause(input, Reason.Always);
            if (parameter.IsPlace) (arguments[i], places[i]) = (_values.Address(new ModelPlace(_parameters.Count + _localTypes.Length + i, [])), input);
            else arguments[i] = input;
        }
        var locals = new ModelValue?[_localTypes.Length];
        for (int i = 0; i < locals.Length; i++)
            if (_localsAreZero && _blocks.IsLive(0, _parameters.Count + i) && !_localTypes[i].Is(PrimitiveTypeCode.Object) && !_localTypes[i].IsPlace)
                locals[i] = _localTypes[i].IsReference ? _null : CodeTypes.IsEnumerator(_localTypes[i]) ? null : Nothing(TypeOf(_localTypes[i], null));

        Enter(0, new CodeState(arguments, locals, places, []), _root);
        while (NextJumps() is var (target, jumps))
        {
            if (CollapseChoices(jumps[0].Root, target)) continue;
            FollowJumps(target, jumps);
        }
        RequireAnswers();
        // The statement is that of the test, where nothing says of which class an object is.
        if (ExactClasses(_open!.Keys).Length > 0) throw Refuse(AnotherMethod);
        if (_asksKeysOfOthers || _asksKeysOf.Count > 0 || NeedsUsualKeysIn(_root, _models, _askedForKeys.Contains)) throw Refuse(OwnComparer);
        Dictionary<ModelValue, ModelValue> same = FindUnchanged();
        CilType[] made = [.. Enumerable.Range(FirstMade, _madeAt.Count).Select(n => _madeTypes.GetValueOrDefault(n) ?? _method.Signature.ReturnType)];
        var names = _localNames.ToDictionary(n => n.Key + _parameters.Count, static n => n.Value);
        // What is made goes by the name of the variable that gets it.
        foreach ((int offset, int number) in _madeAt)
            if (NameAfter(offset) is { } name) names[_parameters.Count + _localTypes.Length + number] = name;
        return new TestCode(_root, _values, same, _open!, [.. _parameters.Select(static p => p.Type), .. _localTypes, .. _parameters.Select(static p => p.Type), .. made],
            names, _drawnIn);
    }

    // ---- what a test asks its framework ---------------------------------------------------

    private static string LastName(string type) => type[(type.LastIndexOf('.') + 1)..];

    /// <summary>Whether a method is a question of a test framework. It fails or does nothing.</summary>
    public static bool IsQuestionOfTest(CilMethod callee) => LastName(callee.TypeName) is "Assert" or "ClassicAssert" && callee.IsStatic;

    /// <summary>A question to a test framework, or a number that is drawn. Null for any other call.</summary>
    private bool? CallOfTest(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (_open is null) return null;
        if (callee.TypeName == "System.Random" && callee.Assembly.Name == "System.Private.CoreLib") return Draw(callee, instruction, state, ref place);
        if (!IsQuestionOfTest(callee)) return null;
        ModelValue[] given = new ModelValue[callee.Signature.ParameterTypes.Length];
        for (int i = given.Length - 1; i >= 0; i--) given[i] = Pop(state, instruction);
        ModelValue? holds = callee.Name switch
        {
            "True" or "IsTrue" when given.Length >= 1 => _values.AsBool(given[0]),
            "False" or "IsFalse" when given.Length >= 1 => _values.AsBool(given[0]) is { } no ? _values.Not(no) : null,
            "Equal" or "AreEqual" when given.Length >= 2 && (given.Length == 2 || IsPlainComparison(given)) => AreEqual(given[0], given[1]),
            "NotEqual" or "AreNotEqual" when given.Length >= 2 && (given.Length == 2 || IsPlainComparison(given)) => AreEqual(given[0], given[1]) is { } equal ? _values.Not(equal) : null,
            "InRange" when given.Length == 3 && callee.TypeArguments is [var type] => IsIn(given[0], given[1], given[2], type),
            "Fail" => _values.False,
            _ => null,
        };
        if (holds is null) throw Refuse($"the question {LastName(callee.TypeName)}.{callee.Name} about these values", instruction);
        return Fails(_values.Not(holds), TestCode.Fails, ref place);
    }

    /// <summary>Whether a question for two equal values has nothing behind them but a message, or for two texts only <c>false</c> for each kind of difference that it could overlook.</summary>
    private bool IsPlainComparison(ModelValue[] given)
        => given.Length == 3 && (IsAnyText(given[2]) || IsCharacters(given[2])) || IsCharacters(OrNull(given[0])) && given.Skip(2).All(g => g.IsLiteral && g.Literal == 0);

    private ModelValue? AreEqual(ModelValue a, ModelValue b)
    {
        AsTexts(ref a, ref b);
        if (a.Type != b.Type) return null;
        if (IsCharacters(a)) return _values.Equal(a, b);
        if (a.Type.IsBits || a.Type == ModelType.Bool)
            return _values.AsBool(a) is { } first && _values.AsBool(b) is { } second ? _values.Equal(first, second) : _values.Equal(a, b);
        return a.Type == ModelType.Decimal ? _values.Calculate(RealFunction.Of(ModelType.Decimal, "eq"), a, b) : null;
    }

    private ModelValue? IsIn(ModelValue actual, ModelValue low, ModelValue high, CilType type)
    {
        if (!actual.Type.IsBits || low.Type != actual.Type || high.Type != actual.Type) return null;
        ModelOperation less = IsSigned(type) || actual.Type.Width > CodeTypes.Of(type).Width ? ModelOperation.SignedLess : ModelOperation.UnsignedLess;
        return _values.And(_values.Not(_values.Compare(less, actual, low)), _values.Not(_values.Compare(less, high, actual)));
    }

    /// <summary>A number drawn by chance can be any that the call allows.</summary>
    private bool Draw(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (place is null) return false;
        ModelValue[] given = new ModelValue[callee.Signature.ParameterTypes.Length];
        for (int i = given.Length - 1; i >= 0; i--) given[i] = Pop(state, instruction);
        if (callee.Name == "get_Shared")
        {
            Push(state, _unknown.OfAnyLength());
            return true;
        }
        Pop(state, instruction);
        CilType type = callee.Signature.ReturnType;
        if (callee.Name is not ("Next" or "NextInt64" or "NextDouble") || given.Length > 2) throw Refuse($"the random {callee.Name}", instruction);
        ModelType drawn = CodeTypes.Of(type);
        if (drawn.IsBits && Shortened(callee, given, instruction) is { } shorter)
        {
            ModelValue all = _values.Variable(CodeTypes.Of(shorter), NameAfter(instruction.Offset));
            _open!.Add(all, shorter);
            _drawnIn.Add(all, place.Root);
            Push(state, _values.Resize(all, drawn.Width, IsSigned(shorter)));
            return true;
        }
        ModelValue number = _values.Variable(drawn, NameAfter(instruction.Offset));
        _open!.Add(number, type);
        _drawnIn.Add(number, place.Root);
        Push(state, number);
        ModelValue within;
        if (drawn.Kind == ModelTypeKind.Real)
        {
            ModelValue zero = _values.Real(drawn, 0), one = _values.Real(drawn, drawn == ModelType.Double ? BitConverter.DoubleToUInt64Bits(1) : throw Refuse($"the random {callee.Name}", instruction));
            within = _values.And(_values.Not(_values.Calculate(RealFunction.Of(drawn, "lt"), number, zero)), _values.Calculate(RealFunction.Of(drawn, "lt"), number, one));
        }
        else
        {
            ModelValue low = given.Length == 2 ? given[0] : _values.Literal(drawn.Width, 0);
            ModelValue high = given.Length > 0 ? given[^1] : _values.Literal(drawn.Width, (UInt128.One << (drawn.Width - 1)) - 1);
            within = _values.And(_values.Not(_values.Compare(ModelOperation.SignedLess, number, low)), _values.Compare(ModelOperation.SignedLess, number, high));
        }
        return Fails(_values.Not(within), TestCode.NeverDrawn, ref place);
    }

    /// <summary>The shorter type of which a test takes every number, as in <c>(ushort)random.Next(65536)</c>, or null.</summary>
    private CilType? Shortened(CilMethod callee, ModelValue[] given, CilInstruction instruction)
    {
        CilInstruction next = _blocks.After(instruction.Offset).FirstOrDefault();
        (PrimitiveTypeCode code, int width) = next.Operation switch
        {
            ILOpCode.Conv_i1 => (PrimitiveTypeCode.SByte, 8),
            ILOpCode.Conv_u1 => (PrimitiveTypeCode.Byte, 8),
            ILOpCode.Conv_i2 => (PrimitiveTypeCode.Int16, 16),
            ILOpCode.Conv_u2 => (PrimitiveTypeCode.UInt16, 16),
            ILOpCode.Conv_i4 when callee.Name == "NextInt64" => (PrimitiveTypeCode.Int32, 32),
            ILOpCode.Conv_u4 when callee.Name == "NextInt64" => (PrimitiveTypeCode.UInt32, 32),
            _ => default,
        };
        bool isWhole = given.Length == 0 || (given.All(static g => g.IsLiteral) && Signed(given[^1]) - (given.Length == 2 ? Signed(given[0]) : 0) >= Int128.One << width);
        return width > 0 && isWhole ? _assembly.Types.GetPrimitiveType(code) : null;

        static Int128 Signed(ModelValue literal) => (Int128)(literal.Literal << (128 - literal.Type.Width)) >> (128 - literal.Type.Width);
    }

    /// <summary>The name of the variable that gets the result of a call, when nothing but conversions stands between them.</summary>
    private string? NameAfter(int call)
    {
        foreach (CilInstruction next in _blocks.After(call))
        {
            int? local = next.Operation switch
            {
                >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 => next.Operation - ILOpCode.Stloc_0,
                ILOpCode.Stloc or ILOpCode.Stloc_s => (int)next.Operand,
                _ => null,
            };
            if (local is { } number) return _localNames.GetValueOrDefault(number);
            if (next.Operation is not (ILOpCode.Conv_i1 or ILOpCode.Conv_i2 or ILOpCode.Conv_i4 or ILOpCode.Conv_i8 or ILOpCode.Conv_u1 or ILOpCode.Conv_u2 or ILOpCode.Conv_u4 or ILOpCode.Conv_u8)) return null;
        }
        return null;
    }
}
