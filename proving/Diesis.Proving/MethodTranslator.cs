// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>One method as steps and values, before it is written in Lean.</summary>
/// <param name="Method">The method.</param>
/// <param name="Parameters">The variables that stand for its parameters.</param>
/// <param name="Result">The type of its result, together with what it leaves in the places it writes.</param>
/// <param name="Root">Where its first step is.</param>
/// <param name="Inputs">For each parameter of the code, its variable. Null where the model has none.</param>
/// <param name="Written">The parameters that are references to places which the method may write.</param>
/// <param name="FollowsFields">Whether it relies on an array or object that is in a field of what it is given. With <c>null</c> there, the call fails.</param>
/// <param name="GivesOwn">Whether the result may be an array or object that others have too. The model then says what is in it when the method ends, and nobody may call the method.</param>
/// <param name="Apart">What has to be two things and not one, or the model is wrong. Who calls the method has to see that it is so. A theorem about the method has to say it.</param>
/// <param name="SteadyInterfaces">The interfaces of the objects that the method is given. Their properties have to give the same each time, or the model is wrong. A theorem has to say this, too.</param>
/// <param name="ExceptionTypes">The defining assembly and type handle for each exception name seen in this method.</param>
internal sealed record MethodModel(
    CilMethod Method, IReadOnlyList<ModelValue> Parameters, ModelType Result, StepPlace Root, IReadOnlyList<ModelValue?> Inputs, IReadOnlyList<int> Written,
    bool FollowsFields, bool GivesOwn, IReadOnlyList<PlacesApart> Apart, IReadOnlyList<string> SteadyInterfaces,
    IReadOnlyDictionary<string, (CodeAssembly Assembly, TypeDefinitionHandle Type)>? ExceptionTypes = null)
{
    /// <summary>Whether it is a model of the second kind, which is given all objects there are and says how they are at the end.</summary>
    public bool IsInMemory { get; init; }

    /// <summary>For a model with one memory, what its values stand for.</summary>
    public ModelNotes? Notes { get; init; }

    /// <summary>For a model with one memory, where each variable stands in the object with the variables of the method: its first cell, and how many it has.</summary>
    public IReadOnlyList<(int First, int Count)> VariablesOfFrame { get; init; } = [];

    /// <summary>For a model with one memory, the arrays that it gives back to an <c>ArrayPool</c>.</summary>
    public IReadOnlyCollection<ModelValue> GivenBackToPool { get; init; } = [];

    /// <summary>Whether the code says that other threads may work with the same objects, by <c>volatile</c>, <c>Interlocked</c> or a lock. A model has only the one that runs the method.</summary>
    public bool IsForOneThread { get; init; }

    /// <summary>Whether the code rents an array from an <c>ArrayPool</c> or gives one back. The pool may give the same one to the next who asks.</summary>
    public bool RentsArrays { get; init; }

    /// <summary>Whether the method copies a struct of which it does not know where .NET reads it, as <see cref="ConditionKind.StructsApart"/> says it.</summary>
    public bool PassesStructs { get; init; }

    /// <summary>Whether .NET can leave out something that the method does, as <see cref="ConditionKind.OperandsKept"/> says it.</summary>
    public bool KeepsOperands { get; init; }

    /// <summary>Whether the method has a <c>Vector&lt;T&gt;</c>, which is as long as the processor has it.</summary>
    public bool HasLongVectors { get; init; }

    /// <summary>Whether the method asks for the culture of the thread, or for what .NET keeps of a culture, as <see cref="ConditionKind.PlainCulture"/> says it.</summary>
    public bool AsksCulture { get; init; }

    /// <summary>Whether the method asks an object of which it does not know the class for an interface, as <see cref="ConditionKind.InterfacesByClass"/> says it.</summary>
    public bool AsksForInterfaces { get; init; }

    /// <summary>Whether the method gives somebody an address that could be kept too long, as <see cref="ConditionKind.AddressesEnd"/> says it.</summary>
    public bool ShowsAddresses { get; init; }

    /// <summary>
    /// The types whose static constructor may fail, or do something that others see, as far as the code tells. .NET runs it at the first use of the type. A model with one memory begins where that has been, so this has to be said.
    /// </summary>
    public IReadOnlyCollection<string> StartedTypes { get; init; } = [];

    /// <summary>The name of the model in Lean.</summary>
    public string Name => IsInMemory ? LeanNames.OfInMemory(Method) : LeanNames.Of(Method);

    /// <summary>How many blocks of the method were followed, each as often as there are copies of it.</summary>
    public int Followed { get; init; }

    /// <summary>Whether it is known to give <c>true</c>, and to throw nothing, when it is given one value twice.</summary>
    public bool IsTrueOfOne { get; init; }

    /// <summary>The parameters about which it has asked whether they are there, and whether it has asked about a field that C# says is never null. The model has the answer that they are.</summary>
    public ThereWhen Asked { get; init; } = new();

    /// <summary>When the object that it gives back is there. Null when that is not known.</summary>
    public ThereWhen? ResultThere { get; init; }

    /// <summary>When each field that C# says is never null has something in it, in what it gives back and leaves. Null when that is not known.</summary>
    public ThereWhen? ResultWhole { get; init; }

    /// <summary>What it gives back when that is always the same array or object of the caller, or null.</summary>
    public WrittenPlace? GivesBack { get; init; }

    /// <summary>What it was given and has put into a field.</summary>
    public IReadOnlyList<KeptPlace> Keeps { get; init; } = [];

    /// <summary>The arrays and objects that it writes into, also when it puts back what was there.</summary>
    public IReadOnlyList<WrittenPlace> WrittenPlaces { get; init; } = [];

    /// <summary>Whether the method or a callee may make a <c>BigInteger</c> of more than 2,147,483,584 bits from bytes or by a shift.</summary>
    public bool NeedsBigIntegerLimit { get; init; }

    /// <summary>Whether the method or a callee looks for a key in a dictionary that somebody else may have made, with a comparer of its own.</summary>
    public bool NeedsUsualKeys => AsksKeysOfOthers || AsksKeysOf.Count > 0;

    /// <summary>The parameters that are such dictionaries themselves. A caller that has made them knows their comparers.</summary>
    public IReadOnlyCollection<int> AsksKeysOf { get; init; } = [];

    /// <summary>Whether there is another one, as in a field.</summary>
    public bool AsksKeysOfOthers { get; init; }

    /// <summary>Whether the result is a dictionary that was made without a comparer.</summary>
    public bool GivesUsualKeys { get; init; }

    /// <summary>Whether its result is a part of the array that it is given, as with <c>Trim</c> of a span. The model says what is in that part when the method ends, and only a caller that knows this may go on with it.</summary>
    public bool GivesPart { get; init; }

    /// <summary>Whether each new array or text in it is at most as long as one that it is given. .NET has a limit for the length, and those stay below it.</summary>
    public bool MakesNoLonger { get; init; }

    /// <summary>Whether it is what a test asks, with the unknown values in the test as its inputs, and not the parameters of the method.</summary>
    public bool IsOfTest { get; init; }

    /// <summary>Whether an exception-returning helper used throw-only message building, so its callers may invoke it only on throw-only paths.</summary>
    public bool UsesThrowOnlyMessages { get; init; }

    /// <summary>Whether the model is right for some calls only.</summary>
    public bool HasConditions => Apart.Count > 0 || SteadyInterfaces.Count > 0 || NeedsBigIntegerLimit || NeedsUsualKeys || IsForOneThread || RentsArrays || PassesStructs || KeepsOperands || HasLongVectors || AsksCulture || AsksForInterfaces || ShowsAddresses || StartedTypes.Count > 0 || ExactClasses.Count > 0;

    /// <summary>The classes of the objects that the method is given and calls a virtual method of. Each such object has to be of exactly this class, or the model is wrong. A theorem has to say this, too.</summary>
    public IReadOnlyList<ModelRecord> ExactClasses { get; init; } = [];

    /// <summary>For a constructor: whether it is right for new objects of its own class only, and not when the constructor of a derived class calls it.</summary>
    public bool IsOfItsOwnClass { get; init; }

    /// <summary>The classes under whose name the method may leave an object of a derived class, in its result or anywhere else.</summary>
    public IReadOnlyCollection<ModelRecord> Mixed { get; init; } = [];

    /// <summary>Where .NET may leave out an operand with what it does, if the method is given something that it knows. Null when there is no such place in it or in what it calls.</summary>
    public OperandsLeftOut? LeftOut { get; init; }

    /// <summary>Whether <c>Math.Pow</c> is called, by the method or by what it calls.</summary>
    public bool HasPower { get; init; }

    /// <summary>Whether the method, or what it calls, makes a number of bits that may stand for no number.</summary>
    public bool MakesOfBits { get; init; }

    /// <summary>What a theorem about the method has to say, each once and always in the same order.</summary>
    public IEnumerable<ModelCondition> Conditions()
    {
        foreach ((string first, string second) in DifferentPlaces()) yield return new ModelCondition(ConditionKind.DifferentPlaces, first, second);
        foreach (string iface in SteadyInterfaces) yield return new ModelCondition(ConditionKind.SteadyProperties, iface);
        if (NeedsBigIntegerLimit) yield return new ModelCondition(ConditionKind.BigIntegersFit);
        if (NeedsUsualKeys) yield return new ModelCondition(ConditionKind.UsualKeys);
        if (IsForOneThread) yield return new ModelCondition(ConditionKind.OneThread);
        if (RentsArrays) yield return new ModelCondition(ConditionKind.ReturnedArrays);
        if (PassesStructs) yield return new ModelCondition(ConditionKind.StructsApart);
        if (KeepsOperands) yield return new ModelCondition(ConditionKind.OperandsKept);
        if (HasLongVectors) yield return new ModelCondition(ConditionKind.LongVectors);
        if (AsksCulture) yield return new ModelCondition(ConditionKind.PlainCulture);
        if (AsksForInterfaces) yield return new ModelCondition(ConditionKind.InterfacesByClass);
        if (ShowsAddresses) yield return new ModelCondition(ConditionKind.AddressesEnd);
        foreach (string type in StartedTypes) yield return new ModelCondition(ConditionKind.StartedType, type);
        foreach (ModelRecord type in ExactClasses) yield return new ModelCondition(ConditionKind.ExactClass, MethodTranslator.NameOf(type));
    }

    /// <summary>What <see cref="Apart"/> asks for, in the words of the code: two parameters, or fields of them as in <c>rows.Upper</c>. The order does not depend on how the compiler wrote the method.</summary>
    /// <param name="names">What each parameter is called, when that is not its name in the code.</param>
    public IEnumerable<(string First, string Second)> DifferentPlaces(IReadOnlyList<string>? names = null)
    {
        IReadOnlyList<CodeParameter> parameters = Method.Parameters;
        return Apart.Select(p => (First: (p.First, Path: p.FirstPath), Second: (First: p.Second, Path: p.SecondPath))).Select(static p => Compare(p.First, p.Second) <= 0 ? p : (First: p.Second, Second: p.First))
            .Order(Comparer<((int First, ImmutableArray<int> Path) First, (int First, ImmutableArray<int> Path) Second)>.Create(static (a, b) => Compare(a.First, b.First) is var c && c != 0 ? c : Compare(a.Second, b.Second)))
            .Select(p => (Name(p.First), Name(p.Second))).Distinct();

        static int Compare((int First, ImmutableArray<int> Path) a, (int First, ImmutableArray<int> Path) b) => a.First != b.First ? a.First.CompareTo(b.First) : a.Path.AsSpan().SequenceCompareTo(b.Path.AsSpan());

        string Name((int First, ImmutableArray<int> Path) place)
        {
            CodeParameter parameter = parameters[place.First];
            string name = names?[place.First] ?? parameter.Name ?? $"argument {place.First + 1}";
            // C# has no name for the object that a method is called on, and a parameter can have the one that it has here.
            while (names is null && parameter.IsThis && parameters.Any(p => !p.IsThis && p.Name == name)) name += "_";
            if (place.Path.IsEmpty) return name;
            // The parameter may be no input of the model, when only what it is put into counts.
            ModelType type = parameter.IsThis ? CodeTypes.OfThis(Method) : CodeTypes.Of(parameter.Type);
            foreach (int field in place.Path)
            {
                // An array or object that may be null has the name of its field.
                if (type.IsOptional)
                {
                    type = type.Element!;
                    continue;
                }
                name += "." + type.Parts[field].Name;
                type = type.Parts[field].Type;
            }
            return name;
        }
    }
}

internal enum ConditionKind
{
    DifferentPlaces,
    SteadyProperties,
    BigIntegersFit,
    UsualKeys,
    ExactClass,
    OneThread,
    ReturnedArrays,
    StartedType,
    StructsApart,
    OperandsKept,
    LongVectors,
    PlainCulture,
    InterfacesByClass,
    AddressesEnd,
}

/// <summary>What has to be true of a call, or the model of the method is wrong: two places that are not one, an interface of which each property gives the same each time, a class of which each object is exactly that, that every <c>BigInteger</c> made stays within 2,147,483,584 bits, that no dictionary has a comparer of its own, that no other thread works with the same objects, that nobody uses an array that was given back to a pool, or that no struct is copied partly over itself on a way that the model does not show.</summary>
/// <param name="Kind">Which kind of condition this is.</param>
/// <param name="First">A place, the interface or the class. Null for <see cref="ConditionKind.BigIntegersFit"/>, <see cref="ConditionKind.UsualKeys"/>, <see cref="ConditionKind.OneThread"/>, <see cref="ConditionKind.ReturnedArrays"/>, <see cref="ConditionKind.StructsApart"/>, <see cref="ConditionKind.PlainCulture"/>, <see cref="ConditionKind.InterfacesByClass"/> and <see cref="ConditionKind.AddressesEnd"/>.</param>
/// <param name="Second">The other place. Only for <see cref="ConditionKind.DifferentPlaces"/>.</param>
internal sealed record ModelCondition(ConditionKind Kind, string? First = null, string? Second = null)
{
    /// <summary>What its name in a theorem begins with.</summary>
    public string Name => Kind switch
    {
        ConditionKind.DifferentPlaces => "apart",
        ConditionKind.SteadyProperties => "steady",
        ConditionKind.ExactClass => "exact",
        ConditionKind.UsualKeys => "keys",
        ConditionKind.OneThread => "alone",
        ConditionKind.ReturnedArrays => "returned",
        ConditionKind.StartedType => "started",
        ConditionKind.StructsApart => "whole",
        ConditionKind.OperandsKept => "kept",
        ConditionKind.LongVectors => "long",
        ConditionKind.PlainCulture => "plain",
        ConditionKind.InterfacesByClass => "cast",
        ConditionKind.AddressesEnd => "ended",
        _ => "fit",
    };

    public LeanTerm InLean => Kind switch
    {
        ConditionKind.DifferentPlaces => LeanSyntax.DifferentPlaces(First!, Second!),
        ConditionKind.SteadyProperties => LeanSyntax.SteadyProperties(First!),
        ConditionKind.ExactClass => LeanSyntax.ExactClass(First!),
        ConditionKind.UsualKeys => LeanSyntax.UsualKeys,
        ConditionKind.OneThread => LeanSyntax.OneThread,
        ConditionKind.ReturnedArrays => LeanSyntax.ReturnedArraysRest,
        ConditionKind.StartedType => LeanSyntax.StartedType(First!),
        ConditionKind.StructsApart => LeanSyntax.StructsApart,
        ConditionKind.OperandsKept => LeanSyntax.OperandsKept,
        ConditionKind.LongVectors => LeanSyntax.LongVectors,
        ConditionKind.PlainCulture => LeanSyntax.PlainCulture,
        ConditionKind.InterfacesByClass => LeanSyntax.InterfacesByClass,
        ConditionKind.AddressesEnd => LeanSyntax.AddressesEnd,
        _ => LeanSyntax.BigIntegersFit,
    };

    /// <summary>What follows "where".</summary>
    /// <param name="quote">What names of the code stand in.</param>
    public string InWords(string quote = "") => Kind switch
    {
        ConditionKind.DifferentPlaces => $"{quote}{First}{quote} and {quote}{Second}{quote} are different places",
        ConditionKind.SteadyProperties => $"the properties of every {quote}{First}{quote}, and of the objects that they give, give the same whenever they are asked, from the beginning of the call on, throw nothing and change nothing",
        ConditionKind.ExactClass => $"every {quote}{First}{quote} is of exactly this class and not of one derived from it",
        ConditionKind.OneThread => "no other thread writes to what the method reads, or reads what it writes, a thread that the method starts begins when the method has ended, and one that it waits for ends",
        ConditionKind.StartedType => $"the static constructor of {quote}{First}{quote} has ended before the call, and without an exception",
        ConditionKind.ReturnedArrays => "nobody uses an array any more that was given back to an ArrayPool",
        ConditionKind.StructsApart => "no struct that is given, returned or kept in a variable is written to a place that lies partly over the one where it was read before",
        ConditionKind.OperandsKept => ".NET leaves out no operand of Math.Max or Math.Min that does something",
        ConditionKind.LongVectors => "a Vector<T> has 32 bytes, as on a processor with AVX2",
        ConditionKind.PlainCulture => "the culture of the thread is one of .NET and of no class derived from CultureInfo, and what .NET keeps of a culture was asked for before",
        ConditionKind.InterfacesByClass => "the class of an object says which interfaces it has, so none is an IDynamicInterfaceCastable and none belongs to COM",
        ConditionKind.AddressesEnd => "nobody uses the address of a variable that was given by ref after that call, or a pointer to an object after the fixed that held the object",
        ConditionKind.UsualKeys => "every dictionary that is written to or asked for a key was made without a comparer of its own",
        _ => "every BigInteger made from bytes or by a shift has at most 2147483584 bits",
    };
}

/// <summary>Two places that a method can reach from its parameters: the number of the parameter, and those of the fields that lead there.</summary>
internal sealed record PlacesApart(int First, ImmutableArray<int> FirstPath, int Second, ImmutableArray<int> SecondPath)
{
    public bool Equals(PlacesApart? other)
        => other is not null && First == other.First && Second == other.Second && FirstPath.AsSpan().SequenceEqual(other.FirstPath.AsSpan()) && SecondPath.AsSpan().SequenceEqual(other.SecondPath.AsSpan());

    public override int GetHashCode() => HashCode.Combine(First, FirstPath.Length, Second, SecondPath.Length);
}

/// <summary>
/// Follows the instructions of a method with symbols in place of numbers and writes down what it does.
/// </summary>
/// <remarks>
/// <para>
/// Only instructions with an exact meaning here are followed. Everything else ends the translation with a
/// <see cref="NotModeledException"/>: there is no approximation and no assumption that is not
/// listed in <c>proving/docs/compiled-code.md</c>.
/// </para>
/// <para>
/// The compiler writes one method in several ways, with and without optimization. So a value is followed through
/// variables and the stack, a variable that is not read again is forgotten, ways that meet are joined
/// where they differ in values only, and tests that share a target become one condition. What
/// is left depends on what the method computes, and in which order it can fail.
/// </para>
/// </remarks>
internal sealed partial class MethodTranslator
{
    private readonly CilMethod _method;
    private readonly ModelValues _values;
    private readonly ModelValue _opaque;

    /// <summary>A new interpolated text on the stack, and on a way that only throws one for the invariant culture or for another one. It can only go into its variable.</summary>
    private readonly ModelValue _begunText, _begunInvariantText, _begunMessage;

    /// <summary>The culture that is the same everywhere, for texts that a program reads again.</summary>
    private readonly ModelValue _invariantCulture;

    /// <summary>The culture of the thread. Of .NET it is, but which one it is nobody knows.</summary>
    private readonly ModelValue _culture;
    private readonly CodeAssembly _assembly;
    private readonly CodeBlocks _blocks;
    private readonly IReadOnlyList<CodeParameter> _parameters;
    private CilType[] _localTypes;
    private readonly Func<CilMethod, MethodModel> _models;
    private readonly bool _localsAreZero;
    private readonly StepPlace _root = new(null);

    /// <summary>What <c>ldnull</c> gives.</summary>
    private readonly ModelValue _null;

    /// <summary>The comparer of .NET for the type that is compared.</summary>
    private readonly ModelValue _comparer;

    /// <summary>For an instruction that can make an array or an object, or put aside one: the number of the place for it, after those of the parameters.</summary>
    private readonly Dictionary<int, int> _madeAt = [];
    private readonly Dictionary<int, CilType> _madeTypes = [];

    /// <summary>Stand for a field without a value: a reference that is null, or what an old struct had. A result with one of them is refused.</summary>
    private readonly Dictionary<ModelValue, string> _missing = [];

    /// <summary>For a value that may stand for <c>null</c>, or for something in it, the types of what is then not there.</summary>
    private readonly Dictionary<ModelValue, HashSet<ModelType>> _nulls = [];

    private bool _followsFields;
    private bool _givesOwn;
    private readonly HashSet<PlacesApart> _apart = [];

    /// <summary>The variables with an array or object that was in a field before the field was given another one. Others may have it as well.</summary>
    private readonly HashSet<int> _aside = [];

    /// <summary>The variables with an array or object that is in a list or dictionary too. It can be read there, and nothing may change it.</summary>
    private readonly HashSet<int> _givenAway = [];

    /// <summary>The contents of objects of which no constructor has run yet.</summary>
    private readonly HashSet<ModelValue> _untouched = [];

    /// <summary>The type that the prefix before a call names.</summary>
    private CilType? _constrained;

    /// <summary>Whether <c>readonly.</c> stands immediately before an <c>ldelema</c>.</summary>
    private bool _readonlyElement;

    private MethodTranslator(CilMethod method, ModelValues values, Func<CilMethod, MethodModel> models)
    {
        _models = models;
        _parameters = method.Parameters;
        _method = method;
        _values = values;
        _assembly = method.Assembly;
        _opaque = values.Variable(ModelType.Opaque, null);
        _begunText = values.Variable(ModelType.Opaque, null);
        _begunInvariantText = values.Variable(ModelType.Opaque, null);
        _begunMessage = values.Variable(ModelType.Opaque, null);
        _invariantCulture = values.Variable(ModelType.Opaque, null);
        _culture = values.Variable(ModelType.Opaque, null);
        _null = values.Variable(ModelType.Opaque, null);
        _comparer = values.Variable(ModelType.Opaque, null);

        if (method.Signature.ParameterTypes.Any(static p => p.IsPlace && CodeTypes.ElementOfSpan(p.Element!) is not null)) throw Refuse("a reference to a span");
        if (method.Signature.ParameterTypes.Any(static p => p.IsPlace && CodeTypes.ElementOfMemory(p.Element!) is not null)) throw Refuse("a reference to a Memory");
        if (method.IsOpen) throw Refuse("a generic method or type without its type arguments");
        MetadataReader metadata = _assembly.Metadata;
        TypeDefinition type = metadata.GetTypeDefinition(method.DeclaringType);
        if ((method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged)) != 0
            || method.Address == 0)
            throw Refuse("a method without code of its own");
        if ((method.Implementation & MethodImplAttributes.Synchronized) != 0) throw Refuse("a method that takes a lock");
        if (IsSignedLogarithm(method)) throw Refuse(SignedLogarithm);
        // For these the runtime has its own code on some processors. In the integer functions of Math and in rotations and counts of bits that code does the same.
        if (method.IsIntrinsic && !IsIntegerMath(method) && !IsRotationOrCount(method)) throw Refuse("a method that the runtime replaces");
        if (method.Initializer is null && MayRunStaticConstructor(method))
        {
            RequireNoEffect(method.DeclaringType);
            _assembly.Library.LoadedTypes.RequireStart(method);
        }

        MethodBodyBlock body = _assembly.BodyAt(method.Address);
        _localTypes = method.LocalsOf(body);
        _localsAreZero = body.LocalVariablesInitialized;
        List<CilInstruction> code = CilCode.Read(body.GetILReader(), method.Display);
        _assembly.Library.LoadedTypes.Require(method, body, code, _localTypes);
        if (method.Initializer is { } part)
        {
            code = [.. code.Where(i => i.Offset >= part.From && i.Offset <= part.To)];
            code[^1] = code[^1] with { Operation = ILOpCode.Ret, Operand = 0 };
        }
        // For .NET that is a damaged method, also when no way leads to the instruction.
        int arguments = method.Signature.ParameterTypes.Length + (method.IsStatic ? 0 : 1);
        if (code.FindIndex(i => CilStack.LocalOf(i) >= _localTypes.Length || CilStack.ArgumentOf(i) >= arguments) is >= 0 and var none) throw Refuse("a variable that does not exist", code[none]);
        List<CilInstruction> asWritten = [.. code];
        ForgetKeptDelegates(body, code);
        ReadRegions(body, code);
        if (OperandTypes.FindOther(method, _localTypes, body, asWritten) is var (other, construct)) throw Refuse(construct, other);
        Dictionary<int, bool>? directOnly = null;
        for (int i = 0; i < _localTypes.Length; i++)
        {
            bool isPart = CodeTypes.ElementShown(_localTypes[i]) is not null;
            if (isPart || (IsInterpolatedStringHandler(_localTypes[i]) && !_localTypes.Any(static t => t.IsPlace))) (directOnly ??= []).Add(_parameters.Count + i, isPart);
        }
        int[] references = [.. Enumerable.Range(0, _localTypes.Length).Where(i => _localTypes[i] is { IsPlace: true, Element: { } there } && CodeTypes.ElementShown(there) is not null).Select(i => _parameters.Count + i)];
        _blocks = ReadBlocks();
        if (_blocks.JumpIntoLoop is not null)
        {
            if (!new LoopEntries(code, _copiedFrom, HandlersOf).MakeSingle()) throw RefuseJump();
            _blocks = ReadBlocks();
            if (_blocks.JumpIntoLoop is not null) throw RefuseJump();
        }
        // Both look at the code as it is now, with the parts of loops that are there twice.
        FindArraysOfParts(code);
        ComputeMustThrow();

        NotModeledException RefuseJump() => new("a jump into the middle of a loop", method.Display, OriginOf(_blocks.JumpIntoLoop!.Value));

        CodeBlocks ReadBlocks()
        {
            _madeAt.Clear();
            foreach (CilInstruction instruction in code)
                if (instruction.Operation is ILOpCode.Newarr or ILOpCode.Newobj or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Stfld or ILOpCode.Ldflda or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Initobj) _madeAt.Add(instruction.Offset, _parameters.Count + _madeAt.Count);
            return new CodeBlocks(code, _parameters.Count, _localTypes.Length, _parameters.Count + _madeAt.Count, method.Display, _handled.Count == 0 ? null : HandlersOf, directOnly, references);
        }
    }

    private static bool IsIntegerMath(CilMethod method)
        => method.TypeName == "System.Math" && method.Assembly.Name == "System.Private.CoreLib"
            && method.Signature.ParameterTypes.All(static p => p.Primitive is >= PrimitiveTypeCode.SByte and <= PrimitiveTypeCode.UInt64);

    /// <param name="method">The method.</param>
    /// <param name="models">Gives the model of a method that is called.</param>
    /// <param name="roundsMeet">Whether ways out of different loops meet also where the model has few copies without that.</param>
    public static MethodModel Translate(CilMethod method, Func<CilMethod, MethodModel> models, bool roundsMeet = false)
    {
        if ((SpanSearchModel(method) ?? ChangedTextModel(method) ?? TextModel(method)) is { } known) return known;
        MethodTranslator translator;
        MethodModel? model = null;
        bool asksForNull = false, partsArePlaces = false;
        NotModeledException? partInSomething = null;
        do
        {
            translator = new MethodTranslator(method, new ModelValues(), models) { _roundsMeet = roundsMeet, _asksForNull = asksForNull, _partsArePlaces = partsArePlaces };
            try
            {
                model = translator.Run();
            }
            catch (ManyCopies) when (!roundsMeet)
            {
                roundsMeet = true;
            }
            catch (NotModeledException problem) when (!partsArePlaces && translator._hasParts && problem.Construct != PartGivenBack)
            {
                // A part of an array was a copy, so nothing could be written there, and no loop could go on with another part. What is given back is refused in both ways.
                if (problem.Construct == PartInSomething) partInSomething = problem;
                partsArePlaces = true;
            }
            catch (NotModeledException) when (!asksForNull && translator._nullOrOther.Count > 0)
            {
                // The method may have asked whether it has null or an object of another type. A model that tells them apart is made in the same way, and refuses what it cannot say.
                asksForNull = true;
            }
            catch (NotModeledException) when (partInSomething is not null)
            {
                throw partInSomething;
            }
        }
        while (model is null);
        model = model with { Followed = translator._followed };
        if (translator._tookAsTwo) translator.RequireTrueOfOneObject(model);
        return model;
    }

    private MethodModel Run()
    {
        int count = _parameters.Count;
        var inputs = new ModelValue?[count];
        _given = inputs;
        var arguments = new ModelValue?[count];
        var places = new ModelValue?[count + _madeAt.Count];
        for (int i = 0; i < count; i++)
        {
            CodeParameter parameter = _parameters[i];
            if (!parameter.IsPlace)
            {
                // Nothing depends on an object of an unknown type or an uninspected exception argument. The model has no place for it, and none for a text that is not read.
                arguments[i] = parameter.Type.Is(PrimitiveTypeCode.Object) || IsExceptionType(parameter.Type) ? _opaque : inputs[i] = _values.Variable(TypeOfParameter(parameter), parameter.Name);
                if (inputs[i] is { } input) _parameterOf.Add(input, i);
                continue;
            }
            arguments[i] = _values.Address(new ModelPlace(count + _localTypes.Length + i, []));
            ModelType type = TypeOfPlace(parameter);
            if (!parameter.IsOnlyWritten)
            {
                ModelValue input = _values.Variable(type, parameter.Name);
                places[i] = inputs[i] = input;
                _parameterOf.Add(input, i);
            }
            else if (!parameter.IsThis)
            {
                places[i] = NotWritten(type, count + _localTypes.Length + i);
                continue;
            }
            // A new object has zeros in its fields. A struct may be made where another one was: what it is made of must not depend on that.
            else if (CodeTypes.IsStruct(_assembly, _method.DeclaringType)) places[i] = NotWritten(type, "a constructor that does not write every field");
            else _untouched.Add(places[i] = Nothing(type));
        }
        for (int i = 0; i < count; i++)
        {
            if (_parameters[i].KnownType is { } knownType)
            {
                arguments[i] = TypeValue(knownType);
                continue;
            }
            if (_parameters[i].Function is not { } function) continue;
            ModelValue? on = function.Same is { } same ? _values.Address(new ModelPlace(count + _localTypes.Length + same, [])) : function.Method.IsStatic || function.Method.HasNoObject ? null : arguments[i];
            arguments[i] = _values.Function(ModelType.Function, function.Method, on);
        }

        // A local that cannot be read before it is written needs no value here, and no type that a model has.
        var locals = new ModelValue?[_localTypes.Length];
        for (int i = 0; i < locals.Length; i++)
            if (_localsAreZero && _blocks.IsLive(0, count + i) && !_localTypes[i].Is(PrimitiveTypeCode.Object) && !_localTypes[i].IsPlace)
                locals[i] = _localTypes[i].IsReference ? _null : CodeTypes.IsEnumerator(_localTypes[i]) || IsInterpolatedStringHandler(_localTypes[i]) ? null : Nothing(TypeOf(_localTypes[i], null));
            else if (!_localsAreZero && _blocks.IsLive(0, count + i) && !_localTypes[i].IsPlace && !CodeTypes.IsEnumerator(_localTypes[i]) && !IsInterpolatedStringHandler(_localTypes[i]))
                locals[i] = NotWritten(TypeOfLocal(_localTypes[i]), count + i);

        // The state changes as the code is followed. What was there before is asked for at the end.
        Enter(0, new CodeState(arguments, locals, [.. places], []), _root);
        while (NextJumps() is var (target, jumps))
        {
            bool hasChanged = false;
            foreach (StepPlace root in jumps.Select(static j => j.Root).Distinct()) hasChanged |= CollapseChoices(root, target);
            if (hasChanged) continue;
            FollowJumps(target, jumps);
        }

        RequireUnchangedParts();
        RequireNewObjects();
        RequireWrittenBefore();
        ThereWhen? resultThere = ResultThere();
        ThereWhen asked = RequireAnswers();
        int[] written = PackResults(places);
        ThereWhen? resultWhole = ResultWhole();
        foreach (StepPlace root in Roots()) MergeEnds(root);
        RequireNoLoopAroundItself();
        // Before what nobody uses is dropped: .NET does that, too, but not with what an operand does.
        OperandsLeftOut? leftOut = RequireAllOperands(inputs);
        RequireOrderWhereItEnds();
        HashSet<ModelValue> used = OrderParameters(_root);
        foreach ((ModelValue missing, string construct) in _missing)
            if (used.Contains(missing)) throw Refuse(construct);
        DropUnreadTexts(inputs, used);

        CilType returns = _method.Signature.ReturnType;
        List<ModelType> results = returns.Is(PrimitiveTypeCode.Void) ? []
            : [IsExceptionType(returns) ? ModelType.NewException("") : _givesNull ? ModelType.OptionalOf(TypeOf(returns, null)) : TypeOf(returns, null)];
        results.AddRange(written.Select(i => TypeOfPlace(_parameters[i])));
        RequireNoPartLeaves(written);
        bool needsBigIntegerLimit = NeedsBigIntegerLimit(inputs);
        RequireUsualKeysCanBeSaid(inputs);
        return new MethodModel(_method, [.. inputs.OfType<ModelValue>()], ModelType.TupleOf(results), _root, inputs, written, _followsFields, _givesOwn, [.. _apart], SteadyInterfaces(inputs),
            _exceptionTypes.Count == 0 ? null : new Dictionary<string, (CodeAssembly, TypeDefinitionHandle)>(_exceptionTypes))
        {
            IsTrueOfOne = written.Length == 0 && IsTrueOfOne(),
            WrittenPlaces = _writtenPlaces,
            Keeps = _kept,
            Asked = asked,
            ResultThere = resultThere,
            ResultWhole = resultWhole,
            NeedsBigIntegerLimit = needsBigIntegerLimit,
            AsksKeysOf = _asksKeysOf,
            AsksKeysOfOthers = _asksKeysOfOthers,
            GivesUsualKeys = _givesUsualKeys == true,
            GivesBack = GivesBack(),
            UsesThrowOnlyMessages = _usedThrowOnlyMessages,
            ExactClasses = ExactClasses(inputs),
            IsOfItsOwnClass = _method.IsConstructor && _parameters[0].IsThis && TypeOfPlace(_parameters[0]).Record is { } own && _exact.Contains(own),
            Mixed = _mixed,
            LeftOut = leftOut,
            HasPower = _hasPower,
            MakesOfBits = _makesOfBits,
        };
    }

    // ---- places ---------------------------------------------------------------------------

    private ModelValue Missing(ModelType type, string construct)
    {
        ModelValue missing = _values.Variable(type, null);
        _missing.Add(missing, construct);
        return missing;
    }

    /// <summary>What stands for the array or object in a field that is null.</summary>
    private ModelValue NullOf(ModelType type, string field)
    {
        ModelValue missing = Missing(type, $"the field {field} that is null");
        _nulls.Add(missing, [type]);
        // What is missing has no fields.
        WholeBecause(missing, Reason.Always);
        return missing;
    }

    /// <summary>The types of the arrays and objects that may be missing in a value.</summary>
    private HashSet<ModelType> NullsIn(params ReadOnlySpan<ModelValue> values)
    {
        var types = new HashSet<ModelType>();
        if (_nulls.Count == 0) return types;
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>();
        foreach (ModelValue value in values) open.Push(value);
        while (open.TryPop(out ModelValue? next))
        {
            if (!seen.Add(next)) continue;
            if (_nulls.TryGetValue(next, out HashSet<ModelType>? found)) types.UnionWith(found);
            foreach (ModelValue argument in next.Arguments) open.Push(argument);
        }
        return types;
    }

    /// <summary>
    /// Has to be asked before values are taken apart and put together again: an object without fields has nothing by which it could be told from null afterwards.
    /// </summary>
    private void RequireNullsWithFields(params ReadOnlySpan<ModelValue> values)
    {
        if (NullsIn(values).Any(static t => t.HasParts && t.Parts.Count == 0)) throw Refuse("a field for an object without fields that is null");
    }

    /// <summary>One of two values. A null in one of them is still found in the result.</summary>
    private ModelValue Choice(ModelValue condition, ModelValue a, ModelValue b)
    {
        if (a != b) RequireNullsWithFields(a, b);
        if (a == b || condition == _values.True) return a;
        if (condition == _values.False) return b;
        ModelValue one = _values.Explained(() => _values.Select(condition, a, b));
        NoteChoice(one, a, b);
        return one;
    }

    /// <summary>A new variable for something that is one of several values. It may stand for null when one of them does.</summary>
    private ModelValue VariableFor(ModelType type, string? name, params ReadOnlySpan<ModelValue> sources)
    {
        ModelValue variable = _values.Variable(type, name);
        HashSet<ModelType> nulls = NullsIn(sources);
        if (nulls.Count > 0) _nulls.Add(variable, nulls);
        StandsFor(variable, sources);
        return variable;
    }

    /// <summary>What a new object has in its fields: zeros, and no arrays and objects.</summary>
    private ModelValue Nothing(ModelType type)
        => type.HasParts ? OneOf(type, [.. type.Parts.Select(p =>
            p.Code is not null && CodeTypes.ElementOfMemory(p.Code) is not null ? _values.EmptyArray(p.Type.Element!)
            : p.Type.CanBeNull ? NullOf(p.Type, p.Name) : Nothing(p.Type))])
            : _values.Zero(type);

    /// <summary>The type of the value in a place that a parameter refers to.</summary>
    private ModelType TypeOfPlace(CodeParameter parameter)
    {
        if (!parameter.IsThis) return TypeOfParameter(parameter);
        try
        {
            return CodeTypes.OfThis(_method);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct);
        }
    }

    /// <summary>
    /// Which places the method may write, and with them the results: each way that returns gives the contents of all these places too.
    /// </summary>
    private int[] PackResults(ModelValue?[] before)
    {
        Dictionary<ModelValue, ModelValue> same = FindUnchanged();
        (StepPlace Place, ReturnStep Step)[] ends = [.. Roots().SelectMany(PlacesUnder).Where(static p => p.Step is ReturnStep).Select(static p => (p, (ReturnStep)p.Step))];
        RequirePlacesApart();
        bool[] hasWrite = [.. Enumerable.Range(0, _parameters.Count).Select(i => _writtenPlaces.Any(w => w.Parameter == i))];
        int[] written = [.. Enumerable.Range(0, _parameters.Count).Where(i => _parameters[i].IsPlace
            // In an object without fields there is nothing to write.
            && (_parameters[i].IsOnlyWritten || (before[i] is not { Type: { HasParts: true, Parts.Count: 0 } } && ends.Any(e => e.Step.Left![i] is not { } left || (Resolve(left, same) is var now && now != before[i] && (hasWrite[i] || !IsSame(now, before[i]!)))))))];
        // What has another value in the end was written to. If no write was noted, nobody was asked about a second reference to it.
        if (written.Any(i => !_parameters[i].IsOnlyWritten && !hasWrite[i])) throw Refuse("a change that no instruction makes");
        _kept = Kept(ends, before, same);
        foreach ((StepPlace place, ReturnStep step) in ends)
        {
            IEnumerable<ModelValue> left = written.Select(i => step.Left![i] ?? throw Refuse("a result that is not written"));
            ModelValue? result = step.Result is { Type.IsOptional: false } there && _givesNull ? _values.Some(there) : step.Result;
            place.Step = new ReturnStep(_values.Tuple([.. result is null ? left : left.Prepend(result)]));
        }

        // What every round hands on as it got it is only known to the rounds.
        foreach (LoopStep loop in Roots().Select(static r => r.Loop).OfType<LoopStep>())
        {
            bool[] stays = [.. loop.State.Select(v => same.ContainsKey(v.Variable))];
            foreach (StepPlace place in Roots().SelectMany(PlacesUnder))
                if (place.Step is NextStep next && next.Loop == loop) RemoveWhere(next.Arguments);
            loop.Kept.AddRange(loop.State.Where((_, i) => stays[i]));
            RemoveWhere(loop.State);

            void RemoveWhere<T>(List<T> items)
            {
                for (int i = items.Count - 1; i >= 0; i--)
                    if (stays[i]) items.RemoveAt(i);
            }
        }
        return written;
    }

    /// <summary>Whether two values are the same in all their parts. Objects of a class without fields have one value, so a round has nothing for them.</summary>
    private bool IsSame(ModelValue one, ModelValue other)
        => one == other || (one.Type == other.Type && one.Type.HasParts && Enumerable.Range(0, one.Type.Parts.Count).All(i => IsSame(_values.Part(one, i), _values.Part(other, i))));

    /// <summary>The variables of rounds and of joined ways that have one and the same value on every way, with this value.</summary>
    private Dictionary<ModelValue, ModelValue> FindUnchanged()
    {
        Dictionary<ModelValue, List<ModelValue>> sources = SourcesOf([.. EveryPlace(_root)]);
        var same = new Dictionary<ModelValue, ModelValue>();
        for (bool changed = true; changed;)
        {
            changed = false;
            foreach ((ModelValue variable, List<ModelValue> from) in sources)
            {
                if (same.ContainsKey(variable)) continue;
                ModelValue[] others = [.. from.Select(v => Resolve(v, same)).Where(v => v != variable).Distinct()];
                if (others.Length != 1) continue;
                same.Add(variable, others[0]);
                changed = true;
            }
        }
        return same;
    }

    private ModelValue Resolve(ModelValue value, Dictionary<ModelValue, ModelValue> same)
    {
        while (same.TryGetValue(value, out ModelValue? known)) value = known;
        return value.Operation switch
        {
            ModelOperation.Part => _values.Part(Resolve(value.Arguments[0], same), (int)value.Literal),
            // This is only compared.
            ModelOperation.Whole => _values.Explained(() => _values.Whole(value.Type, [.. value.Arguments.Select(p => Resolve(p, same))])),
            ModelOperation.Some => _values.Some(Resolve(value.Arguments[0], same)),
            ModelOperation.Content => _values.Content(Resolve(value.Arguments[0], same)),
            _ => value,
        };
    }

    /// <summary>Something that a method can reach through a reference: what a parameter refers to, or a field of it.</summary>
    /// <param name="Parameter">The number of the parameter.</param>
    /// <param name="Path">The numbers of the fields, from what is there on when the parameter may be null.</param>
    /// <param name="Type">The type of what is there.</param>
    /// <param name="Code">Its type in the code.</param>
    /// <param name="IsWithin">Whether it may be a part of something else, as with <c>ref</c>.</param>
    /// <param name="IsElement">Whether it is any object in an array, or in one of its elements. No method writes there.</param>
    /// <param name="Field">The field it is in, if it is not what the parameter itself refers to or an element.</param>
    /// <param name="Owner">The object with that field, when it is an object and not a struct.</param>
    /// <param name="IsInABox">Whether it is the struct in an <c>object</c>. Nothing is around it there.</param>
    private sealed record Reached(int Parameter, ImmutableArray<int> Path, ModelType Type, CilType Code, bool IsWithin, bool IsElement = false, ModelField? Field = null, Reached? Owner = null, bool IsInABox = false);

    /// <summary>
    /// Whether a parameter is an <c>object</c> that may have a struct or a number in it. That one has a place, too, and there are references to it without <c>unsafe</c>: a method of the struct that is called by way of an interface
    /// has one as its <c>this</c>.
    /// </summary>
    private static bool IsBox(CodeParameter parameter) => parameter.IsTested && !parameter.Type.IsReference;

    /// <summary>
    /// Everything that is reached through a reference has its own value in the model. That is right as long as no two of these are the same thing, or none of them is written.
    /// Which two that would be is part of the model, for those who call the method.
    /// </summary>
    private void RequirePlacesApart()
    {
        // A model has the content of an object that can change, and not which one is in the caller's variable. Two variables that are different places can have the same.
        if (_method.Signature.ParameterTypes.Any(p => p.IsPlace && TypeOf(p.Element!, null).LeadsToReference)) throw Refuse("a reference to a reference");
        var all = new List<Reached>();
        for (int i = 0; i < _parameters.Count; i++)
        {
            CodeParameter parameter = _parameters[i];
            if (!parameter.IsPlace && !IsBox(parameter) && (!(parameter.Type.Kind is CilTypeKind.Named or CilTypeKind.Generic) || IsExceptionType(parameter.Type))) continue;
            ModelType type = TypeOfPlace(parameter);
            // Nobody has a reference to an object that is being made. Its fields begin with null, and each is only given what nobody else has.
            if (parameter is { IsThis: true, IsOnlyWritten: true } && type.CanBeNull) continue;
            // Null is no place, so what is said here is about what is there.
            type = ContentOf(type);
            // Behind ref, in and out is a variable, a field or an element, whatever it has. No model has one for an object that can change.
            Reached? there = parameter.IsPlace ? new Reached(i, [], type, parameter.Type, !type.IsReference && !(parameter.IsThis && type.CanBeNull)) : null;
            if (there is not null) all.Add(there);
            if (IsBox(parameter)) all.Add(new Reached(i, [], type, parameter.Type, IsWithin: true, IsInABox: true));
            Nested(new Reached(i, [], type, parameter.Type, false, Owner: there));
        }

        _writtenPlaces = FindWrittenPlaces();
        bool[] changed = [.. all.Select(r => !r.IsElement && _parameters[r.Parameter].IsPlace && (_parameters[r.Parameter].IsOnlyWritten || _writtenPlaces.Any(w => w.Is(r.Parameter, r.Path))))];
        for (int i = 0; i < all.Count; i++)
        {
            for (int j = i + 1; j < all.Count; j++)
            {
                (Reached a, Reached b) = (all[i], all[j]);
                // An object can also be in a field of its own, when the field is for a class that its own is derived from.
                if (!(changed[i] || changed[j]) || AreTwoAlways(a, b)) continue;
                if (MayMeet(a, b))
                {
                    // Which object of an array it is, nobody can say.
                    if (a.IsElement || b.IsElement) throw Refuse(OnePlace);
                    _apart.Add(new PlacesApart(a.Parameter, a.Path, b.Parameter, b.Path));
                }
            }
        }

        // A method that is called asks for two things apart, and knows less about them: a caller with a byte[] and a char[] has two.
        _apart.RemoveWhere(p => Find(p.First, p.FirstPath) is { } one && Find(p.Second, p.SecondPath) is { } other && (AreTwoAlways(one, other) || !MayMeet(one, other)));

        // There is no index in these paths, so no element of an array is meant.
        Reached? Find(int parameter, ImmutableArray<int> path) => all.Find(r => !r.IsElement && r.Parameter == parameter && r.Path.AsSpan().SequenceEqual(path.AsSpan()));

        // What is in one that was found, or is found with it. Its owner is the object that the next fields belong to.
        void Nested(Reached around)
        {
            (int parameter, ImmutableArray<int> path, ModelType type, CilType code) = (around.Parameter, around.Path, around.Type, around.Code);
            if (type.IsOptional)
            {
                // Whether it is null is no step in the code: it is in the same field.
                var content = new Reached(parameter, path.Add(0), type.Element!, code, false, around.IsElement, around.Field, around.Owner);
                if (content.Type.IsReference) all.Add(content);
                Nested(content.Type.IsReference ? content with { Owner = content } : content);
                return;
            }
            if (CodeTypes.PairOfDictionary(code) is var (_, kept))
            {
                Element(type.Element!.Parts[1].Type, kept);
                return;
            }
            if (type.Element is { } element) Element(element, CodeTypes.ElementIn(code));
            for (int i = 0; i < type.Parts.Count; i++)
            {
                ModelField field = type.Parts[i];
                var content = new Reached(parameter, path.Add(i), field.Type, field.Code!, false, around.IsElement, field, around.Owner);
                if (field.Type.IsReference) all.Add(content);
                Nested(field.Type.IsReference ? content with { Owner = content } : content);
            }

            void Element(ModelType inside, CilType one)
            {
                var content = new Reached(parameter, path, inside, one, false, true);
                if (inside.IsReference) all.Add(content);
                Nested(inside.IsReference ? content with { Owner = content } : content);
            }
        }
    }

    /// <summary>What something that a method reaches can be over, as far as its type in the code says it. Whoever asks whether two things can be in one place asks this, and nothing else about what kind of thing each is.</summary>
    internal enum Ground
    {
        /// <summary>Nobody has said what it can be over. So it can be over everything.</summary>
        Unknown,

        /// <summary>
        /// A value, or several one behind the other, that can be anywhere: in a variable, a field, an element, an <c>object</c>, or a type in which two fields lie over each other. So it is with <c>ref</c>, <c>in</c> and <c>out</c>, and with a
        /// span. And so it is with a memory: a <c>MemoryManager&lt;T&gt;</c> gives one over whatever a span can be over.
        /// </summary>
        Anywhere,

        /// <summary>The number or struct in an <c>object</c>. Nothing is around it there, and it is in no array and in no object of another class.</summary>
        InABox,

        /// <summary>An array, a list, a dictionary or an object, with the elements and fields of its type and nothing else.</summary>
        Itself,
    }

    /// <summary>What something can be over, and the type of the value there. For a span and a memory that is the type of an element.</summary>
    internal static (Ground Ground, ModelType Type, CilType Code) GroundOf(bool isWithin, bool isInABox, ModelType type, CilType code)
    {
        if (isInABox) return (Ground.InABox, type, code);
        if (isWithin) return (Ground.Anywhere, type, code);
        if (CodeTypes.ElementShown(code) is { } element && type.Element is { } shown) return (Ground.Anywhere, shown, element);
        bool isKnown = code.Kind == CilTypeKind.Array || code.Dimensions > 0 || CodeTypes.ElementOfList(code) is not null || CodeTypes.PairOfDictionary(code) is not null || type.Record is { IsObject: true };
        return (isKnown ? Ground.Itself : Ground.Unknown, type, code);
    }

    /// <summary>Whether two places can be one, or one of them be in the other.</summary>
    private bool MayMeet(Reached a, Reached b) => MayMeet(_method.Assembly.Library.LoadedTypes, GroundOf(a.IsWithin, a.IsInABox, a.Type, a.Code), GroundOf(b.IsWithin, b.IsInABox, b.Type, b.Code));

    internal static bool MayMeet(LoadedTypes types, (Ground Ground, ModelType Type, CilType Code) a, (Ground Ground, ModelType Type, CilType Code) b)
    {
        return (a.Ground, b.Ground) switch
        {
            (Ground.Unknown, _) or (_, Ground.Unknown) => true,
            (Ground.Itself, Ground.Itself) => CodeTypes.MayBeOne(a.Type, b.Type) && !CodeTypes.AreApart(a.Code, b.Code),
            (Ground.Itself, Ground.InABox) or (Ground.InABox, Ground.Itself) => false,
            (Ground.Itself, _) => CodeTypes.MayLeadInto(types, (a.Type, a.Code), (b.Type, b.Code)),
            (_, Ground.Itself) => CodeTypes.MayLeadInto(types, (b.Type, b.Code), (a.Type, a.Code)),
            _ => types.MayShareBytes(a.Code, b.Code),
        };
    }

    /// <summary>
    /// Whether two references are never to the same thing, because one is in a field that has something of its own. Nobody else has that but the methods that were handed it. The same field of two objects is asked for the
    /// objects: when one of these is in such a field as well, it is no copy of the other, and what they have is two.
    /// </summary>
    private bool AreTwoAlways(Reached a, Reached b)
    {
        return !a.IsWithin && !b.IsWithin && (IsNotIn(a, b) || IsNotIn(b, a));

        bool IsNotIn(Reached one, Reached other)
        {
            if (one.Field is not { Getter: null, Home: { } home } field || !home.OwnFields.IsOwn(field.Handle)) return false;
            if (other.Field is { } second && second.Home == home && second.Handle == field.Handle) return one.Owner is { } first && other.Owner is { } last && AreTwoAlways(first, last);
            // Only a parameter is neither in a field nor in an array.
            return other.Field is not null || other.IsElement || _method.Assembly != home || !home.OwnFields.MayBeHanded(field.Handle, _method.Handle, other.Parameter);
        }
    }

    /// <summary>Why a method has no model that is right for all calls when it has one for those with different places.</summary>
    public const string OnePlace = "two references that may be to one place";

    /// <summary>Why a method has no model that is right for all calls.</summary>
    public static string WhyNotForAll(MethodModel model)
        => model.Apart.Count > 0 ? OnePlace
            : model.SteadyInterfaces.Count > 0 ? "properties of an interface that may not give the same each time"
            : model.ExactClasses.Count > 0 ? AnotherMethod
            : model.NeedsUsualKeys ? OwnComparer
            : model.StartedTypes.Count > 0 ? $"the static constructor of {model.StartedTypes.First()}, which may not end"
            : model.IsForOneThread ? "code for more than one thread"
            : model.RentsArrays ? "an array of a pool, which somebody else may still use"
            : model.PassesStructs ? "a struct that may be copied partly over itself"
            : model.KeepsOperands ? "Math.Min or Math.Max with NaN and an operand that has an effect"
            : model.HasLongVectors ? "a vector that is as long as the processor has it"
            : model.AsksCulture ? "a culture, which can be of a class of the program"
            : model.AsksForInterfaces ? MemoryTranslator.SaysItself
            : BigIntegerMayExceedLimit;

    /// <summary>Looks at a call of a method whose model is right for different places only. What this method cannot know itself, its own callers have to see.</summary>
    private void RequireApart(CilMethod? callee, PlacesApart asked, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        // Nobody has a struct that is being made, and null is no place.
        if (given[asked.First] is not { } one || given[asked.Second] is not { } other || IsNoObjectOfType(one) || IsNoObjectOfType(other)) return;
        // No reference leads to a struct that was put into an object here. When the object was given to this method, what the other one leads to was given, too, or nobody has both: `RequirePlacesApart` asks for each place that is
        // written, also by a call, and each such object.
        if (callee is not null && (IsBox(callee.Parameters[asked.First]) || IsBox(callee.Parameters[asked.Second]))) return;
        ModelPlace a = Below(one, PathOf(asked.First, asked.FirstPath)), b = Below(other, PathOf(asked.Second, asked.SecondPath));
        if (AreApartInOne(a, b)) return;
        // Any two other parts of one array can have an element in common.
        (a, b) = (a.Shown, b.Shown);
        if (IsOutOfAContainer(a, state) is var isOutA && IsOutOfAContainer(b, state) is var isOutB && (isOutA || isOutB))
        {
            RequireApartInContainers(a, isOutA, b, isOutB, state, instruction);
            return;
        }
        if (a.Variable == b.Variable)
        {
            // Two fields of an object that was made here never have the same thing: a field is only given what nobody else has.
            int same = 0;
            while (same < a.Path.Length && same < b.Path.Length && a.Path[same] == b.Path[same]) same++;
            bool isWithin = same == a.Path.Length || same == b.Path.Length;
            // An object and one in a field of it are two when they were made here. When they were given, they can be one, and the callers have to say that they are not.
            if (isWithin && (a.Path.Length == b.Path.Length || !IsObjectAt(a, state) || !IsObjectAt(b, state))) throw Refuse(OnePlace, instruction);
            if (!isWithin && (a.Path[same].Index is not null || b.Path[same].Index is not null)) throw Refuse(OnePlace, instruction);
            // Two fields are two places. Only what they refer to can be one thing.
            if (!isWithin && HasItsOwnPlace(a, same) && HasItsOwnPlace(b, same)) return;
        }
        if (_aside.Contains(a.Variable) || _aside.Contains(b.Variable)) throw Refuse(OnePlace, instruction);
        // What a variable has, and what was made here, nobody can have brought along.
        if (ParameterOf(a) is not { } first || ParameterOf(b) is not { } second) return;
        if (a.Path.Concat(b.Path).Any(static s => s.Index is not null)) throw Refuse(OnePlace, instruction);
        _apart.Add(new PlacesApart(first, FieldsOf(first, a), second, FieldsOf(second, b)));

        // The path to what is there begins behind the question whether it is null.
        ImmutableArray<int> FieldsOf(int parameter, ModelPlace place) => [.. place.Path.Skip(PathToContent(parameter).Length).Select(static s => s.Field)];

        ImmutableArray<int> PathOf(int parameter, ImmutableArray<int> path)
            => given[parameter]!.Place is { } place && state.Variable(place.Variable) is { } whole && _values.At(whole, place.Path.AsSpan()).Type.IsOptional ? path.Insert(0, 0) : path;

        ModelPlace Below(ModelValue whole, ImmutableArray<int> path)
        {
            ModelPlace place = PlaceOf(whole, instruction);
            foreach (int field in path)
            {
                // Only damaged code hands over an object that does not have the fields of the parameter's type.
                if (TypeIn(place, state) is { IsOptional: false } type && field >= type.Parts.Count) throw Refuse("a value of another type than its place", instruction);
                place = place.Below(field);
            }
            return place;
        }

        // Whether a value stands in the fields themselves, from one of them on, and has no reference in it.
        bool HasItsOwnPlace(ModelPlace place, int from)
        {
            for (int i = from + 1; i <= place.Path.Length; i++)
                if (TypeAt(_values.Address(place with { Path = place.Path[..i] }), instruction).IsReference) return false;
            return !TypeOf(TypeAt(_values.Address(place), instruction), instruction).HasReferences;
        }

        // A struct that is handed over is a copy, but an array in it is not.
        int? ParameterOf(ModelPlace place) => place.Variable < _parameters.Count ? place.Path.IsEmpty ? null : place.Variable
            : place.Variable - _parameters.Count - _localTypes.Length is >= 0 and int number && number < _parameters.Count ? number : null;
    }

    // ---- arrays and objects ---------------------------------------------------------------

    /// <summary>The number of the place for what an instruction makes.</summary>
    private int PlaceMadeAt(CilInstruction instruction) => _parameters.Count + _localTypes.Length + _madeAt[instruction.Offset];

    /// <summary>The number of the first place of an array or object that is made here.</summary>
    private int FirstMade => 2 * _parameters.Count + _localTypes.Length;

    /// <summary>The variable for what an instruction makes. No variable may have a reference to what it made in an earlier round.</summary>
    private int MadeAt(CilInstruction instruction, CodeState state)
    {
        int variable = PlaceMadeAt(instruction);
        if (HoldersOf(new ModelPlace(variable, []), state)) throw Refuse("an array or object of an earlier round", instruction);
        return variable;
    }

    /// <param name="content">What is in it.</param>
    /// <param name="type">Its type in the code.</param>
    /// <param name="instruction">What makes it.</param>
    /// <param name="state">What the variables and the stack hold. The stack gets the reference.</param>
    private void Make(ModelValue content, CilType type, CilInstruction instruction, CodeState state)
    {
        int variable = MadeAt(instruction, state);
        _madeTypes[variable] = type;
        state.Variable(variable) = content;
        Push(state, _values.Address(new ModelPlace(variable, [])));
    }

    /// <summary>The places that a variable or the stack has a reference to.</summary>
    private static IEnumerable<ModelPlace> HeldPlaces(CodeState state)
        => state.Arguments.Concat(state.Locals).Concat(state.Stack).OfType<ModelValue>()
            .SelectMany(static v => (IsFunction(v) ? ObjectOf(v) : v)?.Place is { } at ? (v.Pipeline?.Places ?? []).Prepend(at) : v.Pipeline?.Places ?? [])
            .Concat(EnumeratorsOf(state).Select(ListOf));

    /// <summary>Whether a variable or the stack has a reference to a place or somewhere in it.</summary>
    private static bool HoldersOf(ModelPlace place, CodeState state) => HeldPlaces(state).Any(at => at.IsIn(place));

    /// <summary>A called method may have put another array or object into a field of what it writes to. Which one a variable has then is not known.</summary>
    /// <param name="callee">The method.</param>
    /// <param name="written">What it writes to.</param>
    /// <param name="type">As what the method knows it. With null that is not known, and everything in it counts.</param>
    /// <param name="state">What the variables have before the call.</param>
    /// <param name="instruction">The call.</param>
    private void RequireNothingReplaced(CilMethod callee, ModelPlace written, ModelType? type, CodeState state, CilInstruction instruction)
    {
        if (HeldPlaces(state).Any(at => type is null ? at.IsIn(written) : MayBeReplaced(at, written, type, callee.WritesReadOnlyFields)))
            throw Refuse("an array or object that a call may have replaced", instruction);
    }

    /// <summary>
    /// Whether a method may have put another array or object where a place leads to, or where it goes through. A <c>readonly</c> field has the same one as before, unless the method is a
    /// constructor or an <c>init</c> setter, or the field is in a struct: that is written as a whole, with all its fields.
    /// </summary>
    /// <param name="held">The place.</param>
    /// <param name="written">What the method was given and has written into.</param>
    /// <param name="type">What is there.</param>
    /// <param name="writesAll">Whether the method can write each field, also one that is <c>readonly</c>.</param>
    private static bool MayBeReplaced(ModelPlace held, ModelPlace written, ModelType type, bool writesAll)
    {
        if (!held.IsIn(written)) return false;
        // The method has the reference to an array or object itself, and its caller has another one. Of a struct it has the place.
        bool isWritable = !type.LeadsToReference;
        foreach (PlaceStep step in held.Path.AsSpan()[written.Path.Length..])
        {
            if (step.IsPart) continue;
            if (step.Index is not null)
            {
                // A list only gets more elements, and an element that is or has a reference is never written to: Write refuses that.
                type = type.Element!;
                isWritable = false;
            }
            else if (type.IsOptional) type = type.Element!;
            // The method knows the object by its base class, and not the fields that come after those.
            else if (step.Field >= type.Parts.Count) return false;
            else
            {
                isWritable |= writesAll || !type.Parts[step.Field].IsReadOnly;
                type = type.Parts[step.Field].Type;
            }
            if (!type.LeadsToReference) continue;
            if (isWritable) return true;
        }
        return false;
    }

    /// <summary>What is in one place goes to another, and every reference to it goes with it.</summary>
    private void Move(ModelPlace from, ModelPlace to, CodeState state)
    {
        if (EnumeratorsOf(state).Any(e => ListOf(e).IsIn(from))) throw Refuse("a list that is given away while a loop goes through it");
        _leftHere.Add(from.Variable);
        for (int i = 0; i < state.Arguments.Length; i++) state.Arguments[i] = Moved(state.Arguments[i]);
        for (int i = 0; i < state.Locals.Length; i++) state.Locals[i] = Moved(state.Locals[i]);
        for (int i = 0; i < state.Stack.Count; i++) state.Stack[i] = Moved(state.Stack[i])!;

        ModelValue? Moved(ModelValue? value) => value?.Pipeline is { } pipeline ? WithPlaces(pipeline, Moved) : value is not null && IsFunction(value) ? On(value, Moved(ObjectOf(value))) : value?.Place is { } at && at.IsIn(from)
            ? _values.Address(to with { Path = to.Path.AddRange(at.Path.AsSpan()[from.Path.Length..]), IsReadOnly = to.IsReadOnly || at.IsReadOnly }) : value;
    }

    /// <summary>
    /// An array or object that a list or dictionary is given: what is in it. It has to be a new one that nothing else has, and from now on nothing may change it: the model has it
    /// twice then, once in a variable and once there.
    /// </summary>
    private ModelValue GiveAway(ModelValue value, ModelType type, CilInstruction instruction, CodeState state)
    {
        ModelPlace made = value == _null ? throw Refuse("a null in a list or dictionary", instruction) : PlaceOf(value, instruction);
        if (IsOfOthers(made)) throw Refuse("an array or object that others have in a list or dictionary", instruction);
        ModelValue content = Read(state, value, instruction);
        if (content.Type != type) throw Refuse("a value of another type than its place", instruction);
        int kept = MadeAt(instruction, state);
        _madeTypes[kept] = _madeTypes[made.Variable];
        _givenAway.Add(kept);
        var there = new ModelPlace(kept, []);
        Move(made, there, state);
        state.Variable(made.Variable) = null;
        state.Variable(kept) = HoldersOf(there, state) ? content : null;
        return content;
    }

    /// <summary>Whether an array or object may be somewhere else than in the variables of this method.</summary>
    private bool IsOfOthers(ModelPlace place) => place.Variable < FirstMade || !place.Path.IsEmpty || _givenAway.Contains(place.Variable);

    /// <summary>A field is given another array or object. It has to be a new one that no other field has.</summary>
    private void SetReference(ModelPlace field, ModelType type, string name, ModelValue value, CilInstruction instruction, CodeState state)
    {
        ModelPlace? made = value == _null ? null : PlaceOf(value, instruction);
        // Where null can be, the array or object is one step further.
        ModelPlace whole = field;
        ModelType wholeType = type;
        if (type.IsOptional) (field, type) = (field.Below(0), type.Element!);
        if (made == field) return;
        if (made is not null && wholeType.IsOptional) RequireThere(value, state, instruction);
        ModelValue content = made is not null ? Read(state, value, instruction) : wholeType.IsOptional ? _values.None(wholeType) : NullOf(type, name);
        if (content.Type != (made is null ? wholeType : type)) throw Refuse("a value of another type than its place", instruction);
        RequireNoMemoryOnStack(field, state, instruction);
        _fieldsSet.Add((field, instruction.Offset));
        bool isKept = made is not null && IsOfOthers(made);
        if (isKept) NoteShared(made!, field, instruction, state);
        if (HoldersOf(field, state))
        {
            // The old one goes on without the field.
            int aside = MadeAt(instruction, state);
            PutAside(aside, field);
            _madeTypes[aside] = TypeAt(_values.Address(field), instruction);
            state.Variable(aside) = _values.At(state.Variable(field.Variable)!, field.Path.AsSpan());
            Move(field, new ModelPlace(aside, []), state);
        }
        Write(state, _values.Address(made is null ? whole : field), content, instruction, WriteKind.Field);
        if (made is null || isKept) return;
        Move(made, field, state);
        state.Variable(made.Variable) = null;
    }

    /// <summary>The place of an array element. The step before it asks whether there is one.</summary>
    /// <returns>Null when there is a step to write and no place for it.</returns>
    private ModelValue? ElementPlace(CodeState state, CilInstruction instruction, ref StepPlace? place)
    {
        ModelValue index = PopNumber(state, instruction);
        ModelValue array = Pop(state, instruction);
        if (index.Type != ModelType.Bits32) throw Refuse("an index of another size", instruction);
        ModelValue content = Read(state, array, instruction);
        if (content.Type.Kind != ModelTypeKind.Array) throw Refuse("an element of something else than an array", instruction);
        return Fails(_values.Not(_values.InRange(index, content)), "System.IndexOutOfRangeException", ref place)
            ? _values.Address(_values.ElementOf(array.Place!, index)) : null;
    }

    /// <summary>What a variable has that is given an object of an array: the object, or the place where it is when it can change.</summary>
    private void PushElement(CodeState state, ModelValue element, CilInstruction instruction)
    {
        ModelValue there = Read(state, element, instruction);
        if (!there.Type.CanBeNull && !IsCharacters(there)) throw Refuse("a value of another type than its place", instruction);
        Push(state, there.Type.IsReference ? element : there);
    }

    // ---- reading and writing --------------------------------------------------------------

    /// <summary>The value that a place has now.</summary>
    private ModelValue Read(CodeState state, ModelValue address, CilInstruction? instruction)
    {
        ModelPlace place = PlaceOf(address, instruction);
        ModelValue content = _values.At(state.Variable(place.Variable) ?? throw Refuse("a variable that is read before it is written", instruction), place.Path.AsSpan());
        _followsFields |= content.Type.CanBeNull && !place.Path.IsEmpty;
        return NotNull(content, instruction);
    }

    /// <summary>An array or object to which the code follows a reference. With null it would fail there, whether or not it uses what it finds.</summary>
    private ModelValue NotNull(ModelValue content, CilInstruction? instruction)
        => content.Type.CanBeNull && NullsIn(content).Contains(content.Type) ? throw Refuse("the use of a field that may be null", instruction) : content;

    /// <summary>
    /// An object that nothing can change any more, as a value. Until then, while its constructor and what follows <c>with</c> or stands in braces behind it set its fields, it has a place. All
    /// variables with a reference to it have the value from now on.
    /// </summary>
    private ModelValue Settle(CodeState state, ModelValue address, CilInstruction? instruction)
    {
        ModelPlace place = PlaceOf(address, instruction);
        ModelValue content = Read(state, address, instruction);
        // A class without a field that can be written may have one derived from it that has some.
        if (content.Type.IsReference) throw Refuse("an object that can change in a variable of a class that cannot", instruction);
        if (place.Variable < FirstMade)
        {
            // Methods of such an object that are no constructor cannot write its fields, but those that the braces call can.
            if (IsUnfinishedHere) throw Refuse("an object that is given away before it is ready", instruction);
            return content;
        }
        Replace(state.Arguments);
        Replace(state.Locals);
        for (int i = 0; i < state.Stack.Count; i++)
            state.Stack[i] = Settled(state.Stack[i])!;
        if (HoldersOf(place, state)) throw Refuse("a reference into an object that does not change", instruction);
        state.Variable(place.Variable) = null;
        return content;

        void Replace(ModelValue?[] variables)
        {
            for (int i = 0; i < variables.Length; i++) variables[i] = Settled(variables[i]);
        }

        ModelValue? Settled(ModelValue? value) => value == address ? content : value?.Pipeline is { } pipeline ? WithPlaces(pipeline, Settled) : value is not null && IsFunction(value) ? On(value, Settled(ObjectOf(value))) : value;
    }

    /// <summary>What a write means for others who have the same array or object.</summary>
    private enum WriteKind
    {
        /// <summary>What is there changes.</summary>
        Content,

        /// <summary>A field is given another array or object.</summary>
        Field,

        /// <summary>A called method has done it, and its model says what it wrote into.</summary>
        Noted,
    }

    private void Write(CodeState state, ModelValue address, ModelValue value, CilInstruction instruction, WriteKind kind = WriteKind.Content)
    {
        ModelPlace place = PlaceOf(address, instruction);
        if (value == _null) throw Refuse("a place that is given null", instruction);
        if (_staticFields.ContainsValue(place.Variable)) throw Refuse("a change in an array of a static field", instruction);
        if (_readOnly.Contains(place.Variable)) throw Refuse("a change in an object that does not change", instruction);
        RequireWritable(place, state, instruction);
        if (_givenAway.Contains(place.Variable)) throw Refuse("a change in an array or object that a list or dictionary has", instruction);
        if (EnumeratorsOf(state).Any(e => ListOf(e) is var list && (list.IsIn(place) || place.IsIn(list)))) throw Refuse("a change in a list while a loop goes through it", instruction);
        // The caller has the same array.
        if (place.Variable < _parameters.Count && state.Variable(place.Variable) is { Type.HasReferences: true }) throw Refuse("a change in a struct that has an array or object", instruction);
        // Another element may be the same object.
        ModelType along = state.Variable(place.Variable)?.Type ?? ModelType.Unit;
        foreach (PlaceStep step in place.Path)
        {
            along = step.In(along);
            if (step is { Index: not null, IsPart: false } && (along.IsReference || along.HasReferences)) throw Refuse("a change of an object in an array", instruction);
        }
        if (!place.Path.IsEmpty && value.Type != along) throw Refuse(IsAnyText(value) ? "a text that is not known" : "a value of another type than its place", instruction);
        NoteChange(place, state);
        if (kind != WriteKind.Noted) NoteWrite(place, kind == WriteKind.Field);
        ref ModelValue? variable = ref state.Variable(place.Variable);
        if (place.Path.IsEmpty) variable = value;
        else
        {
            ModelValue before = variable ?? throw Refuse("a variable that is read before it is written", instruction);
            variable = _values.Explained(() => _values.With(before, place.Path.AsSpan(), value));
            NoteWritten(variable, before, place.Path.AsSpan());
        }
    }

    private ModelPlace PlaceOf(ModelValue address, CilInstruction? instruction) => address.Place ?? throw Refuse(address.Pipeline is not null ? "a LINQ pipeline that is used by something else than LINQ" : IsAnyText(address) || IsCharacters(address) ? "a text that is read" : "a reference that is not known", instruction);

    /// <summary>The type that the code gives to a place.</summary>
    private CilType TypeAt(ModelValue address, CilInstruction instruction)
    {
        ModelPlace place = PlaceOf(address, instruction);
        int count = _parameters.Count;
        int argument = place.Variable < count ? place.Variable : place.Variable - count - _localTypes.Length;
        CilType type = place.Variable >= FirstMade ? _madeTypes[place.Variable] : argument >= 0 && argument < count ? _parameters[argument].Type : _localTypes[place.Variable - count];
        if (place.Path.IsEmpty) return type;
        ModelType record = argument >= 0 && argument < count && _parameters[argument] is { IsThis: true } or { MayBeNull: true } ? TypeOfPlace(_parameters[argument]) : TypeOf(type, instruction);
        foreach (PlaceStep step in place.Path)
        {
            if (step.IsPart) continue;
            if (record.IsOptional)
            {
                record = record.Element!;
                continue;
            }
            (type, record) = step.Index is null ? (record.Parts[step.Field].Code!, record.Parts[step.Field].Type) : (CodeTypes.ElementIn(type), record.Element!);
        }
        return type;
    }

    /// <summary>The type of the value that a place is for.</summary>
    private ModelType TypeOfValueAt(ModelValue address, CilInstruction instruction)
        => PlaceOf(address, instruction) is { Path.IsEmpty: true } whole && whole.Variable == _parameters.Count + _localTypes.Length && _parameters is [{ IsThis: true }, ..]
            ? TypeOfPlace(_parameters[0]) : TypeOf(TypeAt(address, instruction), instruction);

    /// <summary>Which field of a value an instruction names.</summary>
    private (int Number, ModelField Field) FieldAt(ModelType type, CilInstruction instruction) => FieldAt(type, _assembly, Token(instruction), instruction);

    private (int Number, ModelField Field) FieldAt(ModelType type, CodeAssembly from, EntityHandle token, CilInstruction instruction)
    {
        CodeAssembly assembly;
        FieldDefinitionHandle handle;
        try
        {
            (assembly, handle) = CodeTypes.FieldOf(from, token);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
        FieldDefinition definition = assembly.Metadata.GetFieldDefinition(handle);
        string name = assembly.Metadata.GetString(definition.Name);
        ModelRecord? record = type.Record;
        for (int i = 0; i < type.Parts.Count; i++)
            if (type.Parts[i].Handle == handle && type.Parts[i].Home == assembly) return (i, type.Parts[i]);
        while (record is not null && record.Definition != (assembly, definition.GetDeclaringType())) record = record.Base;
        if (record is null) throw Refuse($"the field {name} of another type", instruction);
        throw Refuse($"the field {record.LeftOut.FirstOrDefault(l => l.StartsWith(CodeTypes.NameOf(name) + " (", StringComparison.Ordinal)) ?? name}", instruction);
    }

    // ---- ways that meet -------------------------------------------------------------------

    /// <summary>The first place of the method, and that of each round, from outside to inside.</summary>
    private List<StepPlace> Roots()
    {
        var roots = new List<StepPlace> { _root };
        for (int i = 0; i < roots.Count; i++)
            foreach (StepPlace place in PlacesUnder(roots[i]))
                if (place.Step is LoopStep loop) roots.Add(loop.Round);
        return roots;
    }

    /// <summary>A place and all below it, but not those in the rounds of loops, in the order in which they are written.</summary>
    private static IEnumerable<StepPlace> PlacesUnder(StepPlace root)
    {
        var open = new Stack<StepPlace>([root]);
        while (open.TryPop(out StepPlace? place))
        {
            yield return place;
            int before = open.Count;
            foreach (StepPlace next in place.Step.Places) open.Push(next);
            if (open.Count - before > 1) Turn(before);
        }

        void Turn(int from)
        {
            StepPlace[] last = new StepPlace[open.Count - from];
            for (int i = 0; i < last.Length; i++) last[i] = open.Pop();
            foreach (StepPlace next in last) open.Push(next);
        }
    }

    /// <summary>The first block that is still to be followed, and every place that leads there from one round or from outside of all.</summary>
    private (int Target, List<StepPlace> Places)? NextJumps()
    {
        int target = int.MaxValue;
        var places = new List<StepPlace>();
        foreach (StepPlace root in Roots())
        {
            foreach (StepPlace place in PlacesUnder(root))
            {
                if (place.Step is not JumpStep jump || jump.Target > target) continue;
                if (jump.Target < target) places.Clear();
                target = jump.Target;
                if (places.Count == 0 || places[0].Root == root || (_roundsMeet && ScopeOf(places[0], target) == ScopeOf(place, target))) places.Add(place);
            }
        }
        return places.Count == 0 ? null : (target, places);
    }

    /// <summary>A choice of which both ways lead to one block, and differ in values only, is a choice between values.</summary>
    private bool CollapseChoices(StepPlace place, int target)
    {
        bool changed = false;
        foreach (StepPlace next in place.Step.Places) changed |= CollapseChoices(next, target);
        if (place.Step is not ChoiceStep { First.Step: JumpStep a, Second.Step: JumpStep b } choice
            || a.Target != target || b.Target != target || a.State.Stack.Count != b.State.Stack.Count || a.State.KeptBelow != b.State.KeptBelow || WhatKeepsApart(a.State, target) != WhatKeepsApart(b.State, target))
            return changed;

        CodeState state = CodeState.WhereTheyMeet([a.State, b.State], Choose(a.State.Arguments, b.State.Arguments), Choose(a.State.Locals, b.State.Locals), Choose(a.State.Places, b.State.Places),
            [.. Choose([.. a.State.Stack], [.. b.State.Stack]).OfType<ModelValue>()]);
        place.Step = new JumpStep(target, state);
        return true;

        ModelValue?[] Choose(ModelValue?[] first, ModelValue?[] second)
            => [.. first.Zip(second, (x, y) => x is null || y is null ? null : x == y || (AsTexts(ref x, ref y) && x == y) || (Lift(ref x, ref y) && x == y) ? x
                : x.Type != y.Type || !x.Type.IsWritable ? throw Refuse(ChoiceOf(x))
                : Choice(choice.Condition, x, y))];
    }

    private void FollowJumps(int target, List<StepPlace> places)
    {
        RequireFewChoices(target, places);
        // The numbers in a place have other names in each loop, so ways out of different loops meet only when they have the same places.
        bool areTogether = places.All(p => DefinitionOf(p) == DefinitionOf(places[0]));
        foreach (var same in places.GroupBy(p => (WhatKeepsApart(((JumpStep)p.Step).State, target), areTogether ? "" : PlacesOf(((JumpStep)p.Step).State))).ToArray()) FollowTogether(target, [.. same]);
    }

    private void FollowTogether(int target, List<StepPlace> places)
    {
        // The end of the method is no meeting place: every way has its own.
        // A test whose answer is known on one way sends that way on at once.
        List<StepPlace> together = places.Count == 1 || IsPlainEnd(target, places[0].Root) ? [] : _blocks.BeginsLoop(target) ? places
            : [.. places.Where(p => !KnowsItsWay(target, p))];
        if (together.Count == 1) together = [];
        foreach (StepPlace place in places)
            if (!together.Contains(place)) Enter(target, StateAt(place), place);
        if (together.Count > 0) Join(target, together);

    }

    private static CodeState StateAt(StepPlace place) => ((JumpStep)place.Step).State.Copy();

    /// <summary>Whether a block begins with a test whose answer is known on this way.</summary>
    private bool KnowsItsWay(int target, StepPlace place) => Try(target, StateAt(place)) is { Condition: { } c } && (c == _values.True || c == _values.False);

    /// <summary>Whether a block does nothing but return a value it was given, or begin the next round of a loop that a place is in.</summary>
    private bool IsPlainEnd(int block, StepPlace root)
    {
        while (true)
        {
            if (LoopAt(block, root) is not null) return true;
            if (_blocks.BeginsLoop(block)) return false;
            int? next = null;
            foreach (CilInstruction instruction in _blocks.Instructions(block))
            {
                switch (instruction.Operation)
                {
                    case ILOpCode.Ret:
                        return true;
                    case ILOpCode.Br or ILOpCode.Br_s or ILOpCode.Leave or ILOpCode.Leave_s:
                        next = (int)instruction.Operand;
                        break;
                    case ILOpCode.Nop or ILOpCode.Ldloc or ILOpCode.Ldloc_s or (>= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3)
                        or ILOpCode.Ldarg or ILOpCode.Ldarg_s or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3)
                        or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4) or ILOpCode.Ldc_i8
                        or ILOpCode.Stloc or ILOpCode.Stloc_s or (>= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3):
                        next = instruction.Next;
                        break;
                    default:
                        return false;
                }
            }
            block = _blocks.BlockAt(next!.Value);
        }
    }

    private void Join(int target, List<StepPlace> places)
    {
        bool isForRounds = places.Any(p => DefinitionOf(p) != DefinitionOf(places[0]));
        StepPlace[] outside = isForRounds ? [.. places.Select(p => PlaceIn(ScopeOf(p, target), p))] : [.. places];
        StepPlace common = outside[0];
        foreach (StepPlace place in outside) common = StepPlace.Common(common, place);
        CodeState[] states = [.. places.Select(static p => ((JumpStep)p.Step).State)];
        if (states.Any(s => s.Stack.Count != states[0].Stack.Count || s.KeptBelow != states[0].KeptBelow)) throw Refuse("a stack of different heights");

        // What stands at the common place moves one place down, under the new step.
        ModelStep before = common.Step;
        var join = new JoinStep(common.Below(), common.Below()) { IsForRounds = isForRounds };
        join.Rest.Step = before;
        foreach (StepPlace next in before.Places) next.MoveUnder(join.Rest);
        common.Step = join;

        var arguments = new List<ModelValue>[places.Count];
        for (int i = 0; i < arguments.Length; i++) arguments[i] = [];
        ModelValue?[] joinedArguments = Meet(static s => s.Arguments, i => _parameters[i].Name);
        ModelValue?[] joinedLocals = Meet(static s => s.Locals, static _ => null);
        ModelValue?[] joinedPlaces = Meet(static s => s.Places, i => i < _parameters.Count ? _parameters[i].Name : null);
        ModelValue?[] joinedStack = Meet(static s => [.. s.Stack], static _ => null);
        for (int i = 0; i < places.Count; i++) places[i].Step = new GoStep(join, arguments[i]);
        Enter(target, CodeState.WhereTheyMeet(states, joinedArguments, joinedLocals, joinedPlaces, [.. joinedStack.OfType<ModelValue>()]), join.Joined);

        ModelValue?[] Meet(Func<CodeState, ModelValue?[]> part, Func<int, string?> name)
        {
            var met = new ModelValue?[part(states[0]).Length];
            for (int v = 0; v < met.Length; v++)
            {
                ModelValue?[] ways = [.. states.Select(s => part(s)[v])];
                if (!ways.Contains(null)) met[v] = MeetIn([.. ways.OfType<ModelValue>()], name(v));
            }
            return met;
        }

        ModelValue MeetIn(ModelValue[] ways, string? name)
        {
            if (ways.All(w => w == ways[0])) return ways[0];
            AsTexts(ways);
            Lift(ways);
            ModelType type = ways[0].Type;
            if (ways.All(w => w == ways[0])) return ways[0];
            if (ways.Any(w => w.Type != type || !w.Type.IsWritable)) throw Refuse(ChoiceOf(ways[0]));
            // When no way has null there, nothing has to be asked again. Behind loops it is, as in each round: what no round changed is known there by being the same value.
            if (!isForRounds && type.IsOptional && ways.Select((w, i) => Known(_values.IsNone(w), places[i])).All(answer => answer == _values.False)) return _values.Some(MeetIn([.. ways.Select(_values.Content)], name));
            RequireNullsWithFields(ways);
            if (type.HasParts) return OneOf(type, [.. type.Parts.Select((p, i) => MeetIn([.. ways.Select(w => _values.Part(w, i))], p.Name))], ways);
            // On the stack a bool is a number, and a variable or field of 8 or 16 bits can be made of one. As a parameter it is a bool again.
            ModelValue?[] bools = [.. ways.Select(_values.AsBool)];
            bool isBool = type != ModelType.Bool && !bools.Contains(null);
            ModelValue parameter = VariableFor(isBool ? ModelType.Bool : type, name, ways);
            join.Parameters.Add(parameter);
            _standsFor.Add(parameter, [.. ways]);
            _meet.Add(parameter, ways);
            for (int i = 0; i < ways.Length; i++) arguments[i].Add(isBool ? bools[i]! : ways[i]);
            return isBool ? _values.Resize(_values.FromBool(parameter), type.Width, signed: false) : parameter;
        }
    }

    // ---- loops ----------------------------------------------------------------------------

    /// <summary>The loop around a place that begins its rounds at a block.</summary>
    private static LoopStep? LoopAt(int block, StepPlace root)
    {
        for (LoopStep? loop = root.Loop; loop is not null; loop = loop.Outside.Loop)
            if (loop.First == block) return loop;
        return null;
    }

    private void Enter(int block, CodeState state, StepPlace place)
    {
        if (!_blocks.BeginsLoop(block))
        {
            Follow(block, state, place);
            return;
        }
        if (state.Stack.Count > 0) throw Refuse("a loop inside of a calculation");

        var loop = new LoopStep(block, place.Root);
        List<(int, ImmutableArray<int>, ModelValue)> wholes = [];
        _wholesOfRounds.Add(loop, wholes);
        // What has begun before the first round has so in each.
        var inside = new CodeState(new ModelValue?[state.Arguments.Length], new ModelValue?[state.Locals.Length], new ModelValue?[state.Places.Length], []) { BegunTexts = state.BegunTexts };
        for (int number = 0; number < state.VariableCount; number++)
            if (state.Variable(number) is { } value && _blocks.IsLive(block, number))
                inside.Variable(number) = InRound(value, NameOf(number), number, []);
        place.Step = loop;
        Follow(block, inside, loop.Round);

        ModelValue InRound(ModelValue value, string? name, int number, ImmutableArray<int> path)
        {
            if (IsAnyText(value) || IsBoxedValue(value)) return _blocks.ChangesInLoop(block, number) ? _opaque : IsBoxedValue(value) ? BoxInRound(value, number) : value;
            if ((value == _culture || value == _invariantCulture) && !_blocks.ChangesInLoop(block, number)) return value;
            if (IsKnownType(value) || IsTypeHandle(value))
            {
                loop.References.Add((number, path, value));
                return value;
            }
            // The array of a static field is the same everywhere, and so is null.
            if (value.Operation == ModelOperation.Constant || (value == _null && !_blocks.ChangesInLoop(block, number))) return value;
            if (value.Type.Kind == ModelTypeKind.Exception)
            {
                loop.References.Add((number, path, value));
                return value;
            }
            if (IsFunction(value))
            {
                // It is the same in every round, too. An object that never changes is handed to the round as a value.
                ModelValue? on = ObjectOf(value) is not { } own ? null : own.Place is { } at ? InsideOf(at, number, path) : ValueInRound(own, number);
                ModelValue function = On(value, on);
                loop.References.Add((number, path, function));
                return function;
            }
            // A reference is to the same place in every round, but for a span or memory, which can be another part of its array. Whether that is so is looked at when a round has ended.
            if (value.Type == ModelType.Address)
            {
                if (path.IsEmpty && _blocks.ChangesInLoop(block, number) && MayBeAnotherPart(number)) return PartInRound(value.Place!, number, state, loop, InsideOf);
                ModelValue same = InsideOf(value.Place!, number, path);
                loop.References.Add((number, path, same));
                return same;
            }
            if (value.Type == ModelType.Enumerator)
            {
                if (!IsOpen(value, place)) throw Refuse("a loop that goes on with a list after its end");
                return EnumeratorAt(InRound(_values.Part(value, 0), null, number, path.Add(0)), InRound(_values.Part(value, 1), null, number, path.Add(1)), _values.True);
            }
            RequireNullsWithFields(value);
            if (!value.Type.IsWritable) throw Refuse("a loop that changes which array or object a variable has");
            bool changes = _blocks.ChangesInLoop(block, number);
            if (value.Type.HasParts)
            {
                ModelValue whole = OneOf(value.Type, [.. value.Type.Parts.Select((p, i) => InRound(_values.Part(value, i), p.Name, number, path.Add(i)))], value);
                if (changes && value.Type.CanBeNull) wholes.Add((number, path, whole));
                return whole;
            }
            ModelValue variable = VariableFor(value.Type, name, value);
            _standsFor.Add(variable, [value]);
            (changes ? loop.State : loop.Kept).Add(new LoopVariable(variable, value, number, path));
            if (!changes) _sameInRounds.Add(variable, value);
            return variable;
        }

        // The object is the same one in each round, and what is in it is handed to the round like any other number.
        ModelValue BoxInRound(ModelValue box, int number)
        {
            (ModelValue content, KnownType type) = _boxed[box];
            if (content.IsLiteral || content.Operation is ModelOperation.True or ModelOperation.False) return box;
            ModelValue inside = _values.Variable(ModelType.Opaque, null);
            _boxed.Add(inside, (ValueInRound(content, number), type));
            return inside;
        }

        ModelValue ValueInRound(ModelValue value, int number)
        {
            if (value.Type.HasParts) return OneOf(value.Type, [.. value.Type.Parts.Select((_, i) => ValueInRound(_values.Part(value, i), number))], value);
            ModelValue variable = VariableFor(value.Type, null, value);
            _standsFor.Add(variable, [value]);
            loop.Kept.Add(new LoopVariable(variable, value, number, []));
            return variable;
        }

        // What stands beside the elements of an array is the same place, but a round speaks only of its own variables: the numbers of the elements are handed to it.
        ModelValue InsideOf(ModelPlace outside, int number, ImmutableArray<int> path)
            => _values.Address(outside with { Path = [.. outside.Path.Select(step => step.With(n => n.IsLiteral ? n : NumberInRound(n, number, path)))] });

        ModelValue NumberInRound(ModelValue index, int number, ImmutableArray<int> path)
        {
            if (loop.Numbers.FirstOrDefault(n => n.Value == index).Key is { } known) return known;
            ModelValue variable = _values.Variable(index.Type, null);
            loop.Numbers.Add(variable, index);
            loop.Kept.Add(new LoopVariable(variable, index, number, path));
            return variable;
        }

        string? NameOf(int number)
            => number < _parameters.Count ? _parameters[number].Name : number - _parameters.Count - _localTypes.Length is >= 0 and int of && of < _parameters.Count ? _parameters[of].Name
                : _open is null ? null : _localNames.GetValueOrDefault(number - _parameters.Count);
    }

    /// <summary>A place as a round of a loop names it, when a round of a loop inside of it has it.</summary>
    private ModelValue SeenFrom(LoopStep loop, ModelValue address, StepPlace place)
    {
        if (IsFunction(address)) return On(address, ObjectOf(address) is { } on ? on.Place is null ? ValueSeenFrom(on) : SeenFrom(loop, on, place) : null);
        for (LoopStep? inner = place.Root.Loop; inner is not null && inner != loop && address.Place is { } named; inner = inner.Outside.Loop)
            address = _values.Address(named with { Path = [.. named.Path.Select(s => s.With(n => inner.Numbers.GetValueOrDefault(n, n)))] });
        return address;

        ModelValue ValueSeenFrom(ModelValue value)
        {
            // This is only compared.
            if (value.Type.HasParts) return _values.Explained(() => _values.Whole(value.Type, [.. value.Type.Parts.Select((_, i) => ValueSeenFrom(_values.Part(value, i)))]));
            for (LoopStep? inner = place.Root.Loop; inner is not null && inner != loop; inner = inner.Outside.Loop)
                value = inner.Kept.Find(v => v.Variable == value)?.Value ?? value;
            return value;
        }
    }

    private NextStep Next(LoopStep loop, CodeState state, StepPlace place)
    {
        if (state.Stack.Count > 0) throw Refuse("a loop inside of a calculation");
        foreach ((int variable, ImmutableArray<int> path, ModelValue address) in loop.References)
        {
            ModelValue? now = state.Variable(variable);
            if (now is null || (!path.IsEmpty && now.Type != ModelType.Enumerator) || SeenFrom(loop, _values.At(now, path.AsSpan()), place) != address) throw Refuse("a loop that changes which array or object a variable has");
            if (now.Type == ModelType.Enumerator && !IsOpen(now, place)) throw Refuse("a loop that goes on with a list after its end");
        }
        // Each field of an object that never changes is a variable of the round. Of one that may be missing there are none.
        foreach ((int number, ImmutableArray<int> path, ModelValue whole) in _wholesOfRounds[loop])
            if (path.IsEmpty && state.Variable(number) is { } now && now.Type != whole.Type) throw Refuse("a loop that gives a variable an object that may be null");
        Dictionary<ModelValue, ModelValue> parts = PartsOfNextRound(loop, state, place);
        var step = new NextStep(loop, [.. loop.State.Select(v => parts.GetValueOrDefault(v.Variable) ?? (
            state.Variable(v.Number) is { } whole && _values.At(whole, v.Path.AsSpan()) is var value && value.Type == v.Variable.Type ? Checked(value, v.Variable)
                : throw Refuse(state.Variable(v.Number) == _opaque ? "a text that is not known" : "a variable that is read before it is written")))]);
        NoteNextRound(loop, state);
        return step;

        // The round was followed as if nothing in this variable were null that was not so before the first one.
        ModelValue Checked(ModelValue value, ModelValue variable)
        {
            if (!NullsIn(value).IsSubsetOf(NullsIn(variable))) throw Refuse("a loop that gives a field the value null");
            StandsFor(variable, value);
            _standsFor[variable].Add(value);
            return value;
        }
    }

    // ---- when all blocks are followed -----------------------------------------------------

    /// <summary>Two ways that both end with a result, or both begin the next round, are one way with a choice between values.</summary>
    private void MergeEnds(StepPlace place)
    {
        foreach (StepPlace next in place.Step.Places) MergeEnds(next);
        if (place.Step is not ChoiceStep choice) return;
        if (choice is { First.Step: ReturnStep a, Second.Step: ReturnStep b })
        {
            if (a.Result is { Type.Kind: ModelTypeKind.Exception } || b.Result is { Type.Kind: ModelTypeKind.Exception })
            {
                if (a.Result?.Type == b.Result?.Type) place.Step = new ReturnStep(a.Result);
                return;
            }
            place.Step = new ReturnStep(a.Result is null || b.Result is null ? null : OneOfTwoTexts(a.Result, b.Result) ?? Choice(choice.Condition, a.Result, b.Result));
        }
        else if (choice is { First.Step: NextStep c, Second.Step: NextStep d } && c.Loop == d.Loop)
            place.Step = new NextStep(c.Loop, [.. c.Arguments.Zip(d.Arguments, (x, y) => Choice(choice.Condition, x, y))]);
    }

    /// <summary>
    /// Puts the parameters of what is joined, and of rounds, in the order of their use, and drops those without any. A variable whose only
    /// use is its own next value has none.
    /// </summary>
    /// <returns>Every variable that is used.</returns>
    internal static HashSet<ModelValue> OrderParameters(StepPlace root)
    {
        List<StepPlace> all = [.. EveryPlace(root)];
        Dictionary<ModelValue, List<ModelValue>> sources = SourcesOf(all);
        List<ModelValue> ends = [.. all.Where(static p => p.Step is not (GoStep or NextStep or LoopStep)).SelectMany(static p => p.Step.Values)];

        var used = new Dictionary<ModelValue, int>();
        var seen = new HashSet<ModelValue>();
        var waiting = new Queue<ModelValue>(ends);
        while (waiting.TryDequeue(out ModelValue? value)) Visit(value);

        foreach (StepPlace place in all)
        {
            if (place.Step is GoStep go) Keep(go.Arguments, go.Join.Parameters);
            else if (place.Step is NextStep next) Keep(next.Arguments, next.Loop.State.ConvertAll(static v => v.Variable));
        }
        foreach (StepPlace place in all)
        {
            if (place.Step is JoinStep join) Keep(join.Parameters, [.. join.Parameters]);
            if (place.Step is not LoopStep loop) continue;
            Keep(loop.Kept, loop.Kept.ConvertAll(static v => v.Variable));
            Keep(loop.State, loop.State.ConvertAll(static v => v.Variable));
        }
        return [.. used.Keys];

        void Visit(ModelValue value)
        {
            if (!seen.Add(value)) return;
            if (value.Operation == ModelOperation.Variable)
            {
                used.Add(value, used.Count);
                if (sources.TryGetValue(value, out List<ModelValue>? from)) foreach (ModelValue source in from) waiting.Enqueue(source);
            }
            foreach (ModelValue argument in value.Arguments) Visit(argument);
        }

        void Keep<T>(List<T> items, List<ModelValue> parameters)
        {
            T[] kept = [.. items.Select((item, i) => (Item: item, Place: used.GetValueOrDefault(parameters[i], -1)))
                .Where(static p => p.Place >= 0).OrderBy(static p => p.Place).Select(static p => p.Item)];
            items.Clear();
            items.AddRange(kept);
        }
    }

    /// <summary>All places in the order in which they are written. A round stands where its loop does.</summary>
    internal static IEnumerable<StepPlace> EveryPlace(StepPlace root)
        => PlacesUnder(root).SelectMany(static p => p.Step is LoopStep loop ? EveryPlace(loop.Round).Prepend(p) : [p]);

    /// <summary>For each variable of a round or of joined ways, every value that it is given.</summary>
    internal static Dictionary<ModelValue, List<ModelValue>> SourcesOf(List<StepPlace> places)
    {
        var sources = new Dictionary<ModelValue, List<ModelValue>>();
        foreach (StepPlace place in places)
        {
            switch (place.Step)
            {
                case GoStep go:
                    for (int i = 0; i < go.Arguments.Count; i++) Source(go.Join.Parameters[i], go.Arguments[i]);
                    break;
                case NextStep next:
                    for (int i = 0; i < next.Arguments.Count; i++) Source(next.Loop.State[i].Variable, next.Arguments[i]);
                    break;
                case LoopStep loop:
                    foreach (LoopVariable v in loop.Kept.Concat(loop.State)) Source(v.Variable, v.Value);
                    break;
            }
        }
        return sources;

        void Source(ModelValue parameter, ModelValue value)
        {
            if (!sources.TryGetValue(parameter, out List<ModelValue>? from)) sources.Add(parameter, from = []);
            from.Add(value);
        }
    }

    // ---- one block ------------------------------------------------------------------------

    /// <summary>How a block ends when nothing in it can fail.</summary>
    /// <param name="Condition">For an end with two ways, what decides between them.</param>
    private sealed record Ending(ModelValue? Condition);

    /// <summary>Follows a block without writing anything down. Null when it does more than compute.</summary>
    private Ending? Try(int block, CodeState state)
    {
        _inThrowOnly = false;
        StepPlace? nowhere = null;
        state.BeginBlock(nowhere, _blocks.IsSeenByDotnet(block));
        foreach (CilInstruction instruction in _blocks.Instructions(block))
        {
            Begin(instruction, state, nowhere);
            if (ConditionOf(instruction, state) is { } condition) return new Ending(condition);
            if (instruction.IsBranch || instruction.Operation is ILOpCode.Ret or ILOpCode.Throw or ILOpCode.Switch) return new Ending(null);
            if (!Execute(instruction, state, ref nowhere)) return null;
            while (PerhapsNull(instruction, state) is { } perhaps)
            {
                ModelValue isNone = _values.IsNone(perhaps);
                if (isNone != _values.True && isNone != _values.False) return null;
                Decide(isNone == _values.True, instruction, state);
            }
        }
        state.Begin(nowhere);
        return new Ending(null);
    }

    /// <param name="block">The block.</param>
    /// <param name="state">What the variables and the stack hold. It is changed.</param>
    /// <param name="at">Where steps are written.</param>
    /// <param name="done">How many of its instructions were followed before, when the way went apart in the middle of it.</param>
    /// <param name="isOpen">Whether the last of these may have left something of which more is to be asked.</param>
    private void Follow(int block, CodeState state, StepPlace at, int done = 0, bool isOpen = false)
    {
        CountBlock();
        StepPlace? place = at;
        CilInstruction[] instructions = [.. _blocks.Instructions(block)];
        CilInstruction last = instructions[^1];
        for (int i = isOpen ? done - 1 : done; i < instructions.Length; i++)
        {
            CilInstruction instruction = instructions[i];
            _inThrowOnly = IsThrowOnly(block, i);
            if (!isOpen && i == 0) state.BeginBlock(place, _blocks.IsSeenByDotnet(block));
            if (!isOpen) Begin(instruction, state, place);
            if (isOpen)
            {
                isOpen = false;
                if (Asks(instruction, i)) return;
                continue;
            }
            if (_handled.Count > 0) _before = (instruction, state.Copy());
            if (ConditionOf(instruction, state) is { } condition)
            {
                Choose(condition, _blocks.BlockAt((int)instruction.Operand), _blocks.BlockAt(instruction.Next), state, place!);
                return;
            }

            switch (instruction.Operation)
            {
                case ILOpCode.Ret:
                    Return(state, place!, instruction);
                    return;
                case ILOpCode.Throw:
                    ModelValue thrown = Pop(state, instruction);
                    if (thrown == _null)
                    {
                        Raise("System.NullReferenceException", place!);
                        return;
                    }
                    if (thrown.Type.Kind != ModelTypeKind.Exception) throw Refuse("an exception that was not made here", instruction);
                    Raise(thrown.Type.Name!, place!);
                    return;
                case ILOpCode.Br or ILOpCode.Br_s:
                    Jump(place!, _blocks.BlockAt((int)instruction.Operand), state);
                    return;
                case ILOpCode.Leave or ILOpCode.Leave_s:
                    state.ClearStack();
                    state.ClearLocalEffects();
                    LeaveRegions(instruction, state);
                    Jump(place!, _blocks.BlockAt((int)instruction.Operand), state);
                    return;
                case ILOpCode.Switch:
                    Switch(instruction, state, place!);
                    return;
            }

            int operands = _operands = state.Stack.Count - state.KeptBelow;
            if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt && TryCallExceptionFactory(instruction, state, block, i, place!)) return;
            if (_handled.Count > 0) RequireRoom(instruction, state);
            Execute(instruction, state, ref place);
            if (place is null)
            {
                // Something that always fails ends the way here.
                _ended[instruction.Offset] = operands;
                return;
            }
            if (Asks(instruction, i)) return;
        }
        state.Begin(place);
        Jump(place!, _blocks.BlockAt(last.Next), state);

        // Whether the way goes apart here, because what was just put on the stack may be null.
        bool Asks(CilInstruction instruction, int number)
        {
            while (PerhapsNull(instruction, state) is { } perhaps && !GoesOn(instructions, number, state.Stack[^1], perhaps.Type.Element!))
            {
                ModelValue isNone = Known(_values.IsNone(perhaps), place!);
                if (isNone != _values.True && isNone != _values.False)
                {
                    StepPlace none = place!.Below(), some = place.Below();
                    place.Step = isNone.Operation == ModelOperation.BoolNot ? new ChoiceStep(isNone.Arguments[0], some, none) : new ChoiceStep(isNone, none, some);
                    CodeState other = state.Copy();
                    Decide(true, instruction, other);
                    Decide(false, instruction, state);
                    Follow(block, other, none, number + 1);
                    Follow(block, state, some, number + 1, isOpen: true);
                    FoldTests(place);
                    return true;
                }
                Decide(isNone == _values.True, instruction, state);
            }
            return false;
        }
    }

    private void Return(CodeState state, StepPlace place, CilInstruction instruction)
    {
        CilType type = _method.Signature.ReturnType;
        ModelValue? result = type.Is(PrimitiveTypeCode.Void) ? null : Pop(state, instruction);
        _givesUsualKeys = _givesUsualKeys != false && HasUsualKeys(result);
        if (result is not null && IsFunction(result)) throw Refuse("a delegate that is given back", instruction);
        if (result is not null && (IsKnownType(result) || IsTypeHandle(result))) throw Refuse("a type object that is given back", instruction);
        if (result is not null && CodeTypes.IsEnumerator(type)) throw Refuse("an enumerator that is given back", instruction);
        if (result?.Pipeline is not null) throw Refuse("a LINQ pipeline that is given back", instruction);
        if (IsExceptionType(type))
        {
            if (result == _null) result = NullExceptionValue();
            else if (result?.Type.Kind != ModelTypeKind.Exception) throw Refuse("an exception that was not made here", instruction);
        }
        else if (result?.Place is { } made && CodeTypes.HasPlace(type))
        {
            NoteReturned(result, state, instruction);
            _leftHere.Add(made.Variable);
            // When the method ends, nobody has the variables that it made.
            // What is in a new list may have come from a list of the caller.
            _givesOwn |= made.Variable < FirstMade || _givenAway.Contains(made.Variable) || IsOutOfAContainer(made, state);
            ModelValue content = Read(state, result, instruction);
            NoteGivenBack(made, ContentOf(content.Type) == TypeOf(type, instruction), content.Type.IsOptional);
            result = AsBase(content, TypeOf(type, instruction), instruction) ?? throw Refuse("a result of another type than the method says", instruction);
        }
        else if (result == _null && !IsString(type))
        {
            // What an old test keeps and what a static field has are never asked whether they are null. A span or a Memory is a struct, and only a damaged method gives null for one.
            if (_open is not null || _method.Initializer is not null || CodeTypes.ElementShown(type) is not null || TypeOf(type, instruction) is not { CanBeNull: true } given) throw Refuse("a result that is null", instruction);
            _givesNull = true;
            result = _values.None(ModelType.OptionalOf(given));
        }
        else if (result is not null)
        {
            _givesOther = true;
            result = Narrow(state, result, type, instruction);
            NoteReturned(result, state, instruction);
        }
        if (state.Stack.Count > 0) throw Refuse("a stack that is not empty at the end", instruction);
        place.Step = new ReturnStep(result) { Left = [.. state.Places] };
    }

    private void Jump(StepPlace place, int target, CodeState state)
    {
        target = PastEmptyBlocks(target);
        CodeState kept = state.Copy();
        foreach (ModelValue value in kept.Stack.ToArray())
            if (value.Place is { } made && made.Variable >= FirstMade && made.Path.IsEmpty && kept.Variable(made.Variable) is { Type.Record.IsFixed: true }) Settle(kept, value, null);
        for (int i = 0; i < kept.VariableCount; i++)
            if (!_blocks.IsLive(target, i) && !kept.Stack.Any(v => v.Place?.Variable == i))
            {
                kept.Variable(i) = null;
                int local = i - kept.Arguments.Length;
                if (local >= 0 && local < kept.LocalHasEffect.Length) kept.LocalHasEffect[local] = false;
            }
        ForgetClasses(kept);
        place.Step = LoopAt(target, place.Root) is { } loop ? Next(loop, kept, place) : new JumpStep(target, kept);
    }

    /// <summary>
    /// Where a way goes on that comes to a block. Without optimization there are blocks that only lead on to another one, as for a <c>break</c>. To jump over them
    /// shows which ways meet.
    /// </summary>
    private int PastEmptyBlocks(int block)
    {
        while (!_blocks.BeginsLoop(block))
        {
            CilInstruction? last = null;
            foreach (CilInstruction instruction in _blocks.Instructions(block))
            {
                if (instruction.Operation is not (ILOpCode.Nop or ILOpCode.Br or ILOpCode.Br_s)) return block;
                last = instruction;
            }
            if (last is not { } end) return block;
            block = _blocks.BlockAt(end.Operation == ILOpCode.Nop ? end.Next : (int)end.Operand);
        }
        return block;
    }

    private void Switch(CilInstruction instruction, CodeState state, StepPlace place)
    {
        ModelValue value = Pop(state, instruction);
        if (value.Type != ModelType.Bits32) throw Refuse("a switch on a value of another size", instruction);
        for (int i = 0; i < instruction.Targets.Length; i++)
        {
            ModelValue condition = Known(_values.Equal(value, _values.Literal(32, (ulong)i)), place);
            int target = _blocks.BlockAt(instruction.Targets[i]);
            if (condition == _values.True)
            {
                Jump(place, target, state);
                return;
            }
            if (condition == _values.False) continue;
            state.ClearLocalEffects();
            StepPlace taken = place.Below();
            StepPlace rest = place.Below();
            place.Step = new ChoiceStep(condition, taken, rest);
            Jump(taken, target, state);
            place = rest;
        }
        Jump(place, _blocks.BlockAt(instruction.Next), state);
    }

    /// <summary>A condition that was already asked on the way to a place has the answer it had there.</summary>
    private ModelValue Known(ModelValue condition, StepPlace place)
    {
        if (condition.Operation == ModelOperation.BoolNot) return _values.Not(Known(condition.Arguments[0], place));
        for (StepPlace below = place; below.Above is { } above; below = above)
            if (above.Step is ChoiceStep choice && AnswerIn(choice.Condition, choice.First == below) is { } answer) return _values.Bool(answer);
        return condition;

        // When "a or b" is false both are, and when "a and b" is true.
        bool? AnswerIn(ModelValue asked, bool holds)
            => asked == condition ? holds : asked.Operation switch
            {
                ModelOperation.BoolNot => AnswerIn(asked.Arguments[0], !holds),
                ModelOperation.BoolAnd when holds => AnswerIn(asked.Arguments[0], true) ?? AnswerIn(asked.Arguments[1], true),
                ModelOperation.BoolOr when !holds => AnswerIn(asked.Arguments[0], false) ?? AnswerIn(asked.Arguments[1], false),
                _ => null,
            };
    }

    /// <summary>Goes one of two ways.</summary>
    private void Choose(ModelValue condition, int whenTrue, int whenFalse, CodeState state, StepPlace place)
    {
        condition = Known(condition, place);
        if (condition.Operation == ModelOperation.BoolNot)
        {
            condition = condition.Arguments[0];
            (whenTrue, whenFalse) = (whenFalse, whenTrue);
        }
        if (whenTrue == whenFalse || condition == _values.True) Jump(place, whenTrue, state);
        else if (condition == _values.False) Jump(place, whenFalse, state);
        else
        {
            state.ClearLocalEffects();
            StepPlace first = place.Below();
            StepPlace second = place.Below();
            // The jumps look at the choice that leads to them.
            place.Step = new ChoiceStep(condition, first, second);
            Jump(first, whenTrue, state);
            Jump(second, whenFalse, state);
        }
        FoldTests(place);
    }

    /// <summary>
    /// Two tests one after the other, of which each can lead to the same block with the same values, are one test with
    /// <c>and</c> or <c>or</c>. That is how the compiler writes these when it optimizes.
    /// </summary>
    private void FoldTests(StepPlace place)
    {
        // A place may have become part of the one above it before.
        while (place.Above is { Step: ChoiceStep outer } above && (outer.First == place || outer.Second == place) && place.Step is ChoiceStep inner)
        {
            bool isFirst = outer.First == place;
            StepPlace other = isFirst ? outer.Second : outer.First;
            ModelValue a = outer.Condition;
            ModelValue b = inner.Condition;
            (ModelValue Condition, StepPlace First, StepPlace Second)? folded =
                SameJump(inner.Second, other) ? isFirst
                    ? (_values.And(a, b), inner.First, inner.Second)
                    : (_values.Or(a, _values.Not(b)), inner.Second, inner.First)
                : SameJump(inner.First, other) ? isFirst
                    ? (_values.And(a, _values.Not(b)), inner.Second, inner.First)
                    : (_values.Or(a, b), inner.First, inner.Second)
                : null;
            if (folded is not var (condition, first, second)) return;
            if (condition.Operation == ModelOperation.BoolNot) (condition, first, second) = (condition.Arguments[0], second, first);
            if (condition == _values.True || condition == _values.False)
            {
                above.Step = (condition == _values.True ? first : second).Step;
                foreach (StepPlace next in above.Step.Places) next.MoveUnder(above);
            }
            else
            {
                above.Step = new ChoiceStep(condition, first, second);
                first.MoveUnder(above);
                second.MoveUnder(above);
            }
            place = above;
        }

        static bool SameJump(StepPlace x, StepPlace y)
            // One of two ways is followed before the other.
            => x.IsWritten && y.IsWritten && (x.Step is NextStep c && y.Step is NextStep d ? c.Loop == d.Loop && c.Arguments.SequenceEqual(d.Arguments)
                : x.Step is JumpStep a && y.Step is JumpStep b && a.Target == b.Target && a.State.IsSameAs(b.State));
    }

    /// <summary>For a branch with two ways, the condition under which it is taken. The operands are taken off the stack.</summary>
    private ModelValue? ConditionOf(CilInstruction instruction, CodeState state)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Brtrue or ILOpCode.Brtrue_s:
                return IsNotZero(Pop(state, instruction), state, instruction);
            case ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                return _values.Not(IsNotZero(Pop(state, instruction), state, instruction));
        }

        (ILOpCode Question, bool Negated)? asked = instruction.Operation switch
        {
            ILOpCode.Beq or ILOpCode.Beq_s => (ILOpCode.Ceq, false),
            ILOpCode.Bne_un or ILOpCode.Bne_un_s => (ILOpCode.Ceq, true),
            ILOpCode.Blt or ILOpCode.Blt_s => (ILOpCode.Clt, false),
            ILOpCode.Blt_un or ILOpCode.Blt_un_s => (ILOpCode.Clt_un, false),
            ILOpCode.Bgt or ILOpCode.Bgt_s => (ILOpCode.Cgt, false),
            ILOpCode.Bgt_un or ILOpCode.Bgt_un_s => (ILOpCode.Cgt_un, false),
            ILOpCode.Bge or ILOpCode.Bge_s => (ILOpCode.Clt, true),
            ILOpCode.Bge_un or ILOpCode.Bge_un_s => (ILOpCode.Clt_un, true),
            ILOpCode.Ble or ILOpCode.Ble_s => (ILOpCode.Cgt, true),
            ILOpCode.Ble_un or ILOpCode.Ble_un_s => (ILOpCode.Cgt_un, true),
            _ => null,
        };
        if (asked is not var (question, negated)) return null;
        ModelValue b = Pop(state, instruction);
        ModelValue a = Pop(state, instruction);
        // "Not less, or not a number" is the opposite of "less" for a double or float, while for whole numbers the opposite of each question is one of the same kind.
        if (negated && a.Type.IsFloating) question = question switch { ILOpCode.Clt => ILOpCode.Clt_un, ILOpCode.Clt_un => ILOpCode.Clt, ILOpCode.Cgt => ILOpCode.Cgt_un, ILOpCode.Cgt_un => ILOpCode.Cgt, _ => question };
        ModelValue answer = Compare(question, a, b, state, instruction);
        return negated ? _values.Not(answer) : answer;
    }

    private ModelValue IsNotZero(ModelValue value, CodeState state, CilInstruction instruction)
    {
        if (IsCharacters(value)) return _values.Not(_values.IsNull(value));
        if (!value.Type.IsBits) return _values.Bool(Exists(value, state, instruction));
        if (value.Type.Width > 64) throw Refuse("a test of an object", instruction);
        return _values.AsBool(value) ?? _values.Not(_values.Equal(value, _values.Literal(value.Type.Width, 0)));
    }

    private ModelValue Compare(ILOpCode question, ModelValue a, ModelValue b, CodeState state, CilInstruction instruction)
    {
        if (a == _null || b == _null)
        {
            ModelValue exists = IsNotZero(a == _null ? b : a, state, instruction);
            if (question is ILOpCode.Ceq) return _values.Not(exists);
            if (question is ILOpCode.Cgt_un && b == _null) return exists;
        }
        if (a.Type.IsFloating && b.Type == a.Type) return CompareReals(question, a, b);
        if (question is ILOpCode.Ceq && IsKnownType(a) && IsKnownType(b)) return _values.Bool(a == b);
        if (question is ILOpCode.Ceq && AreOfOtherTypes(a, b)) return _values.False;
        if (question is ILOpCode.Ceq && AsksForOneObject(a, b)) return _values.Bool(_isOne);
        if (!a.Type.IsBits || a.Type != b.Type || a.Type.Width > 64) throw Refuse("a comparison of objects", instruction);
        switch (question)
        {
            case ILOpCode.Ceq:
                return !(a.IsLiteral && b.IsLiteral) && _values.AsBool(a) is { } first && _values.AsBool(b) is { } second
                    ? _values.Equal(first, second) : _values.Equal(a, b);
            case ILOpCode.Clt:
                return _values.Compare(ModelOperation.SignedLess, a, b);
            case ILOpCode.Cgt:
                return _values.Compare(ModelOperation.SignedLess, b, a);
            case ILOpCode.Clt_un:
                return UnsignedLess(a, b);
            default:
                return UnsignedLess(b, a);
        }

        // "Greater than zero" is how the compiler asks whether a number is not zero.
        ModelValue UnsignedLess(ModelValue x, ModelValue y)
            => x.IsLiteral && x.Literal == 0 ? IsNotZero(y, state, instruction) : _values.Compare(ModelOperation.UnsignedLess, x, y);
    }

    /// <summary>Runs one instruction that is neither a branch nor an end.</summary>
    /// <param name="instruction">The instruction.</param>
    /// <param name="state">What the variables and the stack hold. It is changed.</param>
    /// <param name="place">Where steps are written, null to write none. Null afterwards when the instruction always fails.</param>
    /// <returns>False when there is a step to write and no place for it. The state is then of no use.</returns>
    private bool Execute(CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        _callIsHarmless = false;
        StepPlace? before = place;
        ModelValue?[]? variables = ChangesOnlyWhatItNames(instruction.Operation) ? null : [.. state.Arguments, .. state.Locals, .. state.Places];
        bool done = ExecuteCore(instruction, state, ref place);
        // What an instruction does beside its result is in the model: as a step, or as another value of a variable. Nobody knows of a new object, and a call of a method that only calculates is no such step.
        if ((place != before && !(_callIsHarmless && place?.Above == before && before?.Step is CallStep)) || (variables is not null && HasChanged(variables, state))) state.Effects++;
        return done;
    }

    private bool HasChanged(ModelValue?[] before, CodeState state)
    {
        for (int i = 0; i < state.VariableCount; i++)
        {
            ModelValue? known = i < before.Length ? before[i] : null;
            if (state.Variable(i) != known && (known is not null || i < FirstMade)) return true;
        }
        return false;
    }

    /// <summary>The instructions that change nothing but the stack and the variable that they name. Some of them can fail, which is a step.</summary>
    private static bool ChangesOnlyWhatItNames(ILOpCode operation) => operation is (>= ILOpCode.Nop and <= ILOpCode.Stloc_3) or ILOpCode.Ldarg_s or ILOpCode.Starg_s or ILOpCode.Ldloc_s or ILOpCode.Stloc_s
        or ILOpCode.Ldarg or ILOpCode.Starg or ILOpCode.Ldloc or ILOpCode.Stloc or ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s or (>= ILOpCode.Ldnull and <= ILOpCode.Pop)
        or (>= ILOpCode.Add and <= ILOpCode.Conv_u8) or ILOpCode.Ldstr or ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un;

    private bool ExecuteCore(CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        _givenBack = null;
        ILOpCode operation = instruction.Operation;
        if (_readonlyElement && operation != ILOpCode.Ldelema)
        {
            _readonlyElement = false;
            throw Refuse("the instruction readonly.", instruction);
        }
        if (UseOfNull(instruction, state, ref place) is { } ends) return ends;
        switch (operation)
        {
            case ILOpCode.Nop:
                return true;
            case ILOpCode.Dup:
            {
                ModelValue top = Peek(state, instruction);
                if (top == _begunText || top == _begunInvariantText || top == _begunMessage) throw Refuse(CopyOfInterpolation, instruction);
                if (state.HasEffect(1)) state.Effects++;
                Push(state, top);
                return true;
            }
            case ILOpCode.Pop:
                Pop(state, instruction);
                return true;

            case >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3:
                return LoadArgument(operation - ILOpCode.Ldarg_0);
            case ILOpCode.Ldarg or ILOpCode.Ldarg_s:
                return LoadArgument((int)instruction.Operand);
            case ILOpCode.Starg or ILOpCode.Starg_s:
                int argument = Variable((int)instruction.Operand, state.Arguments);
                // The place of the parameter stays what it is: whoever calls the method sees what was written there before.
                if (_parameters[argument].IsPlace && !CanBeGivenAnother(argument)) throw Refuse("a reference that is changed", instruction);
                state.Arguments[argument] = Narrow(state, Pop(state, instruction), _parameters[argument].Type, instruction);
                return true;
            case >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3:
                return LoadLocal(operation - ILOpCode.Ldloc_0);
            case ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                return LoadLocal((int)instruction.Operand);
            case >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3:
                return StoreLocal(operation - ILOpCode.Stloc_0);
            case ILOpCode.Stloc or ILOpCode.Stloc_s:
                return StoreLocal((int)instruction.Operand);

            case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8:
                // The operation codes are short numbers without a sign, so the difference is taken in longer ones.
                Push(state, _values.Literal(32, (ulong)((int)operation - (int)ILOpCode.Ldc_i4_0)));
                return true;
            case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s:
                Push(state, _values.Literal(32, (ulong)instruction.Operand));
                return true;
            case ILOpCode.Ldc_i8:
                Push(state, _values.Literal(64, (ulong)instruction.Operand));
                return true;
            case ILOpCode.Ldc_r8:
                Push(state, NumberInCode(ModelType.Double, (ulong)instruction.Operand, instruction));
                return true;
            case ILOpCode.Ldc_r4:
                Push(state, NumberInCode(ModelType.Single, (uint)instruction.Operand, instruction));
                return true;
            case ILOpCode.Ldind_r8 or ILOpCode.Ldelem_r8 or ILOpCode.Ldind_r4 or ILOpCode.Ldelem_r4:
            {
                ModelValue? from = operation is ILOpCode.Ldind_r8 or ILOpCode.Ldind_r4 ? Pop(state, instruction) : ElementPlace(state, instruction, ref place);
                if (from is null) return false;
                ModelValue number = Read(state, from, instruction);
                Push(state, number.Type == (operation is ILOpCode.Ldind_r8 or ILOpCode.Ldelem_r8 ? ModelType.Double : ModelType.Single) ? number : throw Refuse("a value of another size than its place", instruction));
                return true;
            }
            case ILOpCode.Stind_r8 or ILOpCode.Stelem_r8 or ILOpCode.Stind_r4 or ILOpCode.Stelem_r4:
            {
                ModelType size = operation is ILOpCode.Stind_r8 or ILOpCode.Stelem_r8 ? ModelType.Double : ModelType.Single;
                ModelValue number = Pop(state, instruction);
                ModelValue? into = operation is ILOpCode.Stind_r8 or ILOpCode.Stind_r4 ? Pop(state, instruction) : ElementPlace(state, instruction, ref place);
                if (into is null) return false;
                if (number.Type != size || TypeOfValueAt(into) != size) throw Refuse("a value of another size than its place", instruction);
                Write(state, into, number, instruction);
                return true;
            }
            case ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.Div or ILOpCode.Rem or ILOpCode.Neg when state.Stack.Count > 0 && state.Stack[^1].Type.IsFloating:
                CalculateReal(operation, state, instruction);
                return true;
            case ILOpCode.Conv_r4 or ILOpCode.Conv_r8 or ILOpCode.Conv_r_un:
                Push(state, ToReal(Pop(state, instruction), instruction));
                return true;

            case ILOpCode.Ldstr:
                Push(state, _values.Characters(_assembly.Metadata.GetUserString(System.Reflection.Metadata.Ecma335.MetadataTokens.UserStringHandle((int)instruction.Operand & 0xffffff))));
                return true;
            case ILOpCode.Ldnull:
                Push(state, _null);
                return true;
            case ILOpCode.Ldftn:
                Push(state, _values.Function(ModelType.Opaque, ResolveForDelegate(instruction), null));
                return true;
            case ILOpCode.Box:
                BoxValue(instruction, state);
                return true;
            case ILOpCode.Unbox_any:
                return UnboxValue(instruction, state, ref place);
            case ILOpCode.Isinst:
                TestType(instruction, state);
                return true;
            case ILOpCode.Castclass:
                return CastObject(instruction, state, ref place);

            case ILOpCode.Ldarga or ILOpCode.Ldarga_s:
            {
                int number = Variable((int)instruction.Operand, state.Arguments);
                if ((_parameters[number].IsPlace && CodeTypes.ElementOfSpan(_parameters[number].Type) is null && CodeTypes.ElementOfMemory(_parameters[number].Type) is null) || IsOptional(_parameters[number])) throw Refuse("a reference to a reference", instruction);
                Push(state, _values.Address(new ModelPlace(number, [])));
                return true;
            }
            case ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                Push(state, _values.Address(new ModelPlace(_parameters.Count + Variable((int)instruction.Operand, state.Locals), [])));
                return true;
            case ILOpCode.Ldfld:
            {
                ModelValue from = Pop(state, instruction);
                ModelPlace? whole = from.Place;
                if (whole is not null) from = Read(state, from, instruction);
                else FollowValue(from, instruction);
                (int number, ModelField field) = FieldAt(from.Type, instruction);
                if (field.Type.IsOptional && !field.Type.LeadsToReference) Push(state, _values.Part(from, number));
                else if (!field.Type.LeadsToReference) Push(state, Widen(_values.Part(from, number), field.Code!, instruction));
                else PushReference((whole ?? throw Refuse("an array or object in a copied struct", instruction)).Below(number), instruction, state);
                return true;
            }
            case ILOpCode.Ldflda:
            {
                ModelValue from = Pop(state, instruction);
                if (from.Place is null && from.Type.CanBeNull)
                {
                    // For a call of a method of the field. No instruction can write there.
                    FollowValue(from, instruction);
                    (int part, ModelField read) = FieldAt(from.Type, instruction);
                    if (read.Type.IsOptional || (read.Type.CanBeNull && (read.Code is null || CodeTypes.ElementOfMemory(read.Code) is null))) throw Refuse("a reference to a reference", instruction);
                    _readOnly.Add(MadeAt(instruction, state));
                    Make(_values.Part(from, part), read.Code!, instruction, state);
                    return true;
                }
                ModelPlace whole = PlaceOf(from, instruction);
                (int number, ModelField field) = FieldAt(Read(state, from, instruction).Type, instruction);
                if (field.Type.IsOptional || (field.Type.CanBeNull && (field.Code is null || CodeTypes.ElementOfMemory(field.Code) is null))) throw Refuse("a reference to a reference", instruction);
                Push(state, _values.Address(whole.Below(number)));
                return true;
            }
            case ILOpCode.Stfld:
            {
                ModelValue value = Pop(state, instruction);
                ModelValue into = Pop(state, instruction);
                ModelPlace whole = PlaceOf(into, instruction);
                if (_readOnly.Contains(whole.Variable)) throw Refuse("a change in an object that does not change", instruction);
                ModelType changed = Read(state, into, instruction).Type;
                (int number, ModelField field) = FieldAt(changed, instruction);
                RequireNotFinished(whole, changed, field, instruction);
                if (field.Type.LeadsToReference) SetReference(whole.Below(number), field.Type, field.Name, value, instruction, state);
                else if (field.Type.IsOptional && value == _null) Write(state, _values.Address(whole.Below(number)), _values.None(field.Type), instruction);
                else if (field.Type.IsOptional && value.Type == field.Type) Write(state, _values.Address(whole.Below(number)), value, instruction);
                else if (field.Type.IsOptional)
                {
                    value = Narrow(state, value, field.Code!, instruction);
                    RequireThere(value, state, instruction);
                    Write(state, _values.Address(whole.Below(number).Below(0)), value, instruction);
                }
                else Write(state, _values.Address(whole.Below(number)), value == _null && field.Type.CanBeNull ? NullOf(field.Type, field.Name) : Narrow(state, value, field.Code!, instruction), instruction);
                return true;
            }
            case ILOpCode.Ldsfld or ILOpCode.Ldsflda:
                ReadStatic(instruction, state);
                return true;
            case ILOpCode.Ldtoken:
                ReadToken(instruction, state);
                return true;
            case ILOpCode.Ldobj or ILOpCode.Stobj when IsInterpolatedStringHandler(NamedType()):
                throw Refuse(CopyOfInterpolation, instruction);
            case ILOpCode.Ldobj or ILOpCode.Stobj when CodeTypes.ElementOfSpan(NamedType()) is not null:
                throw Refuse("a reference to a span", instruction);
            case ILOpCode.Ldobj or ILOpCode.Stobj when CodeTypes.ElementOfMemory(NamedType()) is not null:
                throw Refuse("a reference to a Memory", instruction);
            case ILOpCode.Initobj when CodeTypes.ElementOfSpan(NamedType()) is not null || CodeTypes.ElementOfMemory(NamedType()) is not null:
                MakeEmpty(NamedType(), instruction, state);
                return true;
            case ILOpCode.Ldobj:
            {
                ModelValue from = Pop(state, instruction);
                ModelValue there = ReadAs(NamedType(), from);
                // What is read is the reference, and the content of the object would be a copy of it.
                if (there.Type.LeadsToReference) throw Refuse("a reference to a reference", instruction);
                Push(state, Widen(there, TypeAt(from, instruction), instruction));
                return true;
            }
            case ILOpCode.Stobj:
            {
                ModelValue value = Pop(state, instruction);
                ModelValue into = Pop(state, instruction);
                ModelType type = TypeOf(NamedType(), instruction);
                if (type != TypeOfValueAt(into)) throw Refuse("a value of another type than its place", instruction);
                // The place would have another object, and not another content.
                if (type.LeadsToReference) throw Refuse("a reference to a reference", instruction);
                Write(state, into, Narrow(state, value, TypeAt(into, instruction), instruction), instruction);
                return true;
            }
            case ILOpCode.Initobj:
            {
                ModelValue into = Pop(state, instruction);
                ModelType type = TypeOf(NamedType(), instruction);
                if (type != TypeOfValueAt(into)) throw Refuse("a value of another type than its place", instruction);
                if (type.CanBeNull || (type.HasReferences && HoldersOf(into.Place!, state))) throw Refuse("a struct with an array or object that is cleared", instruction);
                Write(state, into, Nothing(type), instruction);
                return true;
            }
            case ILOpCode.Ldind_i1 or ILOpCode.Ldind_u1 or ILOpCode.Ldind_i2 or ILOpCode.Ldind_u2 or ILOpCode.Ldind_i4 or ILOpCode.Ldind_u4 or ILOpCode.Ldind_i8:
                return Load(Pop(state, instruction));
            case ILOpCode.Stind_i1 or ILOpCode.Stind_i2 or ILOpCode.Stind_i4 or ILOpCode.Stind_i8:
            {
                ModelValue value = Pop(state, instruction);
                return Store(Pop(state, instruction), value);
            }

            case ILOpCode.Ldind_ref:
            {
                ModelValue text = Read(state, Pop(state, instruction), instruction);
                Push(state, IsCharacters(text) ? text : throw Refuse($"the instruction {instruction.Name}", instruction));
                return true;
            }
            case ILOpCode.Stind_ref:
            {
                ModelValue value = Pop(state, instruction);
                return StoreText(Pop(state, instruction), value);
            }

            case ILOpCode.Newarr:
            {
                CilType named = NamedType();
                if (_inThrowOnly && TryNewFormatArray(named, instruction, state)) return true;
                ModelType element = TypeOf(named, instruction);
                if (element.HasReferences || element.BeginsWithNull) throw Refuse("a new array of objects", instruction);
                ModelValue length = PopNumber(state, instruction);
                if (length.Type != ModelType.Bits32) throw Refuse("an array with a length of another size", instruction);
                if (!(length.IsLiteral && length.Literal <= int.MaxValue)
                    && !Fails(_values.Compare(ModelOperation.SignedLess, length, _values.Literal(32, 0)), "System.OverflowException", ref place)) return false;
                Make(_values.NewArray(element, length), new CilType(CilTypeKind.Array, named.Text + "[]") { Element = named }, instruction, state);
                return true;
            }
            case ILOpCode.Ldlen:
            {
                ModelValue content = Read(state, Pop(state, instruction), instruction);
                if (content.Type.Kind != ModelTypeKind.Array) throw Refuse("the length of something else than an array", instruction);
                // The length fits into 31 bits, so it is the same number with the size that this instruction gives.
                Push(state, _values.Length(content));
                return true;
            }
            case ILOpCode.Readonly:
                _readonlyElement = true;
                return true;
            case ILOpCode.Ldelema:
            {
                bool isReadOnly = _readonlyElement;
                _readonlyElement = false;
                if (!isReadOnly) RequireExactArrayBelow(state, 1);
                if (ElementPlace(state, instruction, ref place) is not { } element) return false;
                if (TypeAt(element, instruction).IsReference) throw Refuse("a reference to a reference", instruction);
                Push(state, element);
                return true;
            }
            case ILOpCode.Ldelem or ILOpCode.Ldelem_ref or ILOpCode.Ldelem_i1 or ILOpCode.Ldelem_u1 or ILOpCode.Ldelem_i2 or ILOpCode.Ldelem_u2 or ILOpCode.Ldelem_i4 or ILOpCode.Ldelem_u4 or ILOpCode.Ldelem_i8:
            {
                if (ElementPlace(state, instruction, ref place) is not { } element) return false;
                if (operation == ILOpCode.Ldelem_ref)
                {
                    PushElement(state, element, instruction);
                    return true;
                }
                if (operation != ILOpCode.Ldelem) return Load(element);
                if (TypeAt(element, instruction).IsReference)
                {
                    if (TypeOf(NamedType(), instruction) != TypeOf(TypeAt(element, instruction), instruction)) throw Refuse("a value of another type than its place", instruction);
                    PushElement(state, element, instruction);
                    return true;
                }
                Push(state, Widen(ReadAs(NamedType(), element), TypeAt(element, instruction), instruction));
                return true;
            }
            case ILOpCode.Stelem or ILOpCode.Stelem_ref or ILOpCode.Stelem_i1 or ILOpCode.Stelem_i2 or ILOpCode.Stelem_i4 or ILOpCode.Stelem_i8:
            {
                if (operation == ILOpCode.Stelem_ref && _inThrowOnly && TryStoreFormatArray(instruction, state)) return true;
                ModelValue value = Pop(state, instruction);
                if (operation == ILOpCode.Stelem) RequireExactArrayBelow(state, 1);
                if (operation == ILOpCode.Stelem_ref && IsStoredAsPart(value, state)) return true;
                if (ElementPlace(state, instruction, ref place) is not { } element) return false;
                if (operation == ILOpCode.Stelem_ref) return StoreText(element, value);
                if (operation != ILOpCode.Stelem) return Store(element, value);
                if (TypeOf(NamedType(), instruction) != TypeOfValueAt(element)) throw Refuse("a value of another type than its place", instruction);
                Write(state, element, Narrow(state, value, TypeAt(element, instruction), instruction), instruction);
                return true;
            }

            case ILOpCode.Ceq or ILOpCode.Clt or ILOpCode.Clt_un or ILOpCode.Cgt or ILOpCode.Cgt_un:
            {
                ModelValue b = Pop(state, instruction);
                ModelValue a = Pop(state, instruction);
                Push(state, _values.FromBool(Compare(operation, a, b, state, instruction)));
                return true;
            }

            case ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor:
            {
                (ModelValue a, ModelValue b) = PopPair(state, instruction);
                Push(state, BitwiseOfBools(operation, a, b) ?? _values.Binary(operation switch
                {
                    ILOpCode.Add => ModelOperation.Add,
                    ILOpCode.Sub => ModelOperation.Subtract,
                    ILOpCode.Mul => ModelOperation.Multiply,
                    ILOpCode.And => ModelOperation.And,
                    ILOpCode.Or => ModelOperation.Or,
                    _ => ModelOperation.Xor,
                }, a, b));
                return true;
            }

            case ILOpCode.Add_ovf or ILOpCode.Add_ovf_un or ILOpCode.Sub_ovf or ILOpCode.Sub_ovf_un or ILOpCode.Mul_ovf or ILOpCode.Mul_ovf_un:
            {
                (ModelValue a, ModelValue b) = PopPair(state, instruction);
                return CalculateChecked(operation, a, b, state, ref place);
            }

            case ILOpCode.Div or ILOpCode.Div_un or ILOpCode.Rem or ILOpCode.Rem_un:
            {
                (ModelValue a, ModelValue b) = PopPair(state, instruction);
                return Divide(operation, a, b, state, ref place);
            }

            case ILOpCode.Neg or ILOpCode.Not:
            {
                ModelValue a = PopNumber(state, instruction);
                Push(state, _values.Unary(operation == ILOpCode.Neg ? ModelOperation.Negate : ModelOperation.Complement, a));
                return true;
            }

            case ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un:
            {
                ModelValue by = PopNumber(state, instruction);
                ModelValue a = PopNumber(state, instruction);
                if (by.Type != ModelType.Bits32) throw Refuse("a shift by a number of another size", instruction);
                // By how much the processor shifts then is not defined. The compiler of C# never leaves it open.
                int most = a.Type.Width - 1;
                bool fits = by.IsLiteral ? by.Literal <= (uint)most
                    : by.Operation == ModelOperation.And && by.Arguments.Any(x => x.IsLiteral && x.Literal <= (uint)most);
                if (!fits) throw Refuse("a shift by a number of bits that may be too large", instruction);
                Push(state, _values.Shift(operation switch
                {
                    ILOpCode.Shl => ModelOperation.ShiftLeft,
                    ILOpCode.Shr => ModelOperation.SignedShiftRight,
                    _ => ModelOperation.UnsignedShiftRight,
                }, a, by));
                return true;
            }

            case ILOpCode.Conv_u:
                SizeOfMemory(instruction, state);
                return true;
            case ILOpCode.Localloc:
                NewMemory(instruction, state);
                return true;
            case ILOpCode.Newobj:
                return NewObject(instruction, state, ref place);
            case ILOpCode.Constrained:
                _constrained = CilMethod.TypeAt(_assembly, Token(instruction), _method.Context);
                if (!_blocks.After(instruction.Offset).Take(1).Any(static n => CilStack.TakesType(n.Operation))) throw Refuse(CilStack.NothingTakesType, instruction);
                return true;
            case ILOpCode.Call or ILOpCode.Callvirt:
                return Call(instruction, state, ref place);
        }

        if (ConversionOf(operation) is { } conversion) return Convert(conversion, instruction, state, ref place);
        throw Refuse($"the instruction {instruction.Name}", instruction);

        bool Load(ModelValue address)
        {
            (int width, bool signed) = operation switch
            {
                ILOpCode.Ldind_i1 or ILOpCode.Ldelem_i1 => (8, true),
                ILOpCode.Ldind_u1 or ILOpCode.Ldelem_u1 => (8, false),
                ILOpCode.Ldind_i2 or ILOpCode.Ldelem_i2 => (16, true),
                ILOpCode.Ldind_u2 or ILOpCode.Ldelem_u2 => (16, false),
                ILOpCode.Ldind_i4 or ILOpCode.Ldind_u4 or ILOpCode.Ldelem_i4 or ILOpCode.Ldelem_u4 => (32, true),
                _ => (64, true),
            };
            ModelValue number = Read(state, address, instruction);
            RequireSize(number.Type, width);
            Push(state, number.Type == ModelType.Bool ? _values.FromBool(number) : _values.Resize(number, Math.Max(width, 32), signed));
            return true;
        }

        bool Store(ModelValue address, ModelValue value)
        {
            RequireSize(TypeOfValueAt(address), operation switch
            {
                ILOpCode.Stind_i1 or ILOpCode.Stelem_i1 => 8,
                ILOpCode.Stind_i2 or ILOpCode.Stelem_i2 => 16,
                ILOpCode.Stind_i4 or ILOpCode.Stelem_i4 => 32,
                _ => 64,
            });
            Write(state, address, Narrow(state, value, TypeAt(address, instruction), instruction), instruction);
            return true;
        }

        // A place for a text can have nothing else, since no type is derived from string.
        bool StoreText(ModelValue address, ModelValue value)
        {
            if (TypeOfValueAt(address) != ModelType.Characters) throw Refuse($"the instruction {instruction.Name}", instruction);
            Write(state, address, Narrow(state, value, TypeAt(address, instruction), instruction), instruction);
            return true;
        }

        // The array that an instruction is about, below its other values on the stack.
        void RequireExactArrayBelow(CodeState now, int below)
        {
            if (now.Stack.Count > below && now.Stack[^(below + 1)] is { Place: not null } array && Read(now, array, instruction) is { Type.Kind: ModelTypeKind.Array } content) RequireExactArray(array, content, instruction);
        }

        CilType NamedType()
        {
            try
            {
                return CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, Token(instruction), _method.Context));
            }
            catch (NotModeledException problem)
            {
                throw Refuse(problem.Construct, instruction);
            }
        }

        ModelType TypeOfValueAt(ModelValue address) => this.TypeOfValueAt(address, instruction);

        ModelValue ReadAs(CilType type, ModelValue address)
        {
            ModelValue value = Read(state, address, instruction);
            return value.Type == TypeOf(type, instruction) ? value : throw Refuse("a value of another type than its place", instruction);
        }

        void RequireSize(ModelType type, int width)
        {
            if ((!type.IsBits && type != ModelType.Bool) || (type == ModelType.Bool ? 8 : type.Width) != width) throw Refuse("a value of another size than its place", instruction);
        }

        bool LoadArgument(int number)
        {
            Variable(number, state.Arguments);
            Push(state, Widen(state.Arguments[number]!, _parameters[number].Type, instruction));
            return true;
        }

        bool LoadLocal(int number)
        {
            Variable(number, state.Locals);
            if (state.LocalHasEffect[number]) state.Effects++;
            if (IsInterpolatedStringHandler(_localTypes[number])) throw Refuse(CopyOfInterpolation, instruction);
            ModelValue? there = state.Locals[number];
            // .NET makes every variable empty before the method begins. For an array that is null, and a span or a Memory has no elements then. In C# nobody reads one before it is written, and
            // for other languages there is no model.
            if (there is null || (there == _null && CodeTypes.ElementShown(_localTypes[number]) is not null)) throw Refuse("a variable that is read before it is written", instruction);
            Push(state, Widen(there, _localTypes[number], instruction));
            return true;
        }

        bool StoreLocal(int number)
        {
            Variable(number, state.Locals);
            state.LocalHasEffect[number] = state.Stack.Count > 0 && state.HasEffect(1);
            ModelValue value = Pop(state, instruction);
            if (_localTypes[number].IsPlace && value.Place is { Path.IsEmpty: false } && IsMemoryAt(value, instruction)) throw Refuse("a reference to a Memory", instruction);
            if (TryStoreMessageHandler(number, value, state)) return true;
            // What is put together for a text is nowhere read as a value.
            if (value == _begunText && IsInterpolatedStringHandler(_localTypes[number]))
            {
                BeginText(number, state);
                return true;
            }
            // A query that has no end yet, and an exception (or null in an exception local), stay what they are.
            bool isQuery = value.Pipeline is not null && ElementOfQuery(_localTypes[number]) is not null;
            bool isException = (value.Type.Kind == ModelTypeKind.Exception && _localTypes[number].IsReference)
                || (value == _null && IsExceptionType(_localTypes[number]));
            state.Locals[number] = isQuery || isException || IsNewOfAnotherClass(value, _localTypes[number], state) ? value : Narrow(state, value, _localTypes[number], instruction);
            return true;
        }

        int Variable(int number, ModelValue?[] of)
            => number < of.Length ? number : throw Refuse("a variable that does not exist", instruction);
    }

    /// <summary>A step that ends the method with an exception when a condition holds.</summary>
    private bool Fails(ModelValue condition, string exception, ref StepPlace? place)
    {
        if (condition == _values.False) return true;
        if (place is null) return false;
        condition = Known(condition, place);
        if (condition == _values.False) return true;
        if (condition == _values.True)
        {
            Raise(exception, place);
            place = null;
            return true;
        }

        StepPlace fails = place.Below();
        StepPlace rest = place.Below();
        place.Step = condition.Operation == ModelOperation.BoolNot
            ? new ChoiceStep(condition.Arguments[0], rest, fails) : new ChoiceStep(condition, fails, rest);
        Raise(exception, fails);
        place = rest;
        return true;
    }

    private ModelValue? BitwiseOfBools(ILOpCode operation, ModelValue a, ModelValue b)
    {
        if (operation is ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul || (a.IsLiteral && b.IsLiteral)) return null;
        if (_values.AsBool(a) is not { } first || _values.AsBool(b) is not { } second || a.Type != b.Type) return null;
        // A `long` can be 1 or 0 because of a condition, too, and it stays as wide as it is.
        return _values.Resize(_values.FromBool(operation switch
        {
            ILOpCode.And => _values.And(first, second),
            ILOpCode.Or => _values.Or(first, second),
            _ => _values.Not(_values.Equal(first, second)),
        }), a.Type.Width, signed: false);
    }

    // ---- arithmetic that can fail ---------------------------------------------------------

    /// <summary>An addition, subtraction or multiplication that ends the method when the result does not fit.</summary>
    private bool CalculateChecked(ILOpCode operation, ModelValue a, ModelValue b, CodeState state, ref StepPlace? place)
    {
        (ModelOperation compute, ModelOperation overflows) = operation switch
        {
            ILOpCode.Add_ovf => (ModelOperation.Add, ModelOperation.SignedAddOverflows),
            ILOpCode.Add_ovf_un => (ModelOperation.Add, ModelOperation.UnsignedAddOverflows),
            ILOpCode.Sub_ovf => (ModelOperation.Subtract, ModelOperation.SignedSubtractOverflows),
            ILOpCode.Sub_ovf_un => (ModelOperation.Subtract, ModelOperation.UnsignedSubtractOverflows),
            ILOpCode.Mul_ovf => (ModelOperation.Multiply, ModelOperation.SignedMultiplyOverflows),
            _ => (ModelOperation.Multiply, ModelOperation.UnsignedMultiplyOverflows),
        };
        Push(state, _values.Binary(compute, a, b));
        return Fails(_values.Compare(overflows, a, b), "System.OverflowException", ref place);
    }

    private bool Divide(ILOpCode operation, ModelValue a, ModelValue b, CodeState state, ref StepPlace? place)
    {
        bool signed = operation is ILOpCode.Div or ILOpCode.Rem;
        Push(state, _values.Binary(operation switch
        {
            ILOpCode.Div => ModelOperation.SignedDivide,
            ILOpCode.Div_un => ModelOperation.UnsignedDivide,
            ILOpCode.Rem => ModelOperation.SignedRemainder,
            _ => ModelOperation.UnsignedRemainder,
        }, a, b));
        if (!Fails(_values.Equal(b, _values.Literal(b.Type.Width, 0)), "System.DivideByZeroException", ref place)) return false;
        // The smallest number divided by -1 has no result. A constant that is not -1 cannot lead there.
        bool isMinusOne = b.IsLiteral && b == _values.Literal(b.Type.Width, UInt128.MaxValue);
        if (!signed || place is null || (b.IsLiteral && !isMinusOne)) return true;
        return Fails(_values.Compare(ModelOperation.SignedDivideOverflows, a, b), "System.OverflowException", ref place);
    }

    // ---- conversions ----------------------------------------------------------------------

    /// <param name="Width">How many bits the result has.</param>
    /// <param name="Signed">Whether the result is a signed number.</param>
    /// <param name="Checked">Whether a number that does not fit is an error.</param>
    /// <param name="FromUnsigned">Whether the number that is converted is taken as unsigned.</param>
    private sealed record Conversion(int Width, bool Signed, bool Checked = false, bool FromUnsigned = false);

    private static Conversion? ConversionOf(ILOpCode operation) => operation switch
    {
        ILOpCode.Conv_i1 => new(8, true),
        ILOpCode.Conv_u1 => new(8, false),
        ILOpCode.Conv_i2 => new(16, true),
        ILOpCode.Conv_u2 => new(16, false),
        ILOpCode.Conv_i4 => new(32, true),
        ILOpCode.Conv_u4 => new(32, false),
        ILOpCode.Conv_i8 => new(64, true),
        ILOpCode.Conv_u8 => new(64, false),
        ILOpCode.Conv_ovf_i1 => new(8, true, true),
        ILOpCode.Conv_ovf_u1 => new(8, false, true),
        ILOpCode.Conv_ovf_i2 => new(16, true, true),
        ILOpCode.Conv_ovf_u2 => new(16, false, true),
        ILOpCode.Conv_ovf_i4 => new(32, true, true),
        ILOpCode.Conv_ovf_u4 => new(32, false, true),
        ILOpCode.Conv_ovf_i8 => new(64, true, true),
        ILOpCode.Conv_ovf_u8 => new(64, false, true),
        ILOpCode.Conv_ovf_i1_un => new(8, true, true, true),
        ILOpCode.Conv_ovf_u1_un => new(8, false, true, true),
        ILOpCode.Conv_ovf_i2_un => new(16, true, true, true),
        ILOpCode.Conv_ovf_u2_un => new(16, false, true, true),
        ILOpCode.Conv_ovf_i4_un => new(32, true, true, true),
        ILOpCode.Conv_ovf_u4_un => new(32, false, true, true),
        ILOpCode.Conv_ovf_i8_un => new(64, true, true, true),
        ILOpCode.Conv_ovf_u8_un => new(64, false, true, true),
        _ => null,
    };

    private bool Convert(Conversion to, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (state.Stack.Count > 0 && state.Stack[^1].Type is { IsFloating: true } type)
        {
            if (to is not { Signed: true, Checked: false, Width: 32 or 64 }) throw Refuse($"the instruction {instruction.Name} with a {(type == ModelType.Double ? "double" : "float")}", instruction);
            Push(state, _values.Calculate(RealFunction.Of(type, to.Width == 32 ? "toInt32" : "toInt64"), Pop(state, instruction)));
            return true;
        }
        ModelValue a = PopNumber(state, instruction);
        // To more bits: conv.i8 repeats the sign, conv.u8 does not. A checked conversion goes by what the number was.
        ModelValue number = _values.Resize(a, to.Width, to.Checked ? !to.FromUnsigned : to.Signed);
        // On the stack a short number has 32 bits again.
        Push(state, _values.Resize(number, Math.Max(to.Width, 32), to.Signed));
        return !to.Checked || Fails(_values.Not(Fits(to, a, number)), "System.OverflowException", ref place);
    }

    /// <summary>Whether a number is one that the type of a conversion has.</summary>
    /// <param name="to">The conversion.</param>
    /// <param name="a">The number before.</param>
    /// <param name="number">The converted one.</param>
    private ModelValue Fits(Conversion to, ModelValue a, ModelValue number)
    {
        int from = a.Type.Width;
        if (!to.FromUnsigned && (to.Signed || to.Width < from))
        {
            // It fits when the way back gives the same number.
            return to.Width >= from ? _values.True : _values.Equal(_values.Resize(number, from, to.Signed), a);
        }
        if (!to.FromUnsigned) return _values.Not(_values.Compare(ModelOperation.SignedLess, a, _values.Literal(from, 0)));
        if (to.Signed && to.Width <= from) return _values.Compare(ModelOperation.UnsignedLess, a, _values.Literal(from, UInt128.One << (to.Width - 1)));
        return to.Width >= from ? _values.True : _values.Equal(_values.Resize(number, from, signed: false), a);
    }

    // ---- exceptions and calls -------------------------------------------------------------

    private bool NewObject(CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilMethod constructor = Resolve(instruction);
        if (!constructor.IsConstructor) throw Refuse("a new object without a constructor", instruction);
        FitArguments(constructor, state, instruction);
        if (CodeTypes.IsDelegate(constructor.Assembly, constructor.DeclaringType)) return NewDelegate(constructor, instruction, state, ref place);
        // The runtime calls it while this method goes on, or later, and it can write to anything that the object has.
        if (!CodeTypes.IsStruct(constructor.Assembly, constructor.DeclaringType) && constructor.Assembly.HasFinalizer(constructor.DeclaringType)) throw Refuse("an object with a finalizer", instruction);
        if (IsForVariables(constructor))
        {
            Make(Nothing(CodeTypes.OfThis(constructor)), constructor.Parameters[0].Type, instruction, state);
            return true;
        }
        if (_open is not null && constructor.TypeName == "System.Random")
        {
            for (int i = 0; i < constructor.Signature.ParameterTypes.Length; i++) Pop(state, instruction);
            Push(state, _opaque);
            return true;
        }
        if (NewText(constructor, instruction, state, ref place) is { } text) return text;
        if (NewThrowMessageHandler(constructor, instruction, state) || NewInterpolation(constructor, instruction, state)) return true;
        if (IsDecimal(constructor)) return NewDecimal(constructor, instruction, state);
        if (IsWide(constructor)) return NewWide(constructor, instruction, state);
        if (IsBigInteger(constructor)) return NewBigInteger(constructor, instruction, state, ref place);
        if (CodeTypes.ElementOfSpan(constructor.Parameters[0].Type) is not null) return NewSpan(constructor, instruction, state, ref place);
        if (CodeTypes.ElementOfMemory(constructor.Parameters[0].Type) is not null) return NewMemoryValue(constructor, instruction, state, ref place);
        if (CodeTypes.ElementOfList(constructor.Parameters[0].Type) is { } listed) return NewList(constructor, listed, instruction, state, ref place);
        if (IsDictionary(constructor, instruction)) return NewList(constructor, null, instruction, state, ref place);
        if (!CodeTypes.IsStruct(constructor.Assembly, constructor.DeclaringType)
            && IsExceptionType(constructor.Assembly, constructor.DeclaringType))
            return NewException(constructor, instruction, state);
        return Call(constructor, true, instruction, state, ref place);
    }

    private bool Call(CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType? constrained = _constrained;
        _constrained = null;
        if (place is not null) _calls.Add(instruction.Offset);
        if (constrained is not null && (CallOfConstrainedEnumHasFlag(constrained, instruction, state) is true || CallOfWrittenEnum(constrained, instruction, state))) return true;
        CilMethod callee;
        try
        {
            callee = constrained is { } type ? CilMethod.ResolveIn(type, _assembly, Token(instruction), _method.Context)
                : CilMethod.Resolve(_assembly, Token(instruction), _method.Context);
            _assembly.Library.LoadedTypes.Require(callee);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
        bool isOfValue = constrained is not null;
        // .NET looks at the types of all that is given before anything runs, so this comes before the question about null.
        FitArguments(callee, state, instruction);
        if (instruction.Operation == ILOpCode.Callvirt && !isOfValue && !callee.IsStatic && IsNullAt(callee.Signature.ParameterTypes.Length, state))
        {
            if (place is null) return false;
            RequireNoOrderWithNull(callee, instruction, state);
            return Fails(_values.True, "System.NullReferenceException", ref place);
        }
        if (CallOfTest(callee, instruction, state, ref place) is { } asked) return asked;
        if ((CallOfTypeObject(callee, instruction, state) ?? CallOfNullQuestion(callee, instruction, state) ?? CallOfEnumHasFlag(callee, instruction, state) ?? CallOfKnownType(callee, instruction, state, ref place)) is { } answered) return answered;
        if (CallOfMessage(callee, instruction, state) || CallOfThrowMessage(callee, instruction, state, place) || CallOfInterpolation(callee, instruction, state) || CallOfWrittenNumber(callee, instruction, state)
            || CallOfCulture(callee, instruction, state) || CallOfReferenceQuestion(callee, state))
            return true;
        // Every object begins with this call, and it does nothing. Another library can have a class of the same name.
        if (callee is { TypeName: "System.Object", IsConstructor: true, Assembly.Name: "System.Private.CoreLib" })
        {
            Pop(state, instruction);
            return true;
        }
        // A variable gets its first value from a constructor that is called on its place.
        if (callee.IsConstructor && (IsDecimal(callee) || IsWide(callee) || IsBigInteger(callee)))
        {
            if (IsDecimal(callee)) NewDecimal(callee, instruction, state);
            else if (!IsBigInteger(callee)) NewWide(callee, instruction, state);
            else if (!NewBigInteger(callee, instruction, state, ref place)) return false;
            ModelValue number = Pop(state, instruction);
            Write(state, Pop(state, instruction), number, instruction);
            return true;
        }
        if (callee is { TypeName: "System.Runtime.CompilerServices.RuntimeHelpers", Name: "InitializeArray" } && callee.Assembly.Name == "System.Private.CoreLib")
        {
            InitializeArray(instruction, state);
            return true;
        }
        // The runtime has one such array for each type. Nobody can write to it, and whether two arrays are one is never asked in a model.
        if (callee is { TypeName: "System.Array", Name: "Empty", TypeArguments: [var element] } && callee.Assembly.Name == "System.Private.CoreLib")
        {
            Make(_values.EmptyArray(TypeOf(element, instruction)), callee.Signature.ReturnType, instruction, state);
            NoteExactType(state);
            return true;
        }
        // Its only question is whether its first argument is null.
        if (callee is { TypeName: "System.ArgumentNullException", Name: "ThrowIfNull" } && callee.Assembly.Name == "System.Private.CoreLib" && IsNullAt(1, state)) return Fails(_values.True, "System.ArgumentNullException", ref place);
        if (callee is { TypeName: "System.ArgumentNullException", Name: "ThrowIfNull" } && callee.Assembly.Name == "System.Private.CoreLib" && state.Stack.Count >= 2 && (state.Stack[^2].Place is not null || state.Stack[^2].Type.CanBeNull || IsFunction(state.Stack[^2]) || IsKnownType(state.Stack[^2])))
        {
            Pop(state, instruction);
            if (!Exists(Pop(state, instruction), state, instruction)) throw Refuse("a reference that is null", instruction);
            return true;
        }
        if (CallOfSpan(callee, instruction, state, ref place) is { } seen) return seen;
        if (CallOfPath(callee, instruction, state, ref place) is { } path) return path;
        if (CallOfAsciiInvariant(callee, instruction, state, ref place) is { } asciiChar) return asciiChar;
        if (CallOfBinaryPrimitives(callee, instruction, state, ref place) is { } binary) return binary;
        RequireCountInOrder(callee, instruction, state);
        if (CallOfText(callee, instruction, state, ref place) is { } read) return read;
        if (CallOfArray(callee, instruction, state, ref place) is { } copied) return copied;
        if (CallOfDelegate(callee, instruction, state, ref place) is { } called) return called;
        if (CallOfLinq(callee, instruction, state, ref place) is { } walked) return walked;
        if (CallOfKnownConstant(callee, instruction, state) is { } isAsked) return isAsked;
        if (CallOfDateTime(callee, instruction, state, ref place) is { } date) return date;
        if ((CallOfList(callee, instruction, state, ref place) ?? CallOfDictionary(callee, instruction, state, ref place) ?? CallOfComparer(callee, instruction, state, ref place) ?? CallOfReals(callee, instruction, state, ref place) ?? CallOfWide(callee, instruction, state, ref place) ?? CallOfBits(callee, instruction, state) ?? CallOfLetters(callee, instruction, state) ?? CallOfBigInteger(callee, instruction, state, ref place)) is { } done) return done;
        if (CallOfInterface(callee, instruction, state) is { } known) return known;
        // Nothing is derived from a struct, which generic code calls in this way too, nor from a last class.
        if (instruction.Operation == ILOpCode.Callvirt && callee.IsOverridable) callee = Overriding(callee, instruction, state);
        if (!callee.IsConstructor && IsExceptionType(callee.Signature.ReturnType))
            // Such a call was followed before it came here, unless only the method that runs says what it gives.
            return place is null ? false : throw Refuse("an exception from a method that says less", instruction);
        return Call(callee, false, instruction, state, ref place);
    }

    /// <param name="callee">The method that is called.</param>
    /// <param name="isNew">Whether a constructor is called for a new value or object, which is then on the stack.</param>
    /// <param name="instruction">The call.</param>
    /// <param name="state">What the variables and the stack hold. It is changed.</param>
    /// <param name="place">Where steps are written, null to write none.</param>
    private bool Call(CilMethod callee, bool isNew, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        IReadOnlyList<CodeParameter> parameters = callee.Parameters;
        var given = new ModelValue?[parameters.Count];
        for (int i = given.Length - 1; i >= (isNew ? 1 : 0); i--)
        {
            ModelValue argument = Pop(state, instruction);
            if (IsFunction(argument))
            {
                given[i] = Narrow(state, argument, parameters[i].Type, instruction);
                continue;
            }
            if (IsKnownType(argument) && IsTypeSlot(parameters[i].Type))
            {
                given[i] = argument;
                continue;
            }
            given[i] = parameters[i].IsTested ? ToTest(state, argument, parameters[i], instruction) : IsPerhapsNull(parameters[i], argument) ? argument : Taken(i, argument);
        }
        for (int i = 0; i < given.Length; i++)
            if (given[i] is { } argument && IsPerhapsNull(parameters[i], argument) && !IsOptional(parameters[i])) given[i] = Taken(i, argument);

        ModelValue Taken(int number, ModelValue argument)
        {
            if (parameters[number].IsThis && argument.Type.CanBeNull) FollowValue(argument, instruction);
            else if (parameters[number].IsPlace) PlaceOf(argument != _null ? argument : throw Refuse("an argument that is null", instruction), instruction);
            return parameters[number].IsPlace ? argument : Narrow(state, argument, parameters[number].Type, instruction);
        }

        if (given.Any(static g => g is not null && IsFunction(g)))
        {
            callee = WithFunctions(callee, given, instruction);
            parameters = callee.Parameters;
        }
        if (given.Any(g => g is not null && IsKnownType(g)))
        {
            callee = WithKnownTypes(callee, given);
            parameters = callee.Parameters;
        }
        bool isAccessor = callee.Name.StartsWith("get_", StringComparison.Ordinal) || callee.Name.StartsWith("set_", StringComparison.Ordinal);
        if (place is null && !isAccessor) return false;
        if (IsItself(callee, instruction))
        {
            if (place is null) return false;
            CallItself(given, instruction, state, ref place);
            return true;
        }
        NoteSetter(callee, given, instruction);
        if (given.Length > 0 && (GivesOwnField(callee, given[0], instruction, state) || SetsOwnField(callee, given, instruction, state))) return true;
        if (given is [{ } nullable]) RequireAskedWhetherThere(callee, nullable, state, place, instruction);
        if (OnItsClass(callee, given.Length > 0 ? given[0] : null, instruction, state) is { } below)
        {
            callee = below;
            parameters = callee.Parameters;
        }
        MethodModel model = _models(callee);
        if (model.GivesPart) throw Refuse("a part of an array that is given back", instruction);
        if (model.GivesOwn && (model.GivesBack is not { } own || (given[own.Parameter] is { } from && from != _null && from.Place is null))) throw Refuse("a result that the caller may have already", instruction);
        RequireNotGivenAwayUnfinished(callee, model, given, state, instruction);
        _callIsHarmless = !HasEffect(model, isNew);
        foreach (PlacesApart asked in model.Apart) RequireApart(callee, asked, given, state, instruction);
        _restsOnInterfaces |= model.SteadyInterfaces.Count > 0;
        AskKeysOf(model, given);
        bool isObject = isNew && !CodeTypes.IsStruct(callee.Assembly, callee.DeclaringType);
        if (isObject)
        {
            ModelType made = CodeTypes.OfThis(callee);
            ModelValue nothing = Nothing(made);
            _untouched.Add(nothing);
            Make(nothing, parameters[0].Type, instruction, state);
            given[0] = Pop(state, instruction);
            _new.Add(given[0]!.Place!.Variable);
        }
        // What a method makes can have in its containers what others have, when it was given anything with an object in it.
        bool knowsOthers = given.Where((_, i) => !isNew || i > 0).Any(g => g is not null && g != _null && (g.Place is not null || g.Type.IsReference || g.Type.HasReferences || IsFunction(g)));
        var arguments = new Dictionary<ModelValue, ModelValue>();
        var handed = new List<ModelType>();
        for (int i = 0; i < given.Length; i++)
        {
            if (parameters[i].IsPlace && given[i] is { } address)
            {
                if (parameters[i] is { IsOnlyWritten: true, IsThis: false }) continue;
                if (parameters[i].IsOnlyWritten && CodeTypes.IsStruct(callee.Assembly, callee.DeclaringType))
                {
                    // A constructor does not read what was there.
                    if (TypeOfValueAt(address, instruction) != CodeTypes.OfThis(callee)) throw Refuse("a value of another type than its place", instruction);
                    continue;
                }
                ModelValue there = address.Place is null ? address : Read(state, address, instruction);
                if (parameters[i].IsThis) there = AsBase(there, CodeTypes.OfThis(callee), instruction, handed) ?? throw Refuse("a method of a base class", instruction);
                // The method that runs may read where the one that is named may not.
                if (!parameters[i].IsThis || !OnlyMovesAField(callee, instruction)) NoteUse(address, state, instruction);
                // One constructor of a class calls another one, or one of the base class, before anything is written there.
                if (parameters[i].IsOnlyWritten && !IsUntouched(there))
                    throw Refuse("a constructor that is called again", instruction);
                if (model.Inputs[i] is { } place1) arguments.Add(place1, there);
            }
            else if (model.Inputs[i] is { } input)
            {
                arguments.Add(input, given[i]!);
            }
        }
        Reason? resultThere = For(model.ResultThere, given, arguments.Values, state, instruction), resultWhole = For(model.ResultWhole, given, arguments.Values, state, instruction);
        for (int i = 0; i < given.Length; i++)
            if (model.Inputs[i] is { } input && arguments.TryGetValue(input, out ModelValue? argument))
                arguments[input] = HandedOver(argument, parameters[i], input.Type, handed, instruction);
        RequireClasses(model, isNew, handed, instruction);

        CilType returns = callee.Signature.ReturnType;
        bool isVoid = returns.Is(PrimitiveTypeCode.Void);
        HashSet<ModelValue> objects = [];
        bool isNewVariable = false;
        // A property that only reads or writes a field is that field.
        ModelValue? result = GivesOnlyUnknownText(model) ? _opaque : isAccessor && model.Root.Step is ReturnStep { Result: { } plain } ? _values.Explained(() => Replace(plain, arguments), objects) : null;
        // What the model of the method takes is looked at with everything else that is used. What it leaves out has to be looked at here: the method may have asked whether it is null.
        if (model.FollowsFields && NullsIn([.. arguments.Where(a => result is not null || !model.Parameters.Contains(a.Key)).Select(static a => a.Value)]).Count > 0)
            throw Refuse("the use of a field that may be null", instruction);
        _followsFields |= model.FollowsFields;
        RequireAnswers(model, given, [.. arguments.Values], state, instruction);
        if (result is null)
        {
            if (place is null) return false;
            if (_handled.Count > 0) RequireNothingCaught(ThrownBy(model), instruction);
            if (_handled.Count > 0) RequireRoom(model, instruction);
            result = _values.Variable(model.Result, null);
            isNewVariable = true;
            if (!knowsOthers) _madeOfNothingGiven.Add(result);
            StepPlace rest = place.Below();
            var call = new CallStep(callee, [.. model.Parameters.Select(p => arguments[p])], result, rest);
            _askedForKeys.Add(call);
            place.Step = call;
            place = rest;
            WholeBecause(result, resultWhole);
        }

        NoteWritesOf(callee, model, given, state, instruction);
        int count = model.Written.Count + (isVoid ? 0 : 1);
        for (int i = 0; i < model.Written.Count; i++)
        {
            ModelValue left = count == 1 ? result : _values.Part(result, i + (isVoid ? 0 : 1));
            NoteResult(left, WhyLeft(i));
            if (isNew && !isObject && model.Written[i] == 0)
            {
                Push(state, Widen(left, parameters[0].Type, instruction));
                continue;
            }
            // Where the caller has nothing, nothing was changed.
            if (IsNoObjectOfType(given[model.Written[i]]!)) continue;
            if (IsContentFor(left.Type, given[model.Written[i]]!, state)) left = ContentOf(left);
            // An object that was there still is.
            else if (left.Type.IsOptional && place is not null && given[model.Written[i]]!.Place is { } at && Known(_values.IsNone(_values.At(state.Variable(at.Variable)!, at.Path.AsSpan())), place) == _values.False) left = _values.Some(_values.Content(left));
            ModelPlace written = given[model.Written[i]]!.Place ?? throw Refuse("a change in an object that does not change", instruction);
            if (_readOnly.Contains(written.Variable)) throw Refuse("a change in an object that does not change", instruction);
            RequireNothingReplaced(callee, written, left.Type, state, instruction);
            if (_values.At(state.Variable(written.Variable) ?? left, written.Path.AsSpan()) is var whole && whole.Type != left.Type && whole.Type.Record is { IsObject: true })
            {
                // The method knows the object by its base class, and has changed nothing but the fields of that.
                for (int part = 0; part < left.Type.Parts.Count; part++) Write(state, _values.Address(written.Below(part)), _values.Part(left, part), instruction, WriteKind.Noted);
                continue;
            }
            Write(state, given[model.Written[i]]!, left, instruction, WriteKind.Noted);
        }
        GoOnWithKept(model, given, state, instruction);
        if (isObject) Push(state, given[0]!);
        if (isVoid) return true;
        ModelValue returned = count == 1 ? result : _values.Part(result, 0);
        if (ConstantReturnBool(model, count) is { } always) returned = _values.Bool(always);
        if (model is { GivesOwn: true, GivesBack: { } gives })
        {
            if (given[gives.Parameter] == _null)
            {
                // What was null has nothing that the method could have given back.
                if (!returned.Type.IsOptional) throw Refuse("a result that the caller may have already", instruction);
                Push(state, _null);
                return true;
            }
            // It is what the caller has at that place, so a write through the one is a write through the other.
            ModelPlace back = InArgument(gives, given[gives.Parameter]!.Place!, state);
            if (_values.At(state.Variable(back.Variable)!, back.Path.AsSpan()).Type != ContentOf(returned.Type) || !ContentOf(returned.Type).IsReference) throw Refuse("a result that the caller may have already", instruction);
            if (returned.Type.IsOptional) _givenBack = back;
            if (returned.Type.IsOptional) Push(state, returned);
            else PushReference(back, instruction, state);
        }
        else if (returned.Type.IsOptional)
        {
            _givenType = returns;
            Push(state, returned);
        }
        else if (returns.IsReference)
        {
            if (given.Length == 0 && CodeTypes.ElementOfSpan(returns) is not null) _tables.Add(MadeAt(instruction, state));
            NoteResult(returned, resultThere);
            // An object that nothing can change is a value. Only a new one has a place, since what follows with sets its fields.
            if (returned.Type is { CanBeNull: true, IsReference: false } && resultThere is not { There: [], Whole: [] }) Push(state, returned);
            else
            {
                Make(returned, returns, instruction, state);
                if (model.GivesUsualKeys) _withUsualKeys.Add(PlaceMadeAt(instruction));
            }
        }
        else Push(state, Widen(returned, returns, instruction));
        return true;

        // What a method leaves in an object is that object. Where it has a place for another one, as with ref, nothing is known about what it puts there.
        Reason? WhyLeft(int i)
        {
            int number = model.Written[i];
            bool isSame = parameters[number].IsThis || (CodeTypes.HasPlace(parameters[number].Type) && !callee.Signature.ParameterTypes[number - (callee.IsStatic ? 0 : 1)].IsPlace);
            return isObject && number == 0 ? Reason.Always : isSame && given[number] is { } known && known != _null ? new Reason(ObjectsAt([known], state, instruction), []) : null;
        }

        // A value that was handed over shows itself why it is there.
        void NoteResult(ModelValue value, Reason? there)
        {
            if (isNewVariable && (value == result || (count > 1 && value.Operation == ModelOperation.Part && value.Arguments[0] == result)))
            {
                _isExplained.Add(value);
                if (value.Type.CanBeNull) ThereBecause(value, there);
            }
            else NoteMadeAgain(value, objects, there, resultWhole);
        }
    }

    /// <summary>
    /// An object as one of a class that its own is derived from: the fields of that class, which are the first ones. Null when it is no such object.
    /// </summary>
    /// <param name="value">The object.</param>
    /// <param name="type">The class.</param>
    /// <param name="instruction">What asks for it.</param>
    /// <param name="handed">For an object that a called method is given: gets the class. <see cref="RequireClasses"/> looks at what the method can do with it. In all other cases it is known by that name from now on.</param>
    private ModelValue? AsBase(ModelValue value, ModelType type, CilInstruction? instruction, List<ModelType>? handed = null)
    {
        if (value.Type == type) return value;
        if (AsAskedFor(value, type, instruction) is { } asked) return asked;
        if (type.Record is not { IsObject: true } wanted || value.Type.Record is not { } own || !own.IsOrDerivesFrom(wanted)) return null;
        // What may be null is known by its own type, and would not be found any more behind another one.
        NotNull(value, instruction);
        if (handed is null) _mixed.Add(wanted);
        else handed.Add(type);
        return OneOf(type, [.. type.Parts.Select((_, i) => _values.Part(value, i))], value);
    }

    /// <summary>Whether an object still has in all these fields what a new one has.</summary>
    private bool IsUntouched(ModelValue content)
        => _untouched.Any(made => made == content || (made.Type.Record is { } own && own.IsOrDerivesFrom(content.Type.Record!)
            && content.Type.Parts.Select((_, i) => _values.Part(content, i) == _values.Part(made, i)).All(static same => same)));

    /// <summary>
    /// The field behind a property that does nothing but give or write it, as <c>{ get; set; }</c>. Its caller reads or writes just that field, and nothing else of the object. This is the one place that says so: whoever asks what
    /// such a call uses, and whoever takes it apart, have to go by the same answer. A call that can run a static constructor is a call.
    /// </summary>
    /// <returns>The instruction in the property that names the field, and whether it writes there. Null when the method is anything else.</returns>
    private (CilInstruction At, bool IsWritten)? FieldBehind(CilMethod callee, CilInstruction instruction)
    {
        bool isSetter = callee.Name.StartsWith("set_", StringComparison.Ordinal);
        if (callee.IsStatic || callee.Address == 0 || MayRunStaticConstructor(callee) || !(isSetter || callee.Name.StartsWith("get_", StringComparison.Ordinal))) return null;
        try
        {
            CilInstruction[] code = callee.CodeToFollow();
            return (isSetter ? FieldSetBy(code) : FieldGivenBy(code)) is { } at ? (at, isSetter) : null;
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>
    /// A property that does nothing but give the array or object in one of its object's fields is that field: the caller has a reference to the same thing.
    /// </summary>
    /// <returns>False when the method is anything else.</returns>
    private bool GivesOwnField(CilMethod callee, ModelValue? self, CilInstruction instruction, CodeState state)
    {
        if (!callee.Signature.ReturnType.IsReference || self?.Place is not { } place || FieldBehind(callee, instruction) is not { IsWritten: false, At: var read }) return false;
        ModelValue content = Read(state, self, instruction);
        if (content.Type.Record is not { } own || CodeTypes.OfThis(callee).Record is not { } declaring || !own.IsOrDerivesFrom(declaring)) throw Refuse("a method of a base class", instruction);
        (int number, ModelField field) = FieldAt(content.Type, callee.Assembly, CilStack.TokenOf(read), instruction);
        if (!field.Type.LeadsToReference) return false;
        PushReference(place.Below(number), instruction, state);
        return true;
    }

    /// <summary>A property that does nothing but put an array or object into one of its object's fields: the caller writes to the field, and knows whether what it puts there is new.</summary>
    /// <returns>False when the method is anything else.</returns>
    private bool SetsOwnField(CilMethod callee, ModelValue?[] given, CilInstruction instruction, CodeState state)
    {
        if (given is not [{ Place: { } place } self, { } value] || FieldBehind(callee, instruction) is not { IsWritten: true, At: var written }) return false;
        ModelValue content = Read(state, self, instruction);
        if (content.Type.Record is not { } own || CodeTypes.OfThis(callee).Record is not { } declaring || !own.IsOrDerivesFrom(declaring)) throw Refuse("a method of a base class", instruction);
        (int number, ModelField field) = FieldAt(content.Type, callee.Assembly, CilStack.TokenOf(written), instruction);
        // The model of the method is for an object that is there.
        if (!field.Type.LeadsToReference && !(field.Type.IsOptional && value == _null)) return false;
        if (_readOnly.Contains(place.Variable)) throw Refuse("a change in an object that does not change", instruction);
        SetReference(place.Below(number), field.Type, field.Name, value, instruction, state);
        return true;
    }

    /// <summary>A value of another model with values of this one for its variables. Null if it is more than fields and constants.</summary>
    private ModelValue? Replace(ModelValue value, Dictionary<ModelValue, ModelValue> by)
    {
        switch (value.Operation)
        {
            case ModelOperation.Variable:
                return by.GetValueOrDefault(value);
            case ModelOperation.Literal:
                return _values.Literal(value.Type.Width, value.Literal);
            case ModelOperation.True or ModelOperation.False:
                return _values.Bool(value.Operation == ModelOperation.True);
            case ModelOperation.Text:
                return _values.Text(value.Type, value.Name);
            case ModelOperation.Part:
                return Replace(value.Arguments[0], by) is { } whole ? _values.Part(whole, (int)value.Literal) : null;
            case ModelOperation.Length:
                return Replace(value.Arguments[0], by) is { } array ? _values.Length(array) : null;
            case ModelOperation.Whole:
                ModelValue?[] parts = [.. value.Arguments.Select(p => Replace(p, by))];
                return parts.Contains(null) ? null : _values.Whole(value.Type, [.. parts.OfType<ModelValue>()]);
            default:
                return null;
        }
    }

    // ---- types ----------------------------------------------------------------------------

    private ModelType TypeOf(CilType type, CilInstruction? instruction)
    {
        try
        {
            return CodeTypes.Of(type);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>
    /// Whether a type is one of which a model says nothing. A value of it can only be handed on and become part of a message:
    /// every instruction that looks into it is refused, and so is a method that returns it.
    /// </summary>
    private static bool IsText(CilType type) => type.Is(PrimitiveTypeCode.String) || type.Is(PrimitiveTypeCode.Object);

    private static bool IsSigned(CilType type) => type.Kind == CilTypeKind.Primitive
        && type.Primitive is PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64;

    /// <summary>Whether a number on the evaluation stack is one that its type has. The compiler takes care of that, and CIL can have <c>ldc.i4 256</c> for a <c>byte</c>.</summary>
    private bool IsFitted(ModelValue value, CilType type)
    {
        if (value.Type != ModelType.Bits32) return true;
        type = CodeTypes.Underlying(type);
        if (type.Kind != CilTypeKind.Primitive || type.Primitive is not (>= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.UInt16)) return true;
        if (_fitted.TryGetValue((value, type.Primitive), out bool known)) return known;
        bool isSigned = IsSigned(type), isBool = type.Primitive == PrimitiveTypeCode.Boolean;
        int width = isBool ? 1 : CodeTypes.Of(type).Width;
        return _fitted[(value, type.Primitive)] = value.Operation switch
        {
            ModelOperation.Literal => isBool ? value.Literal <= 1 : _values.Resize(_values.Resize(value, width, signed: false), 32, isSigned) == value,
            ModelOperation.Select => IsFitted(value.Arguments[1], type) && IsFitted(value.Arguments[2], type),
            // Of a bool that is no constant, the one who takes it asks whether it is the answer to a question.
            _ when isBool => true,
            ModelOperation.Variable => _meet.TryGetValue(value, out ModelValue[]? ways) && ways.All(w => IsFitted(w, type)),
            // A number that had fewer bits. Without a sign it needs one bit more in a type that has a sign.
            ModelOperation.ZeroExtend => value.Arguments[0].Type.Width <= (isSigned ? width - 1 : width),
            ModelOperation.SignExtend => isSigned && value.Arguments[0].Type.Width <= width,
            // The upper bits are all the same in a number that fits, and these instructions leave them so. The compiler makes no number smaller behind them.
            ModelOperation.Or or ModelOperation.Xor => IsFitted(value.Arguments[0], type) && IsFitted(value.Arguments[1], type),
            ModelOperation.And => isSigned ? IsFitted(value.Arguments[0], type) && IsFitted(value.Arguments[1], type) : IsFitted(value.Arguments[0], type) || IsFitted(value.Arguments[1], type),
            ModelOperation.Complement => isSigned && IsFitted(value.Arguments[0], type),
            _ => false,
        };
    }

    /// <summary>What <see cref="IsFitted"/> has found, since one value can be a part of many.</summary>
    private readonly Dictionary<(ModelValue Value, PrimitiveTypeCode Type), bool> _fitted = [];

    /// <summary>What a variable has on each of the ways that meet before it.</summary>
    private readonly Dictionary<ModelValue, ModelValue[]> _meet = [];

    /// <summary>Whether a number is of the kind that its type has on the evaluation stack. In CIL a <c>long</c> can be given for a <c>byte</c>, and a number of 32 bits for an <c>Int128</c>.</summary>
    private static bool IsOfKind(ModelValue value, CilType type)
    {
        if (!value.Type.IsBits && value.Type.Kind != ModelTypeKind.Real) return true;
        ModelType known;
        try
        {
            known = CodeTypes.Of(type);
        }
        catch (NotModeledException)
        {
            // Who takes it asks.
            return true;
        }
        return known == ModelType.Bool ? value.Type == ModelType.Bits32 : known.IsBits ? value.Type == ModelType.Bits(Math.Max(known.Width, 32)) : known.Kind != ModelTypeKind.Real || value.Type == known;
    }

    /// <summary>A method that is called finds only the bits for which the types of its parameters have a place. Those of .NET that have a model of their own are given them here, and not each in its own way.</summary>
    private void FitArguments(CilMethod callee, CodeState state, CilInstruction instruction)
    {
        ImmutableArray<CilType> types = callee.Signature.ParameterTypes;
        for (int i = 0, at = state.Stack.Count - types.Length; i < types.Length && at >= 0; i++, at++)
        {
            if (!IsOfKind(state.Stack[at], types[i])) throw Refuse("a value of another type than its place", instruction);
            if (IsFitted(state.Stack[at], types[i])) continue;
            CilType type = CodeTypes.Underlying(types[i]);
            if (type.Is(PrimitiveTypeCode.Boolean)) throw Refuse("a number that is used as a bool", instruction);
            state.Stack[at] = _values.Resize(_values.Resize(state.Stack[at], CodeTypes.Of(type).Width, signed: false), 32, IsSigned(type));
        }
    }

    /// <summary>A variable's value as it is on the evaluation stack, where every number has 32 or 64 bits.</summary>
    private ModelValue Widen(ModelValue value, CilType type, CilInstruction instruction)
        => value.Type.HasReferences ? throw Refuse("a copy of a struct that has an array or object", instruction)
            : value.Type == ModelType.Bool ? _values.FromBool(value)
            : value.Type.IsBits ? _values.Resize(value, Math.Max(value.Type.Width, 32), IsSigned(CodeTypes.Underlying(type))) : value;

    /// <summary>A value from the evaluation stack as a variable of this type holds it.</summary>
    private ModelValue Narrow(CodeState state, ModelValue value, CilType type, CilInstruction instruction)
    {
        if (IsFunction(value)) return CodeTypes.IsDelegate(type) ? value : throw Refuse("a delegate in a variable of another type", instruction);
        if (IsKnownType(value) && IsTypeSlot(type)) return value;
        if (IsTypeHandle(value) && IsTypeHandleSlot(type)) return value;
        if (IsMessageCarrier(state, value, type)) return value;
        if (CodeTypes.IsEnumerator(type) && (value.Type == ModelType.Enumerator || value.Type == ModelType.Address)) return value;
        if (value.Place is not null && CodeTypes.IsFixed(type)) value = Settle(state, value, instruction);
        if (NarrowText(value, type) is { } text) return text;
        if ((value == _culture || value == _invariantCulture) && type.Text is (Culture or FormatProvider)) return value;
        if (_open is not null && (IsText(type) || value == _opaque)) return _opaque;
        if (IsText(type) && value.Type == ModelType.Opaque) return value;
        if (IsExceptionType(type) && (value.Type.Kind == ModelTypeKind.Exception || value == _null || value == _opaque)) return _opaque;
        // What is read or written there is compared with what the place has, each time.
        if ((type.IsPlace || type.IsReference) && (value.Type == ModelType.Address || (value == _null && type.IsReference))) return value;
        ModelType into = TypeOf(type, instruction);
        if ((into.HasParts || into.Kind == ModelTypeKind.Real) && value.Type == into) return value;
        if (into == ModelType.Characters) throw Refuse("a text that is not known", instruction);
        if (into.HasParts && AsBase(value, into, instruction) is { } known) return known;
        if (!into.IsBits && into != ModelType.Bool) throw Refuse("a value of another type than its variable", instruction);
        if (!value.Type.IsBits || value.Type.Width != Math.Max(into.Width, 32)) throw Refuse("a value of another type than its variable", instruction);
        if (into != ModelType.Bool) return _values.Resize(value, into.Width, signed: false);
        return _values.AsBool(value) ?? throw Refuse("a number that is used as a bool", instruction);
    }

    /// <summary>Whether a value is a text or an object of which nothing is known.</summary>
    private bool IsAnyText(ModelValue value) => value == _opaque;

    private static string ChoiceOf(ModelValue value) => value.Type == ModelType.Address ? "a choice between places" : IsFunction(value) ? "a choice between delegates" : "a choice between objects";

    // ---- the evaluation stack -------------------------------------------------------------

    /// <summary>Whether the instruction called a method that changes nothing and always ends.</summary>
    private bool _callIsHarmless;

    private void Push(CodeState state, ModelValue value)
    {
        // A struct can be loaded to read one of its fields. Everything else is a use of what is loaded.
        if (_notWritten.Count > 0 && value.Place is null && value.Type.Record is not { IsObject: false, IsInterface: false }) _used.Add(value);
        state.Stack.Add(value);
    }

    /// <summary>A reference to an array or object, which the code has read from where the place is. So it uses what is there, whatever it does with it.</summary>
    private void PushReference(ModelPlace at, CilInstruction instruction, CodeState state)
    {
        ModelValue reference = _values.Address(at);
        NoteUse(reference, state, instruction);
        Push(state, reference);
    }

    private ModelValue Peek(CodeState state, CilInstruction instruction)
        => state.Stack.Count > 0 ? state.Stack[^1] : throw Refuse("an empty stack", instruction);

    private ModelValue Pop(CodeState state, CilInstruction instruction)
    {
        ModelValue value = Peek(state, instruction);
        state.Stack.RemoveAt(state.Stack.Count - 1);
        return value;
    }

    private ModelValue PopNumber(CodeState state, CilInstruction instruction)
    {
        ModelValue value = Pop(state, instruction);
        // No instruction calculates with 128 bits. What does are methods of .NET.
        return value.Type.IsBits && value.Type.Width <= 64 ? value : throw Refuse("arithmetic with objects", instruction);
    }

    private (ModelValue A, ModelValue B) PopPair(CodeState state, CilInstruction instruction)
    {
        ModelValue b = PopNumber(state, instruction);
        ModelValue a = PopNumber(state, instruction);
        return a.Type == b.Type ? (a, b) : throw Refuse("arithmetic with numbers of two sizes", instruction);
    }

    private EntityHandle Token(CilInstruction instruction)
    {
        try
        {
            var token = System.Reflection.Metadata.Ecma335.MetadataTokens.EntityHandle((int)instruction.Operand);
            return token.IsNil ? throw Refuse("an empty token", instruction) : token;
        }
        catch (ArgumentException)
        {
            throw Refuse("a damaged token", instruction);
        }
    }

    /// <summary>Whether a call of the method can be what runs the static constructor of its type. In a type without the mark for "any time before the first field" it can, except on an object of a class: it has run before that was made.</summary>
    public static bool MayRunStaticConstructor(CilMethod method)
    {
        if (!method.IsStatic && !method.IsConstructor && !CodeTypes.IsStruct(method.Assembly, method.DeclaringType)) return false;
        TypeDefinition type = method.Assembly.Metadata.GetTypeDefinition(method.DeclaringType);
        return HasStaticConstructor(method.Assembly, type) && (type.Attributes & TypeAttributes.BeforeFieldInit) == 0;
    }

    private NotModeledException Refuse(string construct, CilInstruction? instruction = null)
        => new(construct, _method.Display, instruction is { } at ? OriginOf(at.Offset) : null);
}
