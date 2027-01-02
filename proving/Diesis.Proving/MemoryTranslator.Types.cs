// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>A type that another one is derived from, or that it has as an interface.</summary>
/// <param name="Type">The type.</param>
/// <param name="Home">Where it is declared.</param>
/// <param name="Variance">Whether <c>in</c> or <c>out</c> stands at each type parameter.</param>
internal sealed record TypeAbove(CilType Type, (CodeAssembly Assembly, TypeDefinitionHandle Type) Home, GenericParameterAttributes[] Variance);

/// <summary>What the model says of the type of an object: casts, boxes, and which <c>catch</c> takes an exception.</summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>The exceptions that the runtime and the first lines of a method throw most. Of these the model knows from what they are derived.</summary>
    private static readonly string[] UsualExceptions =
    [
        "System.NullReferenceException", "System.IndexOutOfRangeException", "System.OverflowException", "System.DivideByZeroException", "System.InvalidCastException", "System.ArrayTypeMismatchException",
        "System.InvalidOperationException", "System.ArgumentException", "System.ArgumentNullException", "System.ArgumentOutOfRangeException", "System.NotSupportedException", "System.NotImplementedException",
        "System.FormatException", "System.ObjectDisposedException", "System.OutOfMemoryException", "System.OperationCanceledException",
    ];

    private CilType CoreType(string name)
    {
        CodeAssembly core = _method.Assembly.Library.Load("System.Private.CoreLib");
        return core.TryFindType(name, out TypeDefinitionHandle type) ? CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, type, 0)) : throw new NotModeledException($"the type {name}", _method.Display);
    }

    /// <summary>The class of what a value stands for on every way: the object of a type, or the result of one call. What <c>new</c> makes is not among them, see <see cref="MemoryState.Classes"/>.</summary>
    private readonly Dictionary<ModelValue, CilType> _classesOfValues = [];

    /// <summary>The class of an object, when it is known on this way.</summary>
    private CilType? ExactOf(ModelValue number, MemoryState state) => state.Classes.TryGetValue(number, out KnownClass? known) && !known.OrNull ? known.Type : _classesOfValues.GetValueOrDefault(number);

    /// <summary>What is known on this way of the class of an object.</summary>
    private KnownClass? ClassOf(ModelValue number, MemoryState state)
        => state.Classes.TryGetValue(number, out KnownClass? known) ? known : _classesOfValues.TryGetValue(number, out CilType? type) ? new KnownClass(type) : null;

    /// <summary>Notes the class of what a method gives or a field has, when the code of both says that it can have no other one.</summary>
    /// <param name="number">The object.</param>
    /// <param name="answer">What the code says.</param>
    /// <param name="given">What the method was given.</param>
    /// <param name="state">What is known here.</param>
    private void NoteClass(ModelValue number, ClassesGiven.Answer answer, MemorySlot[] given, MemoryState state)
    {
        if (!answer.IsKnown || number.IsLiteral || state.Classes.ContainsKey(number) || _classesOfValues.ContainsKey(number)) return;
        KnownClass? found = answer.Classes switch { [] => null, [var only] => new KnownClass(only, answer.Codes is [var code] ? code : null, answer.OrNull), _ => null };
        if (found is null && answer.Classes.Length > 0) return;
        foreach (int argument in answer.Arguments)
        {
            if (argument >= given.Length || given[argument] is not { Kind: StackKind.Object, Single: var one }) return;
            KnownClass? there = state.Classes.GetValueOrDefault(one) ?? (_classesOfValues.TryGetValue(one, out CilType? always) ? new KnownClass(always) : null);
            if (there is null || (found is not null && !CodeLibrary.IsOne(found.Type, there.Type))) return;
            if (found is not null && !Equals(found.Runs, there.Runs)) there = there with { Runs = null };
            found = new KnownClass(there.Type, there.Runs, answer.OrNull || there.OrNull || found?.OrNull == true);
        }
        if (found is null) return;
        state.Classes = state.Classes.SetItem(number, found);
        if (!found.OrNull) _new.Add(number);
    }

    /// <summary>Of a variable, an element or a result whose type has no classes below it the class is known, whatever the code does with the object after that.</summary>
    private void NoteSealed(MemorySlot of, MemoryState state)
    {
        if (of is not { Kind: StackKind.Object, Leaves: [{ IsLiteral: false } number], Layout.Type: { } type } || state.Classes.ContainsKey(number) || _classesOfValues.ContainsKey(number)) return;
        CilType? only = IsSealed(type) ? type : ClassesBelow.AllBehind(type) is [var one] && !CodeTypes.IsStruct(one) ? one : null;
        if (only is not null) state.Classes = state.Classes.SetItem(number, new KnownClass(only, OrNull: true));
    }

    /// <summary>The class of an object, when it is known on this way that it has this one or is null.</summary>
    private CilType? ExactOrNull(ModelValue number, MemoryState state) => state.Classes.TryGetValue(number, out KnownClass? known) ? known.Type : _classesOfValues.GetValueOrDefault(number);

    /// <summary>Keeps what the type of a value says about its class, before it becomes an <c>object</c>.</summary>
    private void KeepClass(MemorySlot value, MemoryState state)
    {
        if (value is { Kind: StackKind.Object, Layout.Type: { } type } && !value.Single.IsLiteral && !CodeTypes.IsStruct(type) && IsSealed(type) && ExactOrNull(value.Single, state) is null)
            state.Classes = state.Classes.SetItem(value.Single, new KnownClass(type, OrNull: true));
    }

    /// <summary>Notes what is known of the class of an object where the code hands it on. Whoever gets it may have another type for it.</summary>
    /// <param name="place">See <see cref="ModelNotes.Seen"/>.</param>
    /// <param name="value">The object.</param>
    /// <param name="state">What there is.</param>
    private void NoteSeen(object place, MemorySlot value, MemoryState state)
    {
        if (value is not { Kind: StackKind.Object, Leaves: [{ IsLiteral: false } number] } || _new.Contains(number)) return;
        if (ExactOrNull(number, state) is { } exact) _notes.Seen[(place, number)] = (exact, true);
        else if (value.Layout?.Type is { } type && !CodeTypes.IsStruct(type) && !CodeTypes.IsOfCallers(type)) _notes.Seen[(place, number)] = (type, false);
    }

    /// <summary>Whether an object is exactly of a class.</summary>
    private ModelValue IsExactly(MemoryState state, ModelValue number, CilType type, CilInstruction instruction)
    {
        ModelValue name = NameIn(type, instruction);
        return ExactOf(number, state) is { } exact ? AreOne(exact, type, instruction) : IsUsualComparer(number, type) ?? Of("isOf", WithoutWrites(state.Memory), number, name);
    }

    /// <summary>From here on it is known that a number is that of an object of a class.</summary>
    private void IsExactlyNow(ModelValue number, CilType type, MemoryState state)
    {
        IsOfClass(number, type, state);
        _notes.Classes.TryAdd(number, [type]);
        _new.Add(number);
    }

    /// <summary>Notes the class of an object that was made on this way, and for a delegate what it calls.</summary>
    private void IsOfClass(ModelValue number, CilType type, MemoryState state, CilMethod? runs = null)
    {
        if (!_begin.HasFlag(Beginning.MakesOneThatSaysItself) && _looked.Add(type) && AnswersItself(type)) throw new NeedsBegin(Beginning.MakesOneThatSaysItself);
        state.Classes = state.Classes.SetItem(number, new KnownClass(type, runs));
    }

    /// <summary>The classes of objects that the method makes, as far as it was looked whether they say themselves which interfaces they have.</summary>
    private readonly HashSet<CilType> _looked = [];

    /// <summary>
    /// Notes what class the object in the static field behind <c>EqualityComparer&lt;T&gt;.Default</c>, <c>Comparer&lt;T&gt;.Default</c> or <c>ArrayPool&lt;T&gt;.Shared</c> has. .NET has made it before anybody can ask, and nothing writes there
    /// later. Of any other field nothing is known.
    /// </summary>
    private void NoteChoice(CilType owner, CodeAssembly assembly, FieldDefinitionHandle field, MemorySlot value, MemoryState state)
    {
        if (assembly.Name != "System.Private.CoreLib" || owner is not { Kind: CilTypeKind.Generic, Element.Text: var name, Arguments: [var type] }) return;
        string its = assembly.Metadata.GetString(assembly.Metadata.GetFieldDefinition(field).Name);
        if (name == "System.Buffers.ArrayPool`1" && its == "s_shared") IsExactlyNow(value.Single, MemoryCode.SharedPoolOf(type, assembly), state);
        if (name is not ("System.Collections.Generic.EqualityComparer`1" or "System.Collections.Generic.Comparer`1") || its != "<Default>k__BackingField") return;
        bool isForOrder = name == "System.Collections.Generic.Comparer`1";
        if (MemoryCode.UsualComparersOf(type, assembly, isForOrder) is [var only]) IsExactlyNow(value.Single, only.Class, state);
        else
        {
            _usualComparers.TryAdd(value.Single, (type, isForOrder));
            _notes.Classes.TryAdd(value.Single, [.. MemoryCode.UsualComparersOf(type, assembly, isForOrder).Select(static c => c.Class)]);
            _new.Add(value.Single);
        }
    }

    /// <summary>Whether an object is an array, whatever it is an array of.</summary>
    /// <param name="state">What is known here.</param>
    /// <param name="number">The object.</param>
    /// <param name="usual">The array that is most often there. For this one the model says itself that it is one.</param>
    /// <param name="instruction">The instruction.</param>
    private ModelValue IsArray(MemoryState state, ModelValue number, CilType usual, CilInstruction instruction) => ExactOf(number, state) switch
    {
        { IsAnyArray: true } => _values.True,
        { Kind: CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Primitive } => _values.False,
        _ => Of("isKind", WithoutWrites(state.Memory), number, NameIn(CoreType("System.Array"), instruction), _values.Names(!AnyClass.IsIn(usual) && _method.Assembly.Library.NameOf(usual) is { } name ? [name] : []), _values.Names([])),
    };

    /// <summary>Whether an object is of a type or of one below it. It is not null.</summary>
    private ModelValue IsKind(MemoryState state, ModelValue number, CilType type, CilInstruction instruction)
    {
        if (type.Is(PrimitiveTypeCode.Object)) return _values.True;
        CilType? exact = ExactOf(number, state);
        if (exact is { Kind: CilTypeKind.Named or CilTypeKind.Generic } && type.Kind is CilTypeKind.Named or CilTypeKind.Generic)
        {
            if (IsBelow(exact, type)) return _values.True;
            if (!CanBe(exact, type)) return _values.False;
        }
        if (exact is { IsAnyArray: true })
        {
            if (IsArrayLike(exact, type)) return _values.True;
            if (type.Kind is CilTypeKind.Named or CilTypeKind.Generic && !CanBe(exact, type)) return _values.False;
        }
        if (type.Element?.Text == "System.Nullable`1") throw Refuse("a cast to a type with a question mark", instruction);
        ModelValue memory = WithoutWrites(state.Memory);
        ModelValue name = NameIn(type, instruction);
        if (CodeTypes.IsStruct(type) || IsSealed(type)) return Of("isOf", memory, number, name);
        AskWhoSaysInterfaces(exact, CanBeInterface(type), instruction);
        CilType exception = CoreType("System.Exception");
        bool isException = type.Kind == CilTypeKind.Named && IsBelow(type, exception);
        // C# throws nothing else, and .NET puts anything else into such an exception. So a `catch` of it takes all.
        if (isException && _exceptions.Contains(number) && type.Text == exception.Text) return _values.True;
        var yes = new SortedSet<string>(StringComparer.Ordinal);
        var no = new SortedSet<string>(StringComparer.Ordinal);
        foreach (CilType one in Candidates(isException ? exception : null))
        {
            if (_method.Assembly.Library.NameOf(one) is not { } known || known == name.Name) continue;
            if (IsBelow(one, type)) yes.Add(known);
            else if (isException && !HasUnknownAbove(one)) no.Add(known);
        }
        return Of("isKind", memory, number, name, _values.Names(yes), _values.Names(no));
    }

    /// <summary>What a model does not follow: such an object is asked again for each cast.</summary>
    public const string SaysItself = "an object that says itself which interfaces it has";

    /// <summary>Looks who says whether an object has an interface. Only when its class is known, and is none of those whose objects answer themselves, the class does. For any other object a theorem has to say it.</summary>
    /// <param name="exact">The class of the object, when it is known.</param>
    /// <param name="canBeInterface">Whether it is asked for what can be an interface. Nothing else is ever a question for the object itself.</param>
    /// <param name="instruction">The instruction.</param>
    private void AskWhoSaysInterfaces(CilType? exact, bool canBeInterface, CilInstruction instruction)
    {
        if (!canBeInterface || (exact is not null && !HasUnknownAbove(exact) && !AnswersItself(exact))) return;
        // What is asked can be the object that the method itself has made. Then no theorem could say that there is none.
        if (_begin.HasFlag(Beginning.MakesOneThatSaysItself) || (exact is not null && AnswersItself(exact))) throw Refuse(SaysItself, instruction);
        _conditions.Add(ConditionKind.InterfacesByClass);
    }

    /// <summary>Whether a type is an interface, or stands for one that nobody knows here.</summary>
    public static bool CanBeInterface(CilType type)
    {
        if (type.Kind == CilTypeKind.AnyClass) return true;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return false;
        (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!);
        return home.IsMissing || CodeTypes.IsInterface(home, handle);
    }

    /// <summary>Whether .NET asks an object of a class itself which interfaces it has, by <c>IDynamicInterfaceCastable</c>, or asks COM.</summary>
    private static bool AnswersItself(CilType type)
        => (type.Assembly ?? type.Element?.Assembly) is { } assembly && AllAbove(type, assembly).Any(static a => a.Home.Assembly.Metadata.GetTypeDefinition(a.Home.Type).Attributes is var has
            && ((has & (TypeAttributes.Import | TypeAttributes.Interface)) == TypeAttributes.Import
                || ((has & TypeAttributes.Interface) != 0 && a.Home.Assembly.IsPartOfDotnet && a.Home.Assembly.NameOf(a.Home.Type) == "System.Runtime.InteropServices.IDynamicInterfaceCastable")));

    /// <summary>Whether an object of exactly this class can be of a type, also because it says so itself. Only when it cannot is it known that it is not.</summary>
    public static bool CanBe(CilType exact, CilType type) => MayBeBelow(exact, type) || (CanBeInterface(type) && AnswersItself(exact));

    /// <summary>The numbers of exceptions with which calls have ended, and of what is an exception on each way that leads to it.</summary>
    private readonly HashSet<ModelValue> _exceptions = [];

    private bool IsException(ModelValue number, MemoryState state)
        => _exceptions.Contains(number) || (ClassOf(number, state) is { OrNull: false, Type: { Kind: CilTypeKind.Named or CilTypeKind.Generic } type } && IsBelow(type, CoreType("System.Exception")));

    /// <summary>The classes that objects can have, as far as the assembly of the method says: all of them, or those of exceptions with the usual ones of .NET.</summary>
    private CilType[] Candidates(CilType? exception)
    {
        CodeAssembly assembly = _method.Assembly;
        if (assembly.Library.ClassesOf.TryGetValue((assembly, exception is not null), out CilType[]? known)) return known;
        var found = new List<CilType>();
        // .NET itself has thousands.
        if (!assembly.IsPartOfDotnet)
        {
            foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
            {
                TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
                if ((definition.Attributes & (TypeAttributes.Interface | TypeAttributes.Abstract)) != 0 || definition.GetGenericParameters().Count > 0 || definition.BaseType.IsNil) continue;
                CilType one = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, 0));
                if (one.IsValueType || (exception is not null && !IsBelow(one, exception))) continue;
                found.Add(one);
            }
        }
        if (exception is not null) found.AddRange(UsualExceptions.Select(CoreType));
        assembly.Library.ClassesOf.Add((assembly, exception is not null), known = [.. found]);
        return known;
    }

    /// <summary>
    /// Whether a class is another one, or derived from it, or has it as an interface. When it is not, that says nothing yet: the two can still be so because of what stands for a type parameter, or because one type argument may stand for
    /// another. See <see cref="MayBeBelow"/>.
    /// </summary>
    public static bool IsBelow(CilType type, CilType above)
        => IsNamed(type, above) ? SameAbove(type, above).Any(t => CodeLibrary.AreOne(t.Type.Arguments, above.Arguments)) : above.Is(PrimitiveTypeCode.Object) || CodeLibrary.IsOne(type, above);

    /// <summary>Whether a class can be another one, or derived from it, or have it as an interface. What an object of the class can be is asked with <see cref="CanBe"/>.</summary>
    public static bool MayBeBelow(CilType type, CilType above)
        => type.IsAnyArray ? MayBeArray(type, above) : type.Kind == CilTypeKind.AnyClass || above.Kind == CilTypeKind.AnyClass || IsBelow(type, above) || HasUnknownAbove(type) || (IsNamed(type, above) && ThatFit(type, above).Any());

    /// <summary>
    /// Whether an array can stand behind a type. Each array is derived from <c>System.Array</c> and has its interfaces, and those of the collections with <c>T</c> for its elements, which the code of .NET does not say. It can have them for
    /// other elements as well, as <c>IList&lt;uint&gt;</c> for an <c>int[]</c>. One with more dimensions has none of the collections with a <c>T</c>.
    /// </summary>
    private static bool MayBeArray(CilType type, CilType above) => above switch
    {
        { Kind: CilTypeKind.Named, Assembly: { } from } => from.Library.Load("System.Private.CoreLib") is var core && core.TryFindType("System.Array", out TypeDefinitionHandle array)
            && from.Resolve(above.Handle) is var (assembly, handle) && (assembly.IsMissing || AllAbove(core.Types.GetTypeFromDefinition(core.Metadata, array, (byte)SignatureTypeKind.Class), core).Any(a => a.Home == (assembly, handle))),
        { Kind: CilTypeKind.Generic, Element: { } declared } => (type.Dimensions == 0 && declared.Text is "System.Collections.Generic.IList`1" or "System.Collections.Generic.ICollection`1" or "System.Collections.Generic.IEnumerable`1"
            or "System.Collections.Generic.IReadOnlyList`1" or "System.Collections.Generic.IReadOnlyCollection`1") || declared.Assembly!.Resolve(declared.Handle).Assembly.IsMissing,
        // `string` and the numbers are none.
        { Kind: CilTypeKind.Primitive } => above.Is(PrimitiveTypeCode.Object),
        _ => true,
    };

    /// <summary>
    /// Whether an array of the first type is one that a variable of the second can have, so that what is read from it is what the variable says: a <c>string[]</c> in one of the type <c>object[]</c>, or a <c>uint[]</c> in one of the type
    /// <c>int[]</c>. What may be stored in it, the array itself decides.
    /// </summary>
    private static bool IsArrayLike(CilType array, CilType above)
    {
        if (array is not { Kind: CilTypeKind.Array, Element: { } of } || above is not { Kind: CilTypeKind.Array, Element: { } wanted }) return false;
        if (CodeLibrary.IsOne(of, wanted)) return true;
        // A pointer is no struct, and no object either.
        if (IsPointer(of) || of.Called.Length > 0) return false;
        if (!CodeTypes.IsStruct(of) && !CodeTypes.IsStruct(wanted)) return IsBelow(of, wanted) || IsArrayLike(of, wanted);
        return WholeNumberOf(of) is { } number && number == WholeNumberOf(wanted);
    }

    /// <summary>The number with a sign that stands for a whole number, or for an enum of it, and null for anything else. To .NET a <c>char</c> and a <c>bool</c> are none, and a <c>nint</c> is no <c>long</c>, though it has as many bytes.</summary>
    private static PrimitiveTypeCode? WholeNumberOf(CilType type) => CodeTypes.Underlying(type) is not { Kind: CilTypeKind.Primitive } number ? null : number.Primitive switch
    {
        PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte => PrimitiveTypeCode.SByte,
        PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 => PrimitiveTypeCode.Int16,
        PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 => PrimitiveTypeCode.Int32,
        PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 => PrimitiveTypeCode.Int64,
        PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr => PrimitiveTypeCode.IntPtr,
        _ => null,
    };

    /// <summary>The types of the declaration of another one that a class is derived from or has as interfaces, when they can be that one or can stand for it.</summary>
    public static IEnumerable<CilType> ThatFit(CilType type, CilType above)
    {
        foreach ((CilType one, GenericParameterAttributes[] variance) in SameAbove(type, above))
            if (CanStandFor(one, variance, above)) yield return one;
    }

    /// <summary>Whether a type can be another one of the same declaration, or can stand for it.</summary>
    /// <param name="one">The type.</param>
    /// <param name="variance">Whether <c>in</c> or <c>out</c> stands at each type parameter.</param>
    /// <param name="above">The other one.</param>
    public static bool CanStandFor(CilType one, GenericParameterAttributes[] variance, CilType above)
        => Enumerable.Range(0, variance.Length).All(i => AnyClass.MayBeOne(one.Arguments[i], above.Arguments[i]) || (variance[i] != 0 && !CodeTypes.IsStruct(one.Arguments[i]) && !CodeTypes.IsStruct(above.Arguments[i])));

    /// <summary>All types of the declaration of another one that a class is derived from or has as interfaces.</summary>
    public static IEnumerable<CilType> OfDeclaration(CilType type, CilType above) => IsNamed(type, above) ? SameAbove(type, above).Select(static t => t.Type) : [];

    private static bool IsNamed(CilType type, CilType above) => type.Kind is not (CilTypeKind.Array or CilTypeKind.AnyClass) && above.Kind is CilTypeKind.Named or CilTypeKind.Generic;

    /// <summary>The types of the declaration of another one that a class is derived from or has as interfaces, or that it is itself, with whether <c>in</c> or <c>out</c> stands at each type parameter.</summary>
    private static IEnumerable<(CilType Type, GenericParameterAttributes[] Variance)> SameAbove(CilType type, CilType above)
    {
        (CodeAssembly, TypeDefinitionHandle) wanted = CilMethod.DefinitionOf(above, above.Assembly ?? above.Element!.Assembly!);
        return AllAbove(type, wanted.Item1).Where(a => a.Home == wanted).Select(static a => (a.Type, a.Variance));
    }

    /// <summary>Whether something that a type is derived from or has as an interface is in a library whose file is not there. Then nobody knows what else it is.</summary>
    public static bool HasUnknownAbove(CilType type)
    {
        if ((type.Assembly ?? type.Element?.Assembly) is not { Library: { HasMissing: true } library } assembly) return false;
        if (!library.WithUnknownAbove.TryGetValue(type, out bool has)) library.WithUnknownAbove.Add(type, has = AllAbove(type, assembly).Any(static a => a.Home.Assembly.IsMissing));
        return has;
    }

    private const int MostAbove = 5000;

    /// <summary>A type and all that it is derived from or has as interfaces, as far as somebody knows that, see <see cref="HasUnknownAbove"/>, with where each is declared and whether <c>in</c> or <c>out</c> stands at each type parameter.</summary>
    /// <param name="type">The type.</param>
    /// <param name="assembly">Any assembly of the program.</param>
    public static IReadOnlyList<TypeAbove> AllAbove(CilType type, CodeAssembly assembly)
    {
        if (!assembly.Library.Above.TryGetValue(type, out TypeAbove[]? known)) assembly.Library.Above.Add(type, known = [.. FindAbove(type, assembly)]);
        return known;
    }

    private static IEnumerable<TypeAbove> FindAbove(CilType type, CodeAssembly assembly)
    {
        var open = new Stack<CilType>([type]);
        // The numbers of .NET have some interfaces on hundreds of ways.
        var seen = new HashSet<CilType>(CodeLibrary.ByHome);
        while (open.TryPop(out CilType? next))
        {
            if (next.Kind is not (CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Primitive) || MissingLibrary.IsNobody(next) || !seen.Add(next)) continue;
            // `interface I<T> : I<I<T>>` has no end, and .NET does not load it. Who stopped here without a word would say of a class that it is not below another one.
            if (seen.Count > MostAbove) throw new NotModeledException("a type that is derived from more than are followed", type.Text);
            (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(next, next.Assembly ?? next.Element?.Assembly ?? assembly);
            TypeDefinition definition = home.Metadata.GetTypeDefinition(handle);
            yield return new TypeAbove(next, (home, handle), next.Arguments.Length == 0 ? [] : [.. definition.GetGenericParameters().Select(p => home.Metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask)]);
            var context = new CilContext(next.Arguments, []);
            if (!definition.BaseType.IsNil) open.Push(CilMethod.TypeAt(home, definition.BaseType, context));
            foreach (InterfaceImplementationHandle one in definition.GetInterfaceImplementations()) open.Push(CilMethod.TypeAt(home, home.Metadata.GetInterfaceImplementation(one).Interface, context));
        }
    }

    // ---- casts ----------------------------------------------------------------------------

    private void Cast(CilType type, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ModelValue number = PopObject(state, instruction);
        ModelValue fits = _values.Or(_values.Not(IsNotZero(OnObject(type, number), instruction)), IsKind(state, number, type, instruction));
        if (!Fails(_values.Not(fits), "System.InvalidCastException", state, ref at)) return;
        Push(state, OnObject(type, number));
        // The code can have it as an object of any class again.
        NoteSealed(state.Stack[^1], state);
    }

    /// <summary>A number or a struct as an object.</summary>
    private void Box(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        CilType type = TypeAt(instruction);
        MemoryLayout layout = LayoutOf(type, instruction);
        // For a type parameter that is a class there is nothing to do.
        if (layout.IsObject) return;
        if (type.Element?.Text == "System.Nullable`1") throw Refuse("a value with a question mark as an object", instruction);
        MemorySlot value = Pop(state, instruction);
        ModelValue[] leaves = Written(Narrow(value, layout, instruction), state, instruction);
        PassOn(value, layout);
        ModelValue made = New(state);
        IsOfClass(made, type, state);
        state.Memory = Of("addObject", state.Memory, NameIn(type, instruction), _values.Cells(MemoryLayout.TextOf(layout.Cells)));
        Write(state, PlaceAt(made, Number(0), Number(0), layout), layout, leaves, ValueSource.Own, instruction, ref at);
        Push(state, OnObject(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object), made));
    }

    /// <summary>Whether an enum can have the numbers of a type.</summary>
    private static bool CanBeEnum(CilType type)
        => MissingLibrary.Has(type) || CodeTypes.Underlying(type) is { Kind: CilTypeKind.Primitive, Primitive: not (PrimitiveTypeCode.Double or PrimitiveTypeCode.Single) };

    private ModelValue HasSameNumbers(CilType type, ModelValue number, CilInstruction instruction, MemoryState state)
        => ExactOf(number, state) is { } exact && !MissingLibrary.Has(exact) && !MissingLibrary.Has(type)
            ? _values.Bool(CodeTypes.Underlying(exact) is { Kind: CilTypeKind.Primitive } under && under.Primitive == CodeTypes.Underlying(type).Primitive)
            : SaysOf(ObjectOfType(type, instruction), "HasSameNumbersAs", Of("typeOf", WithoutWrites(state.Memory), number));

    private void Unbox(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        CilType type = TypeAt(instruction);
        MemoryLayout layout = LayoutOf(type, instruction);
        if (layout.IsObject)
        {
            Cast(type, instruction, state, ref at);
            return;
        }
        if (type.Element?.Text == "System.Nullable`1") throw Refuse("an object as a value with a question mark", instruction);
        ModelValue number = PopObject(state, instruction);
        if (!AskForObject(number, state, ref at)) return;
        // .NET takes an enum for its number, the other way round, and one enum for another one. For a type with a question mark it does not.
        ModelValue isOne = IsExactly(state, number, type, instruction);
        if (CanBeEnum(type) && instruction.Operand != MemoryCode.OnlyItself) isOne = _values.Or(isOne, HasSameNumbers(type, number, instruction, state));
        if (!Fails(_values.Not(isOne), "System.InvalidCastException", state, ref at)) return;
        MemorySlot place = PlaceAt(number, Number(0), Number(0), layout) with { IsInObject = true };
        if (MissingLibrary.Has(type))
        {
            UnboxMissing(type, number, place, layout, instruction, state, ref at);
            return;
        }
        if (instruction.Operation == ILOpCode.Unbox) Push(state, place);
        else Load(place, layout, instruction, state, ref at);
    }

    /// <summary>
    /// An object as a value of a library whose file is not there. Where it is an enum, the object can be a number, or another enum. How long that number is, and whether it has a sign, only its own type says.
    /// </summary>
    private void UnboxMissing(CilType type, ModelValue number, MemorySlot place, MemoryLayout layout, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ModelValue isExact = IsExactly(state, number, type, instruction);
        if (instruction.Operation == ILOpCode.Unbox)
        {
            if (Require(isExact, ref at, Lost, state)) Push(state, place);
            return;
        }
        MemoryLayout whole = LayoutOfBits(64, instruction);
        (ModelValue isThere, ModelValue bits) = (Inside(state.Memory, place, whole), Of("read64", state.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!));
        foreach ((PrimitiveTypeCode one, int width, bool isSigned) in s_shortNumbers)
        {
            ModelValue isOne = _values.And(_values.Not(isExact), HasSameNumbers(_method.Assembly.Types.GetPrimitiveType(one), number, instruction, state));
            isThere = _values.Select(isOne, Inside(state.Memory, place, LayoutOfBits(width, instruction)), isThere);
            bits = _values.Select(isOne, _values.Resize(Of($"read{width}", state.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!), 64, isSigned), bits);
        }
        if (Require(isThere, ref at, Lost, state)) Push(state, OnStack(layout, [bits], instruction));
    }

    /// <summary>The numbers with fewer than 64 bits, each as it is kept on the stack.</summary>
    private static readonly (PrimitiveTypeCode Type, int Width, bool IsSigned)[] s_shortNumbers =
        [(PrimitiveTypeCode.Byte, 8, false), (PrimitiveTypeCode.SByte, 8, true), (PrimitiveTypeCode.UInt16, 16, false), (PrimitiveTypeCode.Int16, 16, true), (PrimitiveTypeCode.UInt32, 32, true), (PrimitiveTypeCode.Int32, 32, true)];
}
