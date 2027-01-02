// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;

namespace Diesis.Proving.Tests;

/// <summary>
/// Makes calls of a method in which two references are to one object, in which two <c>ref</c> parameters are to one place, or in which a span or memory shows a field of an object, a field of an element, or the bytes of
/// an array. A model that states no condition has to be right for such a call too.
/// </summary>
/// <param name="mayBeWritten">Whether some code can write to a field with a reference while a method runs that is given the object as well. Reflection can do so for each.</param>
/// <param name="isOwn">Whether what is in a field is never anywhere else, whatever is called. No call has it twice then.</param>
internal sealed class SameObjects(Random random, Func<FieldInfo, bool> mayBeWritten, Func<FieldInfo, bool> isOwn)
{
    /// <summary>Somewhere a reference is: a parameter, a field of an object or an element of an array.</summary>
    /// <param name="Name">How one gets there: the number of the parameter, then fields and elements.</param>
    /// <param name="Way">The same with the number of each field in its assembly, as a model knows it.</param>
    /// <param name="Type">What can be put there.</param>
    /// <param name="Owner">The object that has the field or the element. Null for a parameter.</param>
    /// <param name="Member">The field or the element. The same one has another name when the way there is another.</param>
    /// <param name="Get">Gives the reference.</param>
    /// <param name="Set">Puts another one there.</param>
    /// <param name="Field">The field, if it is one.</param>
    private sealed record Slot(string Name, string Way, Type Type, object? Owner, string Member, Func<object?> Get, Action<object> Set, FieldInfo? Field = null);

    /// <summary>What a <c>ref</c> parameter refers to, when it is no variable of its own.</summary>
    /// <param name="Same">The other parameter, or the one with the object that has the field or the element.</param>
    /// <param name="Field">The field of the object, or of the first element when the other one is an array. Null for another parameter, for the first element itself and for a span over the bytes of the array.</param>
    /// <param name="IsInABox">Whether the object is a struct or a number in an <c>object</c>.</param>
    private sealed record Place(int Same, FieldInfo? Field, bool IsInABox = false);

    /// <summary>A memory over a field or over the bytes of an array. .NET lets everybody write such a class.</summary>
    private sealed class Over<T>(SpanOf<T> span, object owner) : MemoryManager<T>
    {
        public override Span<T> GetSpan() => span(owner);

        public override MemoryHandle Pin(int elementIndex = 0) => throw new NotSupportedException();

        public override void Unpin() => throw new NotSupportedException();

        protected override void Dispose(bool disposing)
        {
        }
    }

    private delegate Span<T> SpanOf<T>(object owner);

    private readonly Dictionary<int, Place> _places = [];

    /// <summary>What a parameter that is a span shows, when it is not an array.</summary>
    private readonly Dictionary<int, (Place Place, Type Element)> _shown = [];

    /// <summary>The written calls of a method, by the places that its parameters refer to.</summary>
    private readonly Dictionary<string, Func<object?[], object?>> _callers = [];
    private bool _hasPlaces;

    /// <summary>What was where before the call.</summary>
    private readonly List<(object? Owner, string Member, object There)> _before = [];

    /// <summary>Whether an object is never put where one of a class above its own is asked for. A model can have the condition that no such object is there.</summary>
    public bool OnlyOfTheVeryType { get; init; }

    /// <summary>Whether the method runs also when nothing was found that can be in two places. A call with a span is written here and nowhere else.</summary>
    public bool RunsAnyway { get; init; }

    /// <summary>Whether something is put into two places at all.</summary>
    public bool Shares { get; set; } = true;

    /// <summary>Whether something was shared in the last call.</summary>
    public bool HasShared { get; private set; }

    /// <summary>
    /// Where the caller of the last call still has the array or object that it got as the result, or one inside of that. Null when nowhere. A model that says nothing about it lets a caller write to
    /// the result as if nobody else had it.
    /// </summary>
    public string? ResultIsAlso { get; private set; }

    /// <summary>The arrays and objects that are in more than one place after the last call, with their places, and whether each place got it in that call.</summary>
    private readonly List<(Slot At, bool IsNew)[]> _twice = [];

    /// <summary>What was in each place when the last call had ended, by the way there.</summary>
    private Dictionary<string, object?>? _after;

    /// <summary>What the method was given, as it is after the call.</summary>
    private object?[]? _given;

    /// <summary>
    /// A place that got another array or object in the last call, and a second place that has the same one, when the model does not say so. Or what a model says to be kept, when it is not. Null when
    /// all is as the model says.
    /// </summary>
    public string? FieldIsAlso(MethodModel model)
    {
        if (_after is null) return null;
        (string From, string To)[] kept = [.. model.Keeps.Select(k => (WayTo(model, k.From), WayTo(model, k.To)))];
        foreach ((string from, string to) in kept)
            // What is in an object that has two names is listed under the first one.
            if (_after.TryGetValue(from, out object? given) && _after.TryGetValue(to, out object? there) && Behind(given) != Behind(there)) return $"{from} only and not in {to}, where the model says it is";
        foreach ((Slot At, bool IsNew)[] same in _twice)
            if (same.Any(p => p.IsNew && !kept.Any(k => IsAt(p.At, k.To) ? Behind(At(k.From).There, isWhole: true) == Behind(p.At.Get(), isWhole: true) : p.At.Way.StartsWith(k.To + ".", StringComparison.Ordinal) || p.At.Way.StartsWith(k.To + "[", StringComparison.Ordinal))))
                return string.Join(" and ", same.Select(static p => p.At.Name));
        return null;
    }

    private bool IsAt(Slot slot, string way) => At(way) is var there && there.Owner == slot.Owner && there.Member == slot.Member;

    /// <summary>What stands at the end of a way after the call. An object with two names is listed under one of them only, and the model may speak of the other.</summary>
    private (object? Owner, string? Member, object? There) At(string way)
    {
        string[] steps = way.Split('.');
        object? owner = null, there = _given![int.Parse(steps[0], CultureInfo.InvariantCulture)];
        string member = steps[0];
        foreach (string step in steps.Skip(1))
        {
            owner = there;
            if (owner is null || FieldsOf(owner.GetType()).FirstOrDefault(f => StepOf(f.MetadataToken, f.Module.ModuleVersionId) == step) is not { } field) return default;
            member = $"{field.DeclaringType!.Name}.{field.Name}";
            there = field.GetValue(owner);
        }
        return (owner, member, there);
    }

    /// <summary>A field in a way. A base class can be in another library, where the same number is another field.</summary>
    private static string StepOf(int token, Guid module) => $"{token:x}_{module:N}";

    private static string WayTo(MethodModel model, WrittenPlace place)
    {
        string way = place.Parameter.ToString(CultureInfo.InvariantCulture);
        // A constructor is given an object without content. What it leaves is the first of its results.
        ModelType type = model.Inputs[place.Parameter]?.Type ?? (model.Written.Count == 1 ? model.Result : model.Result.Parts[0].Type);
        while (type.IsOptional) type = type.Element!;
        foreach (int number in place.Path)
        {
            // What is there of a nullable field is a step of its own.
            if (type.IsOptional)
            {
                type = type.Element!;
                continue;
            }
            ModelRecord record = type.Record!;
            way += "." + StepOf(MetadataTokens.GetToken(record.Fields[number].Handle), (record.Fields[number].Home ?? record.Definition?.Assembly)?.ModuleId ?? default);
            type = record.Fields[number].Type;
        }
        return way;
    }

    /// <param name="given">What the method is given, <c>this</c> first. Objects in it are put into others.</param>
    /// <param name="types">The type of each, as the method declares it.</param>
    public void Share(object?[] given, Type[] types)
    {
        _places.Clear();
        _shown.Clear();
        (_hasPlaces, HasShared) = (false, false);
        List<Slot> slots = SlotsOf(given, types);
        for (int tries = 0, wanted = Shares ? random.Next(1, 4) : 0; tries < 20 && wanted > 0; tries++)
        {
            if (slots.Count < 2) break;
            Slot from = slots[random.Next(slots.Count)], to = slots[random.Next(slots.Count)];
            if ((from.Field is { } one && isOwn(one)) || (to.Field is { } other && isOwn(other)) || from.Get() is not { } shared || to.Get() == shared) continue;
            if (OnlyOfTheVeryType && shared.GetType() != to.Type) continue;
            object? fitting = Fitting(shared, to.Type);
            // An object that leads back to itself has no value in a model.
            if (fitting is null || (to.Owner is { } owner && Reaches(shared, owner))) continue;
            to.Set(fitting);
            HasShared = true;
            wanted--;
            slots = SlotsOf(given, types);
        }
        for (int i = 0; i < types.Length; i++)
        {
            _hasPlaces |= IsSpan(types[i]);
            if (!types[i].IsByRef) continue;
            _hasPlaces = true;
            // The value in the box is one of many calls.
            if (types[i].GetElementType() is { IsValueType: true } && given[i] is { } value) given[i] = Copy(value);
        }
        for (int i = 0; i < types.Length; i++)
        {
            if (!Shares || !types[i].IsByRef || random.Next(4) == 0) continue;
            Type element = types[i].GetElementType()!;
            Place[] places = [.. PlacesFor(i, element, given, types)];
            if (places.Length == 0) continue;
            Place place = places[random.Next(places.Length)];
            _places.Add(i, place);
            given[i] = ValueAt(place, given);
            HasShared = true;
        }
        for (int i = 0; i < types.Length; i++)
        {
            if (!Shares || !(IsSpan(types[i]) || IsMemory(types[i])) || _places.Values.Any(p => p.Same == i) || random.Next(3) == 0) continue;
            Type element = types[i].GetGenericArguments()[0];
            Place[] places = [.. PlacesToShow(i, element, given, types)];
            if (places.Length == 0) continue;
            Place place = places[random.Next(places.Length)];
            if (IsSpan(types[i]))
            {
                _shown.Add(i, (place, element));
                given[i] = Now(place, element, given);
            }
            else
            {
                Delegate span = place.Field is { } field ? SpanOver(field, place.IsInABox) : Bytes(nameof(Cast), given[place.Same]!, element).CreateDelegate(typeof(SpanOf<>).MakeGenericType(element));
                given[i] = Helper(types[i].GetGenericTypeDefinition() == typeof(Memory<>) ? nameof(MemoryOver) : nameof(ReadOnlyMemoryOver), element).Invoke(null, [span, given[place.Same]]);
            }
            HasShared = true;
        }
        // A call that ends with an exception says nothing about them.
        _twice.Clear();
        (ResultIsAlso, _after) = (null, null);
        _before.Clear();
        foreach (Slot slot in SlotsOf(given, types))
            if (slot.Get() is { } there) _before.Add((slot.Owner, slot.Member, there));
    }

    /// <summary>Not every number is one that these structs of .NET can have in a field.</summary>
    private static readonly Dictionary<Type, object> OfDotnet = new()
    {
        [typeof(bool)] = true, [typeof(nint)] = (nint)90, [typeof(nuint)] = (nuint)90, [typeof(decimal)] = 90.5m, [typeof(Int128)] = (Int128)90, [typeof(UInt128)] = (UInt128)90, [typeof(Half)] = (Half)90,
        [typeof(DateTime)] = new DateTime(90, DateTimeKind.Utc), [typeof(DateTimeOffset)] = new DateTimeOffset(2001, 2, 3, 4, 5, 6, TimeSpan.FromHours(1)), [typeof(TimeSpan)] = new TimeSpan(90), [typeof(DateOnly)] = DateOnly.FromDayNumber(90),
        [typeof(TimeOnly)] = new TimeOnly(90), [typeof(Guid)] = new Guid(90, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9), [typeof(Rune)] = new Rune('Z'), [typeof(Index)] = ^9, [typeof(Range)] = 9..^9,
    };

    /// <summary>What a variable has before a method writes it that may not read it. These are no zeros, so a model that takes it for zeros gives something else than the method. Null for a reference and for what only the stack has.</summary>
    internal static object? Before(Type type)
    {
        if (!type.IsValueType || type.IsByRefLike) return null;
        if (Nullable.GetUnderlyingType(type) is { } some) return Before(some);
        if (OfDotnet.TryGetValue(type, out object? known)) return known;
        if (type.IsEnum) return Enum.ToObject(type, 1);
        if (type.IsPrimitive) return Convert.ChangeType(90, type, CultureInfo.InvariantCulture);
        object made = RuntimeHelpers.GetUninitializedObject(type);
        // Of all others, only a vector or matrix, a pair and a tuple can have any number in any field.
        if (type.Assembly == typeof(object).Assembly && type.Namespace != "System.Numerics" && !type.IsAssignableTo(typeof(ITuple)) && !(type.IsGenericType && type.GetGenericTypeDefinition() == typeof(KeyValuePair<,>))) return made;
        foreach (FieldInfo field in FieldsOf(type))
            if (field.FieldType.IsValueType) field.SetValue(made, Before(field.FieldType));
        return made;
    }

    private IEnumerable<Place> PlacesFor(int parameter, Type element, object?[] given, Type[] types)
    {
        for (int k = 0; k < types.Length; k++)
        {
            if (k == parameter) continue;
            if (types[k].IsByRef)
            {
                if (types[k].GetElementType() == element && element.IsValueType && !_places.ContainsKey(k) && !_places.Values.Any(p => p.Same == parameter)) yield return new Place(k, null);
                continue;
            }
            if (types[k].IsValueType || given[k] is not { } owner) continue;
            if (owner is Array { Length: > 0, Rank: 1 } && owner.GetType().GetElementType() == element) yield return new Place(k, null);
            else if (owner is not Array)
            {
                // A struct that is called by way of an interface is given a place in its box, so everybody can have one.
                if (owner is ValueType && owner.GetType() == element) yield return new Place(k, null, IsInABox: true);
                foreach (FieldInfo field in FieldsOf(owner.GetType()))
                    if (field.FieldType == element && mayBeWritten(field)) yield return new Place(k, field, owner is ValueType);
            }
        }
    }

    /// <summary>What a span can show of the other things that a method is given.</summary>
    private IEnumerable<Place> PlacesToShow(int parameter, Type element, object?[] given, Type[] types)
    {
        for (int k = 0; k < types.Length; k++)
        {
            if (k == parameter || types[k].IsByRef || (types[k].IsValueType && !IsSpan(types[k])) || _shown.ContainsKey(k) || _shown.Values.Any(s => s.Place.Same == parameter) || given[k] is not { } owner) continue;
            Type? inside = owner is Array { Length: > 0, Rank: 1 } ? owner.GetType().GetElementType() : null;
            if (owner is Array && inside is null) continue;
            if (inside is null || inside is { IsValueType: true, IsPrimitive: false, IsEnum: false })
                foreach (FieldInfo field in FieldsOf(inside ?? owner.GetType()))
                    if (field.FieldType == element && mayBeWritten(field)) yield return new Place(k, field, owner is ValueType);
            if (inside is not null && inside != element && IsWhole(inside) && IsWhole(element)) yield return new Place(k, null);
        }

        // Other bytes than these can be no value of the type.
        static bool IsWhole(Type type) => type.IsEnum || (type.IsPrimitive && type != typeof(bool) && type != typeof(float) && type != typeof(double) && type != typeof(nint) && type != typeof(nuint));
    }

    /// <summary>What a span shows now.</summary>
    private static object Now(Place place, Type element, object?[] given)
    {
        object owner = given[place.Same]!;
        if (place.Field is not { } field) return Bytes(nameof(Read), owner, element).Invoke(null, [owner])!;
        Array one = Array.CreateInstance(element, 1);
        one.SetValue(field.GetValue(owner is Array all ? all.GetValue(0) : owner), 0);
        return one;
    }

    private static MethodInfo Helper(string name, params Type[] types) => typeof(SameObjects).GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!.MakeGenericMethod(types);

    private static MethodInfo Bytes(string name, object owner, Type element) => Helper(name, owner.GetType().GetElementType()!, element);

    private static Span<T> Cast<TFrom, T>(object owner) where TFrom : struct where T : struct => MemoryMarshal.Cast<TFrom, T>(((TFrom[])owner).AsSpan());

    private static T[] Read<TFrom, T>(object owner) where TFrom : struct where T : struct => Cast<TFrom, T>(owner).ToArray();

    private static Memory<T> MemoryOver<T>(SpanOf<T> span, object owner) => new Over<T>(span, owner).Memory;

    private static ReadOnlyMemory<T> ReadOnlyMemoryOver<T>(SpanOf<T> span, object owner) => new Over<T>(span, owner).Memory;

    private static Delegate SpanOver(FieldInfo field, bool isInABox)
    {
        Type span = typeof(Span<>).MakeGenericType(field.FieldType);
        var over = new DynamicMethod("over", span, [typeof(object)], typeof(SameObjects).Module, skipVisibility: true);
        ILGenerator il = over.GetILGenerator();
        il.Emit(OpCodes.Ldarg_0);
        Address(il, field, isInABox);
        il.Emit(OpCodes.Newobj, span.GetConstructor([field.FieldType.MakeByRefType()])!);
        il.Emit(OpCodes.Ret);
        return over.CreateDelegate(typeof(SpanOf<>).MakeGenericType(field.FieldType));
    }

    /// <summary>From an object, or a struct in one, to the address of its field, or from an array to that of a field of its first element.</summary>
    private static void Address(ILGenerator il, FieldInfo field, bool isInABox)
    {
        Type owner = field.DeclaringType!;
        if (isInABox)
        {
            il.Emit(OpCodes.Unbox, owner);
        }
        else if (!owner.IsValueType)
        {
            il.Emit(OpCodes.Castclass, owner);
        }
        else
        {
            il.Emit(OpCodes.Castclass, owner.MakeArrayType());
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ldelema, owner);
        }
        il.Emit(OpCodes.Ldflda, field);
    }

    /// <summary>What is in the places that <c>ref</c> parameters refer to and that spans show, after the call.</summary>
    public void ReadBack(object?[] given)
    {
        foreach ((int parameter, Place place) in _places) given[parameter] = ValueAt(place, given);
        foreach ((int parameter, (Place place, Type element)) in _shown) given[parameter] = Now(place, element, given);
    }

    /// <summary>Looks for arrays and objects that are in two places now.</summary>
    private void LookAtWhatIsShared(object?[] given, Type[] types, object? result)
    {
        List<Slot> slots = SlotsOf(given, types);
        _given = given;
        _after = slots.ToDictionary(static s => s.Way, static s => s.Get());
        (Slot At, object There)[] places = [.. slots.Select(static s => (s, Behind(s.Get(), isWhole: true)!)).Where(p => p.Item2 is not null && CanChange(p.Item2))];
        foreach (IGrouping<object, (Slot At, object There)> same in places.GroupBy(static p => p.There, ReferenceEqualityComparer.Instance))
            if (same.Count() > 1) _twice.Add([.. same.Select(p => (p.At, !_before.Exists(b => b.Owner == p.At.Owner && b.Member == p.At.Member && Behind(b.There, isWhole: true) == p.There)))]);
        if (result is null) return;
        List<Slot> results = SlotsOf([result], [result.GetType()]);
        // A model says of a field of the type object that it says nothing, and whoever reads one is refused. So nobody reaches what is behind it.
        string[] silent = [.. results.Where(static s => s.Field is not null && s.Type == typeof(object)).Select(static s => s.Way)];
        foreach (Slot slot in results.Where(s => !silent.Any(way => s.Way == way || s.Way.StartsWith(way + ".", StringComparison.Ordinal) || s.Way.StartsWith(way + "[", StringComparison.Ordinal))))
            if (Behind(slot.Get(), isWhole: true) is { } inside && CanChange(inside) && places.FirstOrDefault(p => p.There == inside) is { At: { } at }) ResultIsAlso = at.Name;
    }

    private bool CanChange(object there)
        // What stands behind an interface here gives the same each time.
        => there is Array array ? array.Length > 0 : there is not DispatchProxy && (there.GetType().Assembly == typeof(object).Assembly ? there is System.Collections.ICollection : FieldsOf(there.GetType()).Any(f => !f.IsInitOnly || mayBeWritten(f)));

    /// <summary>The same value in a box of its own. <see cref="RuntimeHelpers.GetObjectValue"/> gives a plain number back in the box that it is in.</summary>
    private static object Copy(object value)
    {
        Array one = Array.CreateInstance(value.GetType(), 1);
        one.SetValue(value, 0);
        return one.GetValue(0)!;
    }

    private static object? ValueAt(Place place, object?[] given)
        => place.Field is { } field ? field.GetValue(given[place.Same]) : given[place.Same] is Array array ? array.GetValue(0) : place.IsInABox ? Copy(given[place.Same]!) : given[place.Same];

    /// <summary>
    /// Runs the method. Reflection gives each <c>ref</c> parameter a variable of its own, so a call with such parameters is written here. So is the call of a virtual method, for which reflection takes the one
    /// of the object's own class.
    /// </summary>
    /// <param name="compiled">The method, which is the same each time.</param>
    /// <param name="given">What it is given, <c>this</c> first. Afterwards it has what the method has left there.</param>
    /// <param name="types">The type of each, as the method declares it.</param>
    public object? Invoke(MethodBase compiled, object?[] given, Type[] types)
    {
        if (compiled is not MethodInfo method || !(_hasPlaces || (method is { IsVirtual: true, IsAbstract: false, IsStatic: false } && !method.DeclaringType!.IsValueType)))
        {
            object?[] arguments = [.. given.Skip(compiled.IsStatic ? 0 : 1)];
            object? result = compiled.Invoke(compiled.IsStatic ? null : given[0], arguments);
            for (int i = 0; i < arguments.Length; i++)
                if (types[i + given.Length - arguments.Length].IsByRef) given[i + given.Length - arguments.Length] = arguments[i];
            LookAtWhatIsShared(given, types, result);
            return result;
        }
        string which = string.Join(' ', _places.OrderBy(static p => p.Key)) + string.Join(' ', _shown.OrderBy(static p => p.Key));
        if (!_callers.TryGetValue(which, out Func<object?[], object?>? call)) _callers.Add(which, call = CallOf(method, types, given));
        object? left;
        try
        {
            left = call(given);
        }
        catch (Exception thrown)
        {
            throw new TargetInvocationException(thrown);
        }
        LookAtWhatIsShared(given, types, left);
        return left;
    }

    private Func<object?[], object?> CallOf(MethodInfo method, Type[] types, object?[] given)
    {
        var caller = new DynamicMethod("call", typeof(object), [typeof(object?[])], typeof(SameObjects).Module, skipVisibility: true);
        ILGenerator il = caller.GetILGenerator();
        bool isOfAnObject = !method.IsStatic && !method.DeclaringType!.IsValueType;
        if (isOfAnObject && method is { IsVirtual: true, IsAbstract: false })
        {
            // The object can be of a derived class with a method of its own in this place, and this one is asked for. What is left of the ordinary call is that there is none on null.
            Load(0);
            il.Emit(OpCodes.Callvirt, typeof(object).GetMethod(nameof(GetType))!);
            il.Emit(OpCodes.Pop);
            isOfAnObject = false;
        }
        var locals = new LocalBuilder?[types.Length];
        for (int i = 0; i < types.Length; i++)
        {
            // A reference has no box in which a method can change it, and null has none either.
            if (!types[i].IsByRef || types[i].GetElementType() is not { } element || (element.IsValueType && Nullable.GetUnderlyingType(element) is null)) continue;
            locals[i] = il.DeclareLocal(element);
            Load(i);
            il.Emit(OpCodes.Unbox_Any, element);
            il.Emit(OpCodes.Stloc, locals[i]!);
        }
        for (int i = 0; i < types.Length; i++)
        {
            Type type = types[i];
            if (!type.IsByRef)
            {
                if (_shown.TryGetValue(i, out (Place Place, Type Element) shown))
                {
                    Load(shown.Place.Same);
                    if (shown.Place.Field is { } inside)
                    {
                        Address(il, inside, shown.Place.IsInABox);
                        il.Emit(OpCodes.Newobj, type.GetConstructor([shown.Element.MakeByRefType()])!);
                        continue;
                    }
                    Type span = typeof(Span<>).MakeGenericType(shown.Element);
                    il.Emit(OpCodes.Call, Bytes(nameof(Cast), given[shown.Place.Same]!, shown.Element));
                    if (type != span) il.Emit(OpCodes.Call, span.GetMethod("op_Implicit", [span])!);
                    continue;
                }
                Load(i);
                if (IsSpan(type))
                {
                    Type array = type.GetGenericArguments()[0].MakeArrayType();
                    il.Emit(OpCodes.Castclass, array);
                    il.Emit(OpCodes.Newobj, type.GetConstructor([array])!);
                    continue;
                }
                il.Emit(OpCodes.Unbox_Any, type);
                continue;
            }
            Type element = type.GetElementType()!;
            if (_places.TryGetValue(i, out Place? place) && place.Field is { } field)
            {
                Load(place.Same);
                Address(il, field, place.IsInABox);
            }
            else if (place is { IsInABox: false } && !types[place.Same].IsByRef)
            {
                Load(place.Same);
                il.Emit(OpCodes.Castclass, element.MakeArrayType());
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ldelema, element);
            }
            else if (locals[i] is { } local)
            {
                il.Emit(OpCodes.Ldloca, local);
            }
            else
            {
                Load(place?.Same ?? i);
                il.Emit(OpCodes.Unbox, element);
            }
        }
        il.Emit(isOfAnObject ? OpCodes.Callvirt : OpCodes.Call, method);
        LocalBuilder? given0 = null;
        if (method.ReturnType == typeof(void))
        {
            il.Emit(OpCodes.Ldnull);
        }
        else
        {
            given0 = il.DeclareLocal(method.ReturnType);
            il.Emit(OpCodes.Stloc, given0);
        }
        for (int i = 0; i < types.Length; i++)
        {
            if (locals[i] is not { } local) continue;
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldc_I4, i);
            il.Emit(OpCodes.Ldloc, local);
            il.Emit(OpCodes.Box, local.LocalType);
            il.Emit(OpCodes.Stelem_Ref);
        }
        if (given0 is not null)
        {
            il.Emit(OpCodes.Ldloc, given0);
            il.Emit(OpCodes.Box, method.ReturnType);
        }
        il.Emit(OpCodes.Ret);
        return caller.CreateDelegate<Func<object?[], object?>>();

        void Load(int number)
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldc_I4, number);
            il.Emit(OpCodes.Ldelem_Ref);
        }
    }

    /// <summary>The object itself, or a <c>Memory</c> of the same array.</summary>
    private static object? Fitting(object shared, Type type)
        => type.IsInstanceOfType(shared) || (IsSpan(type) && shared.GetType() == type.GetGenericArguments()[0].MakeArrayType()) ? shared
            : IsMemory(type) && shared.GetType() is { IsArray: true } array && array.GetElementType() == type.GetGenericArguments()[0] ? Activator.CreateInstance(type, shared) : null;

    private static bool IsMemory(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Memory<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlyMemory<>));

    /// <summary>The array behind a <c>Memory</c>, which is another box each time that it is read, or the object itself.</summary>
    /// <param name="there">What is in a place.</param>
    /// <param name="isWhole">Whether only a <c>Memory</c> of all of an array counts. A part of one that can change is a copy in a model, which refuses whatever could tell.</param>
    private static object? Behind(object? there, bool isWhole = false)
    {
        if (there is null || !IsMemory(there.GetType())) return there;
        const BindingFlags inside = BindingFlags.Instance | BindingFlags.NonPublic;
        object? array = there.GetType().GetField("_object", inside)!.GetValue(there);
        return !isWhole || array is not Array { Length: var length } || (int)there.GetType().GetField("_length", inside)!.GetValue(there)! == length ? array : there;
    }

    /// <summary>A span is given as an array, since reflection cannot hand one over.</summary>
    public static bool IsSpan(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Span<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlySpan<>));

    private static bool HasReference(Type type) => IsSpan(type) || (!type.IsValueType && type != typeof(string) && !type.IsPointer && !typeof(Delegate).IsAssignableFrom(type)) || IsMemory(type);

    private static List<Slot> SlotsOf(object?[] given, Type[] types)
    {
        var slots = new List<Slot>();
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        for (int i = 0; i < given.Length; i++)
        {
            int number = i;
            if (types[i].IsByRef || !HasReference(types[i])) continue;
            slots.Add(new Slot(i.ToString(CultureInfo.InvariantCulture), i.ToString(CultureInfo.InvariantCulture), types[i], null, i.ToString(CultureInfo.InvariantCulture), () => given[number], v => given[number] = v));
            Within(given[i], i.ToString(CultureInfo.InvariantCulture), i.ToString(CultureInfo.InvariantCulture));
        }
        return slots;

        void Within(object? owner, string name, string way)
        {
            if (owner is null || owner is string || owner is Delegate || owner.GetType().IsValueType || !seen.Add(owner)) return;
            if (owner is Array { Rank: 1 } array)
            {
                Type element = array.GetType().GetElementType()!;
                if (!HasReference(element)) return;
                for (int i = 0; i < Math.Min(array.Length, 4); i++)
                {
                    int number = i;
                    slots.Add(new Slot($"{name}[{i}]", $"{way}[{i}]", element, owner, $"[{i}]", () => array.GetValue(number), v => array.SetValue(v, number)));
                    Within(array.GetValue(i), $"{name}[{i}]", $"{way}[{i}]");
                }
                return;
            }
            // What .NET's own classes have inside is theirs, and what stands behind an interface here is no object of the program.
            if (owner.GetType().Assembly == typeof(object).Assembly || owner is DispatchProxy || owner.GetType().Assembly == typeof(SameObjects).Assembly) return;
            foreach (FieldInfo field in FieldsOf(owner.GetType()))
            {
                if (!HasReference(field.FieldType)) continue;
                slots.Add(new Slot($"{name}.{field.DeclaringType!.Name}.{field.Name}", $"{way}.{StepOf(field.MetadataToken, field.Module.ModuleVersionId)}", field.FieldType, owner, $"{field.DeclaringType.Name}.{field.Name}", () => field.GetValue(owner), v => field.SetValue(owner, v), field));
                Within(field.GetValue(owner), $"{name}.{field.DeclaringType.Name}.{field.Name}", $"{way}.{StepOf(field.MetadataToken, field.Module.ModuleVersionId)}");
            }
        }
    }

    private static bool Reaches(object from, object to)
        => ReferenceEquals(from, to) || SlotsOf([from], [from.GetType()]).Skip(1).Any(s => ReferenceEquals(s.Get(), to));

    private static IEnumerable<FieldInfo> FieldsOf(Type type)
    {
        for (Type? of = type; of is not null; of = of.BaseType)
            foreach (FieldInfo field in of.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)) yield return field;
    }
}
