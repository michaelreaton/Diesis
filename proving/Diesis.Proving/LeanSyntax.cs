// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Text;

namespace Diesis.Proving;

/// <summary>The few pieces of Lean that a model is written with. Each gives the term that Lean makes of its text.</summary>
internal static class LeanSyntax
{
    private static readonly LeanTerm NatType = LeanTerm.Const("Nat");
    private static readonly LeanTerm BoolType = LeanTerm.Const("Bool");
    private static readonly LeanTerm UnitType = LeanTerm.Const("Unit");
    private static readonly LeanTerm TextType = LeanTerm.Const("String");
    internal static readonly LeanTerm Nothing = LeanTerm.Written(LeanTerm.Const("Unit.unit"), "()", LeanTightness.Atom);
    private static readonly LeanTerm TrueValue = LeanTerm.Written(LeanTerm.Const("Bool.true"), "true", LeanTightness.Name);
    private static readonly LeanTerm FalseValue = LeanTerm.Written(LeanTerm.Const("Bool.false"), "false", LeanTightness.Name);

    public static LeanTerm Nat(BigInteger value)
    {
        LeanTerm number = LeanTerm.Number(value);
        return LeanTerm.Written(
            LeanTerm.Apply(LeanTerm.Const("OfNat.ofNat", 0), NatType, number, LeanTerm.Apply(LeanTerm.Const("instOfNatNat"), number)),
            "{0}", LeanTightness.Atom, (number, LeanTightness.Atom));
    }

    public static LeanTerm TypeOf(ModelType type) => type.Kind switch
    {
        ModelTypeKind.Bits => LeanTerm.Apply(LeanTerm.Const("BitVec"), Nat(type.Width)),
        ModelTypeKind.Bool => BoolType,
        ModelTypeKind.Unit => UnitType,
        ModelTypeKind.Real => LeanTerm.Const(type.Name!),
        ModelTypeKind.Text => LeanTerm.Const("String"),
        ModelTypeKind.Characters => LeanTerm.Const("Dotnet.Text"),
        ModelTypeKind.Record => LeanTerm.Const(type.Record!.Name),
        ModelTypeKind.Array => LeanTerm.Apply(LeanTerm.Const("Array", 0), TypeOf(type.Element!)),
        ModelTypeKind.Optional => LeanTerm.Apply(LeanTerm.Const("Option", 0), TypeOf(type.Element!)),
        ModelTypeKind.Tuple => TypeOfAll([.. type.Parts.Select(static p => TypeOf(p.Type))]),
        ModelTypeKind.Memory => LeanTerm.Const("Dotnet.Memory"),
        ModelTypeKind.End => LeanTerm.Apply(LeanTerm.Const("Dotnet.End"), TypeOf(type.Element!)),
        ModelTypeKind.Cells => LeanTerm.Apply(LeanTerm.Const("List", 0), LeanTerm.Const("Dotnet.Cell")),
        ModelTypeKind.Names => LeanTerm.Apply(LeanTerm.Const("List", 0), LeanTerm.Const("String")),
        ModelTypeKind.Method => TypeOfItself([.. type.Parts.Select(static p => TypeOf(p.Type))], TypeOf(type.Element!)),
        _ => throw new InvalidOperationException($"No Lean type for {type.Kind}."),
    };

    public static LeanTerm Outcome(ModelType type) => Outcome(TypeOf(type));

    public static LeanTerm Outcome(LeanTerm type) => LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome"), type);

    public static LeanTerm Value(ModelType type, LeanTerm? value) => Value(TypeOf(type), value);

    public static LeanTerm Value(LeanTerm type, LeanTerm? value)
    {
        LeanTerm result = value ?? Nothing;
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.value"), type, result),
            ".value {0}", LeanTightness.Application, (result, LeanTightness.Atom));
    }

    /// <summary>A call that neither returns nor throws.</summary>
    public static LeanTerm NoEnd(LeanTerm type) => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.unfinished"), type), ".unfinished", LeanTightness.Atom);

    public static LeanTerm Throws(ModelType type, string exception) => Throws(TypeOf(type), exception);

    public static LeanTerm Throws(LeanTerm type, string exception)
    {
        // Which exception a test framework has for this is its own affair.
        if (exception == TestCode.Fails) exception = "System.InvalidOperationException";
        LeanTerm name = Exception(exception);
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.throws"), type, name),
            ".throws {0}", LeanTightness.Application, (name, LeanTightness.Atom));
    }

    /// <summary>The first outcome, and what follows with its value if it has one.</summary>
    public static LeanTerm Then(ModelType from, LeanTerm to, LeanTerm first, LeanBinder result, LeanTerm rest) => Then(TypeOf(from), to, first, result, rest);

    /// <summary>The same where the type of the first result is written already.</summary>
    public static LeanTerm Then(LeanTerm from, LeanTerm to, LeanTerm first, LeanBinder result, LeanTerm rest)
    {
        LeanTerm next = LeanTerm.Lambda([result], rest);
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.bind"), from, to, first, next),
            "{0}.bind {1}", LeanTightness.Open, (first, LeanTightness.Name), (next, LeanTightness.Open));
    }

    // ---- one memory -----------------------------------------------------------------------

    /// <summary>Goes on after a call in a memory, with its result or with its exception.</summary>
    /// <param name="from">The type of what the call returns.</param>
    /// <param name="to">The type of what follows.</param>
    /// <param name="call">The call.</param>
    /// <param name="next">What follows after a result: a function of it and the memory.</param>
    /// <param name="failed">The same for the exception. Null when it is left to the caller, which only a method itself can do and no round of a loop.</param>
    /// <param name="lost">What a lost call leads to.</param>
    public static LeanTerm AndThen(LeanTerm from, LeanTerm to, LeanTerm call, LeanTerm next, LeanTerm? failed, LeanTerm lost)
        => failed is null
            ? LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.goOn"), from, ((LeanApplication)Plain(to)).Argument, call, next), "{0}.goOn {1}", LeanTightness.Open,
                (call, LeanTightness.Name), (next, LeanTightness.Open))
            : LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.andThen"), from, to, call, next, failed, lost), "{0}.andThen {1} {2} {3}", LeanTightness.Application,
                (call, LeanTightness.Name), (next, LeanTightness.Atom), (failed, LeanTightness.Atom), (lost, LeanTightness.Atom));

    /// <summary>A call of which nobody knows what it does.</summary>
    /// <param name="result">The type of what it returns.</param>
    /// <param name="name">What it is called.</param>
    /// <param name="types">The types of what it is given.</param>
    /// <param name="given">The memory, and what it is given.</param>
    /// <param name="written">The objects that it may write to even when they are texts. Null for any.</param>
    public static LeanTerm Unknown(LeanTerm result, string name, IReadOnlyList<LeanTerm> types, LeanTerm[] given, LeanTerm[]? written)
    {
        LeanTerm number = TypeOf(ModelType.Bits64), numbers = LeanTerm.Apply(LeanTerm.Const("List", 0), number);
        LeanTerm list = written is null ? LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Option.none", 0), numbers), "none", LeanTightness.Atom)
            : LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Option.some", 0), numbers, ListOf(number, written)), "some {0}", LeanTightness.Application, (ListOf(number, written), LeanTightness.Atom));
        LeanTerm text = Of(new ModelValues().Text(ModelType.Text, name), []), all = All(types, given[1..]);
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Memory.unknown"), TypeOfAll(types), given[0], result, text, all, list), written is [] ? "{0}.unknown {1} {2} {3}" : "{0}.unknown {1} {2} {3} {4}", LeanTightness.Application,
            [(given[0], LeanTightness.Name), (result, LeanTightness.Atom), (text, LeanTightness.Atom), (all, LeanTightness.Atom), .. written is [] ? [] : new[] { (list, LeanTightness.Atom) }]);
    }

    /// <summary>A call behind which some of the memory is as it was.</summary>
    /// <param name="result">The type of what the call returns.</param>
    /// <param name="call">The call.</param>
    /// <param name="before">The memory before it.</param>
    /// <param name="kept">The numbers of the objects that stay, and the cells when not all do.</param>
    /// <param name="name">A name for the memory after the call.</param>
    public static LeanTerm Keeping(LeanTerm result, LeanTerm call, LeanTerm before, IEnumerable<(LeanTerm Object, int First, int? Count)> kept, string name)
    {
        var memory = new LeanBinder(name, TypeOf(ModelType.Memory));
        LeanTerm after = new LeanVariable(memory);
        foreach ((LeanTerm @object, int first, int? count) in kept)
        {
            LeanTerm[] a = [after, before, @object, .. count is { } some ? new[] { Bits(64, (UInt128)first), Bits(64, (UInt128)some) } : []];
            after = Calculated(count is null ? RealFunction.OfMemory("keep") : RealFunction.OfMemory("keepCells"), a);
        }
        return Keeping(result, call, LeanTerm.Lambda([memory], after));
    }

    /// <summary>A call behind which the whole memory is as it was.</summary>
    /// <param name="result">The type of what the call returns.</param>
    /// <param name="call">The call.</param>
    /// <param name="before">The memory before it.</param>
    /// <param name="name">A name for the memory after the call.</param>
    public static LeanTerm KeepingAll(LeanTerm result, LeanTerm call, LeanTerm before, string name)
    {
        var memory = new LeanBinder(name, TypeOf(ModelType.Memory));
        return Keeping(result, call, LeanTerm.Lambda([memory], Calculated(RealFunction.OfMemory("keepAll"), [new LeanVariable(memory), before])));
    }

    private static LeanTerm Keeping(LeanTerm result, LeanTerm call, LeanTerm change)
        => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.keeping"), result, call, change), "{0}.keeping {1}", LeanTightness.Application, (call, LeanTightness.Name), (change, LeanTightness.Atom));

    private static LeanTerm Plain(LeanTerm term) => term is LeanNotation written ? Plain(written.Term) : term;

    /// <summary>The cells of a new object as a list.</summary>
    private static LeanTerm CellsOf(string cells)
    {
        LeanTerm type = LeanTerm.Const("Dotnet.Cell"), zero = Bits(64, 0);
        LeanTerm[] all = [.. cells.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(cell => cell switch
        {
            "o" => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Cell.object"), zero), ".object {0}", LeanTightness.Application, (zero, LeanTightness.Atom)),
            "p" => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Cell.place"), zero, zero, zero), ".place {0} {0} {0}", LeanTightness.Application, (zero, LeanTightness.Atom)),
            _ when cell.IndexOf('=', StringComparison.Ordinal) is > 0 and var at => Bytes(Nat(BigInteger.Parse(cell.AsSpan(0, at), CultureInfo.InvariantCulture)), Nat(BigInteger.Parse(cell.AsSpan(at + 1), CultureInfo.InvariantCulture))),
            _ => Bytes(Nat(BigInteger.Parse(cell, CultureInfo.InvariantCulture)), Nat(0)),
        })];
        return ListOf(type, all);

        static LeanTerm Bytes(LeanTerm size, LeanTerm bits)
            => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Cell.bytes"), size, bits), ".bytes {0} {1}", LeanTightness.Application, (size, LeanTightness.Atom), (bits, LeanTightness.Atom));
    }

    private static LeanTerm ListOf(LeanTerm type, LeanTerm[] all)
    {
        LeanTerm list = LeanTerm.Apply(LeanTerm.Const("List.nil", 0), type);
        for (int i = all.Length - 1; i >= 0; i--) list = LeanTerm.Apply(LeanTerm.Const("List.cons", 0), type, all[i], list);
        return LeanTerm.Written(list, $"[{string.Join(", ", all.Select(static (_, i) => "{" + i.ToString(CultureInfo.InvariantCulture) + "}"))}]", LeanTightness.Atom,
            [.. all.Select(static c => (c, LeanTightness.Open))]);
    }

    private static LeanTerm Bits(int width, UInt128 value) => Of(new ModelValue(ModelOperation.Literal, ModelType.Bits(width), [], value, null, 0), []);

    /// <summary>How a call in a memory ends.</summary>
    private static LeanTerm EndOf(ModelValue value, LeanTerm[] a)
    {
        LeanTerm result = TypeOf(value.Type.Element!);
        if (value.Operation == ModelOperation.EndLost) return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.End.lost"), result), ".lost", LeanTightness.Atom);
        bool isValue = value.Operation == ModelOperation.EndValue;
        LeanTerm first = a.Length == 1 ? Nothing : a[0];
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const(isValue ? "Dotnet.End.value" : "Dotnet.End.throws"), result, first, a[^1]), isValue ? ".value {0} {1}" : ".throws {0} {1}",
            LeanTightness.Application, (first, LeanTightness.Atom), (a[^1], LeanTightness.Atom));
    }

    /// <summary>A calculation. One with a memory is written behind it: <c>m.read32 o c x</c>.</summary>
    private static LeanTerm Calculated(RealFunction function, LeanTerm[] a)
    {
        const string memory = "Dotnet.Memory.";
        LeanTerm made = LeanTerm.Apply(LeanTerm.Const(function.Name), a);
        if (!function.Name.StartsWith(memory, StringComparison.Ordinal) || function.Arguments[0].Kind != ModelTypeKind.Memory) return made;
        string arguments = string.Concat(Enumerable.Range(1, a.Length - 1).Select(static i => " {" + i.ToString(CultureInfo.InvariantCulture) + "}"));
        return LeanTerm.Written(made, $"{{0}}.{function.Name[memory.Length..]}{arguments}", a.Length == 1 ? LeanTightness.Name : LeanTightness.Application,
            [.. a.Select(static (v, i) => (v, i == 0 ? LeanTightness.Name : LeanTightness.Atom))]);
    }

    // ---- loops ----------------------------------------------------------------------------

    /// <summary>What a round has as its result: the state for the next one, or the result of the loop.</summary>
    public static LeanTerm Step(LeanTerm state, LeanTerm result) => LeanTerm.Written(
        LeanTerm.Apply(LeanTerm.Const("Dotnet.Step"), state, result), "Dotnet.Step {0} {1}", LeanTightness.Application,
        (state, LeanTightness.Atom), (result, LeanTightness.Atom));

    public static LeanTerm Next(LeanTerm state, LeanTerm result, LeanTerm value) => LeanTerm.Written(
        LeanTerm.Apply(LeanTerm.Const("Dotnet.Step.next"), state, result, value), ".next {0}", LeanTightness.Application, (value, LeanTightness.Atom));

    public static LeanTerm Done(LeanTerm state, LeanTerm result, LeanTerm? value)
    {
        LeanTerm given = value ?? Nothing;
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Step.done"), state, result, given), ".done {0}", LeanTightness.Application,
            (given, LeanTightness.Atom));
    }

    /// <summary>Several types as one, nested to the right as Lean does.</summary>
    public static LeanTerm TypeOfAll(IReadOnlyList<LeanTerm> types)
    {
        if (types.Count == 0) return UnitType;
        LeanTerm all = types[^1];
        for (int i = types.Count - 2; i >= 0; i--)
            all = LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Prod", 0, 0), types[i], all), "{0} × {1}", LeanTightness.Operator,
                (types[i], LeanTightness.Application), (all, LeanTightness.Operator));
        return all;
    }

    /// <summary>Several values as one.</summary>
    public static LeanTerm All(IReadOnlyList<LeanTerm> types, IReadOnlyList<LeanTerm> values)
    {
        if (types.Count == 0) return Nothing;
        LeanTerm all = values[^1];
        string text = "{0}";
        for (int i = types.Count - 2; i >= 0; i--)
            all = LeanTerm.Apply(LeanTerm.Const("Prod.mk", 0, 0), types[i], TypeOfAll([.. types.Skip(i + 1)]), values[i], all);
        if (types.Count == 1) return all;
        text = string.Join(", ", values.Select(static (_, i) => "{" + i.ToString(CultureInfo.InvariantCulture) + "}"));
        return LeanTerm.Written(all, $"({text})", LeanTightness.Name, [.. values.Select(static v => (v, LeanTightness.Open))]);
    }

    /// <summary>A function with each of several values that are given as one.</summary>
    private static LeanTerm WithEach(IReadOnlyList<LeanTerm> types, LeanTerm function, LeanBinder all)
    {
        LeanTerm rest = LeanTerm.Variable(all);
        for (int i = 0; i < types.Count - 1; i++)
        {
            LeanTerm others = TypeOfAll([.. types.Skip(i + 1)]);
            function = LeanTerm.Apply(function, First(types[i], others, rest));
            rest = Second(types[i], others, rest);
        }
        return types.Count == 0 ? function : LeanTerm.Apply(function, rest);
    }

    /// <summary>The type of what a method that calls itself is given to call.</summary>
    public static LeanTerm TypeOfItself(IReadOnlyList<LeanTerm> types, LeanTerm result)
    {
        LeanTerm given = TypeOfAll(types), gives = Outcome(result);
        return LeanTerm.Written(LeanTerm.Arrow([new LeanBinder("_", given)], gives), "{0} → {1}", LeanTightness.Open, (given, LeanTightness.Operator), (gives, LeanTightness.Open));
    }

    /// <summary>A method that calls itself. The function for one call gets what to call, and then its parameters one by one.</summary>
    public static LeanTerm Recursion(IReadOnlyList<LeanTerm> types, LeanTerm result, LeanTerm call, LeanTerm start)
    {
        LeanTerm function = call;
        if (types.Count != 1)
        {
            LeanBinder self = new("self", TypeOfItself(types, result)), all = new("s", TypeOfAll(types));
            function = LeanTerm.Lambda([self, all], WithEach(types, LeanTerm.Apply(call, LeanTerm.Variable(self)), all));
        }
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.recursion"), TypeOfAll(types), result, function, start), "Dotnet.recursion {0} {1}",
            LeanTightness.Application, (function, LeanTightness.Atom), (start, LeanTightness.Atom));
    }

    // ---- methods that call each other --------------------------------------------------------

    /// <summary>What such methods are when no call is left.</summary>
    public static LeanTerm NoCalls(ModelRecord methods)
        => MethodsOf(methods, static type =>
        {
            return LeanTerm.Lambda([new LeanBinder("_", GivenTo(type))], NoEnd(TypeOf(type.Element!)));
        });

    /// <summary>One call of each of such methods.</summary>
    /// <param name="methods">The structure with a field for each of them.</param>
    /// <param name="calls">The definitions for one call, in the order of the fields.</param>
    /// <param name="self">What the calls in it go to.</param>
    public static LeanTerm OneCallOfEach(ModelRecord methods, IReadOnlyList<string> calls, LeanBinder self)
    {
        int next = 0;
        return MethodsOf(methods, type =>
        {
            LeanTerm call = LeanTerm.Apply(LeanTerm.Const(calls[next++]), LeanTerm.Variable(self));
            if (type.Parts.Count == 1) return call;
            var all = new LeanBinder("s", GivenTo(type));
            return LeanTerm.Lambda([all], WithEach([.. type.Parts.Select(static p => TypeOf(p.Type))], call, all));
        });
    }

    private static LeanTerm GivenTo(ModelType method) => TypeOfAll([.. method.Parts.Select(static p => TypeOf(p.Type))]);

    private static LeanTerm MethodsOf(ModelRecord methods, Func<ModelType, LeanTerm> each)
    {
        LeanTerm[] all = [.. methods.Fields.Select(f => each(f.Type))];
        return LeanTerm.Record(LeanTerm.Apply(LeanTerm.Const(methods.Name + ".mk"), all), null, [.. methods.Fields.Zip(all, static (f, m) => (f.Name, m))]);
    }

    /// <summary>One of several methods that call each other.</summary>
    /// <param name="methods">The structure with a field for each of them.</param>
    /// <param name="field">Which one it is.</param>
    /// <param name="none">The definition with <see cref="NoCalls"/>.</param>
    /// <param name="each">The definition with <see cref="OneCallOfEach"/>.</param>
    /// <param name="given">What it is given.</param>
    public static LeanTerm Together(ModelRecord methods, ModelField field, string none, string each, IReadOnlyList<LeanTerm> given)
    {
        LeanTerm[] types = [.. field.Type.Parts.Select(static p => TypeOf(p.Type))];
        LeanTerm never = LeanTerm.Const(none), one = LeanTerm.Const(each), which = LeanTerm.Const($"{methods.Name}.{field.Name}"), all = All(types, given);
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.together"), LeanTerm.Const(methods.Name), TypeOfAll(types), TypeOf(field.Type.Element!), never, one, which, all), "Dotnet.together {0} {1} {2} {3}",
            LeanTightness.Application, (never, LeanTightness.Atom), (one, LeanTightness.Atom), (which, LeanTightness.Atom), (all, LeanTightness.Atom));
    }

    /// <summary>A call of one of the methods, by its field.</summary>
    public static LeanTerm CallOf(ModelRecord methods, ModelField field, LeanTerm self, LeanTerm[] given)
    {
        LeanTerm all = All([.. field.Type.Parts.Select(static p => TypeOf(p.Type))], given);
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const($"{methods.Name}.{field.Name}"), self, all), $"{{0}}.{field.Name} {{1}}", LeanTightness.Application, (self, LeanTightness.Name), (all, LeanTightness.Atom));
    }

    /// <summary>A loop. The function for a round has a parameter for each value of the state, and gets them one by one.</summary>
    public static LeanTerm Loop(IReadOnlyList<LeanTerm> types, LeanTerm result, LeanTerm round, LeanTerm start, string name = "s")
    {
        LeanTerm state = TypeOfAll(types);
        LeanTerm function = round;
        if (types.Count != 1)
        {
            var binder = new LeanBinder(types.Count == 0 ? "_" : name, state);
            function = LeanTerm.Lambda([binder], WithEach(types, round, binder));
        }
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.loop"), state, result, function, start), "Dotnet.loop {0} {1}",
            LeanTightness.Application, (function, LeanTightness.Atom), (start, LeanTightness.Atom));
    }

    private static LeanTerm First(LeanTerm first, LeanTerm second, LeanTerm of)
        => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Prod.fst", 0, 0), first, second, of), "{0}.1", LeanTightness.Name, (of, LeanTightness.Name));

    private static LeanTerm Second(LeanTerm first, LeanTerm second, LeanTerm of)
        => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Prod.snd", 0, 0), first, second, of), "{0}.2", LeanTightness.Name, (of, LeanTightness.Name));

    /// <summary>One part of a value that has parts.</summary>
    private static LeanTerm Part(ModelType type, int number, LeanTerm of)
    {
        if (type.Kind == ModelTypeKind.Record)
        {
            string field = type.Parts[number].Name;
            return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const($"{type.Record!.Name}.{field}"), of), $"{{0}}.{field}", LeanTightness.Name, (of, LeanTightness.Name));
        }
        LeanTerm[] types = [.. type.Parts.Select(static p => TypeOf(p.Type))];
        for (int i = 0; i < number; i++) of = Second(types[i], TypeOfAll(types[(i + 1)..]), of);
        return number == types.Length - 1 ? of : First(types[number], TypeOfAll(types[(number + 1)..]), of);
    }

    /// <summary>A value made of its parts. If it is a variable with some parts changed, only these are written.</summary>
    private static LeanTerm Whole(ModelValue value, LeanTerm[] parts, Func<ModelValue, bool> isVariable, Func<ModelValue, LeanTerm> write)
    {
        if (value.Type.Kind == ModelTypeKind.Tuple) return All([.. value.Type.Parts.Select(static p => TypeOf(p.Type))], parts);
        LeanTerm made = LeanTerm.Apply(LeanTerm.Const(value.Type.Record!.Name + ".mk"), parts);
        ModelValue? from = value.Arguments.Where((_, i) => IsKept(i)).Select(static p => p.Arguments[0]).FirstOrDefault();
        // Lean would make the variable itself of it.
        if (Enumerable.Range(0, parts.Length).All(i => IsKept(i) && value.Arguments[i].Arguments[0] == from)) return made;
        return LeanTerm.Record(made, from is null ? null : write(from),
            [.. value.Type.Parts.Select((p, i) => (p.Name, Value: parts[i], Kept: from is not null && IsKept(i) && value.Arguments[i].Arguments[0] == from))
                .Where(static f => !f.Kept).Select(static f => (f.Name, f.Value))]);

        bool IsKept(int i) => value.Arguments[i] is { Operation: ModelOperation.Part } p && p.Literal == (ulong)i && p.Arguments[0].Type == value.Type && isVariable(p.Arguments[0]);
    }

    /// <summary>The exceptions with a name of their own in the library.</summary>
    internal static readonly Dictionary<string, string> KnownExceptions = new()
    {
        ["System.OverflowException"] = "overflow",
        ["System.DivideByZeroException"] = "divideByZero",
        ["System.IndexOutOfRangeException"] = "indexOutOfRange",
        ["System.NullReferenceException"] = "nullReference",
        ["System.ArgumentException"] = "argument",
        ["System.ArgumentNullException"] = "argumentNull",
        ["System.ArgumentOutOfRangeException"] = "argumentOutOfRange",
        ["System.InvalidOperationException"] = "invalidOperation",
        ["System.NotSupportedException"] = "notSupported",
        ["System.NotImplementedException"] = "notImplemented",
        ["System.FormatException"] = "format",
        ["System.InvalidCastException"] = "invalidCast",
    };

    private static LeanTerm Exception(string name)
    {
        if (KnownExceptions.TryGetValue(name, out string? known))
            return LeanTerm.Written(LeanTerm.Const("Dotnet.Exn." + known), "." + known, LeanTightness.Atom);
        // Any other has the letters of its name as one number. Two names never give the same.
        LeanTerm number = Nat(new BigInteger(Encoding.UTF8.GetBytes(name), isUnsigned: true, isBigEndian: true));
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Exn.other"), number),
            ".other {0} /- " + name + " -/", LeanTightness.Application, (number, LeanTightness.Atom));
    }

    /// <summary><c>if</c> on a condition that is a value of <c>Bool</c>.</summary>
    public static LeanTerm If(LeanTerm type, LeanTerm condition, LeanTerm first, LeanTerm second)
        => Ite(type, LeanTerm.Written(Eq(BoolType, condition, TrueValue), "{0}", LeanTightness.Operator, (condition, LeanTightness.Operator)),
            LeanTerm.Apply(LeanTerm.Const("instDecidableEqBool"), condition, TrueValue), first, second);

    /// <summary><c>if</c> on the equality of two values.</summary>
    public static LeanTerm IfEqual(LeanTerm type, ModelType of, LeanTerm a, LeanTerm b, LeanTerm first, LeanTerm second)
        => Ite(type, Equation(of, a, b), DecidableEquation(of, a, b), first, second);

    private static LeanTerm Ite(LeanTerm type, LeanTerm condition, LeanTerm decidable, LeanTerm first, LeanTerm second)
        => LeanTerm.Choice(LeanTerm.Apply(LeanTerm.Const("ite", 1), type, condition, decidable, first, second), condition, first, second);

    private static LeanTerm Eq(LeanTerm type, LeanTerm a, LeanTerm b) => LeanTerm.Apply(LeanTerm.Const("Eq", 1), type, a, b);

    private static LeanTerm Equation(ModelType of, LeanTerm a, LeanTerm b)
        => LeanTerm.Written(Eq(TypeOf(of), a, b), "{0} = {1}", LeanTightness.Operator, (a, LeanTightness.Application), (b, LeanTightness.Application));

    /// <summary>That Lean can decide whether two keys of a dictionary are one.</summary>
    private static LeanTerm DecidableEquality(ModelType of)
        => of == ModelType.Bool ? LeanTerm.Const("instDecidableEqBool") : of == ModelType.Text ? LeanTerm.Const("instDecidableEqString") : LeanTerm.Apply(LeanTerm.Const("instDecidableEqBitVec"), Nat(of.Width));

    private static LeanTerm DecidableEquation(ModelType of, LeanTerm a, LeanTerm b)
        => of == ModelType.Bool ? LeanTerm.Apply(LeanTerm.Const("instDecidableEqBool"), a, b)
            : of == ModelType.Text ? LeanTerm.Apply(LeanTerm.Const("instDecidableEqString"), a, b)
            : of == ModelType.Characters ? LeanTerm.Apply(LeanTerm.Const("Dotnet.instDecidableEqText"), a, b)
            : LeanTerm.Apply(LeanTerm.Const("instDecidableEqBitVec"), Nat(of.Width), a, b);

    // ---- arrays ---------------------------------------------------------------------------

    /// <summary><c>if</c> on whether an array has an element with a number.</summary>
    public static LeanTerm IfInRange(LeanTerm type, ModelType array, LeanTerm index, LeanTerm of, LeanTerm first, LeanTerm second)
        => Ite(type, IsInRange(array, index, of), DecidableInRange(array, index, of), first, second);

    private static LeanTerm IsInRange(ModelType array, LeanTerm index, LeanTerm of)
    {
        LeanTerm number = Number(index);
        LeanTerm size = Size(array, of);
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("LT.lt", 0), NatType, LeanTerm.Const("instLTNat"), number, size), "{0} < {1}", LeanTightness.Operator,
            (number, LeanTightness.Application), (size, LeanTightness.Application));
    }

    private static LeanTerm DecidableInRange(ModelType array, LeanTerm index, LeanTerm of)
        => LeanTerm.Apply(LeanTerm.Const("Nat.decLt"), Number(index), Size(array, of));

    /// <summary>A number of 32 bits as a <c>Nat</c>. A negative one is larger than any array.</summary>
    private static LeanTerm Number(LeanTerm bits)
        => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("BitVec.toNat"), Nat(32), bits), "{0}.toNat", LeanTightness.Name, (bits, LeanTightness.Name));

    private static LeanTerm Size(ModelType array, LeanTerm of)
        => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.size", 0), TypeOf(array.Element!), of), "{0}.size", LeanTightness.Name, (Before(array, of), LeanTightness.Name));

    private const string NoElements = "#[]";

    /// <summary>An array in front of a dot. Lean has to know the type there, and <c>#[]</c> alone does not say it.</summary>
    private static LeanTerm Before(ModelType array, LeanTerm of)
        => of is LeanNotation { Format: NoElements } ? LeanTerm.Written(of, $"(#[] : {TypeOf(array).Write()})", LeanTightness.Name) : of;

    /// <summary>A value, given its arguments.</summary>
    /// <param name="value">The value.</param>
    /// <param name="a">Its arguments.</param>
    /// <param name="write">Writes a variable. Only a value with parts needs it.</param>
    public static LeanTerm Of(ModelValue value, LeanTerm[] a, Func<ModelValue, LeanTerm>? write = null)
    {
        ModelType of = value.Arguments.Count > 0 ? value.Arguments[0].Type : value.Type;
        switch (value.Operation)
        {
            case ModelOperation.Part:
                return Part(of, (int)value.Literal, a[0]);
            case ModelOperation.Whole:
                return Whole(value, a, v => write is not null && v.Operation == ModelOperation.Variable, v => write!(v));
            case ModelOperation.True:
                return TrueValue;
            case ModelOperation.False:
                return FalseValue;
            case ModelOperation.Literal:
            {
                LeanTerm number = Nat(value.Literal);
                LeanTerm width = Nat(value.Type.Width);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("BitVec.ofNat"), width, number), "{0}#{1}", LeanTightness.Atom,
                    (number, LeanTightness.Atom), (width, LeanTightness.Atom));
            }
            case ModelOperation.Add:
                return Operator("+", "HAdd.hAdd", "instHAdd", "BitVec.instAdd");
            case ModelOperation.Subtract:
                return Operator("-", "HSub.hSub", "instHSub", "BitVec.instSub");
            case ModelOperation.Multiply:
                return Operator("*", "HMul.hMul", "instHMul", "BitVec.instMul");
            case ModelOperation.UnsignedDivide:
                return Operator("/", "HDiv.hDiv", "instHDiv", "BitVec.instDiv");
            case ModelOperation.UnsignedRemainder:
                return Operator("%", "HMod.hMod", "instHMod", "BitVec.instMod");
            case ModelOperation.And:
                return Operator("&&&", "HAnd.hAnd", "instHAndOfAndOp", "BitVec.instAndOp");
            case ModelOperation.Or:
                return Operator("|||", "HOr.hOr", "instHOrOfOrOp", "BitVec.instOrOp");
            case ModelOperation.Xor:
                return Operator("^^^", "HXor.hXor", "instHXorOfXorOp", "BitVec.instXorOp");
            case ModelOperation.ShiftLeft:
                return ShiftOperator("<<<", "HShiftLeft.hShiftLeft", "BitVec.instHShiftLeft");
            case ModelOperation.UnsignedShiftRight:
                return ShiftOperator(">>>", "HShiftRight.hShiftRight", "BitVec.instHShiftRight");
            case ModelOperation.SignedShiftRight:
                return LeanTerm.Written(
                    LeanTerm.Apply(LeanTerm.Const("BitVec.sshiftRight'"), Nat(of.Width), Nat(value.Arguments[1].Type.Width), a[0], a[1]),
                    "{0}.sshiftRight' {1}", LeanTightness.Application, (a[0], LeanTightness.Name), (a[1], LeanTightness.Atom));
            case ModelOperation.Negate:
                return Prefix("-", "Neg.neg", "BitVec.instNeg");
            case ModelOperation.Complement:
                return Prefix("~~~", "Complement.complement", "BitVec.instComplement");
            case ModelOperation.SignExtend:
                return Resize("signExtend");
            case ModelOperation.ZeroExtend or ModelOperation.Truncate:
                return Resize("setWidth");
            case ModelOperation.Equal:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Decidable.decide"), Equation(of, a[0], a[1]), DecidableEquation(of, a[0], a[1])),
                    "decide ({0})", LeanTightness.Application, (Equation(of, a[0], a[1]), LeanTightness.Operator));
            case ModelOperation.BoolNot:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Bool.not"), a[0]), "!{0}", LeanTightness.Operator, (a[0], LeanTightness.Atom));
            case ModelOperation.BoolAnd:
                return Logical("&&", "Bool.and");
            case ModelOperation.BoolOr:
                return Logical("||", "Bool.or");
            case ModelOperation.Element:
            {
                LeanTerm number = Number(a[1]);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.getD", 0), TypeOf(of.Element!), a[0], number, a[2]), "{0}.getD {1} {2}", LeanTightness.Application,
                    (Before(of, a[0]), LeanTightness.Name), (number, LeanTightness.Atom), (a[2], LeanTightness.Atom));
            }
            case ModelOperation.SetElement:
            {
                LeanTerm number = Number(a[1]);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.setIfInBounds", 0), TypeOf(of.Element!), a[0], number, a[2]), "{0}.setIfInBounds {1} {2}",
                    LeanTightness.Application, (Before(of, a[0]), LeanTightness.Name), (number, LeanTightness.Atom), (a[2], LeanTightness.Atom));
            }
            case ModelOperation.Length:
                return LeanTerm.Apply(LeanTerm.Const("BitVec.ofNat"), Nat(32), Size(of, a[0]));
            case ModelOperation.InRange:
            {
                LeanTerm question = IsInRange(value.Arguments[1].Type, a[0], a[1]);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Decidable.decide"), question, DecidableInRange(value.Arguments[1].Type, a[0], a[1])),
                    "decide ({0})", LeanTightness.Application, (question, LeanTightness.Operator));
            }
            case ModelOperation.NewArray:
            {
                LeanTerm number = Number(a[0]);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.replicate", 0), TypeOf(value.Type.Element!), number, a[1]), "Array.replicate {0} {1}",
                    LeanTightness.Application, (number, LeanTightness.Atom), (a[1], LeanTightness.Atom));
            }
            case ModelOperation.Text:
                return value.Type == ModelType.Characters ? Characters(value.Name) : LeanTerm.Text(value.Name!);
            case ModelOperation.IsNull:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Text.isNull"), a[0]), "{0}.isNull", LeanTightness.Name, (a[0], LeanTightness.Name));
            case ModelOperation.Units:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.Text.units"), a[0]), "{0}.units", LeanTightness.Name, (a[0], LeanTightness.Name));
            case ModelOperation.TextOf:
                return LeanTerm.Apply(LeanTerm.Const("Dotnet.Text.of"), a[0]);
            case ModelOperation.None:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Option.none", 0), TypeOf(value.Type.Element!)), "Option.none", LeanTightness.Atom);
            case ModelOperation.Some:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Option.some", 0), TypeOf(of), a[0]), "Option.some {0}", LeanTightness.Application, (a[0], LeanTightness.Atom));
            case ModelOperation.IsNone:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Option.isNone", 0), TypeOf(of.Element!), a[0]), "{0}.isNone", LeanTightness.Name, (a[0], LeanTightness.Name));
            case ModelOperation.Content:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Option.getD", 0), TypeOf(of.Element!), a[0], a[1]), "{0}.getD {1}", LeanTightness.Application,
                    (a[0], LeanTightness.Name), (a[1], LeanTightness.Atom));
            case ModelOperation.Lookup:
            {
                ModelType key = value.Arguments[1].Type;
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.lookup"), TypeOf(key), TypeOf(value.Type.Element!), DecidableEquality(key), a[0], a[1]), "Dotnet.lookup {0} {1}", LeanTightness.Application,
                    (a[0], LeanTightness.Atom), (a[1], LeanTightness.Atom));
            }
            case ModelOperation.Real:
                return NumberOf(value);
            case ModelOperation.Calculate:
                return Calculated(RealFunction.All[(int)value.Literal], a);
            case ModelOperation.CellNumber:
                return LeanTerm.Written(Bits(64, value.Literal), $"{{0}} /- {value.Name!.Replace("-/", "- /", StringComparison.Ordinal)} -/", LeanTightness.Application, (Bits(64, value.Literal), LeanTightness.Atom));
            case ModelOperation.Cells:
                return CellsOf(value.Name!);
            case ModelOperation.Names:
            {
                var texts = new ModelValues();
                return ListOf(LeanTerm.Const("String"), [.. value.Name!.Split('\n', StringSplitOptions.RemoveEmptyEntries).Select(n => Of(texts.Text(ModelType.Text, n), []))]);
            }
            case ModelOperation.JoinedText:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("HAppend.hAppend", 0, 0, 0), TextType, TextType, TextType, LeanTerm.Apply(LeanTerm.Const("instHAppendOfAppend", 0), TextType, LeanTerm.Const("instAppendString")), a[0], a[1]),
                    // Lean reads several of them from the left, as they are.
                    "{0} ++ {1}", LeanTightness.Operator, (a[0], value.Arguments[0].Operation == ModelOperation.JoinedText ? LeanTightness.Operator : LeanTightness.Application), (a[1], LeanTightness.Application));
            case ModelOperation.EndValue or ModelOperation.EndThrows or ModelOperation.EndLost:
                return EndOf(value, a);
            case ModelOperation.EmptyArray:
            {
                LeanTerm element = TypeOf(value.Type.Element!);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("List.toArray", 0), element, LeanTerm.Apply(LeanTerm.Const("List.nil", 0), element)), NoElements, LeanTightness.Atom);
            }
            case ModelOperation.Elements:
                return Elements(TypeOf(value.Type.Element!), a);
            case ModelOperation.Constant:
                return LeanTerm.Const(LeanNames.Of(value.Function!));
            case ModelOperation.Push:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.push", 0), TypeOf(of.Element!), a[0], a[1]), "{0}.push {1}", LeanTightness.Application,
                    (Before(of, a[0]), LeanTightness.Name), (a[1], LeanTightness.Atom));
            case ModelOperation.Fill:
            {
                LeanTerm size = Size(of, a[0]);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.replicate", 0), TypeOf(of.Element!), size, a[1]), "Array.replicate {0} {1}",
                    LeanTightness.Application, (size, LeanTightness.Atom), (a[1], LeanTightness.Atom));
            }
            case ModelOperation.Append:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.append", 0), TypeOf(of.Element!), a[0], a[1]), "{0}.append {1}", LeanTightness.Application,
                    (Before(of, a[0]), LeanTightness.Name), (a[1], LeanTightness.Atom));
            case ModelOperation.Reverse:
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.reverse", 0), TypeOf(of.Element!), a[0]), "{0}.reverse", LeanTightness.Name, (Before(of, a[0]), LeanTightness.Name));
            case ModelOperation.Sort:
            {
                ModelType key = of.Element!;
                LeanTerm order = (KeyOrder)(int)(value.Literal >> 1) switch
                {
                    KeyOrder.Signed => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("BitVec.sle"), Nat(key.Width)), "BitVec.sle", LeanTightness.Name),
                    KeyOrder.Unsigned => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("BitVec.ule"), Nat(key.Width)), "BitVec.ule", LeanTightness.Name),
                    KeyOrder.Bool => LeanTerm.Const("Dotnet.boolLe"),
                    KeyOrder.Double => LeanTerm.Const("Dotnet.Double.sortsBefore"),
                    KeyOrder.Single => LeanTerm.Const("Dotnet.Single.sortsBefore"),
                    _ => LeanTerm.Const("Dotnet.Decimal.le"),
                };
                if ((value.Literal & 1) != 0) order = LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.down"), TypeOf(key), order), "Dotnet.down {0}", LeanTightness.Application, (order, LeanTightness.Atom));
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.sortBy"), TypeOf(key), TypeOf(value.Type.Element!), order, a[0], a[1]), "Dotnet.sortBy {0} {1} {2}", LeanTightness.Application,
                    (order, LeanTightness.Atom), (Before(of, a[0]), LeanTightness.Atom), (Before(value.Type, a[1]), LeanTightness.Atom));
            }
            case ModelOperation.Copy:
            {
                LeanTerm start = Number(a[1]), place = Number(a[3]), count = Number(a[4]);
                return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Dotnet.copy"), TypeOf(of.Element!), a[0], start, a[2], place, count), "Dotnet.copy {0} {1} {2} {3} {4}", LeanTightness.Application,
                    (a[0], LeanTightness.Atom), (start, LeanTightness.Atom), (a[2], LeanTightness.Atom), (place, LeanTightness.Atom), (count, LeanTightness.Atom));
            }
            case ModelOperation.Select:
                return value.Arguments[0].Operation == ModelOperation.Equal
                    ? throw new InvalidOperationException("The equation is written by the caller.")
                    : If(TypeOf(value.Type), a[0], a[1], a[2]);
            default:
                return QuestionNames.TryGetValue(value.Operation, out string? name) ? Method(name)
                    : throw new InvalidOperationException($"No Lean text for {value.Operation}.");
        }

        LeanTerm Operator(string sign, string function, string instance, string own)
        {
            LeanTerm type = TypeOf(of);
            LeanTerm operation = LeanTerm.Apply(LeanTerm.Const(instance, 0), type, LeanTerm.Apply(LeanTerm.Const(own), Nat(of.Width)));
            return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const(function, 0, 0, 0), type, type, type, operation, a[0], a[1]),
                $"{{0}} {sign} {{1}}", LeanTightness.Operator, (a[0], LeanTightness.Application), (a[1], LeanTightness.Application));
        }

        LeanTerm ShiftOperator(string sign, string function, string own)
        {
            LeanTerm type = TypeOf(of);
            ModelType by = value.Arguments[1].Type;
            LeanTerm operation = LeanTerm.Apply(LeanTerm.Const(own), Nat(of.Width), Nat(by.Width));
            return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const(function, 0, 0, 0), type, TypeOf(by), type, operation, a[0], a[1]),
                $"{{0}} {sign} {{1}}", LeanTightness.Operator, (a[0], LeanTightness.Application), (a[1], LeanTightness.Application));
        }

        LeanTerm Prefix(string sign, string function, string own)
            => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const(function, 0), TypeOf(of), LeanTerm.Apply(LeanTerm.Const(own), Nat(of.Width)), a[0]),
                sign + "{0}", LeanTightness.Operator, (a[0], LeanTightness.Atom));

        LeanTerm Logical(string sign, string function)
            => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const(function), a[0], a[1]), $"{{0}} {sign} {{1}}", LeanTightness.Operator,
                (a[0], LeanTightness.Application), (a[1], LeanTightness.Application));

        LeanTerm Resize(string name)
        {
            LeanTerm width = Nat(value.Type.Width);
            return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("BitVec." + name), Nat(of.Width), width, a[0]), $"{{0}}.{name} {{1}}",
                LeanTightness.Application, (a[0], LeanTightness.Name), (width, LeanTightness.Atom));
        }

        LeanTerm Method(string name)
            => LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("BitVec." + name), [Nat(of.Width), .. a]), $"{{0}}.{name} {{1}}",
                LeanTightness.Application, (a[0], LeanTightness.Name), (a[1], LeanTightness.Atom));
    }

    /// <summary>An array by its elements. Lean writes a long one in another way than the kernel has it, so it is put together from short ones.</summary>
    private static LeanTerm Elements(LeanTerm element, ReadOnlySpan<LeanTerm> all)
    {
        const int most = 32;
        if (all.Length > most)
        {
            LeanTerm first = Elements(element, all[..most]), rest = Elements(element, all[most..]);
            return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Array.append", 0), element, first, rest), "{0}.append ({1})", LeanTightness.Application, (first, LeanTightness.Name), (rest, LeanTightness.Open));
        }
        LeanTerm list = LeanTerm.Apply(LeanTerm.Const("List.nil", 0), element);
        for (int i = all.Length - 1; i >= 0; i--) list = LeanTerm.Apply(LeanTerm.Const("List.cons", 0), element, all[i], list);
        return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("List.toArray", 0), element, list),
            $"#[{string.Join(", ", Enumerable.Range(0, all.Length).Select(static i => $"{{{i.ToString(CultureInfo.InvariantCulture)}}}"))}]", LeanTightness.Atom, [.. all.ToArray().Select(static e => (e, LeanTightness.Open))]);
    }

    /// <summary>A text by its characters, with the text itself in a comment.</summary>
    private static LeanTerm Characters(string? text)
    {
        if (text is null) return LeanTerm.Const("Dotnet.Text.null");
        LeanTerm bits = TypeOf(ModelType.Bits16);
        LeanTerm units = text.Length == 0 ? Of(new ModelValue(ModelOperation.EmptyArray, ModelType.ArrayOf(ModelType.Bits16), [], 0, null, 0), [])
            : Elements(bits, [.. text.Select(static c => Of(new ModelValue(ModelOperation.Literal, ModelType.Bits16, [], c, null, 0), []))]);
        LeanTerm made = LeanTerm.Apply(LeanTerm.Const("Dotnet.Text.of"), units);
        // Nothing in the comment may end it, or be a line of its own. The braces are places for a term.
        string shown = CodeText.Of(text).Replace("-/", "- /", StringComparison.Ordinal).Replace("/-", "/ -", StringComparison.Ordinal);
        return shown.AsSpan().ContainsAny('{', '}') ? LeanTerm.Written(made, "Dotnet.Text.of {0}", LeanTightness.Application, (units, LeanTightness.Atom))
            : LeanTerm.Written(made, $"Dotnet.Text.of {{0}} /- {shown} -/", LeanTightness.Application, (units, LeanTightness.Atom));
    }

    /// <summary>A value without variables.</summary>
    public static LeanTerm OfKnown(ModelValue value) => Of(value, [.. value.Arguments.Select(OfKnown)]);

    /// <summary>A <c>double</c> or <c>float</c> by its bits, with the number itself in a comment, and a <c>decimal</c> by its digits and how many of them stand behind the point.</summary>
    private static LeanTerm NumberOf(ModelValue value)
    {
        if (value.Type == ModelType.BigInteger)
            return ModelValues.BigOf(value) is var whole && whole.Sign < 0 ? LeanTerm.Apply(LeanTerm.Const("Dotnet.BigInteger.negative"), Nat(-whole)) : LeanTerm.Apply(LeanTerm.Const("Dotnet.BigInteger.of"), Nat(whole));
        UInt128 bits = value.Arguments[1].Literal << 64 | value.Arguments[0].Literal;
        if (value.Type.IsFloating)
        {
            LeanTerm number = Nat((BigInteger)bits), width = Nat(value.Type.Width);
            LeanTerm pattern = LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("BitVec.ofNat"), width, number), "{0}#{1}", LeanTightness.Atom, (number, LeanTightness.Atom), (width, LeanTightness.Atom));
            string shown = value.Type == ModelType.Double ? BitConverter.UInt64BitsToDouble((ulong)bits).ToString("R", CultureInfo.InvariantCulture) : BitConverter.UInt32BitsToSingle((uint)bits).ToString("R", CultureInfo.InvariantCulture);
            return LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const($"{value.Type.Name}.mk"), pattern), $"{value.Type.Name}.mk {{0}} /- {shown} -/", LeanTightness.Application, (pattern, LeanTightness.Atom));
        }
        // The sign is the highest bit, the scale stands in the eight bits from the 113th on, and the digits are the lowest 96.
        bool isNegative = bits >> 127 != 0;
        return LeanTerm.Apply(LeanTerm.Const(isNegative ? "Dotnet.Decimal.negative" : "Dotnet.Decimal.of"), Nat((BigInteger)(bits & ((UInt128.One << 96) - 1))), Nat((int)((bits >> 112) & 0xff)));
    }

    /// <summary>The condition that two places are not one.</summary>
    public static LeanTerm DifferentPlaces(string first, string second) => LeanTerm.Apply(LeanTerm.Const("Dotnet.DifferentPlaces"), LeanTerm.Text(first), LeanTerm.Text(second));

    /// <summary>The condition that the properties of an interface give the same each time.</summary>
    public static LeanTerm SteadyProperties(string type) => LeanTerm.Apply(LeanTerm.Const("Dotnet.SteadyProperties"), LeanTerm.Text(type));

    /// <summary>The condition that every <c>BigInteger</c> made from bytes or by a shift stays within 2,147,483,584 bits.</summary>
    public static LeanTerm BigIntegersFit { get; } = LeanTerm.Const("Dotnet.BigIntegersFit");

    /// <summary>That no other thread works with what a method reads and writes.</summary>
    public static LeanTerm OneThread { get; } = LeanTerm.Const("Dotnet.OneThread");

    /// <summary>That nobody uses an array any more that was given back to a pool.</summary>
    public static LeanTerm ReturnedArraysRest { get; } = LeanTerm.Const("Dotnet.ReturnedArraysRest");

    /// <summary>That no struct is copied partly over itself on a way that a model does not show.</summary>
    public static LeanTerm StructsApart { get; } = LeanTerm.Const("Dotnet.StructsApart");

    /// <summary>That .NET leaves out no operand of <c>Math.Max</c> or <c>Math.Min</c>.</summary>
    public static LeanTerm OperandsKept { get; } = LeanTerm.Const("Dotnet.OperandsKept");

    /// <summary>That a <c>Vector&lt;T&gt;</c> has 32 bytes.</summary>
    public static LeanTerm LongVectors { get; } = LeanTerm.Const("Dotnet.LongVectors");

    /// <summary>That the culture of the thread is one of .NET, and that what .NET keeps of it is there.</summary>
    public static LeanTerm PlainCulture { get; } = LeanTerm.Const("Dotnet.PlainCulture");

    /// <summary>That the class of an object says which interfaces it has.</summary>
    public static LeanTerm InterfacesByClass { get; } = LeanTerm.Const("Dotnet.InterfacesByClass");

    /// <summary>That nobody uses an address longer than what it leads to is sure to be there.</summary>
    public static LeanTerm AddressesEnd { get; } = LeanTerm.Const("Dotnet.AddressesEnd");

    /// <summary>That the static constructor of a type has ended.</summary>
    public static LeanTerm StartedType(string type) => LeanTerm.Apply(LeanTerm.Const("Dotnet.StartedType"), LeanTerm.Text(type));

    public static LeanTerm UsualKeys { get; } = LeanTerm.Const("Dotnet.UsualKeys");

    /// <summary>The condition that every object of a class is of exactly that class.</summary>
    public static LeanTerm ExactClass(string type) => LeanTerm.Apply(LeanTerm.Const("Dotnet.ExactClass"), LeanTerm.Text(type));

    /// <summary>Terms that together have every constant a model can have.</summary>
    public static IEnumerable<LeanTerm> Vocabulary()
    {
        foreach (ModelOperation operation in Enum.GetValues<ModelOperation>())
        {
            // Of these, a variable and an address are no words, and the others are among the words below.
            if (operation is ModelOperation.Variable or ModelOperation.Select or ModelOperation.Part or ModelOperation.Whole or ModelOperation.Address or ModelOperation.Function) continue;
            if (operation is ModelOperation.Element or ModelOperation.SetElement or ModelOperation.Length or ModelOperation.InRange or ModelOperation.NewArray
                or ModelOperation.EmptyArray or ModelOperation.Push or ModelOperation.Fill or ModelOperation.Append or ModelOperation.Reverse or ModelOperation.Sort or ModelOperation.Copy or ModelOperation.Text or ModelOperation.IsNull or ModelOperation.Units or ModelOperation.TextOf or ModelOperation.None or ModelOperation.Some or ModelOperation.IsNone or ModelOperation.Content or ModelOperation.Lookup or ModelOperation.Real or ModelOperation.Calculate or ModelOperation.Elements or ModelOperation.Constant
                or ModelOperation.CellNumber or ModelOperation.Cells or ModelOperation.Names or ModelOperation.JoinedText or ModelOperation.EndValue or ModelOperation.EndThrows or ModelOperation.EndLost) continue;
            bool ofBools = operation is ModelOperation.BoolNot or ModelOperation.BoolAnd or ModelOperation.BoolOr;
            ModelType type = ofBools ? ModelType.Bool : ModelType.Bits32;
            var a = new ModelValue(ModelOperation.Variable, type, [], 0, null, 0);
            LeanTerm any = LeanTerm.Number(0);
            yield return Of(new ModelValue(operation, type, [a, a], 0, null, 1), [any, any]);
        }
        LeanTerm zero = LeanTerm.Number(0);
        LeanTerm outcome = Outcome(ModelType.Unit);
        yield return IfEqual(outcome, ModelType.Bool, zero, zero, zero, zero);
        yield return If(outcome, zero, Value(ModelType.Unit, null), Throws(ModelType.Unit, "another"));
        yield return Then(ModelType.Bool, UnitType, zero, new LeanBinder("a", BoolType), zero);
        foreach (string exception in KnownExceptions.Keys) yield return Throws(ModelType.Unit, exception);
        LeanTerm step = Step(BoolType, UnitType);
        yield return LeanTerm.Apply(step, Next(BoolType, UnitType, zero), Done(BoolType, UnitType, null));
        yield return Loop([BoolType, BoolType], UnitType, zero, All([BoolType, BoolType], [zero, zero]));
        yield return Recursion([BoolType, BoolType], UnitType, zero, All([BoolType, BoolType], [zero, zero]));
        var values = new ModelValues();
        ModelValue array = values.Variable(ModelType.ArrayOf(ModelType.Bits32), null);
        ModelValue some = values.Variable(ModelType.Bits32, null);
        foreach (ModelValue value in new[] { values.Element(array, some), values.SetElement(array, some, some), values.Length(array), values.InRange(some, array), values.NewArray(ModelType.Bits32, some),
            values.EmptyArray(ModelType.Bits32), values.Push(array, some), values.Elements(ModelType.Bits32, [some]), values.Fill(array, some), values.Append(array, array), values.Reverse(array), values.Copy(array, some, array, some, some) })
            yield return Of(value, [.. value.Arguments.Select(_ => zero)]);
        yield return LeanTerm.Apply(TypeOf(array.Type), IfInRange(outcome, array.Type, zero, zero, zero, zero));
        foreach (ModelType real in new[] { ModelType.Double, ModelType.Single, ModelType.Decimal }) yield return LeanTerm.Apply(TypeOf(real), Of(values.Real(real, 0), []));
        yield return Of(values.Real(ModelType.Decimal, UInt128.One << 127), []);
        foreach (int whole in new[] { 0, -1 }) yield return LeanTerm.Apply(TypeOf(ModelType.BigInteger), Of(values.Big(whole), []));
        foreach (RealFunction function in RealFunction.All) yield return LeanTerm.Const(function.Name);
        // The kernel reads a text that is written out as a call of these two.
        yield return LeanTerm.Apply(TypeOf(ModelType.Text), LeanTerm.Const("String.ofList"), LeanTerm.Const("Char.ofNat"));
        ModelValue text = values.Variable(ModelType.Characters, null);
        foreach (ModelValue value in new[] { values.IsNull(text), values.Units(text), values.TextOf(values.Units(text)), values.Characters(null) })
            yield return LeanTerm.Apply(TypeOf(text.Type), Of(value, [.. value.Arguments.Select(_ => zero)]));
        yield return IfEqual(outcome, ModelType.Characters, zero, zero, zero, zero);
        ModelValue perhaps = values.Variable(ModelType.OptionalOf(array.Type), null);
        foreach (ModelValue value in new[] { values.None(perhaps.Type), values.Some(array), values.IsNone(perhaps), values.Content(perhaps) })
            yield return LeanTerm.Apply(TypeOf(perhaps.Type), Of(value, [.. value.Arguments.Select(_ => zero)]));
        foreach (ModelType key in new[] { ModelType.Bits32, ModelType.Bool, ModelType.Text })
        {
            ModelValue pairs = values.Variable(ModelType.ArrayOf(ModelType.TupleOf([key, ModelType.Bits32])), null);
            yield return Of(values.Lookup(pairs, values.Variable(key, null)), [zero, zero]);
        }
        foreach (KeyOrder order in Enum.GetValues<KeyOrder>())
        {
            ModelType key = order switch { KeyOrder.Bool => ModelType.Bool, KeyOrder.Double => ModelType.Double, KeyOrder.Single => ModelType.Single, KeyOrder.Decimal => ModelType.Decimal, _ => ModelType.Bits32 };
            yield return Of(values.Sort(order, true, values.Variable(ModelType.ArrayOf(key), null), array), [zero, zero]);
        }
        // What is known of it.
        yield return LeanTerm.Const("Dotnet.sortBy_perm");
        yield return LeanTerm.Const("Dotnet.Double.sort_perm");
        yield return LeanTerm.Const("Dotnet.Single.sort_perm");
        yield return DifferentPlaces("", "");
        yield return SteadyProperties("");
        yield return BigIntegersFit;
        yield return OneThread;
        yield return ReturnedArraysRest;
        yield return StructsApart;
        yield return OperandsKept;
        yield return LongVectors;
        yield return PlainCulture;
        yield return InterfacesByClass;
        yield return AddressesEnd;
        yield return StartedType("");
        yield return UsualKeys;
        yield return ExactClass("");
        // What the library has for statements.
        yield return LeanTerm.Const("Dotnet.Outcome.returns");
        yield return LeanTerm.Const("Dotnet.Outcome.ifReturns");
        // What only a model with one memory has: cells and what stands in them, names of types, and how a call ends.
        ModelValue memory = values.Variable(ModelType.Memory, null), name1 = values.Variable(ModelType.Text, null);
        foreach (ModelValue value in new[] { values.CellNumber(0, ""), values.Cells("o p 8 8=1"), values.Names(["one"]), values.Joined(name1, values.Text(ModelType.Text, "[]")), values.EndValue(ModelType.Bits32, some, memory),
            values.EndThrows(ModelType.Bits32, values.Variable(ModelType.Bits64, null), memory), values.EndLost(ModelType.Bits32) })
            yield return LeanTerm.Apply(TypeOf(value.Type), Of(value, [.. value.Arguments.Select(_ => zero)]));
        yield return TypeOf(memory.Type);
        foreach (string name in new[] { "Outcome.andThen", "Outcome.goOn", "Outcome.gives", "Outcome.ifGives", "Outcome.keeping", "Outcome.unfinished", "Memory.unknown", "together" }) yield return LeanTerm.Const("Dotnet." + name);
    }

    /// <summary>The operations that Lean has as functions of two numbers.</summary>
    private static readonly Dictionary<ModelOperation, string> QuestionNames = new()
    {
        [ModelOperation.SignedDivide] = "sdiv",
        [ModelOperation.SignedRemainder] = "srem",
        [ModelOperation.SignedLess] = "slt",
        [ModelOperation.UnsignedLess] = "ult",
        [ModelOperation.SignedAddOverflows] = "saddOverflow",
        [ModelOperation.UnsignedAddOverflows] = "uaddOverflow",
        [ModelOperation.SignedSubtractOverflows] = "ssubOverflow",
        [ModelOperation.UnsignedSubtractOverflows] = "usubOverflow",
        [ModelOperation.SignedMultiplyOverflows] = "smulOverflow",
        [ModelOperation.UnsignedMultiplyOverflows] = "umulOverflow",
        [ModelOperation.SignedDivideOverflows] = "sdivOverflow",
    };
}

/// <summary>Names of the code as names of Lean.</summary>
internal static class LeanNames
{
    /// <summary>What every name of a model begins with. No definition written by a person may.</summary>
    public const string Models = "Compiled";

    /// <summary>What the name of a method is followed by, for the model that works in one memory.</summary>
    public const string InMemory = ".inMemory";

    /// <summary>What the name of a method that calls itself is followed by, for the definition of one call.</summary>
    public const string OneCall = ".itself";

    /// <summary>What the name of a method is followed by, for the definition that also asks for what the model rests on: that two places are two, or that a property gives the same each time. No theorem may speak about such a method without it.</summary>
    public const string When = ".when";

    /// <summary>The name of the method for that definition, else the name itself.</summary>
    public static string WithoutCondition(string name) => name.EndsWith(When, StringComparison.Ordinal) ? name[..^When.Length] : name;

    /// <summary>The name of the model of the same method of the usual kind, for one with one memory. Null for any other name.</summary>
    public static string? WithoutMemory(string name)
    {
        string plain = WithoutCondition(name);
        if (!plain.EndsWith(InMemory, StringComparison.Ordinal)) return null;
        plain = plain[..^InMemory.Length];
        return plain.EndsWith('»') && plain.LastIndexOf(OfHome, StringComparison.Ordinal) is > 0 and var home && plain.IndexOf('»', home) == plain.Length - 1 ? plain[..home] : plain;
    }

    /// <summary>What begins the part of a name that says from which library a hidden type is, where several libraries can each have one with its name. C# has no method with a space in its name.</summary>
    private const string OfHome = ".«in ";

    /// <summary>Whether a name is that of a round of a loop in a method, of what comes after loops, or of one call of a method that calls itself.</summary>
    /// <param name="name">Any name.</param>
    /// <param name="method">The name of the model of the method.</param>
    public static bool IsPartOf(string name, string method) => name.StartsWith(method + ".loop", StringComparison.Ordinal) || name.StartsWith(method + ".rest", StringComparison.Ordinal) || name == method + OneCall;

    /// <summary>What the name of the first one of several methods that call each other is followed by, for the structure with a function for each of them, for these functions when no call is left, and for one call of each.</summary>
    public const string Group = ".Group", NoCalls = ".noCalls", OneCallOfEach = ".oneCallOfEach";

    // All words that Lean 4.35 to 4.38 has with its own library, from Lean.Parser.getTokenTable, and some that it reads in another way at some places: "given", "requires", "ensures" and "throws" cannot be the name of a parameter in a definition. A word that is missing here gives a text that Lean refuses, and never another meaning.
    private static readonly HashSet<string> Words = [.. (
        "abbrev add_decl_doc assert assert_not_exists assert_not_imported at attribute axiom bif binder_predicate break builtin_cbv_simproc builtin_cbv_simproc_decl " +
        "builtin_dsimproc builtin_dsimproc_decl builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl by by_elab calc catch cbv_eval cbv_simproc " +
        "cbv_simproc_decl class coinductive coinductive_fixpoint continue dbg_trace declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_command_config_elab " +
        "declare_command_config_elab_legacy declare_config_elab declare_config_elab_legacy declare_core_config_elab declare_decidable_int_quantifiers " +
        "declare_decidable_uint_quantifiers declare_eval_bin declare_eval_bin_bitwise declare_eval_bin_bool_pred declare_int_theorems declare_simp_like_tactic " +
        "declare_sint_simprocs declare_syntax_cat declare_term_config_elab declare_uint_simprocs declare_uint_theorems decreasing_by def def_eval_config_item " +
        "deprecated_module deprecated_syntax deriving do docs_to_verso dsimproc dsimproc_decl elab elab_rules elab_stx_quot else end ensures eval_prec eval_prio example exists export " +
        "extends finally for forall from fun generalizing given grind_annotated grind_pattern grind_propagator have haveI hiding idbg if import in include include_str inductive " +
        "inductive_fixpoint inferInstanceAs infix infixl infixr init_grind_norm init_quot initialize instance leading_parser let let_delayed let_expr let_fun let_tmp letI " +
        "local logNamedError logNamedErrorAt logNamedWarning logNamedWarningAt macro macro_rules match match_expr matches max_prec meta mod_cast module monotonicity_by mut " +
        "mutual namespace nat_lit no_index nofun nomatch noncomputable nonrec norm_cast_add_elim notation omit opaque open partial partial_fixpoint postfix prefix private " +
        "Prop protected public rec recall recommended_spelling register_builtin_option register_error_explanation register_grind_attr register_label_attr register_linter_set " +
        "register_option register_parser_alias register_simp_attr register_sym_dsimp register_sym_simp register_sym_simp_attr register_tactic_tag renaming repeat reprove " +
        "requires return run_cmd run_elab run_meta scoped seal section set_library_suggestions set_option show show_panel_widgets show_raw_term show_term show_term_elab simproc " +
        "simproc_decl sorry Sort StateRefT structure suffices syntax tactic_alt tactic_extension tactic_name tactic_tag termination_by test_extern then theorem this throw " +
        "throwError throwErrorAt throwNamedError throwNamedErrorAt throws trailing_parser try Type unif_hint universe unless unlock_limits unsafe unseal until using variable where " +
        "while with with_annotate_term with_weak_namespace without_expected_type").Split(' ')];

    // The words of Lean and of the library with which the text of a model begins a term. In X.Array and in the methods of that type, Lean would read Array as the type itself.
    private static readonly HashSet<string> Taken = ["Array", "BitVec", "Bool", "Compiled", "Dotnet", "Nat", "Option", "Unit", "decide", "max", "min"];

    /// <summary>One part of a name, in « » where Lean needs them.</summary>
    public static string Part(string name)
    {
        // No name in C# ends with a prime. In another language one can, and then it must not be the name that Own has made of another.
        if (name.Length == 0 || name.AsSpan().ContainsAny('«', '»') || name.Any(char.IsControl) || IsOwn(name)) throw new NotModeledException("a name that Lean cannot write");
        bool plain = !Words.Contains(name) && (char.IsAsciiLetter(name[0]) || name[0] == '_') && name != "_"
            && name.All(static c => char.IsAsciiLetterOrDigit(c) || c == '_');
        return plain ? name : $"«{name}»";
    }

    /// <summary>One part of the name of a type, a method or a field. A prime stands behind a word that the texts of the models use themselves: a class <c>Array</c> is <c>Array'</c>.</summary>
    public static string Own(string name) => Taken.Contains(name) ? name + "'" : Part(name);

    private static bool IsOwn(string name) => name.EndsWith('\'') && Taken.Contains(name[..^1]);

    /// <summary>A name of an exported file as the model has it: with « » around every part that Lean cannot read without them, as the name of the method that <c>with</c> calls on a record.</summary>
    public static string AsWritten(string name)
    {
        var parts = new List<string>();
        for (int from = 0; from < name.Length;)
        {
            int end = name[from] == '«' ? name.IndexOf('»', from) + 1 : name.IndexOf('.', from);
            if (end <= 0) end = name.Length;
            string part = name[from..end];
            parts.Add(part.Length == 0 || part[0] == '«' || part.Any(char.IsControl) || part.All(char.IsAsciiDigit) || IsOwn(part) ? part : Part(part));
            from = end + 1;
        }
        return string.Join('.', parts);
    }

    /// <summary>The name of the structure for a type, which is also the first part of the names of its methods.</summary>
    /// <param name="name">The name of a type in the code.</param>
    /// <param name="arguments">What stands for its type parameters. They are part of the name: <c>Pair_of_int</c>.</param>
    public static string OfType(string name, IReadOnlyList<CilType> arguments)
    {
        if (arguments.Count > 0) name = string.Join('_', [CodeTypes.WithoutNumbers(name), "of", .. arguments.Select(static t => PlainText(t.Text))]);
        return OfType(name);
    }

    public static string OfType(CodeAssembly assembly, System.Reflection.Metadata.TypeDefinitionHandle type, IReadOnlyList<CilType> arguments)
        => OfType(assembly.CompilerNames.Of(type) ?? assembly.NameOf(type), arguments);

    public static string OfType(string name) => string.Join('.', [Models, .. name.Split('.').Where(static p => p.Length > 0).Select(Own)]);

    /// <summary>The name of the model of a method that works in one memory with everything else.</summary>
    /// <remarks>
    /// Such a model comes to the inside of .NET, where several assemblies have a type of their own with one name, as <c>System.Number</c>. So the assembly is a part of the name for all but the largest of them.
    /// Another library can have a hidden type with the name of one of .NET, too, since it also runs where .NET does not have that one yet: its own <c>System.Diagnostics.UnreachableException</c>. And what the compiler
    /// writes for itself, as <c>&lt;PrivateImplementationDetails&gt;</c>, each library has. There the library is a part behind the name, and also where a library that this one refers to has a type with the same name.
    /// </remarks>
    public static string OfInMemory(CilMethod method)
    {
        CodeAssembly home = method.Assembly;
        string name = Of(method);
        if (!home.IsPartOfDotnet && home.SharesName(method.DeclaringType)) return $"{name}{OfHome}{PlainText(home.Name)}»{InMemory}";
        if (home.Name == "System.Private.CoreLib" || IsPublic(home, method.DeclaringType)) return name + InMemory;
        if (!home.IsPartOfDotnet) return name + (IsOfEachLibrary(home, method.DeclaringType) ? $"{OfHome}{PlainText(home.Name)}»" : "") + InMemory;
        string inside = "_in_" + PlainText(home.Name);
        return (name.EndsWith('»') ? name[..^1] + inside + "»" : name + inside) + InMemory;

        static bool IsPublic(CodeAssembly assembly, System.Reflection.Metadata.TypeDefinitionHandle type)
        {
            System.Reflection.Metadata.TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
            return definition.GetDeclaringType() is { IsNil: false } around ? IsPublic(assembly, around) : (definition.Attributes & System.Reflection.TypeAttributes.VisibilityMask) == System.Reflection.TypeAttributes.Public;
        }

        static bool IsOfEachLibrary(CodeAssembly assembly, System.Reflection.Metadata.TypeDefinitionHandle type)
        {
            string name = assembly.NameOf(type);
            return name.StartsWith("System.", StringComparison.Ordinal) || name.StartsWith('<');
        }
    }

    /// <summary>The name of the model of a method.</summary>
    public static string Of(CilMethod method)
    {
        if (method.Initializer is not null) return $"{OfType(method.Assembly, method.DeclaringType, [])}.{Own(method.Name)}";
        // What the compiler has made of a lambda stands in a type of its own. In Lean it stands beside the method around it.
        string? ofLambda = method.Assembly.CompilerNames.Of(method.Handle);
        string name = ofLambda ?? method.Name;
        // Methods that share a name are told apart by their parameters.
        if (method.IsConstructor) name = "new";
        CilMethod declared = new(method.Assembly, method.Handle);
        CilMethod[] all = ofLambda is not null ? [declared] : [.. CilMethod.OfType(method.Assembly, method.DeclaringType, method.Name)];
        if (all.Length > 1) name = string.Join('_', [name, .. TextsOf(declared)]);
        // Of the conversions of a type, several can differ only in what they give.
        CilMethod[] same = [.. all.Where(m => TextsOf(m).SequenceEqual(TextsOf(declared)))];
        if (same.Length > 1)
        {
            // Those with another number of type parameters have other names, since what stands for these is a part of the name.
            CilMethod[] alike = [.. same.Where(m => m.Signature.GenericParameterCount == declared.Signature.GenericParameterCount && PlainText(m.Signature.ReturnType.Text) == PlainText(declared.Signature.ReturnType.Text))];
            if (alike.Length > 1)
            {
                // One can take a reference where the other one takes a pointer, or the address of code with other parameters. Of those that are written alike in all of that, each but the first has its number.
                string[] exact = ExactTextsOf(declared);
                int number = Array.FindIndex([.. alike.Where(m => ExactTextsOf(m).SequenceEqual(exact))], m => m.Handle == declared.Handle) + 1;
                name = string.Join('_', [method.IsConstructor ? "new" : method.Name, .. exact, .. number > 1 ? [$"no{number.ToString(CultureInfo.InvariantCulture)}"] : Array.Empty<string>()]);
            }
            name = $"{name}_to_{PlainText(declared.Signature.ReturnType.Text)}";
        }
        System.Reflection.Metadata.TypeDefinitionHandle type = ofLambda is null ? method.DeclaringType : method.Assembly.CompilerNames.OwnerOf(method.DeclaringType);
        // That type has the type parameters of the method around the lambda behind those of the type around it.
        int ofType = ofLambda is null ? method.Context.OfType.Count : method.Assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count;
        CilType[] arguments = [.. method.Context.OfType.Skip(ofType), .. method.TypeArguments];
        if (arguments.Length > 0) name = string.Join('_', [name, "of", .. arguments.Select(static t => PlainText(t.Text))]);
        string around = OfType(method.Assembly, type, [.. method.Context.OfType.Take(ofType)]);
        foreach (CodeFunction function in method.Functions)
        {
            string given = Of(function.Method);
            given = given.StartsWith(around + ".", StringComparison.Ordinal) ? given[(around.Length + 1)..] : given[(Models.Length + 1)..];
            name += "_with_" + new string([.. given.Where(static c => c is not ('«' or '»' or '\'')).Select(static c => c == '.' ? '_' : c)]);
            if (function.Same is { } at) name += "_on_" + (method.Parameters[at].Name ?? at.ToString(CultureInfo.InvariantCulture));
        }
        foreach (CodeTypeArgument known in method.KnownTypes)
            name += "_type_" + PlainText(known.Type.Display);
        if (method.On is { } below) name += "_on_" + PlainText(below.Text);
        if (method.Arrivals is { IsOfUser: false } its) name += "_used_" + its.Name;
        return $"{around}.{Own(name)}";
    }

    /// <summary>The generic methods of an assembly whose model for every class has a name, without what stands there for one memory.</summary>
    public static IEnumerable<CilMethod> MethodsForAnyClass(CodeAssembly assembly, string model)
    {
        if (!model.Contains("_of_any_", StringComparison.Ordinal)) yield break;
        foreach (System.Reflection.Metadata.TypeDefinitionHandle type in assembly.Metadata.TypeDefinitions)
        {
            // The name of the type stands at the beginning, and what stands for its type parameters behind it.
            string name = OfType(CodeTypes.WithoutNumbers(assembly.NameOf(type)));
            if (assembly.NameOf(type).AsSpan().ContainsAny('«', '»') || !model.StartsWith(name, StringComparison.Ordinal) || model.Length == name.Length || model[name.Length] is not ('.' or '_')) continue;
            foreach (CilMethod declared in CilMethod.OfType(assembly, type))
            {
                if (!declared.IsOpen || declared.Name == ".cctor" || declared.Name.AsSpan().ContainsAny('«', '»')
                    || !AnyClass.ParametersIn(declared).All(p => AnyClass.CanBeClass(assembly, p.Parameter))) continue;
                CilMethod method = MethodName.ForAnyClass(declared);
                if (Of(method) == model) yield return method;
            }
        }
    }

    /// <summary>The methods of an assembly whose model has a name.</summary>
    public static IEnumerable<CilMethod> MethodsOf(CodeAssembly assembly, string model)
    {
        for (int dot = model.IndexOf('.', StringComparison.Ordinal); dot >= 0; dot = model.IndexOf('.', dot + 1))
        {
            foreach (CilMethod method in assembly.TypesInLean[model[..dot]].SelectMany(type => WithLambdas(assembly, type)).SelectMany(type => CilMethod.OfType(assembly, type)))
                if (method.Name != ".cctor" && !method.Name.AsSpan().ContainsAny('«', '»') && !method.IsOpen && Of(method) == model) yield return method;
        }
    }

    /// <summary>A type, and those that the compiler has put into it for lambdas.</summary>
    private static IEnumerable<System.Reflection.Metadata.TypeDefinitionHandle> WithLambdas(CodeAssembly assembly, System.Reflection.Metadata.TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetNestedTypes().Where(t => assembly.CompilerNames.OwnerOf(t) == type).Prepend(type);

    /// <summary>The type of an assembly whose fields a structure has.</summary>
    public static ModelRecord? RecordOf(CodeAssembly assembly, string structure)
        => assembly.TypesInLean[structure].Select(type => CodeTypes.RecordOf(assembly, type, [])).FirstOrDefault();

    private static IEnumerable<string> TextsOf(CilMethod method) => method.Signature.ParameterTypes.Select(static p => PlainText(p.Text));

    private static string[] ExactTextsOf(CilMethod method)
        => [.. method.Signature.ParameterTypes.Select(static p => PlainText(ExactText(p).Replace("&", "_ref", StringComparison.Ordinal).Replace("*", "_ptr", StringComparison.Ordinal)))];

    /// <summary>The text of a type, with what the code at an address is given and gives back.</summary>
    private static string ExactText(CilType type)
        => type.Called.Length > 0 ? string.Join(' ', [type.IsUnmanaged ? "unmanaged delegate" : "delegate", .. type.Called.Select(ExactText)])
            : type is { Kind: not CilTypeKind.Generic, Element: { } element } && type.Text.StartsWith(element.Text, StringComparison.Ordinal) ? ExactText(element) + type.Text[element.Text.Length..]
            : type.Text;

    private static string PlainText(string type)
    {
        string text = AnyClass.Shown(type, "any_").Replace("[]", "Array", StringComparison.Ordinal);
        return new string([.. text.Select(static c => char.IsAsciiLetterOrDigit(c) ? c : '_')]);
    }

    /// <summary>A name that is not in use yet, and is from then on.</summary>
    public static string Fresh(string wish, bool numbered, HashSet<string> used)
    {
        // The name of a field can have them already.
        wish = wish.Replace("«", "", StringComparison.Ordinal).Replace("»", "", StringComparison.Ordinal);
        if (IsOwn(wish)) wish = wish[..^1];
        // Parameters are often called min and max. Only what stands in the way of a type is changed.
        if (!numbered && used.Add(wish)) return wish is "min" or "max" ? wish : Own(wish);
        for (int i = 1; ; i++)
        {
            string name = wish + i.ToString(CultureInfo.InvariantCulture);
            if (used.Add(name)) return Part(name);
        }
    }
}
