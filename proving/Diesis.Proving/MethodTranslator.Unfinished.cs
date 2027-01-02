// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A class without a field that can be written is a value in a model, whoever has the object. That is right once the object is finished. While its constructor or an <c>init</c> setter runs, and
/// between <c>new</c> and the last setter in the braces behind it, a <c>readonly</c> field can still get another value, and whoever got the object before that sees it. A class with fields that can
/// be written has a place instead of a value, but a method of a base class without such fields has the object as a value again.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>For the place of each object that is made here, the calls after which others may have the object, and those of an <c>init</c> setter.</summary>
    private readonly Dictionary<int, HashSet<int>> _seenAt = [], _setAt = [];

    /// <summary>
    /// No call may give an object away that is not finished: neither an object of which a constructor or setter runs here, nor one that is made here and gets another value from an <c>init</c>
    /// setter later. The method that is called does not know that the object is not finished, so its caller has to ask.
    /// </summary>
    /// <param name="callee">The method that is called.</param>
    /// <param name="model">Its model.</param>
    /// <param name="given">What the call hands over.</param>
    /// <param name="state">What the variables have before the call.</param>
    /// <param name="instruction">The call.</param>
    private void RequireNotGivenAwayUnfinished(CilMethod callee, MethodModel model, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        int first = _parameters.Count + _localTypes.Length;
        for (int variable = IsUnfinishedHere ? first : FirstMade; variable < state.VariableCount; variable++)
        {
            ModelType? type = variable == first && _parameters is [{ IsThis: true }, ..] ? CodeTypes.OfThis(_method) : state.Variable(variable)?.Type;
            if ((type is { IsOptional: true } ? type.Element : type)?.Record is not { IsObject: true } own || FixedPartOf(own) is not { } part) continue;
            // A constructor or setter of the object is asked the same about its own calls, unless it does not know the part of the object that is a value.
            bool asksItself = callee.Parameters is [{ IsThis: true }, ..] && IsIt(given[0], variable) && IsUnfinishedIn(callee)
                && (own.IsFixed || (CodeTypes.OfThis(callee).Record is { } known && known.IsOrDerivesFrom(part)));
            if (asksItself || !MayGiveAway(callee, model, given, variable, own, state)) continue;
            if (variable < FirstMade) throw Refuse("an object that is given away before it is ready", instruction);
            RequireSetBeforeSeen(_seenAt, variable, instruction);
        }
    }

    /// <summary>
    /// Notes where an <c>init</c> setter of an object that is made here is called. That has to come before every short way of a call: a setter that only sets its field has no call in a model.
    /// Of any other object but <c>this</c>, only code that is not from the C# compiler calls one. Whoever has that object may have it as a value.
    /// </summary>
    private void NoteSetter(CilMethod callee, ModelValue?[] given, CilInstruction instruction)
    {
        if (!callee.WritesReadOnlyFields || callee.IsConstructor || CodeTypes.IsStruct(callee.Assembly, callee.DeclaringType)) return;
        ModelPlace? place = given is [{ Place: { Path.IsEmpty: true } whole }, ..] ? whole : null;
        if (place is not null && IsUnfinishedThis(place)) return;
        if (place is null || place.Variable < FirstMade || _aside.Contains(place.Variable)) throw Refuse(FinishedObject, instruction);
        RequireSetBeforeSeen(_setAt, place.Variable, instruction);
    }

    private const string FinishedObject = "a readonly field of an object that is finished";

    /// <summary>The runtime lets any code write a <c>readonly</c> field. C# writes only those of <c>this</c>, in a constructor or an <c>init</c> setter.</summary>
    private void RequireNotFinished(ModelPlace place, ModelType type, ModelField field, CilInstruction instruction)
    {
        if (field.IsReadOnly && type.Record is { IsObject: true } && !IsUnfinishedThis(place)) throw Refuse(FinishedObject, instruction);
    }

    private bool IsUnfinishedThis(ModelPlace place)
        => _method.WritesReadOnlyFields && _parameters is [{ IsThis: true }, ..] && place.Path.IsEmpty && place.Variable == _parameters.Count + _localTypes.Length;

    /// <summary>Notes a call, and asks whether a setter can still run after somebody has got the object. Where the two stand in the code does not say which one runs first.</summary>
    private void RequireSetBeforeSeen(Dictionary<int, HashSet<int>> calls, int variable, CilInstruction instruction)
    {
        if (!calls.TryGetValue(variable, out HashSet<int>? those)) calls.Add(variable, those = []);
        if (!those.Add(instruction.Offset) || !_seenAt.TryGetValue(variable, out HashSet<int>? seen) || !_setAt.TryGetValue(variable, out HashSet<int>? set)) return;
        int made = _madeAt.Single(m => _parameters.Count + _localTypes.Length + m.Value == variable).Key;
        if (seen.Any(s => set.Any(t => _blocks.LeadsTo(s, t, made)))) throw Refuse("an object that is given away before it is ready", instruction);
    }

    /// <summary>Whether the fields of <c>this</c> can still get other values when the method has ended. Any setter counts, as long as its name says so.</summary>
    private bool IsUnfinishedHere => IsUnfinishedIn(_method);

    private static bool IsUnfinishedIn(CilMethod method) => method.WritesReadOnlyFields || method.Name.StartsWith("set_", StringComparison.Ordinal);

    /// <summary>The class as which an object is a value: its own one, or the next base class of which no field can be written.</summary>
    private static ModelRecord? FixedPartOf(ModelRecord own)
    {
        for (ModelRecord? record = own; record is not null; record = record.Base)
            if (record.IsFixed) return record;
        return null;
    }

    private static bool IsIt(ModelValue? given, int variable) => given?.Place is { Path.IsEmpty: true } place && place.Variable == variable;

    /// <summary>Whether a call can leave an object as a value in its result or in anything that it writes to.</summary>
    private bool MayGiveAway(CilMethod callee, MethodModel model, ModelValue?[] given, int variable, ModelRecord own, CodeState state)
    {
        // An object that is a value everywhere else is known to nobody before it is handed over. Another one can be behind anything that has room for it.
        if (!given.Any(g => IsIt(g, variable) || (!own.IsFixed && g is not null && LeadsTo(g)))) return false;
        bool isVoid = callee.Signature.ReturnType.Is(PrimitiveTypeCode.Void);
        int before = isVoid ? 0 : 1, count = model.Written.Count + before;
        ModelType Part(int i) => count == 1 ? model.Result : model.Result.Parts[i].Type;
        // What the call leaves in the object itself is no other place. Its fields are.
        return (!isVoid && MayHave(Part(0), own))
            || model.Written.Where((number, i) => IsIt(given[number], variable) ? Part(i + before).Parts.Any(p => MayHave(p.Type, own)) : MayHave(Part(i + before), own)).Any();

        bool LeadsTo(ModelValue value)
            => value.Place is not { } place ? IsAnyText(value) || IsFunction(value) || HasFunction(value.Type)
                : state.Variable(place.Variable) is not { } there || HasRoom(_values.At(there, place.Path.AsSpan()).Type);

        bool HasRoom(ModelType type)
            => type.Kind == ModelTypeKind.Function || type.Record is { IsInterface: true } || (type.Record is { IsObject: true } record && (record.IsOrDerivesFrom(own) || own.IsOrDerivesFrom(record)))
                || (type.Element is { } element && HasRoom(element)) || type.Parts.Any(p => HasRoom(p.Type));

        static bool HasFunction(ModelType type) => type.Kind == ModelTypeKind.Function || (type.Element is { } element && HasFunction(element)) || type.Parts.Any(static p => HasFunction(p.Type));
    }

    /// <summary>
    /// Whether a value of a type can be an object of a class or have one in it, as a value. A class with fields that can be written has a place, which shows what is written later. Of what an
    /// interface stands for nothing is known.
    /// </summary>
    private static bool MayHave(ModelType type, ModelRecord own)
        => type.Kind is ModelTypeKind.Function or ModelTypeKind.Address or ModelTypeKind.Exception
            || type.Record is { IsInterface: true }
            || (type.Record is { IsObject: true } record && (own.IsFixed ? record.IsOrDerivesFrom(own) || own.IsOrDerivesFrom(record) : record.IsFixed && own.IsOrDerivesFrom(record)))
            || (type.Element is { } element && MayHave(element, own))
            || type.Parts.Any(p => MayHave(p.Type, own));
}
