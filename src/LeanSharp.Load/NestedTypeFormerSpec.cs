using System;
using System.Collections.Generic;
using LeanSharp;

namespace LeanSharp.Load;

/// <summary>Why a recursor's motive layout cannot be used as nested-family evidence.</summary>
public enum MotiveShapeFailure
{
    None,
    OrdinaryFamilyOrder,
    SharedNestedCount,
    MotiveCount,
    ParameterTelescope,
    MotiveBinder,
    MotiveTelescope,
    MinorBinder,
    RecursorMotiveDisagreement,
    RecursorMinorDisagreement,
}

/// <summary>One motive slot exposed by an exported recursor type.</summary>
public sealed class MotiveShapeSpec(int ordinal, bool isAuxiliary, int indexCount, ExprId majorType)
{
    public int Ordinal { get; } = ordinal;
    public bool IsAuxiliary { get; } = isAuxiliary;
    public int IndexCount { get; } = indexCount;
    public ExprId MajorType { get; } = majorType;
}

/// <summary>An auxiliary nested type former, represented by its recursor motive slot.</summary>
public sealed class NestedTypeFormerSpec(int ordinal, int indexCount, ExprId majorType)
{
    public int Ordinal { get; } = ordinal;
    public int IndexCount { get; } = indexCount;
    public ExprId MajorType { get; } = majorType;
}

/// <summary>One globally shared minor-premise slot exposed by an exported recursor.</summary>
public sealed class MinorShapeSpec(int ordinal, NameId name, ExprId type)
{
    public int Ordinal { get; } = ordinal;
    public NameId Name { get; } = name;
    public ExprId Type { get; } = type;
}

/// <summary>Validated motive-shape extraction for one recursor in an exported inductive family.</summary>
public sealed class MotiveShapeExtraction(
    MotiveShapeFailure failure,
    string detail,
    MotiveShapeSpec[] motives,
    NestedTypeFormerSpec[] nestedTypeFormers,
    MinorShapeSpec[] minors)
{
    public MotiveShapeFailure Failure { get; } = failure;
    public string Detail { get; } = detail;
    public MotiveShapeSpec[] Motives { get; } = motives;
    public NestedTypeFormerSpec[] NestedTypeFormers { get; } = nestedTypeFormers;
    public MinorShapeSpec[] Minors { get; } = minors;
    public bool IsValid => Failure == MotiveShapeFailure.None;
}

/// <summary>
/// Extracts ordinary and auxiliary type-former shapes from a recursor's motive telescope.
/// </summary>
public static class NestedTypeFormerExtractor
{
    /// <summary>
    /// Extracts one canonical motive layout and proves every exported recursor exposes the same
    /// layout. Nested compilation is a property of the whole block, not of whichever recursor a
    /// caller happened to inspect first.
    /// </summary>
    public static MotiveShapeExtraction ExtractFamily(ExportedInductive family, ExprArena arena)
    {
        if (family.Recs.Length == 0)
            return Fail(MotiveShapeFailure.MotiveCount, "family exports no recursors");

        MotiveShapeExtraction canonical = Extract(family, family.Recs[0], arena);
        if (!canonical.IsValid) return canonical;

        for (int i = 1; i < family.Recs.Length; i++)
        {
            MotiveShapeExtraction candidate = Extract(family, family.Recs[i], arena);
            if (!candidate.IsValid) return candidate;
            if (!SameShapes(canonical.Motives, candidate.Motives))
                return Fail(MotiveShapeFailure.RecursorMotiveDisagreement,
                    $"recursor[{i}] motive layout differs from recursor[0]");
            if (!SameMinors(canonical.Minors, candidate.Minors))
                return Fail(MotiveShapeFailure.RecursorMinorDisagreement,
                    $"recursor[{i}] minor layout differs from recursor[0]");
        }

        return canonical;
    }

    public static MotiveShapeExtraction Extract(ExportedInductive family, RecursorInfo recursor, ExprArena arena)
    {
        if (family.Types.Length == 0)
            return Fail(MotiveShapeFailure.OrdinaryFamilyOrder, "has no ordinary members");

        NameId[] ordinary = family.Types[0].All;
        if (ordinary.Length != family.Types.Length)
            return Fail(MotiveShapeFailure.OrdinaryFamilyOrder,
                $"declares {ordinary.Length} names in all but has {family.Types.Length} members");

        for (int i = 0; i < family.Types.Length; i++)
        {
            if (ordinary[i] != family.Types[i].Name || !SameNames(family.Types[i].All, ordinary))
                return Fail(MotiveShapeFailure.OrdinaryFamilyOrder,
                    "members and all lists are not the same ordered ordinary family");
        }
        if (!SameNames(recursor.All, ordinary))
            return Fail(MotiveShapeFailure.OrdinaryFamilyOrder,
                "recursor all does not match the ordered ordinary family");

        uint nested = family.Types[0].NumNested;
        for (int i = 1; i < family.Types.Length; i++)
            if (family.Types[i].NumNested != nested)
                return Fail(MotiveShapeFailure.SharedNestedCount,
                    "members do not share the same numNested");

        int expectedMotives = checked(ordinary.Length + (int)nested);
        if (recursor.NumMotives != expectedMotives)
            return Fail(MotiveShapeFailure.MotiveCount,
                $"declares {recursor.NumMotives} motives, expected {expectedMotives} ordinary plus nested slots");

        ExprId cursor = recursor.Type;
        for (int parameter = 0; parameter < recursor.NumParams; parameter++)
        {
            if (arena.Kind(cursor) != ExprKind.ForallE)
                return Fail(MotiveShapeFailure.ParameterTelescope,
                    $"declares {recursor.NumParams} parameters but exposes only {parameter} leading binders");
            cursor = arena.BindingBody(cursor);
        }

        var motives = new List<MotiveShapeSpec>(expectedMotives);
        var nestedSpecs = new List<NestedTypeFormerSpec>((int)nested);
        for (int slot = 0; slot < expectedMotives; slot++)
        {
            if (arena.Kind(cursor) != ExprKind.ForallE)
                return Fail(MotiveShapeFailure.MotiveBinder,
                    $"declares {expectedMotives} motives but exposes only {slot} motive binders after parameters");

            ExprId motive = arena.BindingDomain(cursor);
            cursor = arena.BindingBody(cursor);
            int binders = 0;
            ExprId major = default;
            while (arena.Kind(motive) == ExprKind.ForallE)
            {
                major = arena.BindingDomain(motive);
                binders++;
                motive = arena.BindingBody(motive);
            }
            if (binders == 0 || arena.Kind(motive) != ExprKind.Sort)
                return Fail(MotiveShapeFailure.MotiveTelescope,
                    $"motive[{slot}] is not a telescope ending in Sort");

            bool auxiliary = slot >= ordinary.Length;
            var shape = new MotiveShapeSpec(slot, auxiliary, binders - 1, major);
            motives.Add(shape);
            if (auxiliary) nestedSpecs.Add(new NestedTypeFormerSpec(slot, binders - 1, major));
        }

        var minors = new List<MinorShapeSpec>((int)recursor.NumMinors);
        for (int slot = 0; slot < recursor.NumMinors; slot++)
        {
            if (arena.Kind(cursor) != ExprKind.ForallE)
                return Fail(MotiveShapeFailure.MinorBinder,
                    $"declares {recursor.NumMinors} minors but exposes only {slot} minor binders");
            minors.Add(new MinorShapeSpec(slot, arena.BinderName(cursor), arena.BindingDomain(cursor)));
            cursor = arena.BindingBody(cursor);
        }

        return new MotiveShapeExtraction(MotiveShapeFailure.None, string.Empty,
            [.. motives], [.. nestedSpecs], [.. minors]);
    }

    private static MotiveShapeExtraction Fail(MotiveShapeFailure failure, string detail)
        => new(failure, detail, [], [], []);

    private static bool SameNames(NameId[] left, NameId[] right)
    {
        if (left.Length != right.Length) return false;
        for (int i = 0; i < left.Length; i++)
            if (left[i] != right[i]) return false;
        return true;
    }

    private static bool SameShapes(MotiveShapeSpec[] left, MotiveShapeSpec[] right)
    {
        if (left.Length != right.Length) return false;
        for (int i = 0; i < left.Length; i++)
            if (left[i].Ordinal != right[i].Ordinal
                || left[i].IsAuxiliary != right[i].IsAuxiliary
                || left[i].IndexCount != right[i].IndexCount
                || left[i].MajorType != right[i].MajorType)
                return false;
        return true;
    }

    private static bool SameMinors(MinorShapeSpec[] left, MinorShapeSpec[] right)
    {
        if (left.Length != right.Length) return false;
        for (int i = 0; i < left.Length; i++)
            if (left[i].Ordinal != right[i].Ordinal || left[i].Type != right[i].Type)
                return false;
        return true;
    }
}
