using System;
using System.Collections.Generic;
using LeanSharp;

namespace LeanSharp.Load;

/// <summary>Why a certified nested family cannot yet be compiled as a virtual mutual block.</summary>
public enum NestedRecursorPlanFailure
{
    None,
    InvalidLayout,
    IndexedMotive,
    MissingCertificate,
    RecursorTarget,
    RuleCoverage,
    MinorConclusion,
    ConstructorApplication,
    InductionHypothesis,
}

/// <summary>A direct recursive constructor field and the motive that eliminates its value.</summary>
public sealed class NestedRecursiveEdge(int fieldIndex, int targetMotiveOrdinal)
{
    public int FieldIndex { get; } = fieldIndex;
    public int TargetMotiveOrdinal { get; } = targetMotiveOrdinal;
}

/// <summary>One globally ordered constructor case in the virtual mutual block.</summary>
public sealed class NestedCasePlan(
    int minorOrdinal,
    NameId constructor,
    uint fieldCount,
    NestedRecursiveEdge[] recursiveEdges)
{
    public int MinorOrdinal { get; } = minorOrdinal;
    public NameId Constructor { get; } = constructor;
    public uint FieldCount { get; } = fieldCount;
    public NestedRecursiveEdge[] RecursiveEdges { get; } = recursiveEdges;
}

/// <summary>One ordinary or certified auxiliary motive treated as a virtual mutual member.</summary>
public sealed class NestedVirtualMemberPlan(
    int motiveOrdinal,
    ExprId majorType,
    uint majorTypeParameterCount,
    NameId recursor,
    NestedCasePlan[] cases)
{
    public int MotiveOrdinal { get; } = motiveOrdinal;
    public ExprId MajorType { get; } = majorType;
    public uint MajorTypeParameterCount { get; } = majorTypeParameterCount;
    public NameId Recursor { get; } = recursor;
    public NestedCasePlan[] Cases { get; } = cases;
}

/// <summary>The complete no-index direct-recursion graph needed by nested iota generation.</summary>
public sealed class NestedRecursorPlan(
    NestedVirtualMemberPlan[] members,
    NestedCasePlan[] globalCases)
{
    public NestedVirtualMemberPlan[] Members { get; } = members;
    public NestedCasePlan[] GlobalCases { get; } = globalCases;
}

/// <summary>Fail-closed result of virtual mutual graph extraction.</summary>
public sealed class NestedRecursorPlanning(
    NestedRecursorPlanFailure failure,
    string detail,
    NestedRecursorPlan? plan)
{
    public NestedRecursorPlanFailure Failure { get; } = failure;
    public string Detail { get; } = detail;
    public NestedRecursorPlan? Plan { get; } = plan;
    public bool IsValid => Failure == NestedRecursorPlanFailure.None && Plan is not null;
}

/// <summary>
/// Derives a virtual mutual graph from an exported nested recursor telescope.
/// </summary>
/// <remarks>
/// This first lane accepts only zero-index motives and direct recursive fields. Constructor
/// ownership comes from checked ordinary metadata or a List/Array certificate; minor order and
/// induction-hypothesis edges come from expression structure. Binder names are never evidence.
/// </remarks>
public static class NestedRecursorPlanner
{
    public static NestedRecursorPlanning Build(
        ExportedInductive family,
        MotiveShapeExtraction layout,
        IReadOnlyDictionary<int, NestedContainerCertificate> certificates,
        ExprArena arena,
        NameTable names)
    {
        ArgumentNullException.ThrowIfNull(family);
        ArgumentNullException.ThrowIfNull(layout);
        ArgumentNullException.ThrowIfNull(certificates);
        ArgumentNullException.ThrowIfNull(arena);
        ArgumentNullException.ThrowIfNull(names);

        if (!layout.IsValid || layout.Motives.Length == 0 || family.Recs.Length == 0
            || layout.Minors.Length != family.Recs[0].NumMinors)
            return Fail(NestedRecursorPlanFailure.InvalidLayout,
                "family-wide motive/minor extraction is not valid for this block");

        int motiveCount = layout.Motives.Length;
        for (int i = 0; i < motiveCount; i++)
            if (layout.Motives[i].Ordinal != i || layout.Motives[i].IndexCount != 0)
                return Fail(NestedRecursorPlanFailure.IndexedMotive,
                    $"motive[{i}] is not an ordered zero-index motive");

        if (family.Types.Length > motiveCount)
            return Fail(NestedRecursorPlanFailure.InvalidLayout,
                "the block has more ordinary members than motives");

        var constructorOwners =
            new Dictionary<int, (int Motive, uint Params, uint Fields)>();
        for (int member = 0; member < family.Types.Length; member++)
        {
            if (layout.Motives[member].IsAuxiliary)
                return Fail(NestedRecursorPlanFailure.InvalidLayout,
                    $"ordinary motive[{member}] is marked auxiliary");
            (ExprId ordinaryHead, List<ExprId> ordinaryArgs) =
                Spine(arena, layout.Motives[member].MajorType);
            if (arena.Kind(ordinaryHead) != ExprKind.Const
                || arena.ConstName(ordinaryHead) != family.Types[member].Name
                || ordinaryArgs.Count != family.Types[member].NumParams)
                return Fail(NestedRecursorPlanFailure.InvalidLayout,
                    $"ordinary motive[{member}] does not eliminate its declared member");

            int ownedCount = 0;
            foreach (ConstructorInfo ctor in family.Ctors)
                if (ctor.Induct == family.Types[member].Name)
                {
                    if (ctor.Cidx >= family.Types[member].Ctors.Length
                        || family.Types[member].Ctors[ctor.Cidx] != ctor.Name
                        || !constructorOwners.TryAdd(
                            ctor.Name.Value, (member, ctor.NumParams, ctor.NumFields)))
                        return Fail(NestedRecursorPlanFailure.RuleCoverage,
                            "an ordinary constructor has inconsistent ownership or order");
                    ownedCount++;
                }
            if (ownedCount != family.Types[member].Ctors.Length)
                return Fail(NestedRecursorPlanFailure.RuleCoverage,
                    $"ordinary motive[{member}] constructor list is incomplete");
        }

        for (int ordinal = family.Types.Length; ordinal < motiveCount; ordinal++)
        {
            if (!layout.Motives[ordinal].IsAuxiliary
                || !certificates.TryGetValue(ordinal, out NestedContainerCertificate? certificate))
                return Fail(NestedRecursorPlanFailure.MissingCertificate,
                    $"auxiliary motive[{ordinal}] has no container certificate");

            (ExprId auxiliaryHead, List<ExprId> auxiliaryArgs) =
                Spine(arena, layout.Motives[ordinal].MajorType);
            if (arena.Kind(auxiliaryHead) != ExprKind.Const
                || arena.ConstName(auxiliaryHead) != certificate.Container
                || auxiliaryArgs.Count != 1
                || auxiliaryArgs[0] != certificate.ElementType)
                return Fail(NestedRecursorPlanFailure.MissingCertificate,
                    $"auxiliary motive[{ordinal}] does not match its certificate");

            bool directElement = false;
            for (int ordinary = 0; ordinary < family.Types.Length; ordinary++)
                directElement |= layout.Motives[ordinary].MajorType == certificate.ElementType;
            if (!directElement)
                return Fail(NestedRecursorPlanFailure.MissingCertificate,
                    $"auxiliary motive[{ordinal}] is not a direct ordinary-family occurrence");

            (NameId Name, uint Fields)[] ctors = certificate.Kind switch
            {
                NestedContainerKind.Array =>
                    [(names.Str(certificate.Container, "mk"), 1u)],
                NestedContainerKind.List =>
                [
                    (names.Str(certificate.Container, "nil"), 0u),
                    (names.Str(certificate.Container, "cons"), 2u),
                ],
                _ => [],
            };
            foreach ((NameId ctor, uint fields) in ctors)
                if (!constructorOwners.TryAdd(ctor.Value, (ordinal, 1, fields)))
                    return Fail(NestedRecursorPlanFailure.RuleCoverage,
                        "a certified auxiliary constructor has duplicate ownership");
        }

        if (family.Recs.Length != motiveCount)
            return Fail(NestedRecursorPlanFailure.RecursorTarget,
                $"exports {family.Recs.Length} recursors for {motiveCount} motives");

        var targetRecursors = new NameId[motiveCount];
        var rules = new Dictionary<int, (uint Fields, int Motive)>();
        RecursorInfo recursorTemplate = family.Recs[0];
        foreach (RecursorInfo recursor in family.Recs)
        {
            if (recursor.NumParams != recursorTemplate.NumParams
                || recursor.NumIndices != 0
                || recursor.NumMotives != motiveCount
                || recursor.NumMinors != layout.Minors.Length
                || !SameNames(recursor.LevelParams, recursorTemplate.LevelParams))
                return Fail(NestedRecursorPlanFailure.RecursorTarget,
                    "virtual member recursors do not share one prefix and level ordering");
            if (recursor.Rules.Length == 0)
                return Fail(NestedRecursorPlanFailure.RecursorTarget,
                    "a virtual member recursor has no constructor rules");

            int target = -1;
            foreach (RecursorRule rule in recursor.Rules)
            {
                if (!constructorOwners.TryGetValue(
                        rule.Ctor.Value, out (int Motive, uint Params, uint Fields) owner))
                    return Fail(NestedRecursorPlanFailure.RuleCoverage,
                        "a recursor rule names an uncertified constructor");
                if (rule.NFields != owner.Fields)
                    return Fail(NestedRecursorPlanFailure.RuleCoverage,
                        "a recursor rule field count disagrees with checked constructor metadata");
                if (target < 0) target = owner.Motive;
                else if (target != owner.Motive)
                    return Fail(NestedRecursorPlanFailure.RecursorTarget,
                        "one recursor mixes constructors from different virtual members");
                if (!rules.TryAdd(rule.Ctor.Value, (rule.NFields, owner.Motive)))
                    return Fail(NestedRecursorPlanFailure.RuleCoverage,
                        "a constructor rule is exported more than once");
            }

            if (!targetRecursors[target].IsAnonymous)
                return Fail(NestedRecursorPlanFailure.RecursorTarget,
                    $"motive[{target}] has more than one target recursor");
            targetRecursors[target] = recursor.Name;
        }

        for (int i = 0; i < targetRecursors.Length; i++)
            if (targetRecursors[i].IsAnonymous)
                return Fail(NestedRecursorPlanFailure.RecursorTarget,
                    $"motive[{i}] has no target recursor");

        if (rules.Count != layout.Minors.Length || rules.Count != constructorOwners.Count)
            return Fail(NestedRecursorPlanFailure.RuleCoverage,
                $"rules cover {rules.Count} constructors but the telescope has {layout.Minors.Length} minors");

        var globalCases = new NestedCasePlan[layout.Minors.Length];
        var casesByMotive = new List<NestedCasePlan>[motiveCount];
        for (int i = 0; i < casesByMotive.Length; i++) casesByMotive[i] = [];

        foreach (MinorShapeSpec minor in layout.Minors)
        {
            List<ExprId> binders = Telescope(arena, minor.Type, out ExprId conclusion);
            (ExprId motiveHead, List<ExprId> motiveArgs) = Spine(arena, conclusion);
            if (arena.Kind(motiveHead) != ExprKind.BVar || motiveArgs.Count != 1)
                return Fail(NestedRecursorPlanFailure.MinorConclusion,
                    $"minor[{minor.Ordinal}] does not conclude in a zero-index motive application");

            (ExprId ctorHead, List<ExprId> ctorArgs) = Spine(arena, motiveArgs[0]);
            if (arena.Kind(ctorHead) != ExprKind.Const)
                return Fail(NestedRecursorPlanFailure.MinorConclusion,
                    $"minor[{minor.Ordinal}] major premise is not a constructor application");

            NameId ctor = arena.ConstName(ctorHead);
            if (!constructorOwners.TryGetValue(
                    ctor.Value, out (int Motive, uint Params, uint Fields) owner)
                || !rules.TryGetValue(ctor.Value, out (uint Fields, int Motive) rule)
                || owner.Motive != rule.Motive)
                return Fail(NestedRecursorPlanFailure.RuleCoverage,
                    $"minor[{minor.Ordinal}] constructor is not covered by one certified rule");

            int expectedMotiveBVar =
                binders.Count + minor.Ordinal + (motiveCount - 1 - owner.Motive);
            if (arena.BVarIndex(motiveHead) != expectedMotiveBVar)
                return Fail(NestedRecursorPlanFailure.MinorConclusion,
                    $"minor[{minor.Ordinal}] concludes in the wrong motive");

            if (binders.Count < rule.Fields
                || ctorArgs.Count != owner.Params + rule.Fields)
                return Fail(NestedRecursorPlanFailure.ConstructorApplication,
                    $"minor[{minor.Ordinal}] constructor arity does not match its rule");

            for (int field = 0; field < rule.Fields; field++)
            {
                ExprId argument = ctorArgs[(int)owner.Params + field];
                int expected = binders.Count - 1 - field;
                if (arena.Kind(argument) != ExprKind.BVar || arena.BVarIndex(argument) != expected)
                    return Fail(NestedRecursorPlanFailure.ConstructorApplication,
                        $"minor[{minor.Ordinal}] does not pass field[{field}] to its constructor");
            }

            var edges = new List<NestedRecursiveEdge>();
            var edgeFields = new HashSet<int>();
            for (int binder = (int)rule.Fields; binder < binders.Count; binder++)
            {
                (ExprId ihHead, List<ExprId> ihArgs) = Spine(arena, binders[binder]);
                if (arena.Kind(ihHead) != ExprKind.BVar || ihArgs.Count != 1
                    || arena.Kind(ihArgs[0]) != ExprKind.BVar)
                    return Fail(NestedRecursorPlanFailure.InductionHypothesis,
                        $"minor[{minor.Ordinal}] IH[{binder - rule.Fields}] is not a direct motive application");

                int motiveOffset =
                    (int)arena.BVarIndex(ihHead) - binder - minor.Ordinal;
                int target = motiveCount - 1 - motiveOffset;
                int field = binder - 1 - (int)arena.BVarIndex(ihArgs[0]);
                if (target < 0 || target >= motiveCount
                    || field < 0 || field >= rule.Fields
                    || !edgeFields.Add(field))
                    return Fail(NestedRecursorPlanFailure.InductionHypothesis,
                        $"minor[{minor.Ordinal}] IH[{binder - rule.Fields}] has an invalid target");

                edges.Add(new NestedRecursiveEdge(field, target));
            }

            var casePlan = new NestedCasePlan(minor.Ordinal, ctor, rule.Fields, [.. edges]);
            globalCases[minor.Ordinal] = casePlan;
            casesByMotive[owner.Motive].Add(casePlan);
        }

        for (int i = 0; i < globalCases.Length; i++)
            if (globalCases[i] is null)
                return Fail(NestedRecursorPlanFailure.RuleCoverage,
                    $"global minor[{i}] was not planned");

        var members = new NestedVirtualMemberPlan[motiveCount];
        for (int i = 0; i < motiveCount; i++)
        {
            (_, List<ExprId> majorArgs) = Spine(arena, layout.Motives[i].MajorType);
            members[i] = new NestedVirtualMemberPlan(
                i, layout.Motives[i].MajorType, (uint)majorArgs.Count,
                targetRecursors[i], [.. casesByMotive[i]]);
        }

        return new NestedRecursorPlanning(
            NestedRecursorPlanFailure.None, string.Empty, new NestedRecursorPlan(members, globalCases));
    }

    private static NestedRecursorPlanning Fail(NestedRecursorPlanFailure failure, string detail)
        => new(failure, detail, null);

    private static List<ExprId> Telescope(ExprArena arena, ExprId expression, out ExprId body)
    {
        var binders = new List<ExprId>();
        while (arena.Kind(expression) == ExprKind.ForallE)
        {
            binders.Add(arena.BindingDomain(expression));
            expression = arena.BindingBody(expression);
        }
        body = expression;
        return binders;
    }

    private static (ExprId Head, List<ExprId> Args) Spine(ExprArena arena, ExprId expression)
    {
        var args = new List<ExprId>();
        while (arena.Kind(expression) == ExprKind.App)
        {
            args.Add(arena.AppArg(expression));
            expression = arena.AppFn(expression);
        }
        args.Reverse();
        return (expression, args);
    }

    private static bool SameNames(NameId[] left, NameId[] right)
    {
        if (left.Length != right.Length) return false;
        for (int i = 0; i < left.Length; i++)
            if (left[i] != right[i]) return false;
        return true;
    }
}
