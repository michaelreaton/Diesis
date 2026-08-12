using System;
using System.Collections.Generic;
using LeanSharp;

namespace LeanSharp.Load;

/// <summary>The only container shapes presently admitted for nested auxiliary planning.</summary>
public enum NestedContainerKind { List, Array }

/// <summary>Why an exported container cannot certify a nested auxiliary.</summary>
public enum NestedContainerFailure
{
    None,
    UnexpectedIndices,
    NotUnaryApplication,
    UnrecognizedContainer,
    WrongContainerDeclaration,
    WrongConstructors,
    WrongRecursor,
}

/// <summary>Verified metadata needed by a later nested-recursor compiler.</summary>
public sealed class NestedContainerCertificate(
    NestedContainerKind kind, NameId container, NameId recursor, ExprId elementType)
{
    public NestedContainerKind Kind { get; } = kind;
    public NameId Container { get; } = container;
    public NameId Recursor { get; } = recursor;
    public ExprId ElementType { get; } = elementType;
}

/// <summary>Fail-closed result of recognizing and validating one nested type former.</summary>
public sealed class NestedContainerCertification(
    NestedContainerFailure failure, string detail, NestedContainerCertificate? certificate)
{
    public NestedContainerFailure Failure { get; } = failure;
    public string Detail { get; } = detail;
    public NestedContainerCertificate? Certificate { get; } = certificate;
    public bool IsCertified => Failure == NestedContainerFailure.None;
}

/// <summary>
/// Recognizes the two audited containers used by <c>Lean.Syntax</c>, and no arbitrary application.
/// </summary>
public static class NestedContainerCertificateExtractor
{
    public static NestedContainerCertification Certify(NestedTypeFormerSpec nested,
        ExportedInductive containerFamily, ExprArena arena, NameTable names)
    {
        ArgumentNullException.ThrowIfNull(nested);
        ArgumentNullException.ThrowIfNull(containerFamily);
        ArgumentNullException.ThrowIfNull(arena);
        ArgumentNullException.ThrowIfNull(names);

        if (nested.IndexCount != 0)
            return Fail(NestedContainerFailure.UnexpectedIndices,
                "List and Array nested auxiliaries must have no indices");

        (ExprId head, List<ExprId> args) = Spine(arena, nested.MajorType);
        if (arena.Kind(head) != ExprKind.Const || args.Count != 1)
            return Fail(NestedContainerFailure.NotUnaryApplication,
                "nested major type is not a unary constant application");

        NameId container = arena.ConstName(head);
        NestedContainerKind? kind = container == names.FromParts("List")
            ? NestedContainerKind.List
            : container == names.FromParts("Array") ? NestedContainerKind.Array : null;
        if (kind is null)
            return Fail(NestedContainerFailure.UnrecognizedContainer,
                "only List and Array are currently certified nested containers");

        if (!HasExpectedDeclaration(containerFamily, container))
            return Fail(NestedContainerFailure.WrongContainerDeclaration,
                "exported container family is not the expected one-member, unary, non-nested declaration");

        NameId recursor = names.Str(container, "rec");
        bool constructorsValid = kind == NestedContainerKind.List
            ? HasListConstructors(containerFamily, container, names)
            : HasArrayConstructors(containerFamily, container, names);
        if (!constructorsValid)
            return Fail(NestedContainerFailure.WrongConstructors,
                "constructors do not match the audited container shape");

        bool recursorValid = kind == NestedContainerKind.List
            ? HasRecursor(containerFamily.Recs[0], recursor, container, 1, 2,
                [names.Str(container, "nil"), names.Str(container, "cons")])
            : HasRecursor(containerFamily.Recs[0], recursor, container, 1, 1,
                [names.Str(container, "mk")]);
        if (!recursorValid)
            return Fail(NestedContainerFailure.WrongRecursor,
                "recursor metadata does not match the audited container shape");

        return new NestedContainerCertification(NestedContainerFailure.None, string.Empty,
            new NestedContainerCertificate(kind.Value, container, recursor, args[0]));
    }

    private static bool HasExpectedDeclaration(ExportedInductive family, NameId container)
        => family.Types.Length == 1
        && family.Types[0].Name == container
        && family.Types[0].NumParams == 1
        && family.Types[0].NumIndices == 0
        && family.Types[0].NumNested == 0
        && family.Types[0].All.Length == 1
        && family.Types[0].All[0] == container
        && family.Recs.Length == 1;

    private static bool HasListConstructors(ExportedInductive family, NameId container, NameTable names)
    {
        NameId nil = names.Str(container, "nil");
        NameId cons = names.Str(container, "cons");
        return family.Ctors.Length == 2
            && SameNames(family.Types[0].Ctors, [nil, cons])
            && HasConstructor(family, 0, nil, container, 0, 1, 0)
            && HasConstructor(family, 1, cons, container, 1, 1, 2);
    }

    private static bool HasArrayConstructors(ExportedInductive family, NameId container, NameTable names)
    {
        NameId mk = names.Str(container, "mk");
        return family.Ctors.Length == 1
            && SameNames(family.Types[0].Ctors, [mk])
            && HasConstructor(family, 0, mk, container, 0, 1, 1);
    }

    private static bool HasConstructor(ExportedInductive family, int position, NameId name, NameId owner,
        uint cidx, uint numParams, uint numFields)
        => family.Ctors.Length > position
        && family.Ctors[position].Name == name
        && family.Ctors[position].Induct == owner
        && family.Ctors[position].Cidx == cidx
        && family.Ctors[position].NumParams == numParams
        && family.Ctors[position].NumFields == numFields;

    private static bool HasRecursor(RecursorInfo recursor, NameId name, NameId owner,
        uint numParams, uint numMinors, NameId[] ruleNames)
    {
        if (recursor.Name != name || recursor.NumParams != numParams || recursor.NumIndices != 0
            || recursor.NumMotives != 1 || recursor.NumMinors != numMinors
            || recursor.All.Length != 1 || recursor.All[0] != owner || recursor.Rules.Length != ruleNames.Length)
            return false;
        for (int i = 0; i < ruleNames.Length; i++)
            if (recursor.Rules[i].Ctor != ruleNames[i]
                || recursor.Rules[i].NFields != ExpectedFields(ruleNames.Length, i))
                return false;
        return true;
    }

    private static uint ExpectedFields(int ruleCount, int position)
        => ruleCount == 2 ? (position == 0 ? 0u : 2u) : 1u;

    private static bool SameNames(NameId[] actual, NameId[] expected)
    {
        if (actual.Length != expected.Length) return false;
        for (int i = 0; i < actual.Length; i++)
            if (actual[i] != expected[i]) return false;
        return true;
    }

    private static NestedContainerCertification Fail(NestedContainerFailure failure, string detail)
        => new(failure, detail, null);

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
}
