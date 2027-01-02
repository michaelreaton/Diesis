// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis;

internal sealed partial class TypeChecker
{
    /// <summary>
    /// Admits a definition, theorem, opaque constant or axiom that an earlier run of this same
    /// kernel build checked, without checking its type and value again.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The kernel cannot know that the declaration was checked; the caller vouches for it. The
    /// only caller is the driver's manifest option, which calls this only for a declaration
    /// whose content fingerprint, covering its whole dependency cone, is listed in a manifest
    /// written by a run of the same build that checked that declaration in full
    /// (<c>docs/design.md</c>, section 10, gives the argument). Everything else goes through
    /// <see cref="AddDeclaration"/>.
    /// </para>
    /// <para>
    /// The structural checks that cost nothing are still made, so that what enters the
    /// environment has the shape <see cref="AddDeclaration"/> would give it: the name is new,
    /// the universe parameters are distinct and are the only ones used, a definition or theorem
    /// has a value, and every constant the type and value name is already in the environment.
    /// A violation is a rejection, as it would be from a full check.
    /// </para>
    /// </remarks>
    public ConstantInfo AdmitPreverified(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        ReducibilityKind reducibility,
        uint? hintHeight)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        if (_runIdle) EndRun();
        if (kind is not (ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque or ConstantKind.Axiom))
            throw new ArgumentOutOfRangeException(nameof(kind), kind, "Only definitions, theorems, opaque constants and axioms can be admitted from a manifest.");

        // A built-in is trusted only through the check AddDeclaration makes of it, so there is
        // no admitting one on a caller's word.
        if (IsReservedName(name))
            throw new InvalidOperationException($"Name #{name.Value} is a built-in's and must be checked in full.");

        if (_env.Contains(name))
            throw new TypeCheckException($"Constant #{name.Value} is already declared.");

        RefuseFreeVariables(type, value);
        CheckNoDuplicateLevelParams(levelParams);
        CheckLevelParamsDeclared(levelParams, type);
        if (value is { } declaredValue)
            CheckLevelParamsDeclared(levelParams, declaredValue);
        else if (kind is ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque)
            throw new TypeCheckException($"#{name.Value} is a {kind} but has no value.");
        if (kind == ConstantKind.Axiom && value is not null)
            throw new TypeCheckException($"Axiom #{name.Value} has a value.");

        RequireDeclared(type);
        if (value is { } v)
            RequireDeclared(v);

        uint height = HeightFor(kind, reducibility, type, value, hintHeight);
        var info = new ConstantInfo(kind, name, levelParams, type, value, reducibility, height);
        AdmitOrdinary(info);
        return info;
    }

    /// <summary>
    /// Admits a declaration that is the same, with everything it rests on, as one that this build
    /// checked. The caller found that by comparing the two (<c>docs/design.md</c>, section 14).
    /// </summary>
    /// <remarks>
    /// <see cref="AdmitPreverified"/> walks the terms once more to see that they name declared
    /// constants and universe parameters. Here they are the terms that were checked, and the walk
    /// costs as much as the check would. A constant that is missing nevertheless is absent for
    /// whatever reads this declaration, as any undeclared one is.
    /// </remarks>
    public ConstantInfo AdmitVouched(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        ReducibilityKind reducibility,
        uint? hintHeight)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        if (_runIdle) EndRun();
        if (kind is not (ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque or ConstantKind.Axiom))
            throw new ArgumentOutOfRangeException(nameof(kind), kind, "Only definitions, theorems, opaque constants and axioms can be admitted unchecked.");
        if (kind == ConstantKind.Axiom != value is null)
            throw new ArgumentException("An axiom has no value, and any other of these has one.", nameof(value));
        if (IsReservedName(name))
            throw new InvalidOperationException($"Name #{name.Value} is a built-in's and must be checked in full.");
        if (_env.Contains(name))
            throw new TypeCheckException($"Constant #{name.Value} is already declared.");
        RefuseFreeVariables(type, value);

        var info = new ConstantInfo(kind, name, levelParams, type, value, reducibility, HeightFor(kind, reducibility, type, value, hintHeight));
        AdmitOrdinary(info);
        return info;
    }

    private void RequireDeclared(ExprId root)
    {
        foreach (NameId referenced in Env.ReferencedConstants(_a, root))
            if (!_env.Contains(referenced))
                throw new TypeCheckException($"Unknown constant #{referenced.Value}.");
    }
}
