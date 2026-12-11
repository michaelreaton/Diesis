using System;

namespace Diesis;

public sealed partial class TypeChecker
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
        if (kind is not (ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque or ConstantKind.Axiom))
            throw new ArgumentOutOfRangeException(nameof(kind), kind, "Only definitions, theorems, opaque constants and axioms can be admitted from a manifest.");

        // A built-in is trusted only through the check AddDeclaration makes of it, so there is
        // no admitting one on a caller's word.
        if (IsReservedName(name))
            throw new InvalidOperationException($"Name #{name.Value} is a built-in's and must be checked in full.");

        if (_env.Contains(name))
            throw new TypeCheckException($"Constant #{name.Value} is already declared.");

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

        uint height = hintHeight
            ?? (kind != ConstantKind.Definition || reducibility != ReducibilityKind.Regular ? 0u
                : value is { } hv ? _env.HeightOf(_a, type, hv) : _env.HeightOf(_a, type));
        var info = new ConstantInfo(kind, name, levelParams, type, value, reducibility, height);
        _env.Add(info);
        InvalidateEnvironmentCaches();
        return info;
    }

    private void RequireDeclared(ExprId root)
    {
        foreach (NameId referenced in Env.ReferencedConstants(_a, root))
            if (!_env.Contains(referenced))
                throw new TypeCheckException($"Unknown constant #{referenced.Value}.");
    }
}
