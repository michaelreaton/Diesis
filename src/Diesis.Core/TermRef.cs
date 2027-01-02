// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis;

/// <summary>
/// An <see cref="ExprId"/> that knows whether the term it names still exists.
/// </summary>
/// <remarks>
/// <para>
/// A bare <see cref="ExprId"/> is an index into the arena, and rollback reuses indices. So an id
/// held across a rollback does not dangle into empty space, which would be caught — it silently
/// becomes a <b>different, well-formed term</b>. Nothing throws, nothing looks wrong, and whatever
/// reads it is told a confident lie.
/// </para>
/// <para>
/// That has happened twice here. A diagnostic holding the term that produced the longest unary
/// chain crashed a full run when the index happened to land past the arena's end — the lucky
/// version of the bug. The unlucky version is the one that did not crash: a
/// <see cref="TypeCheckException"/> carrying the two terms that failed to match would have shown
/// two unrelated terms and called them the mismatch.
/// </para>
/// <para>
/// Both were fixed by hand, by invalidating the reference at the rollback site. That works and
/// does not scale: it is correct only as long as every future site that retains an id remembers
/// to register itself with the rollback, and nothing makes anyone remember. A TermRef carries the
/// answer with it instead, so a retention site is safe by construction rather than by discipline.
/// </para>
/// </remarks>
internal readonly struct TermRef : IEquatable<TermRef>
{
    private readonly ExprId _id;
    private readonly int _epoch;

    private TermRef(ExprId id, int epoch)
    {
        _id = id;
        _epoch = epoch;
        HasValue = true;
    }

    /// <summary>Whether a term was ever recorded. Distinct from whether it still exists.</summary>
    public bool HasValue { get; }

    /// <summary>Records a term along with the arena state that makes it meaningful.</summary>
    public static TermRef Capture(ExprArena arena, ExprId id)
    {
        ArgumentNullException.ThrowIfNull(arena);
        return new TermRef(id, arena.Epoch);
    }

    /// <summary>The term, if it is still there.</summary>
    /// <remarks>
    /// The only way to read a TermRef. There is deliberately no property returning the id
    /// unconditionally: that would be a bare <see cref="ExprId"/> again, and the caller would have
    /// no way to tell a live one from a reused index.
    /// </remarks>
    public bool TryResolve(ExprArena arena, out ExprId id)
    {
        ArgumentNullException.ThrowIfNull(arena);
        id = _id;
        return HasValue && arena.IsLive(_id, _epoch);
    }

    /// <summary>The term, or an exception naming what happened to it.</summary>
    public ExprId Resolve(ExprArena arena)
        => TryResolve(arena, out ExprId id)
            ? id
            : throw new InvalidOperationException(
                HasValue
                    ? $"Term #{_id.Value} was captured at epoch {_epoch} and has since been rolled back."
                    : "No term was captured.");

    public bool Equals(TermRef other)
        => HasValue == other.HasValue && _id == other._id && _epoch == other._epoch;

    public override bool Equals(object? obj) => obj is TermRef other && Equals(other);

    public override int GetHashCode() => HashCode.Combine(HasValue, _id, _epoch);

    public static bool operator ==(TermRef left, TermRef right) => left.Equals(right);

    public static bool operator !=(TermRef left, TermRef right) => !left.Equals(right);
}
