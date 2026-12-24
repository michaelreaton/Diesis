// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The retained-reference invariant, checked rather than documented.
/// </summary>
/// <remarks>
/// Rollback reuses arena indices, so an <see cref="ExprId"/> held across one silently becomes a
/// different term. The first case below demonstrates that directly, because the whole design rests
/// on it being true and nothing else in the suite says so out loud.
///
/// The rest check <see cref="TermRef"/>, which exists to make the hazard impossible to hold
/// wrongly. Both halves matter equally: a reference that reports everything dead would pass every
/// must-not case here and be worthless.
/// </remarks>
public sealed class TermRefTests
{
    private static ExprArena NewArena() => new(new LevelArena());

    /// <summary>A bare id held across a rollback comes back naming something else.</summary>
    /// <remarks>
    /// The hazard itself, stated as a test. It is not a bug being reproduced — it is the arena
    /// working exactly as designed, which is what makes the retention so easy to get wrong: there
    /// is no corruption to detect afterwards, and the term that comes back is perfectly well
    /// formed.
    /// </remarks>
    [Fact]
    public void A_bare_id_held_across_a_rollback_names_a_different_term()
    {
        ExprArena a = NewArena();
        var names = new NameTable();

        var mark = a.Mark();
        ExprId before = a.Const(names.FromParts("before"), ReadOnlySpan<LevelId>.Empty);

        a.RollbackTo(mark);

        // The index is free again, so the next node minted takes it.
        ExprId after = a.Const(names.FromParts("after"), ReadOnlySpan<LevelId>.Empty);

        Assert.Equal(before.Value, after.Value);
        Assert.Equal(names.FromParts("after"), a.ConstName(before));
    }

    /// <summary>A TermRef to a discarded term reports that it is gone.</summary>
    [Fact]
    public void A_captured_ref_does_not_survive_the_rollback_that_discards_it()
    {
        ExprArena a = NewArena();
        var names = new NameTable();

        var mark = a.Mark();
        TermRef captured = TermRef.Capture(a, a.Const(names.FromParts("scratch"), ReadOnlySpan<LevelId>.Empty));

        Assert.True(captured.TryResolve(a, out _));

        a.RollbackTo(mark);
        a.Const(names.FromParts("replacement"), ReadOnlySpan<LevelId>.Empty);

        Assert.False(captured.TryResolve(a, out _));
        Assert.Throws<InvalidOperationException>(() => captured.Resolve(a));
    }

    /// <summary>A TermRef to a term the rollback kept still resolves.</summary>
    /// <remarks>
    /// Criterion 2, and the case that decides whether any of this is useful. Every other case
    /// here asserts that a reference is dead, and a TermRef whose answer was always "gone" would
    /// pass all of them while making the diagnostics it exists to protect permanently silent.
    ///
    /// The term is created BEFORE the mark, so the rollback does not reach it. This is the
    /// ordinary case in the kernel — most of what a diagnostic points at was loaded, not built
    /// as scratch — and it has to keep working.
    /// </remarks>
    [Fact]
    public void A_captured_ref_survives_a_rollback_that_does_not_reach_it()
    {
        ExprArena a = NewArena();
        var names = new NameTable();

        ExprId kept = a.Const(names.FromParts("kept"), ReadOnlySpan<LevelId>.Empty);
        TermRef captured = TermRef.Capture(a, kept);

        var mark = a.Mark();
        a.Const(names.FromParts("scratch"), ReadOnlySpan<LevelId>.Empty);
        a.RollbackTo(mark);

        Assert.True(captured.TryResolve(a, out ExprId resolved));
        Assert.Equal(kept, resolved);
        Assert.Equal(names.FromParts("kept"), a.ConstName(resolved));
    }

    /// <summary>Rollbacks that do not reach a term never accumulate into a false negative.</summary>
    /// <remarks>
    /// The liveness test scans every rollback since the capture, so a long-lived reference is
    /// asked about more rollbacks the longer it lives. If the scan were wrong in the safe-looking
    /// direction — treating any rollback as invalidating — a reference would go dead purely
    /// because time passed, which no single-rollback case would catch.
    /// </remarks>
    [Fact]
    public void Many_later_rollbacks_do_not_invalidate_an_earlier_term()
    {
        ExprArena a = NewArena();
        var names = new NameTable();

        TermRef captured = TermRef.Capture(a, a.Const(names.FromParts("kept"), ReadOnlySpan<LevelId>.Empty));

        for (int i = 0; i < 200; i++)
        {
            var mark = a.Mark();
            a.Const(names.FromParts($"scratch{i}"), ReadOnlySpan<LevelId>.Empty);
            a.RollbackTo(mark);
        }

        Assert.Equal(200, a.Epoch);
        Assert.True(captured.TryResolve(a, out _));
    }

    /// <summary>A term is dead once ANY rollback since its capture reached it.</summary>
    /// <remarks>
    /// Criterion 6. The invalidating rollback is not the most recent one, and the ones after it
    /// cut back to a higher point — so an implementation that consulted only the latest rollback,
    /// or only the shallowest, would report the term live. Both are plausible simplifications of
    /// "scan every rollback since capture".
    /// </remarks>
    [Fact]
    public void A_term_stays_dead_once_any_intervening_rollback_reached_it()
    {
        ExprArena a = NewArena();
        var names = new NameTable();

        ExprId baseTerm = a.Const(names.FromParts("base"), ReadOnlySpan<LevelId>.Empty);

        var deep = a.Mark();
        TermRef captured = TermRef.Capture(a, a.Const(names.FromParts("scratch"), ReadOnlySpan<LevelId>.Empty));

        a.RollbackTo(deep);                       // this one discards it

        // Later, shallower rollbacks over terms minted afterwards.
        for (int i = 0; i < 5; i++)
        {
            a.Const(names.FromParts($"filler{i}"), ReadOnlySpan<LevelId>.Empty);
            var shallow = a.Mark();
            a.Const(names.FromParts($"more{i}"), ReadOnlySpan<LevelId>.Empty);
            a.RollbackTo(shallow);
        }

        Assert.False(captured.TryResolve(a, out _));

        // And the term that predates all of it is untouched.
        Assert.True(TermRef.Capture(a, baseTerm).TryResolve(a, out _));
    }

    /// <summary>A default TermRef holds nothing, and says so rather than resolving to node zero.</summary>
    /// <remarks>
    /// A struct is zero-initialized, and a zeroed TermRef would otherwise resolve to
    /// <c>ExprId(0)</c> at epoch 0 — a real, live node. A diagnostic that had recorded nothing
    /// would then print whichever term happens to be first in the arena.
    /// </remarks>
    [Fact]
    public void A_ref_that_captured_nothing_resolves_to_nothing()
    {
        ExprArena a = NewArena();
        var names = new NameTable();
        a.Const(names.FromParts("first"), ReadOnlySpan<LevelId>.Empty);

        TermRef empty = default;

        Assert.False(empty.HasValue);
        Assert.False(empty.TryResolve(a, out _));
        Assert.Throws<InvalidOperationException>(() => empty.Resolve(a));
    }

    /// <summary>Appending to the arena is not an epoch change.</summary>
    /// <remarks>
    /// Only rollback can invalidate an id, so only rollback moves the epoch. If appending bumped
    /// it, every reference would go stale the moment anything else was built and the mechanism
    /// would report the hazard everywhere — indistinguishable, from the caller's side, from a
    /// kernel that had lost all its diagnostics.
    /// </remarks>
    [Fact]
    public void Building_terms_does_not_move_the_epoch()
    {
        ExprArena a = NewArena();
        var names = new NameTable();

        Assert.Equal(0, a.Epoch);
        for (int i = 0; i < 50; i++)
            a.Const(names.FromParts($"n{i}"), ReadOnlySpan<LevelId>.Empty);

        Assert.Equal(0, a.Epoch);
    }
}
