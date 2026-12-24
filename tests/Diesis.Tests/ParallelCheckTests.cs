// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The pieces the check on several threads is made of: registering a declaration unchecked,
/// freezing the arena and the environment, forking both for a thread, and checking a
/// registered declaration in a fork as the single-threaded check would have at its place in
/// the file. Each test here fails under the fault it names: a later declaration visible to an
/// earlier one, a write reaching shared state, a built-in trusted too early, an admission
/// that reads a declaration nobody has checked.
/// </summary>
public abstract class ParallelCheckTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture() => new(UseValueChecker);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        public ConstantInfo Axiom(string name, ExprId type)
            => Tc.Register(ConstantKind.Axiom, N(name), [], type, null);

        public ConstantInfo Def(string name, ExprId type, ExprId value)
            => Tc.Register(ConstantKind.Definition, N(name), [], type, value);

        /// <summary>
        /// Schedules a declaration just registered and checks it on the checker that
        /// registered it, which may read it from then on.
        /// </summary>
        public ConstantInfo CheckHere(ConstantInfo registered)
        {
            Assert.Equal([registered], Tc.ScheduleRest());
            Tc.CheckRegistered(registered);
            return registered;
        }

        /// <summary>
        /// Schedules every registered declaration that is not yet, freezes what the forks
        /// share and gives one fork of the checker.
        /// </summary>
        public TypeChecker Fork(CheckCancellation? cancellation = null)
        {
            Tc.ScheduleRest();
            return ForkAsScheduled(cancellation);
        }

        /// <summary>Freezes what the forks share and gives one fork, scheduling nothing.</summary>
        public TypeChecker ForkAsScheduled(CheckCancellation? cancellation = null)
        {
            if (!Arena.IsFrozen) Arena.Freeze();
            if (!Env.IsFrozen) Env.Freeze();
            return Tc.Fork(Arena.Fork(Levels.Fork()), cancellation);
        }
    }

    // ---- what a fork accepts and refuses --------------------------------

    [Fact]
    public void A_fork_accepts_registered_declarations_that_are_valid()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));
        ConstantInfo id = f.Def("id", f.Arrow(f.C("T"), f.C("T")),
            f.Arena.Lam(f.N("x"), f.C("T"), f.Arena.BVar(0)));
        ConstantInfo b = f.Def("b", f.C("T"), f.Arena.App(f.C("id"), f.C("a")));

        TypeChecker fork = f.Fork();
        foreach (ConstantInfo info in (ConstantInfo[])[t, a, id, b])
            fork.CheckRegistered(info);
    }

    [Fact]
    public void A_fork_rejects_a_registered_declaration_that_is_not_valid()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        ConstantInfo bad = f.Def("bad", f.C("T"), f.C("T"));

        Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(bad));
    }

    [Fact]
    public void A_declaration_that_names_itself_is_refused()
    {
        // The environment holds `loop` when its own check runs. In file order it does not.
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        ConstantInfo loop = f.Def("loop", f.C("T"), f.C("loop"));

        var ex = Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(loop));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_declaration_that_names_a_later_one_is_refused()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        ConstantInfo early = f.Def("early", f.C("T"), f.C("late"));
        ConstantInfo late = f.Def("late", f.C("T"), f.C("a"));

        TypeChecker fork = f.Fork();
        var ex = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
        fork.CheckRegistered(late);
    }

    [Fact]
    public void A_type_that_names_a_later_declaration_is_refused()
    {
        var f = NewFixture();
        ConstantInfo early = f.Axiom("early", f.C("Later"));
        f.Axiom("Later", f.Type0);

        Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(early));
    }

    [Fact]
    public void A_projection_of_a_later_structure_is_refused()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        ConstantInfo early = f.Def("early", f.C("T"), f.Arena.Proj(f.N("S"), 0, f.C("a")));
        f.Axiom("S", f.Type0);

        var ex = Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(early));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void What_a_fork_kept_from_a_later_declaration_does_not_answer_for_an_earlier_one()
    {
        // The fork checks `user` first and keeps what it learned about `late` across
        // declarations. `early` comes before `late` in the file and still may not name it.
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        ConstantInfo early = f.Def("early", f.C("T"), f.C("late"));
        ConstantInfo late = f.Def("late", f.C("T"), f.C("a"));
        ConstantInfo user = f.Def("user", f.C("T"), f.C("late"));

        TypeChecker fork = f.Fork();
        fork.CheckRegistered(late);
        fork.CheckRegistered(user);
        fork.CheckRegistered(user);
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
    }

    [Fact]
    public void A_later_constant_reached_through_an_earlier_one_does_not_exist_for_the_check()
    {
        // `mid` is itself not valid: it names `Late`, which comes after it. The check of `user`
        // names only `mid` and `x`, and must still not see `Late`: with it, `mid` would unfold
        // to `A` and `user` would pass; without it, as in file order, `mid` is stuck.
        var f = NewFixture();
        f.Axiom("A", f.Type0);
        f.Axiom("x", f.C("A"));
        f.Def("mid", f.Type0, f.C("Late"));
        ConstantInfo user = f.Def("user", f.C("mid"), f.C("x"));
        f.Def("Late", f.Type0, f.C("A"));

        var ex = Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(user));
        Assert.Contains("does not have its declared type", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void The_same_declarations_in_file_order_pass_once_nothing_is_named_early()
    {
        var f = NewFixture();
        ConstantInfo a = f.Axiom("A", f.Type0);
        ConstantInfo x = f.Axiom("x", f.C("A"));
        ConstantInfo late = f.Def("Late", f.Type0, f.C("A"));
        ConstantInfo mid = f.Def("mid", f.Type0, f.C("Late"));
        ConstantInfo user = f.Def("user", f.C("mid"), f.C("x"));

        TypeChecker fork = f.Fork();
        foreach (ConstantInfo info in (ConstantInfo[])[user, mid, late, x, a])
            fork.CheckRegistered(info);
    }

    [Fact]
    public void A_theorem_whose_type_is_not_a_proposition_is_refused_in_a_fork_too()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        ConstantInfo thm = f.Tc.Register(ConstantKind.Theorem, f.N("thm"), [], f.C("T"), f.C("a"));

        var ex = Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(thm));
        Assert.Contains("not a proposition", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_universe_parameter_that_is_not_declared_is_refused_in_a_fork_too()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        ConstantInfo bad = f.Tc.Register(
            ConstantKind.Axiom, f.N("bad"), [], f.Arena.Sort(f.Levels.Param(u)), null);

        Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(bad));
    }

    // ---- registering ----------------------------------------------------

    [Fact]
    public void A_registered_declaration_is_checked_only_once_it_was_scheduled()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);

        Assert.Throws<InvalidOperationException>(() => f.Tc.CheckRegistered(t));
        TypeChecker fork = f.ForkAsScheduled();
        Assert.Throws<InvalidOperationException>(() => fork.CheckRegistered(t));
        Assert.Equal(1, f.Tc.UncheckedCount);
    }

    [Fact]
    public void The_checker_that_registered_checks_a_scheduled_declaration_once()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));

        Assert.Equal([t, a], f.Tc.ScheduleRest());
        Assert.Equal(2, f.Tc.UncheckedCount);
        f.Tc.CheckRegistered(t);
        Assert.Equal(1, f.Tc.UncheckedCount);
        f.Tc.CheckRegistered(a);
        Assert.Equal(0, f.Tc.UncheckedCount);

        // Checked is not scheduled: there is nothing left to check.
        Assert.Throws<InvalidOperationException>(() => f.Tc.CheckRegistered(t));
        Assert.Empty(f.Tc.ScheduleRest());
    }

    [Fact]
    public void A_name_cannot_be_registered_twice_or_after_it_was_admitted()
    {
        var f = NewFixture();
        f.CheckHere(f.Axiom("T", f.Type0));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);

        Assert.Throws<TypeCheckException>(() => f.Axiom("T", f.Type0));
        Assert.Throws<TypeCheckException>(() => f.Axiom("a", f.C("T")));
    }

    [Fact]
    public void A_built_in_cannot_be_registered_unchecked()
    {
        var f = NewFixture();
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);

        Assert.Throws<InvalidOperationException>(() => f.Tc.Register(
            ConstantKind.Definition, builtins.Names.NatAdd, [], f.Type0, f.Type0));
        Assert.Null(f.Env.Find(builtins.Names.NatAdd));
    }

    [Fact]
    public void A_fork_checks_a_constant_of_its_own_environment_only()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        var other = NewFixture();
        ConstantInfo foreign = other.Axiom("T", other.Type0);

        Assert.Throws<InvalidOperationException>(() => f.Fork().CheckRegistered(foreign));
    }

    [Fact]
    public void A_checker_is_forked_only_onto_a_fork_of_its_frozen_arena()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);

        // Not frozen.
        Assert.Throws<InvalidOperationException>(() => f.Arena.Fork(f.Levels.Clone()));
        Assert.Throws<InvalidOperationException>(() => f.Tc.Fork(f.Arena));

        f.Arena.Freeze();
        ExprArena forked = f.Arena.Fork(f.Levels.Fork());

        // The environment is not frozen yet.
        Assert.Throws<InvalidOperationException>(() => f.Tc.Fork(forked));
        f.Env.Freeze();

        // An arena that is not a fork, and the levels it must not share.
        Assert.Throws<InvalidOperationException>(() => f.Tc.Fork(f.Arena));
        Assert.Throws<ArgumentException>(() => f.Arena.Fork(f.Levels));

        f.Tc.Fork(forked);
    }

    // ---- built-ins as of the declaration's place in the file ------------

    [Fact]
    public void A_fork_trusts_a_built_in_only_for_declarations_after_it()
    {
        var f = NewFixture();
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);
        ConstantInfo before = f.Axiom("T", f.Type0);
        builtins.AddNat();
        ConstantInfo after = f.Def("three", builtins.Nat, f.Arena.NatLit(3));

        Assert.True(f.Tc.IsTrustedBuiltin(builtins.Names.Nat));

        TypeChecker fork = f.Fork();
        Assert.False(fork.IsTrustedBuiltin(builtins.Names.Nat));
        fork.CheckRegistered(after);
        Assert.True(fork.IsTrustedBuiltin(builtins.Names.Nat));
        fork.CheckRegistered(before);
        Assert.False(fork.IsTrustedBuiltin(builtins.Names.Nat));

        // The checker the forks came from is as it was.
        Assert.True(f.Tc.IsTrustedBuiltin(builtins.Names.Nat));
    }

    [Fact]
    public void A_numeral_before_Nat_is_refused_as_it_is_in_file_order()
    {
        // Both placed before `Nat`: one names it, the other does not name anything.
        var f = NewFixture();
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);
        f.Axiom("T", f.Type0);
        ConstantInfo names = f.Def("early", builtins.Nat, f.Arena.NatLit(3));
        ConstantInfo silent = f.Def("silent", f.C("T"), f.Arena.NatLit(3));
        builtins.AddNat();

        TypeChecker fork = f.Fork();
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(names));
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(silent));
    }

    // ---- stopping -------------------------------------------------------

    [Fact]
    public void A_fork_stops_when_a_stop_was_requested()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        var cancellation = new CheckCancellation();
        TypeChecker fork = f.Fork(cancellation);

        fork.CheckRegistered(t);
        Assert.True(cancellation.Request());
        Assert.False(cancellation.Request());
        Assert.Throws<OperationCanceledException>(() => fork.CheckRegistered(t));
    }

    // ---- the frozen environment -----------------------------------------

    [Fact]
    public void A_frozen_environment_admits_and_withdraws_nothing()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        f.Env.Freeze();

        Assert.Throws<InvalidOperationException>(() => f.Axiom("U", f.Type0));
        Assert.Throws<InvalidOperationException>(() => f.Env.Withdraw(f.N("T")));
        Assert.NotNull(f.Env.Find(f.N("T")));

        f.Env.Thaw();
        f.Axiom("U", f.Type0);
    }

    [Fact]
    public void Constants_are_ordered_as_they_were_admitted()
    {
        var f = NewFixture();
        ConstantInfo t = f.CheckHere(f.Axiom("T", f.Type0));
        ConstantInfo a = f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        ConstantInfo b = f.Axiom("b", f.C("T"));

        Assert.Equal(0, t.Order);
        Assert.Equal(1, a.Order);
        Assert.Equal(2, b.Order);
        Assert.Throws<InvalidOperationException>(() => new Env().Add(t));
    }

    // ---- the frozen arena and its forks ---------------------------------

    [Fact]
    public void A_frozen_arena_finds_its_terms_and_makes_none()
    {
        var f = NewFixture();
        ExprId t = f.C("T");
        ExprId tt = f.Arrow(t, t);
        f.Arena.Freeze();

        Assert.Equal(tt, f.Arrow(t, t));
        Assert.Throws<InvalidOperationException>(() => f.C("U"));
        Assert.Throws<InvalidOperationException>(() => f.Arena.NatLit(7));
        Assert.Throws<InvalidOperationException>(() => f.Arena.Mark());

        f.Arena.Thaw();
        f.C("U");
    }

    [Fact]
    public void A_fork_has_every_term_of_its_arena_under_the_same_id_and_its_own_besides()
    {
        var f = NewFixture();
        ExprId t = f.C("T");
        ExprId tt = f.Arrow(t, t);
        int count = f.Arena.Count;
        f.Arena.Freeze();

        ExprArena one = f.Arena.Fork(f.Levels.Fork());
        ExprArena two = f.Arena.Fork(f.Levels.Clone());

        Assert.Equal(tt, one.Forall(f.N("_"), t, t));
        Assert.Equal(tt, two.Forall(f.N("_"), t, t));

        ExprId mine = one.App(tt, t);
        Assert.True(mine.Value >= (uint)count);
        Assert.Equal(mine, one.App(tt, t));
        Assert.Equal(ExprKind.App, one.Kind(mine));

        // The other fork and the arena itself have not got it.
        Assert.Equal(count, f.Arena.Count);
        ExprId theirs = two.Lam(f.N("x"), t, tt);
        Assert.Equal(ExprKind.Lam, two.Kind(theirs));
        Assert.Equal(ExprKind.App, one.Kind(mine));
        Assert.Equal(tt, one.AppFn(mine));
    }

    [Fact]
    public void Terms_kept_since_a_mark_are_in_the_forks_after_a_freeze()
    {
        // An inductive type's terms are made after the last declaration's mark and kept.
        var f = NewFixture();
        ExprId t = f.C("T");
        ExprArena.ArenaMark mark = f.Arena.Mark();
        f.Arena.RollbackTo(mark);
        ExprId kept = f.Arrow(t, t);

        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Fork());

        Assert.Equal(kept, fork.Forall(f.N("_"), t, t));
    }

    [Fact]
    public void A_fork_rolls_back_its_own_terms_and_never_the_shared_ones()
    {
        var f = NewFixture();
        ExprId t = f.C("T");
        ExprArena.ArenaMark shared = f.Arena.Mark();
        f.Arena.RollbackTo(shared);
        int count = f.Arena.Count;
        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Fork());

        ExprArena.ArenaMark mark = fork.Mark();
        ExprId scratch = fork.App(t, t);
        fork.RollbackTo(mark);
        Assert.Equal(scratch, fork.App(t, t));
        fork.RollbackTo(mark);

        Assert.Throws<ArgumentOutOfRangeException>(() => fork.RollbackTo(shared));
        Assert.Equal(count, f.Arena.Count);
        Assert.Equal(ExprKind.Const, fork.Kind(t));
    }

    [Fact]
    public void A_fork_cannot_keep_terms_past_a_mark()
    {
        // Keeping them means entering them in the main table, which is shared.
        var f = NewFixture();
        ExprId t = f.C("T");
        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Fork());

        fork.Mark();
        fork.App(t, t);
        Assert.Throws<InvalidOperationException>(() => fork.Mark());
    }

    [Fact]
    public void A_fork_is_not_frozen_or_forked_again()
    {
        var f = NewFixture();
        f.C("T");
        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Fork());

        Assert.Throws<InvalidOperationException>(fork.Freeze);
        Assert.Throws<InvalidOperationException>(() => fork.Fork(f.Levels.Fork()));
        Assert.Throws<InvalidOperationException>(() => fork.Levels.Fork());
        Assert.Throws<InvalidOperationException>(() => fork.Levels.Clone());
    }

    [Fact]
    public void A_level_made_in_one_copy_is_not_in_the_other()
    {
        var levels = new LevelArena();
        LevelId one = levels.Literal(1);
        LevelArena copy = levels.Clone();

        Assert.Equal(one, copy.Literal(1));
        int before = levels.Count;
        copy.Literal(5);
        Assert.Equal(before, levels.Count);
        Assert.True(copy.Count > before);
    }

    [Fact]
    public void A_fork_takes_the_block_of_one_its_thread_has_finished_with()
    {
        var f = NewFixture();
        ExprId t = f.C("T");
        f.Arena.Freeze();
        ExprArena first = f.Arena.Fork(f.Levels.Fork());
        ExprArena.ArenaMark mark = first.Mark();
        first.App(t, t);
        first.RollbackTo(mark);
        Assert.Equal(1, first.BlocksAllocated);

        // Between rounds the arena itself goes on.
        f.Arena.Thaw();
        ExprId kept = f.Arrow(t, t);
        f.Arena.Freeze();

        ExprArena second = f.Arena.Fork(f.Levels.Fork(), first);
        second.Mark();
        ExprId mine = second.App(kept, t);
        Assert.Equal(0, second.BlocksAllocated);
        Assert.Equal(1, second.BlocksReused);

        // Only the memory passed: the second fork holds what the arena holds now and what
        // it makes itself, and nothing the first one made.
        Assert.Equal(kept, second.Forall(f.N("_"), t, t));
        Assert.Equal(mine, second.App(kept, t));
        Assert.Equal(ExprKind.App, second.Kind(mine));
        Assert.Equal(kept, second.AppFn(mine));
        Assert.Equal(t, second.AppArg(mine));

        // The first fork is finished: it makes no term, is not thawed and is not given twice.
        Assert.Throws<InvalidOperationException>(() => first.App(t, kept));
        Assert.Throws<InvalidOperationException>(first.Thaw);
        Assert.Throws<ArgumentException>(() => f.Arena.Fork(f.Levels.Fork(), first));

        // Nor is an arena that is not a fork given up.
        Assert.Throws<ArgumentException>(() => f.Arena.Fork(f.Levels.Fork(), f.Arena));
        Assert.Throws<ArgumentException>(() => f.Arena.Fork(f.Levels.Fork(), new ExprArena(new LevelArena())));
    }

    [Fact]
    public void A_fork_that_ended_in_the_middle_of_a_declaration_gives_its_block_too()
    {
        var f = NewFixture();
        ExprId t = f.C("T");
        f.Arena.Freeze();
        ExprArena first = f.Arena.Fork(f.Levels.Fork());
        first.Mark();
        ExprId left = first.App(t, t);
        Assert.Equal(1, first.BlocksAllocated);

        ExprArena second = f.Arena.Fork(f.Levels.Fork(), first);
        second.Mark();
        ExprId lam = second.Lam(f.N("x"), t, t);
        Assert.Equal(0, second.BlocksAllocated);
        Assert.Equal(1, second.BlocksReused);

        // The same id, and the second fork's own term under it.
        Assert.Equal(left, lam);
        Assert.Equal(ExprKind.Lam, second.Kind(lam));
        Assert.Equal(lam, second.Lam(f.N("x"), t, t));

        // The first fork has lost what it made, and makes nothing.
        Assert.Throws<InvalidOperationException>(() => first.App(t, t));
        Assert.Throws<ArgumentOutOfRangeException>(() => first.Kind(left));
    }

    [Fact]
    public void A_frozen_level_arena_finds_its_levels_and_makes_none()
    {
        var f = NewFixture();
        LevelId one = f.Levels.Literal(1);
        LevelId u = f.Levels.Param(f.N("u"));
        LevelId max = f.Levels.Max(one, u);
        LevelId normal = f.Levels.Normalize(max);
        LevelId unseen = f.Levels.IMax(u, f.Levels.Max(u, one));
        Assert.Throws<InvalidOperationException>(() => f.Levels.Fork());

        // The term arena's freeze is the level arena's.
        f.Arena.Freeze();
        Assert.True(f.Levels.IsFrozen);
        int count = f.Levels.Count;

        Assert.Equal(one, f.Levels.Literal(1));
        Assert.Equal(max, f.Levels.Max(one, u));
        Assert.Equal(normal, f.Levels.Normalize(max));

        // No new level, and no normal form that was not found before: either would write a
        // table the forks read.
        Assert.Throws<InvalidOperationException>(() => f.Levels.Literal(7));
        Assert.Throws<InvalidOperationException>(() => f.Levels.Succ(max));
        Assert.Throws<InvalidOperationException>(() => f.Levels.Normalize(unseen));
        Assert.Equal(count, f.Levels.Count);

        f.Arena.Thaw();
        Assert.False(f.Levels.IsFrozen);
        Assert.Equal(count, f.Levels.Succ(max).Value);
        f.Levels.Normalize(unseen);
    }

    [Fact]
    public void A_level_fork_has_every_level_under_the_same_id_and_its_own_besides()
    {
        var f = NewFixture();
        LevelId one = f.Levels.Literal(1);
        LevelId u = f.Levels.Param(f.N("u"));
        LevelId max = f.Levels.Max(one, u);
        LevelId normal = f.Levels.Normalize(max);
        LevelId unseen = f.Levels.IMax(u, f.Levels.Max(u, one));
        f.Arena.Freeze();
        int count = f.Levels.Count;

        LevelArena a = f.Levels.Fork(), b = f.Levels.Fork();
        Assert.True(a.IsFork);
        Assert.False(f.Levels.IsFork);
        Assert.Equal(count, a.Count);

        // What the arena had: the same ids, the same kinds, and the normal form it had found.
        Assert.Equal(one, a.Literal(1));
        Assert.Equal(max, a.Max(one, u));
        Assert.Equal(LevelKind.Max, a.Kind(max));
        Assert.Equal(normal, a.Normalize(max));

        // What a fork makes is its own. Two forks number their own levels from the same
        // place, so the same id names different levels in each.
        LevelId mine = a.Succ(max);
        LevelId theirs = b.IMax(max, u);
        Assert.Equal(count, mine.Value);
        Assert.Equal(count, theirs.Value);
        Assert.Equal(mine, a.Succ(max));
        Assert.Equal(theirs, b.IMax(max, u));
        Assert.Equal(LevelKind.Succ, a.Kind(mine));
        Assert.Equal(LevelKind.IMax, b.Kind(theirs));

        // A normal form the arena had not found is found by each fork for itself, and found
        // again: it is remembered in the fork.
        LevelId inA = a.Normalize(unseen);
        Assert.Equal(inA, a.Normalize(unseen));
        Assert.True(a.Equiv(inA, unseen));
        b.Normalize(unseen);

        // The arena has none of it.
        Assert.Equal(count, f.Levels.Count);
        f.Arena.Thaw();
        Assert.Equal(count, f.Levels.Succ(max).Value);
    }

    [Fact]
    public void A_fork_finds_the_universe_lists_and_literals_it_started_with_and_keeps_its_own()
    {
        var f = NewFixture();
        LevelId one = f.Levels.Literal(1);
        LevelId u = f.Levels.Param(f.N("u"));
        ExprId poly = f.Arena.Const(f.N("c"), [u, one]);
        ExprId three = f.Arena.NatLit(3);
        ExprId hello = f.Arena.StrLit("hello");
        f.Arena.Freeze();
        int count = f.Arena.Count;
        ExprArena fork = f.Arena.Fork(f.Levels.Fork());
        ExprArena other = f.Arena.Fork(f.Levels.Fork());

        // What the arena had, under the same ids.
        Assert.Equal(poly, fork.Const(f.N("c"), [u, one]));
        Assert.Equal(three, fork.NatLit(3));
        Assert.Equal(hello, fork.StrLit("hello"));
        Assert.Equal([u, one], fork.ConstLevels(poly).ToArray());
        Assert.Equal(3UL, fork.Literal(three).Small);
        Assert.Equal("hello", fork.Literal(hello).Str);

        // What the fork makes: found again in the fork, and gone with a rollback.
        ExprArena.ArenaMark mark = fork.Mark();
        ExprId four = fork.NatLit(4);
        ExprId swapped = fork.Const(f.N("c"), [one, u]);
        ExprId bye = fork.StrLit("bye");
        Assert.True(four.Value >= (uint)count && swapped.Value >= (uint)count && bye.Value >= (uint)count);
        Assert.Equal(four, fork.NatLit(4));
        Assert.Equal(swapped, fork.Const(f.N("c"), [one, u]));
        Assert.Equal(bye, fork.StrLit("bye"));
        Assert.Equal(4UL, fork.Literal(four).Small);
        Assert.Equal([one, u], fork.ConstLevels(swapped).ToArray());

        // The other fork has its own under the same ids.
        other.Mark();
        ExprId five = other.NatLit(5);
        Assert.Equal(four, five);
        Assert.Equal(5UL, other.Literal(five).Small);
        Assert.Equal(4UL, fork.Literal(four).Small);

        fork.RollbackTo(mark);
        Assert.Equal(poly, fork.Const(f.N("c"), [u, one]));
        Assert.Equal(three, fork.NatLit(3));
        Assert.Equal(hello, fork.StrLit("hello"));
        ExprId six = fork.NatLit(6);
        Assert.Equal(four, six);
        Assert.Equal(6UL, fork.Literal(six).Small);
        fork.RollbackTo(mark);

        // Two rollbacks later the fork is where the mark was, in every table.
        Assert.Equal(mark, fork.Mark());

        // A mark of the arena itself is below what the fork may roll back to.
        f.Arena.Thaw();
        ExprArena.ArenaMark below = f.Arena.Mark();
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.RollbackTo(below));

        // The arena never had any of it.
        Assert.Equal(count, f.Arena.Count);
        Assert.Equal(three, f.Arena.NatLit(3));
        Assert.Equal((uint)count, f.Arena.NatLit(4).Value);
    }

    [Fact]
    public void Substitution_work_counted_on_another_thread_is_added_by_the_one_that_reports()
    {
        var f = NewFixture();
        ExprId t = f.C("T");
        ExprId body = f.Arena.App(f.Arena.BVar(0), f.Arena.BVar(0));
        long[]? captured = null;
        var thread = new Thread(() =>
        {
            Subst.Instantiate1(f.Arena, body, t);
            captured = Subst.CaptureCounters();
        });

        long[] before = Subst.CaptureCounters();
        thread.Start();
        thread.Join();

        // Nothing another thread counts reaches this one by itself.
        Assert.Equal(before, Subst.CaptureCounters());
        Assert.Contains(captured!, count => count > 0);

        Subst.AddCounters(captured);
        long[] after = Subst.CaptureCounters();
        for (int i = 0; i < after.Length; i++)
            Assert.Equal(before[i] + captured![i], after[i]);
    }

    // ---- what an admission may read -------------------------------------

    /// <summary>
    /// <c>loop : Type := (fun x : Type => x x) (fun x : Type => x x)</c>, registered. It is
    /// not well typed, which its own check finds at once, and unfolding it never ends.
    /// </summary>
    private static ConstantInfo RegisterLoop(Fixture f)
    {
        ExprId w = f.Arena.Lam(f.N("x"), f.Type0, f.Arena.App(f.Arena.BVar(0), f.Arena.BVar(0)));
        return f.Def("loop", f.Type0, f.Arena.App(w, w));
    }

    [Fact]
    public void An_inductive_type_is_not_admitted_against_a_declaration_nobody_checked()
    {
        var f = NewFixture();
        ConstantInfo loop = RegisterLoop(f);
        var family = new InductiveDecl(f.N("I"), [], f.C("loop"), 0, 0, []);
        NameId rec = f.Names.FromParts("I", "rec");

        // Its check asks whether `loop` is a sort, which unfolds `loop` without end. The
        // lookup of `loop` refuses first.
        Assert.Throws<InvalidOperationException>(() => f.Tc.AddInductive(family, rec));

        // What the admission can read is checked first, and that check ends: `loop` is
        // rejected, as it is on one thread before the inductive type is reached.
        Assert.Equal([loop], f.Tc.ScheduleCone([f.C("loop")]));
        Assert.Throws<InvalidOperationException>(() => f.Tc.AddInductive(family, rec));
        Assert.Throws<TypeCheckException>(() => f.Tc.CheckRegistered(loop));

        // A check that did not pass leaves the declaration unchecked and unread.
        Assert.Equal(1, f.Tc.UncheckedCount);
        Assert.Throws<InvalidOperationException>(() => f.Tc.AddInductive(family, rec));
        Assert.False(f.Env.Contains(f.N("I")));
    }

    [Fact]
    public void A_quotient_constant_is_not_admitted_against_a_declaration_nobody_checked()
    {
        var f = NewFixture();
        RegisterLoop(f);
        var names = new QuotNames(
            Quot: f.N("Quot"),
            Mk: f.Names.FromParts("Quot", "mk"),
            Lift: f.Names.FromParts("Quot", "lift"),
            Ind: f.Names.FromParts("Quot", "ind"),
            Eq: f.N("Eq"),
            EqRefl: f.Names.FromParts("Eq", "refl"));

        // The stated type is compared with the one type `Quot` has, which unfolds `loop`.
        Assert.Throws<InvalidOperationException>(
            () => f.Tc.AddQuot(names, QuotConstant.Type, names.Quot, [f.N("u")], f.C("loop")));
        Assert.False(f.Env.Contains(names.Quot));
    }

    [Fact]
    public void A_built_in_is_not_admitted_against_a_declaration_nobody_checked()
    {
        var f = NewFixture();
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);
        RegisterLoop(f);

        // `Nat.add : loop := Type`: the type of the value is compared with `loop`.
        Assert.Throws<InvalidOperationException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, builtins.Names.NatAdd, [], f.C("loop"), f.Type0));
        Assert.False(f.Env.Contains(builtins.Names.NatAdd));
        Assert.False(f.Tc.IsTrustedBuiltin(builtins.Names.NatAdd));
    }

    [Fact]
    public void An_admission_reads_a_registered_declaration_once_it_was_checked()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));

        void Admit(string name) => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N(name), [], f.C("T"), f.C("a"));

        // Registered, then scheduled, then one of the two checked: not yet.
        Assert.Throws<InvalidOperationException>(() => Admit("b"));
        Assert.Equal([t, a], f.Tc.ScheduleCone([f.C("T"), f.C("a")]));
        Assert.Throws<InvalidOperationException>(() => Admit("b"));
        f.Tc.CheckRegistered(t);
        Assert.Throws<InvalidOperationException>(() => Admit("b"));
        f.Tc.CheckRegistered(a);

        Admit("b");
        Assert.True(f.Env.Contains(f.N("b")));
        Assert.Equal(0, f.Tc.UncheckedCount);
    }

    [Fact]
    public void A_refused_read_leaves_nothing_behind()
    {
        // The refusal comes in the middle of a check. What that check had made is undone as
        // for any other failure, and the same admission passes afterwards.
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        int terms = f.Arena.Count;
        ExprId type = f.Arrow(f.C("T"), f.C("T"));
        ExprId value = f.Arena.Lam(f.N("x"), f.C("T"), f.Arena.BVar(0));
        int withTheTerms = f.Arena.Count;
        Assert.True(withTheTerms > terms);

        Assert.Throws<InvalidOperationException>(
            () => f.Tc.AddDeclaration(ConstantKind.Definition, f.N("id"), [], type, value));
        Assert.Equal(withTheTerms, f.Arena.Count);
        Assert.False(f.Env.Contains(f.N("id")));

        Assert.Equal([t], f.Tc.ScheduleCone([type, value]));
        f.Tc.CheckRegistered(t);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("id"), [], type, value);
        Assert.True(f.Env.Contains(f.N("id")));
    }

    // ---- what is scheduled ----------------------------------------------

    [Fact]
    public void What_a_term_can_read_is_scheduled_once_and_in_file_order()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));
        ConstantInfo d0 = f.Def("d0", f.Type0, f.C("T"));
        ConstantInfo u = f.Axiom("U", f.Type0);
        ConstantInfo d1 = f.Def("d1", f.Type0, f.C("d0"));
        ConstantInfo d2 = f.Def("d2", f.Type0, f.C("d1"));
        ConstantInfo v = f.Def("v", f.C("d2"), f.C("a"));
        Assert.Equal(7, f.Tc.UncheckedCount);

        // `d2` names `d1`, which names `d0`, which names `T`: through values, to the end.
        Assert.Equal([t, d0, d1, d2], f.Tc.ScheduleCone([f.C("d2")]));

        // What is scheduled is not scheduled again, and neither is what was checked.
        Assert.Empty(f.Tc.ScheduleCone([f.C("d2"), f.C("d1")]));
        f.Tc.CheckRegistered(t);
        Assert.Equal([a, v], f.Tc.ScheduleCone([f.C("v"), f.C("T")]));

        // The rest is what no term asked for.
        Assert.Equal([u], f.Tc.ScheduleRest());
        Assert.Empty(f.Tc.ScheduleRest());
        Assert.Empty(f.Tc.ScheduleCone([f.C("U")]));

        // Scheduling checks nothing.
        Assert.Equal(6, f.Tc.UncheckedCount);
    }

    /// <summary>
    /// The walk skips a term it has been over, because every registered constant under it was
    /// scheduled then. A withdrawal frees a name to be registered again under such a term:
    /// were the term still skipped, the declaration would be left pending, and the next check
    /// to read it would be refused as reading something unchecked.
    /// </summary>
    [Fact]
    public void A_name_registered_again_after_a_withdrawal_is_scheduled_through_a_term_walked_before()
    {
        var f = NewFixture();

        // Something is left pending throughout, or there would be nothing to walk for.
        ConstantInfo unread = f.Axiom("unread", f.Type0);

        using (f.Tc.OpenAdmission())
        {
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
            Assert.Empty(f.Tc.ScheduleCone([f.C("T")]));
        }

        Assert.Null(f.Env.Find(f.N("T")));
        ConstantInfo t = f.Axiom("T", f.Type0);
        Assert.Equal([t], f.Tc.ScheduleCone([f.C("T")]));
        f.Tc.CheckRegistered(t);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        Assert.Equal([unread], f.Tc.ScheduleRest());
    }

    [Fact]
    public void Scheduling_follows_types_binders_lets_and_the_structures_of_projections()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo inType = f.Axiom("inType", f.Type0);
        ConstantInfo inDomain = f.Axiom("inDomain", f.Type0);
        ConstantInfo inBody = f.Axiom("inBody", f.Type0);
        ConstantInfo inLetType = f.Axiom("inLetType", f.Type0);
        ConstantInfo inLetValue = f.Axiom("inLetValue", f.Type0);
        ConstantInfo inLetBody = f.Axiom("inLetBody", f.Type0);
        ConstantInfo structure = f.Axiom("S", f.Type0);
        ConstantInfo projected = f.Axiom("projected", f.Type0);
        ConstantInfo argument = f.Axiom("argument", f.Type0);
        f.Axiom("unread", f.Type0);

        // None of this is well typed. Scheduling reads names, and judges nothing.
        ConstantInfo typed = f.Def("typed", f.C("inType"), f.C("T"));
        ExprId term = f.Arena.App(
            f.Arena.Lam(f.N("x"), f.C("inDomain"),
                f.Arena.Forall(f.N("y"), f.C("inBody"),
                    f.Arena.Let(f.N("z"), f.C("inLetType"), f.C("inLetValue"), f.C("inLetBody")))),
            f.Arena.App(
                f.Arena.Proj(f.N("S"), 0, f.C("projected")),
                f.Arena.App(f.C("argument"), f.C("typed"))));

        Assert.Equal(
            [t, inType, inDomain, inBody, inLetType, inLetValue, inLetBody, structure, projected, argument, typed],
            f.Tc.ScheduleCone([term]));
    }

    [Fact]
    public void A_term_made_after_the_first_registration_is_followed_too()
    {
        // The terms of a file are all read before anything is registered, and the walk keeps
        // a record of the ones it has been over. A term newer than that record is walked all
        // the same.
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ExprId late = f.Arrow(f.C("T"), f.C("late"));
        ConstantInfo l = f.Axiom("late", f.Type0);

        Assert.Equal([t, l], f.Tc.ScheduleCone([late]));
        Assert.Empty(f.Tc.ScheduleCone([late]));
    }

    [Fact]
    public void A_fork_schedules_and_confirms_nothing()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        TypeChecker fork = f.Fork();

        Assert.Throws<InvalidOperationException>(() => fork.ScheduleCone([f.C("T")]));
        Assert.Throws<InvalidOperationException>(() => fork.ScheduleRest());
        Assert.Throws<InvalidOperationException>(() => fork.ConfirmChecked([t]));
    }

    [Fact]
    public void A_fork_reads_what_is_scheduled_with_its_declaration_and_nothing_less()
    {
        // `early` names `X` before `X` is declared, so `early` is not valid. The walk went
        // over the term `X` then, when it named nothing, and does not go over it again: `g`,
        // which is valid, is scheduled without `X`.
        var f = NewFixture();
        ConstantInfo early = f.Def("early", f.Type0, f.C("X"));
        Assert.Equal([early], f.Tc.ScheduleCone([f.C("early")]));
        ConstantInfo x = f.Axiom("X", f.Type0);
        ConstantInfo g = f.Def("g", f.Type0, f.C("X"));
        Assert.Equal([g], f.Tc.ScheduleCone([f.C("g")]));

        TypeChecker fork = f.ForkAsScheduled();

        // The round fails at `early`, which is what makes the missing `X` harmless...
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));

        // ...and `g` is not checked against a declaration nobody is checking.
        Assert.Throws<InvalidOperationException>(() => fork.CheckRegistered(g));
        Assert.Throws<InvalidOperationException>(() => fork.CheckRegistered(x));
    }

    [Fact]
    public void A_fork_may_read_a_scheduled_declaration_and_the_checker_that_admits_may_not()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));
        Assert.Equal([t, a], f.Tc.ScheduleRest());

        // On a fork `a` is checked while `T` is only scheduled: another thread has it.
        TypeChecker fork = f.ForkAsScheduled();
        fork.CheckRegistered(a);
        fork.CheckRegistered(t);
        f.Env.Thaw();
        f.Arena.Thaw();

        // The checker that admits reads neither until it is told that both passed.
        Assert.Throws<InvalidOperationException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("b"), [], f.C("T"), f.C("a")));
        f.Tc.ConfirmChecked([t, a]);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("b"), [], f.C("T"), f.C("a"));
    }

    [Fact]
    public void Checks_are_confirmed_for_scheduled_declarations_once_the_forks_are_done()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));
        Assert.Equal([t], f.Tc.ScheduleCone([f.C("T")]));

        // Not while the forks may be running.
        TypeChecker fork = f.ForkAsScheduled();
        fork.CheckRegistered(t);
        Assert.Throws<InvalidOperationException>(() => f.Tc.ConfirmChecked([t]));
        f.Env.Thaw();
        Assert.Throws<InvalidOperationException>(() => f.Tc.ConfirmChecked([t]));
        f.Arena.Thaw();

        // Not for a declaration that was never scheduled, nor for one of another checker.
        Assert.Throws<InvalidOperationException>(() => f.Tc.ConfirmChecked([a]));
        var other = NewFixture();
        ConstantInfo ofAnother = other.Axiom("T", other.Type0);
        Assert.Throws<InvalidOperationException>(() => f.Tc.ConfirmChecked([ofAnother]));
        Assert.Equal(2, f.Tc.UncheckedCount);

        f.Tc.ConfirmChecked([t]);
        Assert.Equal(1, f.Tc.UncheckedCount);

        // And not twice.
        Assert.Throws<InvalidOperationException>(() => f.Tc.ConfirmChecked([t]));
        Assert.Equal(1, f.Tc.UncheckedCount);
    }

    // ---- the checker that admits, between admissions --------------------

    [Fact]
    public void The_checker_that_admits_checks_a_declaration_as_of_its_place_and_sees_everything_after()
    {
        var f = NewFixture();
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo silent = f.Def("silent", f.C("T"), f.Arena.NatLit(3));
        ConstantInfo later = f.Def("later", f.Type0, f.C("after"));
        builtins.AddNat();
        ConstantInfo after = f.Def("after", builtins.Nat, f.Arena.NatLit(3));
        f.Tc.ScheduleRest();
        Assert.True(f.Tc.IsTrustedBuiltin(builtins.Names.Nat));

        f.Tc.CheckRegistered(t);

        // Before `Nat` there is no numeral, and a later declaration cannot be named: both
        // refused as in file order, although this checker has admitted `Nat` and holds
        // `after` in its environment.
        Assert.Throws<TypeCheckException>(() => f.Tc.CheckRegistered(silent));
        Assert.True(f.Tc.IsTrustedBuiltin(builtins.Names.Nat));
        Assert.Throws<TypeCheckException>(() => f.Tc.CheckRegistered(later));
        Assert.True(f.Tc.IsTrustedBuiltin(builtins.Names.Nat));

        // After `Nat` there is one.
        f.Tc.CheckRegistered(after);
        Assert.True(f.Tc.IsTrustedBuiltin(builtins.Names.Nat));
        Assert.Equal(2, f.Tc.UncheckedCount);

        // The checker goes on admitting, with the whole environment in view.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("four"), [], builtins.Nat, f.Arena.NatLit(4));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("same"), [], builtins.Nat, f.C("after"));
    }

    [Fact]
    public void The_checker_that_admits_checks_nothing_while_forks_are_in_use()
    {
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        f.Fork();

        Assert.Throws<InvalidOperationException>(() => f.Tc.CheckRegistered(t));
        Assert.Equal(1, f.Tc.UncheckedCount);
    }

    [Fact]
    public void Rounds_and_admissions_take_turns()
    {
        // Register, check on forks, admit an inductive type that reads what was checked,
        // register more that names the type, check on new forks.
        var f = NewFixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));
        ConstantInfo unread = f.Def("unread", f.C("T"), f.C("a"));

        NameId box = f.N("Box"), mk = f.Names.FromParts("Box", "mk");
        ExprId boxType = f.Arena.Const(box, ReadOnlySpan<LevelId>.Empty);
        ExprId mkType = f.Arrow(f.C("T"), boxType);
        var family = new InductiveDecl(box, [], f.Type0, 0, 0, [new ConstructorDecl(mk, mkType)]);

        List<ConstantInfo> first = f.Tc.ScheduleCone([f.Type0, mkType]);
        Assert.Equal([t], first);
        TypeChecker fork = f.ForkAsScheduled();
        fork.CheckRegistered(t);
        f.Env.Thaw();
        f.Arena.Thaw();

        // The round is over for its forks with the thaw, whatever is still scheduled.
        Assert.Throws<InvalidOperationException>(() => fork.CheckRegistered(t));
        f.Tc.ConfirmChecked(first);

        f.Tc.AddInductive(family, f.Names.FromParts("Box", "rec"));

        ConstantInfo boxed = f.Def("boxed", boxType,
            f.Arena.App(f.Arena.Const(mk, ReadOnlySpan<LevelId>.Empty), f.C("a")));
        List<ConstantInfo> rest = f.Tc.ScheduleRest();
        Assert.Equal([a, unread, boxed], rest);

        // The forks of the second round know the type the first round came before.
        TypeChecker second = f.ForkAsScheduled();

        // A fork of the first round is of an environment that has since changed, and it
        // has no part in the second: not while everything is frozen again, and not after.
        Assert.Throws<InvalidOperationException>(() => fork.CheckRegistered(a));

        foreach (ConstantInfo info in rest) second.CheckRegistered(info);
        f.Env.Thaw();
        f.Arena.Thaw();
        f.Tc.ConfirmChecked(rest);
        Assert.Equal(0, f.Tc.UncheckedCount);

        Assert.Throws<InvalidOperationException>(() => fork.CheckRegistered(boxed));
    }

    // ---- several threads ------------------------------------------------

    [Fact]
    public void Forks_on_several_threads_check_every_declaration_once_and_agree()
    {
        // A chain in which every definition unfolds through all the ones before it.
        var f = NewFixture();
        var registered = new List<ConstantInfo>
        {
            f.Axiom("T", f.Type0),
            f.Axiom("a", f.C("T")),
            f.Def("d0", f.Type0, f.C("T")),
        };
        for (int i = 1; i < 200; i++)
            registered.Add(f.Def($"d{i}", f.Type0, f.C($"d{i - 1}")));
        for (int i = 0; i < 200; i++)
            registered.Add(f.Def($"v{i}", f.C($"d{i}"), f.C("a")));

        Assert.Equal(registered, f.Tc.ScheduleRest());
        f.Arena.Freeze();
        f.Env.Freeze();
        int arenaCount = f.Arena.Count;
        int next = 0, checkedCount = 0;
        var faults = new List<Exception>();
        var threads = new Thread[4];
        var forks = new TypeChecker[threads.Length];
        for (int w = 0; w < threads.Length; w++)
        {
            int worker = w;
            threads[w] = new Thread(() =>
            {
                try
                {
                    TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.Fork()));
                    forks[worker] = fork;
                    while (true)
                    {
                        int i = Interlocked.Increment(ref next) - 1;
                        if (i >= registered.Count) break;
                        fork.CheckRegistered(registered[i]);
                        Interlocked.Increment(ref checkedCount);
                    }
                }
                catch (Exception ex)
                {
                    lock (faults) faults.Add(ex);
                }
            });
        }

        foreach (Thread thread in threads) thread.Start();
        foreach (Thread thread in threads) thread.Join();
        f.Env.Thaw();
        f.Arena.Thaw();

        Assert.Empty(faults);
        Assert.Equal(registered.Count, checkedCount);
        Assert.Equal(arenaCount, f.Arena.Count);

        long before = f.Tc.FuelBurned;
        long forked = 0;
        foreach (TypeChecker fork in forks)
        {
            forked += fork.FuelBurned;
            f.Tc.AddCounters(fork);
        }

        Assert.True(forked > 0);
        Assert.Equal(before + forked, f.Tc.FuelBurned);

        // Only now may the checker that registered them read them.
        Assert.Equal(registered.Count, f.Tc.UncheckedCount);
        f.Tc.ConfirmChecked(registered);
        Assert.Equal(0, f.Tc.UncheckedCount);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("last"), [], f.C("d199"), f.C("a"));
    }

    // ---- fork runs and spent-fork storage reuse -------------------------

    [Fact]
    public void Fork_run_continues_in_strictly_increasing_order_and_rolls_back_on_FinishFork()
    {
        var f = NewFixture();
        f.Tc.UseValueChecker = false;
        f.Tc.ForkRunTerms = 10_000;
        ConstantInfo t = f.Axiom("T", f.Type0);
        ConstantInfo a = f.Axiom("a", f.C("T"));
        ConstantInfo id = f.Def("id", f.Arrow(f.C("T"), f.C("T")),
            f.Arena.Lam(f.N("x"), f.C("T"), f.Arena.BVar(0)));
        ConstantInfo d1 = f.Def("d1", f.C("T"), f.Arena.App(f.C("id"), f.C("a")));
        ConstantInfo d2 = f.Def("d2", f.C("T"), f.Arena.App(f.C("id"), f.C("d1")));
        ConstantInfo d3 = f.Def("d3", f.C("T"), f.Arena.App(f.C("id"), f.C("d2")));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        ExprArena forkArena = f.Arena.Fork(f.Levels.Fork());
        int baseCount = forkArena.Count;
        TypeChecker fork = f.Tc.Fork(forkArena);

        foreach (ConstantInfo info in (ConstantInfo[])[t, a, id, d1, d2, d3])
            fork.CheckRegistered(info);

        Assert.Equal(1, fork.RunsOfDeclarations);
        Assert.Equal(5, fork.DeclarationsContinuingARun);
        Assert.True(forkArena.Count > baseCount);

        fork.FinishFork();
        Assert.Equal(baseCount, forkArena.Count);
    }

    [Fact]
    public void Fork_run_breaks_on_out_of_order_declaration_and_blocks_later_constant()
    {
        // `user` is after `Late`, so checking `user` establishes `mid == A` in both term memos and
        // kept caches. `early` is before `Late`, so `mid` must stay stuck when `early` is checked
        // afterwards on the same fork.
        var f = NewFixture();
        f.Tc.ForkRunTerms = 10_000;
        f.Axiom("A", f.Type0);
        f.Axiom("x", f.C("A"));
        f.Def("mid", f.Type0, f.C("Late"));
        ConstantInfo early = f.Def("early", f.C("mid"), f.C("x"));
        f.Def("Late", f.Type0, f.C("A"));
        ConstantInfo user = f.Def("user", f.C("mid"), f.C("x"));

        TypeChecker fork = f.Fork();
        fork.CheckRegistered(user);
        Assert.Equal(1, fork.RunsOfDeclarations);

        var ex = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        Assert.Contains("does not have its declared type", ex.Message, StringComparison.Ordinal);
        fork.FinishFork();
    }

    [Fact]
    public void Fork_run_breaks_across_builtin_validation_boundary()
    {
        var f = NewFixture();
        f.Tc.ForkRunTerms = 10_000;
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);
        ConstantInfo before = f.Axiom("T", f.Type0);
        builtins.AddNat();
        ConstantInfo after = f.Def("three", builtins.Nat, f.Arena.NatLit(3));

        TypeChecker fork = f.Fork();
        fork.CheckRegistered(before);
        fork.CheckRegistered(after);
        fork.FinishFork();

        Assert.Equal(2, fork.RunsOfDeclarations);
        Assert.Equal(0, fork.DeclarationsContinuingARun);
    }

    [Fact]
    public void Fork_run_rolls_back_and_clears_caches_on_failed_declaration()
    {
        var f = NewFixture();
        f.Tc.UseValueChecker = false;
        f.Tc.ForkRunTerms = 10_000;
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        ConstantInfo id = f.Def("id", f.Arrow(f.C("T"), f.C("T")),
            f.Arena.Lam(f.N("x"), f.C("T"), f.Arena.BVar(0)));
        ConstantInfo d1 = f.Def("d1", f.C("T"), f.Arena.App(f.C("id"), f.C("a")));
        ConstantInfo bad = f.Def("bad", f.C("T"), f.C("T"));
        ConstantInfo d2 = f.Def("d2", f.C("T"), f.Arena.App(f.C("id"), f.C("d1")));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        ExprArena forkArena = f.Arena.Fork(f.Levels.Fork());
        int baseCount = forkArena.Count;
        TypeChecker fork = f.Tc.Fork(forkArena);

        fork.CheckRegistered(id);
        fork.CheckRegistered(d1);
        Assert.True(forkArena.Count > baseCount);

        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(bad));
        Assert.Equal(baseCount, forkArena.Count);

        fork.CheckRegistered(d2);
        Assert.Equal(2, fork.RunsOfDeclarations);
        fork.FinishFork();
        Assert.Equal(baseCount, forkArena.Count);
    }

    [Fact]
    public void Fork_reuses_empty_storage_from_spent_fork_without_leaking_caches()
    {
        var f = NewFixture();
        f.Tc.ForkRunTerms = 10_000;
        f.Axiom("A", f.Type0);
        f.Axiom("x", f.C("A"));
        f.Def("mid", f.Type0, f.C("Late"));
        ConstantInfo early = f.Def("early", f.C("mid"), f.C("x"));
        f.Def("Late", f.Type0, f.C("A"));
        ConstantInfo user = f.Def("user", f.C("mid"), f.C("x"));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();

        ExprArena arena1 = f.Arena.Fork(f.Levels.Fork());
        TypeChecker fork1 = f.Tc.Fork(arena1);
        fork1.CheckRegistered(user);
        // Deliberately omit fork1.FinishFork() to verify TakeStorageOf closes and clears everything.

        f.Env.Thaw();
        f.Arena.Thaw();
        f.Arena.Freeze();
        f.Env.Freeze();

        ExprArena arena2 = f.Arena.Fork(f.Levels.Fork(), arena1);
        TypeChecker fork2 = f.Tc.Fork(arena2, spent: fork1);

        // Spent fork is permanently disabled and cannot be reused again; parent cannot be passed.
        Assert.Throws<InvalidOperationException>(() => fork1.CheckRegistered(user));
        Assert.Throws<ArgumentException>(() => f.Tc.Fork(f.Arena.Fork(f.Levels.Fork()), spent: fork1));
        Assert.Throws<ArgumentException>(() => f.Tc.Fork(f.Arena.Fork(f.Levels.Fork()), spent: f.Tc));

        // Zero cached equalities or reductions leaked from fork1: `early` is still rejected.
        Assert.Throws<TypeCheckException>(() => fork2.CheckRegistered(early));
        fork2.CheckRegistered(user);
        fork2.FinishFork();
    }

    [Fact]
    public void Fork_run_resets_early_argument_allowance_for_each_declaration()
    {
        var f = NewFixture();
        f.Tc.ForkRunTerms = 10_000;
        f.Tc.EarlyArgumentSteps = 2;
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        f.Axiom("b", f.C("T"));
        // `k x y = a`: ignores its second argument. Comparing `k a a` vs `k a b` tries arguments
        // early, fails, and spends steps; the next declaration in the same fork run must still get
        // a fresh allowance.
        f.Def("k", f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.C("T"))),
            f.Arena.Lam(f.N("x"), f.C("T"), f.Arena.Lam(f.N("y"), f.C("T"), f.C("a"))));
        f.Def("P", f.Arrow(f.C("T"), f.Type0),
            f.Arena.Lam(f.N("x"), f.C("T"), f.C("T")));
        ExprId kaa = f.Arena.App(f.Arena.App(f.C("k"), f.C("a")), f.C("a"));
        ExprId kab = f.Arena.App(f.Arena.App(f.C("k"), f.C("a")), f.C("b"));
        ExprId kba = f.Arena.App(f.Arena.App(f.C("k"), f.C("b")), f.C("a"));
        ExprId kbb = f.Arena.App(f.Arena.App(f.C("k"), f.C("b")), f.C("b"));
        f.Axiom("p1", f.Arena.App(f.C("P"), kaa));
        f.Axiom("p2", f.Arena.App(f.C("P"), kba));
        ConstantInfo d1 = f.Def("d1", f.Arena.App(f.C("P"), kab), f.C("p1"));
        ConstantInfo d2 = f.Def("d2", f.Arena.App(f.C("P"), kbb), f.C("p2"));

        TypeChecker fork = f.Fork();
        fork.CheckRegistered(d1);
        long checksAfterD1 = fork.SameHeadArgumentChecks;
        fork.CheckRegistered(d2);
        long checksAfterD2 = fork.SameHeadArgumentChecks;
        fork.FinishFork();

        Assert.Equal(1, fork.RunsOfDeclarations);
        Assert.Equal(1, fork.DeclarationsContinuingARun);
        Assert.True(checksAfterD1 >= 1);
        Assert.True(checksAfterD2 > checksAfterD1);
    }
}

public sealed class ParallelCheckTests(ValueKernelClassGuard guard) : ParallelCheckTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ParallelCheckTests_TermKernel(ValueKernelClassGuard guard) : ParallelCheckTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
