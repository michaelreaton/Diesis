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
/// earlier one, a write reaching shared state, a built-in trusted too early.
/// </summary>
public sealed class ParallelCheckTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u") };
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        public ConstantInfo Axiom(string name, ExprId type)
            => Tc.Register(ConstantKind.Axiom, N(name), [], type, null);

        public ConstantInfo Def(string name, ExprId type, ExprId value)
            => Tc.Register(ConstantKind.Definition, N(name), [], type, value);

        /// <summary>Freezes what the forks share and gives one fork of the checker.</summary>
        public TypeChecker Fork(CheckCancellation? cancellation = null)
        {
            if (!Arena.IsFrozen) Arena.Freeze();
            if (!Env.IsFrozen) Env.Freeze();
            return Tc.Fork(Arena.Fork(Levels.Clone()), cancellation);
        }
    }

    // ---- what a fork accepts and refuses --------------------------------

    [Fact]
    public void A_fork_accepts_registered_declarations_that_are_valid()
    {
        var f = new Fixture();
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
        var f = new Fixture();
        f.Axiom("T", f.Type0);
        ConstantInfo bad = f.Def("bad", f.C("T"), f.C("T"));

        Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(bad));
    }

    [Fact]
    public void A_declaration_that_names_itself_is_refused()
    {
        // The environment holds `loop` when its own check runs. In file order it does not.
        var f = new Fixture();
        f.Axiom("T", f.Type0);
        ConstantInfo loop = f.Def("loop", f.C("T"), f.C("loop"));

        var ex = Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(loop));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_declaration_that_names_a_later_one_is_refused()
    {
        var f = new Fixture();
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
        var f = new Fixture();
        ConstantInfo early = f.Axiom("early", f.C("Later"));
        f.Axiom("Later", f.Type0);

        Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(early));
    }

    [Fact]
    public void A_projection_of_a_later_structure_is_refused()
    {
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        ConstantInfo thm = f.Tc.Register(ConstantKind.Theorem, f.N("thm"), [], f.C("T"), f.C("a"));

        var ex = Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(thm));
        Assert.Contains("not a proposition", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_universe_parameter_that_is_not_declared_is_refused_in_a_fork_too()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        ConstantInfo bad = f.Tc.Register(
            ConstantKind.Axiom, f.N("bad"), [], f.Arena.Sort(f.Levels.Param(u)), null);

        Assert.Throws<TypeCheckException>(() => f.Fork().CheckRegistered(bad));
    }

    // ---- registering ----------------------------------------------------

    [Fact]
    public void Only_a_fork_checks_registered_declarations()
    {
        var f = new Fixture();
        ConstantInfo t = f.Axiom("T", f.Type0);

        Assert.Throws<InvalidOperationException>(() => f.Tc.CheckRegistered(t));
    }

    [Fact]
    public void A_name_cannot_be_registered_twice_or_after_it_was_admitted()
    {
        var f = new Fixture();
        f.Axiom("T", f.Type0);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);

        Assert.Throws<TypeCheckException>(() => f.Axiom("T", f.Type0));
        Assert.Throws<TypeCheckException>(() => f.Axiom("a", f.C("T")));
    }

    [Fact]
    public void A_built_in_cannot_be_registered_unchecked()
    {
        var f = new Fixture();
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);

        Assert.Throws<InvalidOperationException>(() => f.Tc.Register(
            ConstantKind.Definition, builtins.Names.NatAdd, [], f.Type0, f.Type0));
        Assert.Null(f.Env.Find(builtins.Names.NatAdd));
    }

    [Fact]
    public void A_fork_checks_a_constant_of_its_own_environment_only()
    {
        var f = new Fixture();
        f.Axiom("T", f.Type0);
        var other = new Fixture();
        ConstantInfo foreign = other.Axiom("T", other.Type0);

        Assert.Throws<InvalidOperationException>(() => f.Fork().CheckRegistered(foreign));
    }

    [Fact]
    public void A_checker_is_forked_only_onto_a_fork_of_its_frozen_arena()
    {
        var f = new Fixture();
        f.Axiom("T", f.Type0);

        // Not frozen.
        Assert.Throws<InvalidOperationException>(() => f.Arena.Fork(f.Levels.Clone()));
        Assert.Throws<InvalidOperationException>(() => f.Tc.Fork(f.Arena));

        f.Arena.Freeze();
        ExprArena forked = f.Arena.Fork(f.Levels.Clone());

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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
        ConstantInfo t = f.Axiom("T", f.Type0);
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
        var f = new Fixture();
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
        var f = new Fixture();
        ExprId t = f.C("T");
        ExprId tt = f.Arrow(t, t);
        int count = f.Arena.Count;
        f.Arena.Freeze();

        ExprArena one = f.Arena.Fork(f.Levels.Clone());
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
        var f = new Fixture();
        ExprId t = f.C("T");
        ExprArena.ArenaMark mark = f.Arena.Mark();
        f.Arena.RollbackTo(mark);
        ExprId kept = f.Arrow(t, t);

        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Clone());

        Assert.Equal(kept, fork.Forall(f.N("_"), t, t));
    }

    [Fact]
    public void A_fork_rolls_back_its_own_terms_and_never_the_shared_ones()
    {
        var f = new Fixture();
        ExprId t = f.C("T");
        ExprArena.ArenaMark shared = f.Arena.Mark();
        f.Arena.RollbackTo(shared);
        int count = f.Arena.Count;
        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Clone());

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
        var f = new Fixture();
        ExprId t = f.C("T");
        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Clone());

        fork.Mark();
        fork.App(t, t);
        Assert.Throws<InvalidOperationException>(() => fork.Mark());
    }

    [Fact]
    public void A_fork_is_not_frozen_or_forked_again()
    {
        var f = new Fixture();
        f.C("T");
        f.Arena.Freeze();
        ExprArena fork = f.Arena.Fork(f.Levels.Clone());

        Assert.Throws<InvalidOperationException>(fork.Freeze);
        Assert.Throws<InvalidOperationException>(() => fork.Fork(fork.Levels.Clone()));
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
    public void Substitution_work_counted_on_another_thread_is_added_by_the_one_that_reports()
    {
        var f = new Fixture();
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

    // ---- several threads ------------------------------------------------

    [Fact]
    public void Forks_on_several_threads_check_every_declaration_once_and_agree()
    {
        // A chain in which every definition unfolds through all the ones before it.
        var f = new Fixture();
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
                    TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.Clone()));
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
    }
}
