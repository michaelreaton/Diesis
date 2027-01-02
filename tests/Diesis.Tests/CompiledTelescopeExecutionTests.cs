// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Exercises compiled telescope return plans (TelePlan/TeleOp DAGs, RetTagAppBVar1/2),
/// compiled domain pattern trees (TelePatNode, TeleWrapper, ConvertMatchedPatInductive),
/// direct open-lambda checking, direct dependent Forall domain conversion,
/// closed-app strict-prefix reuse, partial last-binder evaluation, multi-Forall peeling
/// in InferRemaining, and _codeTop rollback invalidation.
/// </summary>
public abstract class CompiledTelescopeExecutionTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    protected Fixture NewFixture() => new(UseValueChecker);

    protected sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }

        public ExprId Prop { get; }
        public ExprId Type { get; }
        public ExprId Type1 { get; }
        public ExprId D { get; }
        public ExprId E { get; }
        public ExprId D1 { get; }
        public ExprId D2 { get; }
        public ExprId E1 { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("motive_u");

            Prop = Arena.Sort(LevelArena.Zero);
            Type = Arena.Sort(Levels.Literal(1));
            Type1 = Arena.Sort(Levels.Literal(2));

            D = Ax("D", Type);
            E = Ax("E", Type);
            D1 = Ax("d1", D);
            D2 = Ax("d2", D);
            E1 = Ax("e1", E);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId Let(ExprId type, ExprId value, ExprId body) => Arena.Let(N("v"), type, value, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Ax(string name, ExprId type, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), lparams, type, null);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public ExprId Def(string name, ExprId type, ExprId value, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, type, value);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public ExprId AddPairInductive(string name)
        {
            NameId indName = N(name);
            NameId mkName = N(name + ".mk");
            ExprId indConst = C(name);
            ExprId indType = Pi(Type, Pi(Type, Type));
            ExprId mkType = Pi(Type, Pi(Type, Pi(V(1), Pi(V(1), App(indConst, V(3), V(2))))));
            Tc.AddInductive(
                new InductiveDecl(indName, [], indType, 2, 0, [new ConstructorDecl(mkName, mkType)]),
                N(name + ".rec"));
            return indConst;
        }

        public void Accepts(ExprId type, ExprId value, params NameId[] lparams)
            => Tc.AddDeclaration(ConstantKind.Definition, N("ok" + Names.Count), lparams, type, value);

        public void Rejects(ExprId type, ExprId value, params NameId[] lparams)
            => Assert.Throws<TypeCheckException>(() =>
                Tc.AddDeclaration(ConstantKind.Definition, N("bad" + Names.Count), lparams, type, value));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void A_checked_argument_can_be_demanded_later_under_a_different_binder(int captures)
    {
        var f = NewFixture();
        ExprId family = f.Ax("family", f.Pi(f.D, f.Type));
        ExprId make = f.Ax("make", f.Pi(f.D, f.App(family, f.V(0))));
        ExprId use = f.Ax("use", f.Pi(f.D, f.Pi(f.App(family, f.V(0)), f.D)));
        ExprId combine = f.Ax("combine", f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D))));
        ExprId join = f.Ax("join", f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId term = f.App(combine, f.V(0), captures >= 2 ? f.V(1) : f.V(0),
            captures == 3 ? f.V(2) : f.V(0));
        // join erases its first argument. Inside the lambda the same
        // expression now refers to the new local and use needs its value.
        ExprId Body(ExprId domain) => f.Lam(f.D, f.Lam(f.D, f.Lam(f.D,
            f.App(join, term, f.App(f.Lam(domain,
                f.App(use, term, f.App(make, term))), domain == f.D ? f.D1 : f.E1)))));
        ExprId type = f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D)));

        f.Accepts(type, Body(f.D));
        f.Rejects(type, Body(f.E));
    }

    [Fact]
    public void Mixed_arguments_recheck_the_register_head_universe_and_dependent_index()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        LevelId param = f.Levels.Param(u);
        LevelId one = f.Levels.Literal(1), two = f.Levels.Literal(2);
        f.Ax("family", f.Pi(f.D, f.Arena.Sort(param)), u);
        f.Ax("make", f.Pi(f.D, f.App(f.C("family", param), f.V(0))), u);
        f.Ax("use", f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.D,
            f.Pi(f.App(f.C("family", param), f.V(0)), f.D)))), u);
        ExprId other = f.Ax("other", f.Pi(f.D, f.Type));
        ExprId different = f.Ax("different", f.Pi(f.D, f.App(other, f.V(0))));
        ExprId join = f.Ax("join", f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId next = f.Ax("next", f.Pi(f.D, f.D));
        // Under T : Type, x : T, y z : D, check a mixed run of local
        // and application arguments twice in the same declaration.
        ExprId type = f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.D, f.Pi(f.D, f.D))));
        ExprId t = f.V(3), x = f.V(2), y = f.V(1), z = f.V(0);
        ExprId index = f.App(next, y);
        ExprId Call(LevelId level, ExprId arg, ExprId witness)
            => f.App(f.C("use", level), t, arg, index, witness);
        ExprId first = Call(one, x, f.App(f.C("make", one), index));
        ExprId Body(ExprId second) => f.Lam(f.Type, f.Lam(f.V(0), f.Lam(f.D, f.Lam(f.D,
            f.App(join, first, second)))));

        f.Accepts(type, Body(Call(two, x, f.App(f.C("make", two), index))));
        f.Rejects(type, Body(Call(two, x, f.App(f.C("make", one), index))));
        f.Rejects(type, Body(Call(one, x, f.App(different, index))));
        f.Rejects(type, Body(Call(one, x, f.App(f.C("make", one), f.App(next, z)))));
        f.Rejects(type, Body(Call(one, y, f.App(f.C("make", one), index))));
    }

    [Fact]
    public void Forcing_a_local_call_uses_the_saved_expression_after_its_slot_is_consumed()
    {
        var f = NewFixture();
        ExprId fn = f.Pi(f.D, f.D);
        ExprId family = f.Ax("family", f.Pi(f.D, f.Type));
        ExprId make = f.Ax("make", f.Pi(f.D, f.App(family, f.V(0))));
        ExprId use = f.Ax("use", f.Pi(f.D, f.Pi(f.App(family, f.V(0)), f.D)));
        // A local function has no constant telescope to materialize its
        // application during checking. The second argument needs its value.
        ExprId applied = f.App(f.V(1), f.V(0));
        ExprId Body(ExprId index) => f.Lam(fn, f.Lam(f.D,
            f.App(use, applied, f.App(make, index))));
        ExprId expected = f.Pi(fn, f.Pi(f.D, f.D));

        f.Accepts(expected, Body(applied));
        f.Rejects(expected, Body(f.V(0)));
        f.Rejects(expected, Body(f.App(f.V(1), f.D1)));
    }

    [Theory]
    [InlineData(5)]
    [InlineData(8)]
    [InlineData(32)]
    [InlineData(33)]
    public void Nested_calls_keep_earlier_registers_and_the_pending_suffix_separate(int arity)
    {
        var f = NewFixture();
        ExprId family = f.Ax("family", f.Pi(f.D, f.Pi(f.D, f.Type)));
        ExprId make = f.Ax("make", f.Pi(f.D, f.Pi(f.D, f.App(family, f.V(1), f.V(0)))));
        // The final domain reads the first and penultimate arguments.
        ExprId type = f.Pi(f.App(family, f.V((uint)arity - 2), f.V(0)), f.D);
        for (int i = 1; i < arity; i++) type = f.Pi(f.D, type);
        ExprId use = f.Ax("use", type);
        ExprId Body(bool swap)
        {
            ExprId term = f.V(0);
            for (int depth = 0; depth < 36; depth++)
            {
                ExprId call = f.App(use, f.V(1), term);
                for (int i = 2; i < arity - 2; i++) call = f.App(call, f.D1);
                ExprId last = swap && depth == 1
                    ? f.App(make, f.V(0), f.V(1))
                    : f.App(make, f.V(1), f.V(0));
                term = f.App(call, f.V(0), last);
            }
            return f.Lam(f.D, f.Lam(f.D, term));
        }

        ExprId expected = f.Pi(f.D, f.Pi(f.D, f.D));
        f.Accepts(expected, Body(false));
        f.Rejects(expected, Body(true));
        f.Accepts(expected, Body(false));
    }

    [Fact]
    public void An_erased_application_must_check_again_if_its_middle_capture_changes()
    {
        var f = NewFixture();
        ExprId combine = f.Ax("combine", f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D))));
        ExprId ignore = f.Ax("ignore", f.Pi(f.D, f.D));
        ExprId arg = f.App(combine, f.V(2), f.V(1), f.V(0));
        ExprId TypeAt(ExprId middle) => f.Pi(f.D, f.Pi(middle, f.Pi(f.D, f.D)));
        ExprId TermAt(ExprId middle) => f.Lam(f.D, f.Lam(middle, f.Lam(f.D, f.App(ignore, arg))));

        f.Accepts(TypeAt(f.D), TermAt(f.D));
        f.Rejects(TypeAt(f.E), TermAt(f.E));
        f.Accepts(TypeAt(f.D), TermAt(f.D));
    }

    [Fact]
    public void An_erased_application_cannot_reuse_an_undeclared_universe()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        ExprId type = f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId combine = f.Ax("combine", type, u);
        ExprId ignore = f.Ax("ignore", f.Pi(f.D, f.D));
        // Only this nested call mentions u. The surrounding type and all
        // three captures are identical in both declarations.
        ExprId arg = f.App(combine, f.V(2), f.V(1), f.V(0));
        ExprId term = f.Lam(f.D, f.Lam(f.D, f.Lam(f.D, f.App(ignore, arg))));
        f.Accepts(type, term, u);
        f.Rejects(type, term);
        f.Accepts(type, term, u);
    }

    [Fact]
    public void An_erased_application_checked_again_for_its_value_keeps_every_operand()
    {
        var f = NewFixture();
        ExprId type = f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId combine = f.Ax("combine", type);
        ExprId family = f.Ax("F", f.Pi(f.D, f.Type));
        ExprId make = f.Ax("make", f.Pi(f.D, f.App(family, f.V(0))));
        ExprId use = f.Ax("use", f.Pi(f.D, f.Pi(f.D, f.Pi(f.App(family, f.V(0)), f.D))));
        ExprId arg = f.App(combine, f.V(2), f.V(1), f.V(0));
        ExprId Term(ExprId last) => f.Lam(f.D, f.Lam(f.D, f.Lam(f.D,
            f.App(use, arg, arg, f.App(make, last)))));

        f.Accepts(type, Term(arg));
        f.Rejects(type, Term(f.App(combine, f.V(2), f.V(0), f.V(1))));
    }

    [Theory]
    [InlineData(14, true)]
    [InlineData(1, false)]
    [InlineData(13, false)]
    public void Nested_return_plan_keeps_child_slots_when_the_workspace_grows(int expectedDepth, bool valid)
    {
        var f = NewFixture();
        ExprId kind = f.Type;
        for (int i = 0; i < 8; i++) kind = f.Pi(f.Type, kind);
        ExprId layer = f.Ax("layer", kind);
        ExprId Nest(ExprId x, int depth)
        {
            ExprId term = x;
            for (int i = 0; i < depth; i++) term = f.App(layer, term, x, x, x, x, x, x, x);
            return term;
        }

        // The fourteenth frame requests 32 free slots with 104 still in use.
        // Its parent must write back the compiled first operand into the new array.
        ExprId make = f.Ax("make", f.Pi(f.Type, Nest(f.V(0), 14)));
        ExprId consumeType = f.D;
        var calls = new ExprId[4];
        for (int i = calls.Length - 1; i >= 0; i--)
        {
            ExprId arg = f.Ax("arg" + i, f.Type);
            calls[i] = f.App(make, arg);
            consumeType = f.Pi(Nest(arg, i >= 3 ? expectedDepth : 14), consumeType);
        }
        ExprId value = f.App(f.Ax("consume", consumeType), calls);
        if (valid) f.Accepts(f.D, value);
        else f.Rejects(f.D, value);
    }

    [Theory]
    [InlineData(2)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(65)]
    public void Individually_checked_open_prefixes_do_not_hide_a_wrong_later_argument(int arity)
    {
        var f = NewFixture();
        ExprId[] types = new ExprId[arity + 1];
        types[arity] = f.D;
        for (int i = arity - 1; i >= 0; i--) types[i] = f.Pi(f.D, types[i + 1]);
        ExprId head = f.Ax("many", types[0]);
        ExprId sinkType = f.D;
        for (int i = arity; i > 0; i--) sinkType = f.Pi(types[i], sinkType);
        ExprId sink = f.Ax("sink", sinkType);
        ExprId Body(int wrong)
        {
            var prefixes = new ExprId[arity];
            ExprId current = head;
            for (int i = 0; i < arity; i++)
            {
                current = f.App(current, i == wrong ? f.E1 : f.V(0));
                prefixes[i] = current;
            }
            return f.Lam(f.D, f.App(sink, prefixes));
        }
        ExprId type = f.Pi(f.D, f.D);
        f.Accepts(type, Body(-1));
        f.Rejects(type, Body(arity - 1));
        f.Rejects(type, Body(arity / 2));
        f.Rejects(type, Body(0));
    }

    [Fact]
    public void Delta_keeps_the_argument_order_across_partial_and_surplus_applications()
    {
        var f = NewFixture();
        ExprId binary = f.Pi(f.D, f.Pi(f.D, f.D));
        ExprId op = f.Ax("op", binary);
        ExprId flip = f.Def("flip", binary,
            f.Lam(f.D, f.Lam(f.D, f.App(op, f.V(0), f.V(1)))));
        ExprId partial = f.App(flip, f.D1);
        Assert.True(f.Tc.IsDefEq(partial, f.Lam(f.D, f.App(op, f.V(0), f.D1))));
        Assert.False(f.Tc.IsDefEq(partial, f.Lam(f.D, f.App(op, f.D1, f.V(0)))));

        ExprId pick = f.Def("pick", f.Pi(binary, f.Pi(f.D, binary)),
            f.Lam(binary, f.Lam(f.D, f.V(1))));
        ExprId call = f.App(pick, flip, f.D2, f.D1, f.D2);
        Assert.True(f.Tc.IsDefEq(call, f.App(op, f.D2, f.D1)));
        Assert.False(f.Tc.IsDefEq(call, f.App(op, f.D1, f.D2)));
    }

    [Fact]
    public void Delta_substitutes_levels_in_the_body_at_each_call()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        LevelId param = f.Levels.Param(u);
        ExprId sort = f.Arena.Sort(param);
        f.Ax("family", f.Pi(f.D, sort), u);
        f.Def("alias", f.Pi(f.D, sort), f.Lam(f.D, f.App(f.C("family", param), f.V(0))), u);
        foreach (int level in new[] { 1, 2, 1 })
        {
            LevelId l = f.Levels.Literal(level);
            ExprId call = f.App(f.C("alias", l), f.D1);
            ExprId actual = f.App(f.C("family", l), f.D1);
            Assert.True(f.Tc.IsDefEq(call, actual));
            Assert.False(f.Tc.IsDefEq(call, f.App(f.C("family", l), f.D2)));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(32)]
    [InlineData(33)]
    public void Delta_preserves_the_outer_variable_across_the_call_mask_boundary(int arity)
    {
        var f = NewFixture();
        ExprId type = f.D;
        ExprId body = f.V((uint)arity - 1);
        for (int k = 0; k < arity; k++)
        {
            type = f.Pi(f.D, type);
            body = f.Lam(f.D, body);
        }
        ExprId call = f.Def("first", type, body);
        for (int k = 0; k < arity; k++)
            call = f.App(call, k == 0 ? f.D1 : f.D2);
        Assert.True(f.Tc.IsDefEq(call, f.D1));
        Assert.False(f.Tc.IsDefEq(call, f.D2));
    }

    [Fact]
    public void Argument_conversion_unfolds_the_family_with_the_current_arguments()
    {
        var f = NewFixture();
        ExprId family = f.Ax("Family", f.Pi(f.D, f.Pi(f.D, f.Type)));
        ExprId swap = f.Def("Swap", f.Pi(f.D, f.Pi(f.D, f.Type)),
            f.Lam(f.D, f.Lam(f.D, f.App(family, f.V(0), f.V(1)))));
        ExprId consume = f.Ax("consume", f.Pi(f.D, f.Pi(f.D,
            f.Pi(f.App(swap, f.V(1), f.V(0)), f.D))));
        ExprId witness = f.Ax("witness", f.App(family, f.D2, f.D1));

        f.Accepts(f.D, f.App(consume, f.D1, f.D2, witness));
        f.Rejects(f.D, f.App(consume, f.D2, f.D1, witness));
        f.Rejects(f.D, f.App(consume, f.D1, f.D1, witness));
    }

    [Fact]
    public void Compiled_return_plan_evaluates_nested_dag_and_bvar_motives_and_rejects_mismatches()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("Pair");
        ExprId wrap = f.Ax("F", f.Pi(f.Type, f.Type));
        ExprId closedT = f.App(wrap, f.D);

        // Return type with shared DAG subexpression `F A` and closed subexpression `F D`:
        // mkDag (A : Type) : Pair (F A) (Pair (F A) (F D))
        ExprId fA = f.App(wrap, f.V(0));
        ExprId retDag = f.App(pair, fA, f.App(pair, fA, closedT));
        ExprId mkDag = f.Ax("mkDag", f.Pi(f.Type, retDag));

        // Invoke 3 times so lazy RetPlan compiles on 2nd use and executes compiled plan on 3rd.
        f.Accepts(f.App(pair, f.App(wrap, f.D), f.App(pair, f.App(wrap, f.D), closedT)), f.App(mkDag, f.D));
        f.Accepts(f.App(pair, f.App(wrap, f.E), f.App(pair, f.App(wrap, f.E), closedT)), f.App(mkDag, f.E));
        f.Accepts(f.App(pair, f.App(wrap, f.D), f.App(pair, f.App(wrap, f.D), closedT)), f.App(mkDag, f.D));
        f.Rejects(f.App(pair, f.App(wrap, f.D), f.App(pair, f.App(wrap, f.E), closedT)), f.App(mkDag, f.D));

        // BVar-headed unary motive (RetTagAppBVar1): elim1 (P : D -> Type) (x : D) : P x
        ExprId elim1 = f.Ax("elim1", f.Pi(f.Pi(f.D, f.Type), f.Pi(f.D, f.App(f.V(1), f.V(0)))));
        ExprId pAx = f.Ax("P1", f.Pi(f.D, f.Type));
        // Neutral motive head
        f.Accepts(f.App(pAx, f.D1), f.App(elim1, pAx, f.D1));
        f.Rejects(f.App(pAx, f.D2), f.App(elim1, pAx, f.D1));
        // Lambda motive head (both using and ignoring its binder)
        f.Accepts(f.App(pAx, f.D1), f.App(elim1, f.Lam(f.D, f.App(pAx, f.V(0))), f.D1));
        f.Accepts(f.E, f.App(elim1, f.Lam(f.D, f.E), f.D1));
        f.Rejects(f.D, f.App(elim1, f.Lam(f.D, f.E), f.D1));

        // BVar-headed binary motive (RetTagAppBVar2): elim2 (P : D -> E -> Type) (x : D) (y : E) : P x y
        ExprId elim2 = f.Ax("elim2", f.Pi(f.Pi(f.D, f.Pi(f.E, f.Type)), f.Pi(f.D, f.Pi(f.E, f.App(f.V(2), f.V(1), f.V(0))))));
        ExprId p2Ax = f.Ax("P2", f.Pi(f.D, f.Pi(f.E, f.Type)));
        f.Accepts(f.App(p2Ax, f.D1, f.E1), f.App(elim2, p2Ax, f.D1, f.E1));
        f.Accepts(f.App(p2Ax, f.D1, f.E1), f.App(elim2, f.Lam(f.D, f.Lam(f.E, f.App(p2Ax, f.V(1), f.V(0)))), f.D1, f.E1));
        f.Rejects(f.App(p2Ax, f.D2, f.E1), f.App(elim2, f.Lam(f.D, f.Lam(f.E, f.App(p2Ax, f.V(1), f.V(0)))), f.D1, f.E1));
    }

    [Fact]
    public void Compiled_domain_patterns_handle_nested_inductive_bvar_head_and_arrow_domains()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("Box");
        ExprId tag = f.Ax("T", f.Pi(f.Type, f.Type));
        ExprId aliasD = f.Def("AliasD", f.Type, f.D);

        // Nested 2+ compound child domain: useNested (A B : Type) (x : Box (T A) (T B)) : D
        ExprId useNested = f.Ax("useNested",
            f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.App(pair, f.App(tag, f.V(1)), f.App(tag, f.V(0))), f.D))));
        ExprId bDE = f.Ax("bDE", f.App(pair, f.App(tag, f.D), f.App(tag, f.E)));
        ExprId bAliasE = f.Ax("bAliasE", f.App(pair, f.App(tag, aliasD), f.App(tag, f.E)));
        ExprId bED = f.Ax("bED", f.App(pair, f.App(tag, f.E), f.App(tag, f.D)));

        // Repeated calls exercise 1st use, 2nd-use TelePat compilation, and 3rd-use MatchPat + ConvertMatchedPatInductive.
        f.Accepts(f.D, f.App(useNested, f.D, f.E, bDE));
        f.Accepts(f.D, f.App(useNested, f.D, f.E, bDE));
        f.Accepts(f.D, f.App(useNested, f.D, f.E, bAliasE));
        f.Accepts(f.D, f.App(useNested, aliasD, f.E, bDE));
        f.Rejects(f.D, f.App(useNested, f.D, f.E, bED));

        // BVar-headed domain: usePred (P : D -> Type) (x : D) (h : P x) : D
        ExprId usePred = f.Ax("usePred",
            f.Pi(f.Pi(f.D, f.Type), f.Pi(f.D, f.Pi(f.App(f.V(1), f.V(0)), f.D))));
        ExprId pred = f.Ax("Pred", f.Pi(f.D, f.Type));
        ExprId h1 = f.Ax("h1", f.App(pred, f.D1));
        ExprId h2 = f.Ax("h2", f.App(pred, f.D2));
        f.Accepts(f.D, f.App(usePred, pred, f.D1, h1));
        f.Accepts(f.D, f.App(usePred, pred, f.D1, h1));
        f.Accepts(f.D, f.App(usePred, f.Lam(f.D, f.App(pred, f.V(0))), f.D1, h1));
        f.Rejects(f.D, f.App(usePred, pred, f.D1, h2));

        // Nested shifted non-dependent Arrow domain: useArrow (A B : Type) (g : (T A -> T B) -> A) : D
        ExprId useArrow = f.Ax("useArrow",
            f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.Pi(f.Pi(f.App(tag, f.V(1)), f.App(tag, f.V(1))), f.V(2)), f.D))));
        ExprId gOk = f.Ax("gOk", f.Pi(f.Pi(f.App(tag, f.D), f.App(tag, f.E)), f.D));
        ExprId gBadCod = f.Ax("gBadCod", f.Pi(f.Pi(f.App(tag, f.D), f.App(tag, f.E)), f.E));
        ExprId gBadDom = f.Ax("gBadDom", f.Pi(f.Pi(f.App(tag, f.E), f.App(tag, f.D)), f.D));
        f.Accepts(f.D, f.App(useArrow, f.D, f.E, gOk));
        f.Accepts(f.D, f.App(useArrow, f.D, f.E, gOk));
        f.Accepts(f.D, f.App(useArrow, f.D, f.E, gOk));
        f.Rejects(f.D, f.App(useArrow, f.D, f.E, gBadCod));
        f.Rejects(f.D, f.App(useArrow, f.D, f.E, gBadDom));
    }

    [Fact]
    public void Compiled_wrapper_domains_match_and_reject_mismatches()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("WBox");
        // Unary wrapper (like outParam) and binary wrapper (like optParam)
        ExprId outW = f.Def("outW", f.Pi(f.Type, f.Type), f.Lam(f.Type, f.V(0)));
        ExprId optW = f.Def("optW", f.Pi(f.Type, f.Pi(f.V(0), f.Type)), f.Lam(f.Type, f.Lam(f.V(0), f.V(1))));

        // AppDomain wrapper (outW A) and AppGeneralDomain wrapper (optW (WBox A B) def)
        ExprId useOut = f.Ax("useOut", f.Pi(f.Type, f.Pi(f.App(outW, f.V(0)), f.D)));
        ExprId useOpt = f.Ax("useOpt",
            f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.App(pair, f.V(1), f.V(0)), f.Pi(f.App(optW, f.App(pair, f.V(2), f.V(1)), f.V(0)), f.D)))));
        ExprId bDE = f.Ax("wbDE", f.App(pair, f.D, f.E));
        ExprId bED = f.Ax("wbED", f.App(pair, f.E, f.D));

        // Repeat to exercise lazy upgrade to TeleWrapper and repeated MatchBinderWrapper hits.
        f.Accepts(f.D, f.App(useOut, f.D, f.D1));
        f.Accepts(f.D, f.App(useOut, f.D, f.D1));
        f.Accepts(f.D, f.App(useOut, f.E, f.E1));
        f.Rejects(f.D, f.App(useOut, f.D, f.E1));

        f.Accepts(f.D, f.App(useOpt, f.D, f.E, bDE, bDE));
        f.Accepts(f.D, f.App(useOpt, f.D, f.E, bDE, bDE));
        f.Accepts(f.D, f.App(useOpt, f.D, f.E, bDE, bDE));
        f.Rejects(f.D, f.App(useOpt, f.D, f.E, bDE, bED));
    }

    [Fact]
    public void Open_lambda_direct_checking_handles_arrows_dependents_and_universe_params()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("LBox");
        ExprId aliasD = f.Def("LAliasD", f.Type, f.D);
        ExprId mkBox = f.Ax("mkLBox", f.Pi(f.Type, f.Pi(f.Type, f.App(pair, f.V(1), f.V(0)))));

        // Single-arrow ArrowBVar: takeAB (A B : Type) (fn : A -> B) : D
        ExprId takeAB = f.Ax("takeAB", f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.Pi(f.V(1), f.V(1)), f.D))));
        // Single-arrow TelePatKind.Arrow returning inductive: takeBox (A B : Type) (fn : A -> LBox A B) : D
        ExprId takeBox = f.Ax("takeBox", f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.Pi(f.V(1), f.App(pair, f.V(2), f.V(1))), f.D))));
        // Multi-binder dependent ForallE domain: takeDep (P : D -> Type) (fn : (x : D) -> P x -> D) : D
        ExprId takeDep = f.Ax("takeDep", f.Pi(f.Pi(f.D, f.Type), f.Pi(f.Pi(f.D, f.Pi(f.App(f.V(1), f.V(0)), f.D)), f.D)));

        // Repeated calls exercise repeated checks of one lambda, ArrowBVar fast path, and TelePatKind.Arrow fast path (with convertible body).
        ExprId openFn = f.Lam(f.D, f.V(1)); // captures outer D variable
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeAB, f.D, f.D, openFn)));
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeAB, f.D, f.D, openFn)));
        f.Rejects(f.Pi(f.E, f.D), f.Lam(f.E, f.App(takeAB, f.D, f.D, f.Lam(f.D, f.V(1)))));
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeAB, f.D, f.D, f.Lam(f.E, f.V(1)))));

        // Compiled TelePatKind.Arrow with convertible inductive body (LBox AliasD E ≡ LBox D E)
        ExprId openBox = f.Lam(f.D, f.App(mkBox, aliasD, f.V(1)));
        f.Accepts(f.Pi(f.Type, f.D), f.Lam(f.Type, f.App(takeBox, f.D, f.V(0), openBox)));
        f.Accepts(f.Pi(f.Type, f.D), f.Lam(f.Type, f.App(takeBox, f.D, f.V(0), openBox)));
        f.Accepts(f.Pi(f.Type, f.D), f.Lam(f.Type, f.App(takeBox, f.D, f.V(0), openBox)));
        f.Rejects(f.Pi(f.Type, f.D), f.Lam(f.Type, f.App(takeBox, f.D, f.V(0), f.Lam(f.D, f.App(mkBox, f.E, f.V(1))))));

        // Multi-binder dependent ForallE domain
        ExprId pred = f.Ax("LPred", f.Pi(f.D, f.Type));
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeDep, pred, f.Lam(f.D, f.Lam(f.App(pred, f.V(0)), f.V(2))))));
        f.Rejects(f.Pi(f.E, f.D), f.Lam(f.E, f.App(takeDep, pred, f.Lam(f.D, f.Lam(f.App(pred, f.V(0)), f.V(2))))));
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeDep, pred, f.Lam(f.D, f.Lam(f.D, f.V(2))))));

        // Lambda with LetE inside body
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeAB, f.D, f.D, f.Lam(f.D, f.Let(f.D, f.V(0), f.V(0))))));
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeAB, f.D, f.D, f.Lam(f.D, f.Let(f.D, f.E1, f.V(0))))));

        // Repeated checks must respect declared universe parameters across declarations in the same session.
        NameId u = f.N("lam_u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));
        ExprId polyId = f.Ax("polyIdU", f.Pi(f.Type, f.Pi(f.V(0), f.V(1))), u);
        ExprId polyIdU = f.C("polyIdU", f.Levels.Param(u));
        ExprId takeU = f.Ax("takeU", f.Pi(f.Type1, f.Pi(f.Pi(f.D, f.V(1)), f.D)));
        ExprId lamLetWithU = f.Lam(f.D, f.Let(f.Arena.Sort(f.Levels.Succ(f.Levels.Param(u))), sortU, f.V(2)));
        f.Accepts(f.Pi(f.Type, f.D), f.Lam(f.Type, f.App(takeU, f.Type, lamLetWithU)), u);
        f.Rejects(f.Pi(f.Type, f.D), f.Lam(f.Type, f.App(takeU, f.Type, lamLetWithU)));
        ExprId lamAppWithU = f.Lam(f.D, f.App(polyIdU, f.D, f.V(1)));
        f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeAB, f.D, f.D, lamAppWithU)), u);
        f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(takeAB, f.D, f.D, lamAppWithU)));
        _ = polyId;
    }

    [Fact]
    public void Dependent_forall_domain_conversion_accepts_convertible_and_rejects_mismatched()
    {
        var f = NewFixture();
        ExprId pred = f.Ax("DPred", f.Pi(f.Type, f.Pi(f.V(0), f.Type)));
        ExprId aliasD = f.Def("DAlias", f.Type, f.D);

        // takeDepPi (A : Type) (f : (x : A) -> DPred A x) : D
        ExprId takeDepPi = f.Ax("takeDepPi",
            f.Pi(f.Type, f.Pi(f.Pi(f.V(0), f.App(pred, f.V(1), f.V(0))), f.D)));
        ExprId okDep = f.Ax("okDep", f.Pi(aliasD, f.App(pred, aliasD, f.V(0))));
        ExprId badDepDom = f.Ax("badDepDom", f.Pi(f.E, f.App(pred, f.E, f.V(0))));
        ExprId badDepCod = f.Ax("badDepCod", f.Pi(f.D, f.D));

        // Repeated calls exercise GeneralDomain -> GeneralSeenOnce -> GeneralFallbackDomain.
        f.Accepts(f.D, f.App(takeDepPi, f.D, okDep));
        f.Accepts(f.D, f.App(takeDepPi, f.D, okDep));
        f.Accepts(f.D, f.App(takeDepPi, f.D, okDep));
        f.Rejects(f.D, f.App(takeDepPi, f.D, badDepDom));
        f.Rejects(f.D, f.App(takeDepPi, f.D, badDepCod));
    }

    [Fact]
    public void Closed_app_strict_prefix_and_partial_last_binder_preserve_erased_args_and_soundness()
    {
        var f = NewFixture();
        // g (p : D) (T : Type) (x : T) : D — arg 0 is erased in g's type!
        ExprId g = f.Ax("gClosed", f.Pi(f.D, f.Pi(f.Type, f.Pi(f.V(0), f.D))));
        ExprId tag = f.Ax("tagClosed", f.Pi(f.D, f.Type));
        ExprId mkTag = f.Ax("mkTagClosed", f.Pi(f.D, f.App(tag, f.V(0))));
        ExprId use = f.Ax("useClosed", f.Pi(f.Type, f.Pi(f.V(0), f.D)));

        ExprId pref1 = f.App(g, f.D1, f.D);
        ExprId pref2 = f.App(g, f.D2, f.D);

        // First check closed prefix in non-demanded closed context, then extend into demanded closed context.
        f.Accepts(f.Pi(f.D, f.D), pref1);
        f.Accepts(f.D, f.App(pref1, f.D1));
        f.Accepts(f.D, f.App(use, f.App(tag, f.App(pref1, f.D1)), f.App(mkTag, f.App(pref1, f.D1))));
        f.Rejects(f.D, f.App(use, f.App(tag, f.App(pref1, f.D1)), f.App(mkTag, f.App(pref2, f.D1))));
        f.Rejects(f.D, f.App(pref1, f.E1));

        // Partial last-binder evaluation: both non-dependent and dependent final binder.
        ExprId pair = f.AddPairInductive("PBox");
        ExprId nonDepLast = f.Ax("nonDepLast", f.Pi(f.Type, f.Pi(f.D, f.App(pair, f.V(1), f.D))));
        ExprId depLast = f.Ax("depLast", f.Pi(f.Type, f.Pi(f.Type, f.App(pair, f.V(1), f.V(0)))));
        f.Accepts(f.Pi(f.D, f.App(pair, f.E, f.D)), f.App(nonDepLast, f.E));
        f.Rejects(f.Pi(f.D, f.App(pair, f.D, f.D)), f.App(nonDepLast, f.E));
        f.Accepts(f.Pi(f.Type, f.App(pair, f.E, f.V(0))), f.App(depLast, f.E));
        f.Rejects(f.Pi(f.Type, f.App(pair, f.D, f.V(0))), f.App(depLast, f.E));
    }

    [Fact]
    public void InferRemaining_multi_forall_peeling_checks_every_argument_and_bvar_values()
    {
        var f = NewFixture();
        ExprId rel = f.Ax("Rel3", f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.V(1), f.Type))));
        // Dependent 3-arg function type in a local variable -> enters InferRemaining with ValKind.Forall!
        ExprId hTy = f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.V(1), f.App(rel, f.V(2), f.V(1), f.V(0)))));

        // Apply local h to 3 BVar arguments and check dependent return type
        f.Accepts(
            f.Pi(hTy, f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.V(1), f.App(rel, f.V(2), f.V(1), f.V(0)))))),
            f.Lam(hTy, f.Lam(f.Type, f.Lam(f.V(0), f.Lam(f.V(1), f.App(f.V(3), f.V(2), f.V(1), f.V(0)))))));

        // Swapped return type args must be rejected
        f.Rejects(
            f.Pi(hTy, f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.V(1), f.App(rel, f.V(2), f.V(0), f.V(1)))))),
            f.Lam(hTy, f.Lam(f.Type, f.Lam(f.V(0), f.Lam(f.V(1), f.App(f.V(3), f.V(2), f.V(1), f.V(0)))))));

        // Wrong 2nd argument type must be rejected
        f.Rejects(
            f.Pi(hTy, f.App(rel, f.D, f.D1, f.D1)),
            f.Lam(hTy, f.App(f.V(0), f.D, f.E1, f.D1)));

        // Wrong 3rd argument type must be rejected
        f.Rejects(
            f.Pi(hTy, f.App(rel, f.D, f.D1, f.D1)),
            f.Lam(hTy, f.App(f.V(0), f.D, f.D1, f.E1)));
    }
}

public sealed class CompiledTelescopeExecutionTests(ValueKernelClassGuard guard) : CompiledTelescopeExecutionTestsBase(guard)
{
    protected override bool UseValueChecker => true;

    [Fact]
    public void Wrapper_domain_invalidates_after_withdrawal_and_redefinition()
    {
        var f = NewFixture();
        ExprId w = f.Def("tempWrap", f.Pi(f.Type, f.Type), f.Lam(f.Type, f.V(0)));
        ExprId useW = f.Ax("useTempWrap", f.Pi(f.Type, f.Pi(f.App(w, f.V(0)), f.D)));

        // Warm up wrapper compilation and hit TeleWrapper.
        f.Accepts(f.D, f.App(useW, f.D, f.D1));
        f.Accepts(f.D, f.App(useW, f.D, f.D1));
        f.Accepts(f.D, f.App(useW, f.D, f.D1));

        // Withdraw tempWrap and redefine it as an opaque axiom (no longer a wrapper!).
        f.Env.Withdraw(f.N("tempWrap"));
        f.Ax("tempWrap", f.Pi(f.Type, f.Type));

        // Must now reject `d1 : D` against `tempWrap D` because `tempWrap` no longer unfolds to `D`!
        f.Rejects(f.D, f.App(useW, f.D, f.D1));
    }

    [Fact]
    public void Compiled_telescopes_invalidate_when_arena_rollback_reuses_ids()
    {
        var f = NewFixture();
        ExprArena.ArenaMark mark = f.Arena.Mark();

        // Admit a constant whose type is created AFTER the mark, compile its telescope, and check a call.
        ExprId tyD = f.Pi(f.D, f.D);
        ExprId fn1 = f.Ax("rolledFn", tyD);
        f.Accepts(f.D, f.App(fn1, f.D1));
        f.Accepts(f.D, f.App(fn1, f.D1));

        // Withdraw the constant and roll back the arena to reuse the exact same ExprId for a different type!
        f.Env.Withdraw(f.N("rolledFn"));
        f.Arena.RollbackTo(mark);

        ExprId tyE = f.Pi(f.E, f.E);
        ExprId fn2 = f.Ax("rolledFn2", tyE);
        // Must use the NEW type `E -> E` (accept E1, reject D1), never the stale rolled-back `D -> D` telescope!
        f.Accepts(f.E, f.App(fn2, f.E1));
        f.Rejects(f.E, f.App(fn2, f.D1));
    }
}

/// <summary>
/// Code compiled from syntax outlives a rollback only below the rollback's mark, and a
/// compiled plan is found again by its root without a second compilation.
/// </summary>
public sealed class RetainedCodeTests(ValueKernelClassGuard guard) : CompiledTelescopeExecutionTestsBase(guard)
{
    protected override bool UseValueChecker => true;

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_checked_open_application_must_survive_both_visibility_and_id_validation(bool rollback)
    {
        var f = NewFixture();
        var checker = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        ExprId type = f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId outer1 = f.Ax("outer1", f.Pi(f.D, f.D));
        ExprId outer2 = f.Ax("outer2", f.Pi(f.D, f.D));
        ExprId good = f.Ax("good", type);
        ExprId bad = f.Ax("bad", f.Pi(f.D, f.Pi(f.E, f.Pi(f.D, f.D))));
        ExprId x = f.V(2), y = f.V(1), z = f.V(0);
        void Check(int order, int visibleBelow, ExprId outer, ExprId arg)
            => checker.CheckDeclaration(ConstantKind.Definition, f.N("test"), [], type,
                f.Lam(f.D, f.Lam(f.D, f.Lam(f.D, f.App(outer, arg)))),
                order, visibleBelow, builtinsMask: 0, checkState: null, readableState: 0,
                cancellation: null, resourceBudget: null, nat: null, str: null,
                natName: NameId.Anonymous, stringName: NameId.Anonymous);

        ExprArena.ArenaMark mark = f.Arena.Mark();
        ExprId call = f.App(good, x, y, z);
        Check(100, int.MaxValue, outer1, call);
        if (rollback)
        {
            f.Arena.RollbackTo(mark);
            ExprId replacement = f.App(bad, x, y, z);
            Assert.Equal(call, replacement);
            // Begin the new session, then simulate a collision in the admission
            // bitset. A set bit cannot make the old judgment valid again.
            Check(101, int.MaxValue, outer1, z);
            checker.StoreForTesting.MarkCheckedOpen(replacement);
            Assert.Throws<TypeCheckException>(() => Check(102, int.MaxValue, outer2, replacement));
        }
        else
        {
            int hidden = f.Env.Find(f.N("good"))!.Order;
            Assert.Throws<TypeCheckException>(() => Check(101, hidden, outer2, call));
#if DIESIS_PLACES
            Assert.Equal(1, checker.DeclarationsContinuingARun);
#endif
        }
    }

    [Fact]
    public void Rollback_of_younger_syntax_keeps_older_telescopes_and_retires_the_rest()
    {
        var f = NewFixture();
        ExprId kept = f.Ax("keptFn", f.Pi(f.D, f.E));
        f.Accepts(f.E, f.App(kept, f.D1));
        f.Accepts(f.E, f.App(kept, f.D1));
        ExprArena.ArenaMark mark = f.Arena.Mark();

        ExprId young = f.Pi(f.E, f.D);
        ExprId rolled = f.Ax("rolledFn", young);
        f.Accepts(f.D, f.App(rolled, f.E1));
        f.Accepts(f.D, f.App(rolled, f.E1));
        ValueChecker vc = f.Tc.ValueCheckerForTesting!;
        int before = vc.CompiledTelescopeCountForTesting;
        Assert.True(before >= 2);

        f.Env.Withdraw(f.N("rolledFn"));
        f.Arena.RollbackTo(mark);
        ExprId reused = f.Pi(f.E, f.E);
        Assert.Equal(young, reused);
        ExprId fn2 = f.Ax("rolledFn2", reused);

        // The id of `E -> D` now names `E -> E`. Its telescope must be compiled again.
        f.Accepts(f.E, f.App(fn2, f.E1));
        f.Rejects(f.D, f.App(fn2, f.E1));
        f.Rejects(f.E, f.App(fn2, f.D1));

        // The older telescope answers as before, and nothing below the mark was recompiled:
        // the table grew by the one telescope of the reused id.
        f.Accepts(f.E, f.App(kept, f.D1));
        f.Rejects(f.E, f.App(kept, f.E1));
        f.Rejects(f.D, f.App(kept, f.D1));
        Assert.Equal(before + 1, vc.CompiledTelescopeCountForTesting);
    }

    [Fact]
    public void Rollback_to_an_older_mark_forgets_the_plans_of_discarded_roots()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("Pair");
        ExprId wrap = f.Ax("F", f.Pi(f.Type, f.Type));
        ExprId closedD = f.App(wrap, f.D);
        ExprId closedE = f.App(wrap, f.E);
        ExprId open = f.App(wrap, f.V(0));
        ExprId half = f.App(pair, open);
        // Every argument outlives the rollback below.
        ExprId[] args = [f.D, f.E, closedD, closedE, f.App(wrap, closedD), f.App(wrap, closedE)];
        ExprArena.ArenaMark outer = f.Arena.Mark();

        // mk (A : Type) : Pair (F A) (Pair (F A) (F D)), made above the outer mark.
        ExprId ret1 = f.App(half, f.App(half, closedD));
        ExprId ty1 = f.Pi(f.Type, ret1);
        ExprId mk1 = f.Ax("mkTemp", ty1);

        // A second mark seals that syntax: it is permanent until a rollback to the outer one.
        f.Arena.Mark();
        ExprId Expected(ExprId a, ExprId closed) => f.App(pair, f.App(wrap, a), f.App(pair, f.App(wrap, a), closed));
        ExprId wantD = Expected(f.D, closedD);
        ExprId wantE = Expected(f.E, closedD);
        ExprId otherD = Expected(f.D, closedE);
        // A return plan compiles after a few evaluations; use distinct arguments.
        foreach (ExprId a in args) f.Accepts(Expected(a, closedD), f.App(mk1, a));
        f.Accepts(wantD, f.App(mk1, f.D));
        f.Accepts(wantE, f.App(mk1, f.E));
        f.Rejects(otherD, f.App(mk1, f.D));
        ValueChecker vc = f.Tc.ValueCheckerForTesting!;
        Assert.True(vc.CompiledPlanCountForTesting >= 1);

        f.Env.Withdraw(f.N("mkTemp"));
        f.Arena.RollbackTo(outer);

        // The same ids now spell Pair (F A) (Pair (F A) (F E)).
        ExprId ret2 = f.App(half, f.App(half, closedE));
        ExprId ty2 = f.Pi(f.Type, ret2);
        Assert.Equal(ret1, ret2);
        Assert.Equal(ty1, ty2);
        ExprId mk2 = f.Ax("mkTemp2", ty2);
        f.Arena.Mark();
        ExprId newD = Expected(f.D, closedE);
        ExprId newE = Expected(f.E, closedE);
        ExprId staleD = Expected(f.D, closedD);
        foreach (ExprId a in args) f.Accepts(Expected(a, closedE), f.App(mk2, a));
        f.Accepts(newD, f.App(mk2, f.D));
        f.Accepts(newE, f.App(mk2, f.E));
        f.Rejects(staleD, f.App(mk2, f.D));
        f.Rejects(Expected(f.E, closedD), f.App(mk2, f.E));
    }

    [Fact]
    public void A_plan_is_compiled_once_for_a_root_shared_by_two_telescopes()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("Pair");
        ExprId wrap = f.Ax("F", f.Pi(f.Type, f.Type));
        ExprId closedD = f.App(wrap, f.D);
        ExprId open = f.App(wrap, f.V(0));
        ExprId ret = f.App(pair, open, f.App(pair, open, closedD));
        ExprId Want(ExprId a) => f.App(pair, f.App(wrap, a), f.App(pair, f.App(wrap, a), closedD));
        ExprId wrong = f.App(pair, f.App(wrap, f.E), f.App(pair, closedD, closedD));

        // Two constants whose types differ only in how the binder is written share the return type.
        ExprId tyA = f.Arena.Forall(f.N("a"), f.Type, ret);
        ExprId tyB = f.Arena.Forall(f.N("b"), f.Type, ret, BinderInfo.Implicit);
        Assert.NotEqual(tyA, tyB);
        ExprId mkA = f.Ax("mkA", tyA);
        ExprId mkB = f.Ax("mkB", tyB);

        // Distinct arguments: a repeated closed call is answered from its checked type.
        // A return plan compiles after a few evaluations; use distinct arguments.
        ExprId closedE = f.App(wrap, f.E);
        ExprId[] args = [f.D, f.E, closedD, closedE, f.App(wrap, closedD), f.App(wrap, closedE)];
        foreach (ExprId a in args) f.Accepts(Want(a), f.App(mkA, a));
        ValueChecker vc = f.Tc.ValueCheckerForTesting!;
        int plans = vc.CompiledPlanCountForTesting;
        Assert.True(plans >= 1);

        foreach (ExprId a in args) f.Accepts(Want(a), f.App(mkB, a));
        f.Rejects(wrong, f.App(mkB, f.E));
        f.Rejects(wrong, f.App(mkA, f.E));
        Assert.Equal(plans, vc.CompiledPlanCountForTesting);
    }

    [Fact]
    public void A_return_plan_compiles_on_the_first_call_and_still_rejects_mismatches()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("Pair");
        ExprId wrap = f.Ax("F", f.Pi(f.Type, f.Type));
        ExprId closedD = f.App(wrap, f.D);
        // mk (A : Type) : Pair (F A) (Pair (F A) (F D))
        ExprId fA = f.App(wrap, f.V(0));
        ExprId mk = f.Ax("mkTwice", f.Pi(f.Type, f.App(pair, fA, f.App(pair, fA, closedD))));
        ExprId Want(ExprId a) => f.App(pair, f.App(wrap, a), f.App(pair, f.App(wrap, a), closedD));
        ValueChecker vc = f.Tc.ValueCheckerForTesting!;

        int before = vc.CompiledPlanCountForTesting;
        // The first call compiles the return type and runs the plan.
        f.Accepts(Want(f.D), f.App(mk, f.D));
        int afterFirst = vc.CompiledPlanCountForTesting;
        Assert.True(afterFirst > before);
        f.Accepts(Want(f.E), f.App(mk, f.E));
        Assert.Equal(afterFirst, vc.CompiledPlanCountForTesting);

        f.Rejects(Want(f.E), f.App(mk, f.D));
        f.Rejects(f.App(pair, f.App(wrap, f.D), f.App(pair, f.App(wrap, f.E), closedD)), f.App(mk, f.D));
        f.Accepts(Want(closedD), f.App(mk, closedD));
        Assert.Equal(afterFirst, vc.CompiledPlanCountForTesting);
    }

    [Fact]
    public void An_unfolded_body_compiles_its_plan_on_first_use_and_still_rejects_mismatches()
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("Pair");
        ExprId mkPair = f.C("Pair.mk");
        // twice (A : Type) : Type := Pair A A
        ExprId twice = f.Def("twice", f.Pi(f.Type, f.Type), f.Lam(f.Type, f.App(pair, f.V(0), f.V(0))));
        ValueChecker vc = f.Tc.ValueCheckerForTesting!;
        int before = vc.CompiledPlanCountForTesting;

        // One unfolding of the body is enough to compile and run its plan.
        f.Accepts(f.App(twice, f.D), f.App(mkPair, f.D, f.D, f.D1, f.D2));
        int after = vc.CompiledPlanCountForTesting;
        Assert.True(after > before);

        f.Rejects(f.App(twice, f.D), f.App(mkPair, f.D, f.E, f.D1, f.E1));
        f.Rejects(f.App(twice, f.E), f.App(mkPair, f.D, f.D, f.D1, f.D2));
        f.Accepts(f.App(twice, f.E), f.App(mkPair, f.E, f.E, f.E1, f.E1));
        f.Accepts(f.App(twice, f.D), f.App(mkPair, f.D, f.D, f.D2, f.D1));
        Assert.Equal(after, vc.CompiledPlanCountForTesting);
    }

    [Theory]
    [InlineData(3)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(40)]
    public void Bound_operands_compile_in_place_up_to_the_nesting_limit(int depth)
    {
        var f = NewFixture();
        ExprId pair = f.AddPairInductive("Pair");
        ExprId wrap = f.Ax("F", f.Pi(f.Type, f.Type));

        // deep (A B : Type) : F (F ... (Pair A B)), with both variables below `depth` applications.
        ExprId Nest(ExprId inner)
        {
            for (int i = 0; i < depth; i++) inner = f.App(wrap, inner);
            return inner;
        }
        ExprId deep = f.Ax("deep", f.Pi(f.Type, f.Pi(f.Type, Nest(f.App(pair, f.V(1), f.V(0))))));
        ExprId de = Nest(f.App(pair, f.D, f.E));
        ExprId ed = Nest(f.App(pair, f.E, f.D));
        ExprId dd = Nest(f.App(pair, f.D, f.D));
        f.Accepts(de, f.App(deep, f.D, f.E));
        f.Accepts(ed, f.App(deep, f.E, f.D));
        f.Accepts(dd, f.App(deep, f.D, f.D));
        f.Accepts(Nest(f.App(pair, f.E, f.E)), f.App(deep, f.E, f.E));
        f.Rejects(ed, f.App(deep, f.D, f.D));
        f.Rejects(de, f.App(deep, f.E, f.D));
    }
}

public sealed class CompiledTelescopeExecutionTests_TermKernel(ValueKernelClassGuard guard) : CompiledTelescopeExecutionTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
