// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A judgment is kept with the latest constant it read, and not at all after it missed one. Both
/// notes are set aside while a part is judged, so an exception out of a part must not lose them
/// where the declaration goes on after it.
/// </summary>
public sealed class InterruptedJudgmentTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId D { get; }
        public ExprId A { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            D = Axiom("D", Type0);
            A = Axiom("a", D);
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string name) => Names.FromParts(name);
        public ExprId C(string name) => C(N(name));
        public ExprId C(NameId name) => Arena.Const(name, ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId from, ExprId to) => Arena.Forall(N("x"), from, to);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Axiom(string name, ExprId type) => Add(ConstantKind.Axiom, name, type, null);
        public ExprId Def(string name, ExprId type, ExprId value) => Add(ConstantKind.Definition, name, type, value);
        private ExprId Add(ConstantKind kind, string name, ExprId type, ExprId? value)
        {
            Tc.AddDeclaration(kind, N(name), [], type, value);
            return C(name);
        }

        public NameId Type(string name, ExprId sort, ExprId constructorType, uint parameters = 0)
        {
            NameId made = Names.Str(N(name), "mk");
            Tc.AddInductive(
                new InductiveDecl(N(name), [], sort, parameters, 0, [new ConstructorDecl(made, constructorType)]),
                Names.Str(N(name), "rec"));
            return made;
        }

        public int Place(string name) => Env.Find(N(name))!.Order;
    }

    // Each has an application of `take` with an argument that names `late`, and after it one whose
    // type is compared with the domain by way of the proofs `long` and `short`. The type of `long`
    // takes one judgment within another for each of its binders. The domain is closed, a definition
    // of variables, one with a part around a variable, or read from a record.
    public static TheoryData<string> Comparisons => ["closed", "variables", "nested", "record"];

    [Theory]
    [MemberData(nameof(Comparisons))]
    public void A_comparison_that_is_given_up_keeps_the_latest_constant_read_before_it(string way)
    {
        long abandoned = 0;
        for (int steps = 1; steps <= 60; steps++)
        {
            var f = new Fixture();
            ExprArena a = f.Arena;
            ExprId proposition = f.Axiom("P", f.Prop);
            ExprId proved = proposition, proof = f.Axiom("p", proposition);
            for (int i = 0; i < 12; i++)
            {
                proved = f.Pi(f.D, proved);
                proof = f.Lam(f.D, proof);
            }
            ExprId brief = f.Axiom("short", proved);
            ExprId[] first = [];
            ExprId domain, found;
            switch (way)
            {
                case "variables":
                    ExprId of = f.Def("Of", f.Pi(proved, f.Type0), f.Lam(proved, f.D));
                    (domain, found, first) = (f.App(of, a.BVar(1)), f.App(of, proof), [brief]);
                    break;
                case "nested":
                    ExprId step = f.Axiom("step", f.Pi(f.D, f.D));
                    ExprId both = f.Def("Both", f.Pi(f.D, f.Pi(proved, f.Type0)), f.Lam(f.D, f.Lam(proved, f.D)));
                    (domain, first) = (f.App(both, f.App(step, a.BVar(1)), a.BVar(2)), [brief, f.A]);
                    found = f.App(both, f.App(step, f.A), proof);
                    break;
                case "record":
                    NameId made = f.Type("Record", a.Sort(f.Levels.Literal(2)), f.Pi(f.Type0, f.C("Record")));
                    ExprId family = f.Axiom("Q", f.Pi(proved, f.Type0));
                    f.Def("one", f.C("Record"), f.App(f.C(made), f.App(family, proof)));
                    (domain, found) = (f.App(family, brief), a.Proj(f.N("Record"), 0, f.C("one")));
                    break;
                default:
                    ExprId use = f.Def("use", f.Pi(proved, f.D), f.Lam(proved, f.A));
                    ExprId at = f.Axiom("At", f.Pi(f.D, f.Type0));
                    (domain, found) = (f.App(at, f.App(use, brief)), f.App(at, f.App(use, proof)));
                    break;
            }
            ExprId x = f.Axiom("x", found);
            ExprId take = f.Pi(f.D, f.Pi(domain, f.D));
            if (first.Length > 1) take = f.Pi(f.D, take);
            f.Axiom("take", first.Length == 0 ? take : f.Pi(proved, take));
            f.Def("same", f.Pi(f.D, f.D), f.Lam(f.D, a.BVar(0)));
            if (way == "nested")
            {
                // Such a domain is compiled when it is met for the second time.
                ExprId y = f.Axiom("y", f.App(f.C("Both"), f.App(f.C("step"), f.A), brief));
                f.Def("once", f.D, f.App(f.C("take"), brief, f.A, f.A, y));
                f.Def("twice", f.D, f.App(f.C("take"), brief, f.A, f.App(f.C("same"), f.A), y));
            }
            ExprId late = f.Def("late", f.D, f.A);
            ExprId judged = f.App(f.App(f.C("take"), first), late, x);

            // A failed check ends the session, and with it what is known of the parts of `long`.
            Assert.Throws<TypeCheckException>(() => f.Def("bad", f.D, f.D));
            // Otherwise two proofs in one place are not compared at all.
            f.Tc.MaskProofArguments = false;
            f.Tc.EarlyArgumentSteps = steps;
            f.Def("wanted", f.D, f.App(f.C("same"), judged));
            abandoned += f.Tc.SameHeadArgumentsAbandoned;

            ValueStore store = f.Tc.ValueCheckerForTesting!.StoreForTesting;
            Assert.True(store.TryGetCheckedExpr(judged, out ValueStore.CheckedExprSlot kept));
            Assert.True(kept.MaxConstOrder >= f.Place("late"), $"{way}, {steps} steps: {kept.MaxConstOrder}");
        }
        // Only the comparison of two calls of one definition is counted when it is given up.
        Assert.True(abandoned > 0 || way != "closed");
    }

    public static TheoryData<string, int> Failures
    {
        get
        {
            TheoryData<string, int> all = AllFailures;
            // From Lean 4.38 on the second type is asked for without a catch.
            if (!LeanProfile.Renovated) all.Add("IsDefEqUnitLike", 1);
            return all;
        }
    }

    private static TheoryData<string, int> AllFailures => new()
    {
        { "IsDefEqProofIrrelevant", 0 }, { "IsDefEqProofIrrelevant", 1 }, { "TryEtaExpansion", 1 },
        { "TryEtaStruct", 0 }, { "IsDefEqUnitLike", 0 }, { "IsPropVal", 0 },
        { "TryCanonicalConstructor", 0 }, { "TryCanonicalConstructor", 1 }, { "IsWrittenProof", 0 },
        { "TryEtaExpandStructure", 0 },
    };

    [Theory]
    [MemberData(nameof(Failures))]
    public void A_question_that_a_failed_inference_answers_keeps_both_notes(string question, int at)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId proof = f.Axiom("p", f.Axiom("P", f.Prop));
        f.Type("Unit", f.Type0, f.C("Unit"));
        NameId box = f.Type("Box", f.Type0, f.Pi(f.D, f.C("Box")));
        ExprId any = f.Axiom("any", f.C("Unit"));
        NameId holds = f.Names.Str(f.N("Holds"), "mk");
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Holds"), [], f.Pi(f.C("Unit"), f.Prop), 0, 1,
                [new ConstructorDecl(holds, f.App(f.C("Holds"), any))]),
            f.Names.Str(f.N("Holds"), "rec"));
        f.Axiom("read", f.D);
        f.Axiom("missing", f.D);
        ValueChecker checker = f.Tc.ValueCheckerForTesting!;
        checker.SetVisibilityForTesting(f.Place("missing"));

        object Run(string method, Type[] types, params object?[] arguments)
        {
            try { return typeof(ValueChecker).GetMethod(method, Hidden, types)!.Invoke(checker, arguments)!; }
            catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
        }
        uint Value(ExprId term)
            => (uint)Run("Eval", [typeof(ExprId), typeof(uint), typeof(uint)], term, ValueStore.EmptyEnv, ValueStore.EmptySub);
        FieldInfo latest = typeof(ValueChecker).GetField("_subtreeMaxOrder", Hidden)!;
        FieldInfo missed = typeof(ValueChecker).GetField("_absentRead", Hidden)!;

        // The type of this function is not found: its body applies an element to itself.
        uint wrong = Value(f.Lam(f.D, f.App(f.A, f.A)));
        uint good = Value(proof);
        Type u = typeof(uint);
        RecursorMeta Recursor(string family, NameId constructor, uint parameters, uint fields) =>
            new(f.Names.Str(f.N(family), "rec"), f.N(family), parameters, 0, 1, 1, [constructor], [fields], [[]], true)
            {
                WrittenProof = ProofMajor.AtSomeUniverses,
            };
        uint first = at == 0 ? wrong : good, second = at == 0 ? good : wrong;
        Func<object> ask;
        switch (question)
        {
            case "IsDefEqProofIrrelevant":
                ask = () => Run(question, [u, u], first, second);
                break;
            case "TryEtaExpansion":
                uint pi = Value(f.Pi(f.Lam(f.D, f.App(f.A, f.A)), f.D));
                ask = () => Run(question, [u, u], wrong, pi);
                break;
            case "TryEtaStruct":
                uint boxed = Value(f.App(f.C(box), f.A));
                ask = () => Run(question, [u, u], wrong, boxed);
                break;
            case "IsDefEqUnitLike":
                uint one = Value(any);
                ask = () => Run(question, [u, u], at == 0 ? wrong : one, at == 0 ? one : wrong);
                break;
            case "IsPropVal":
                ask = () => Run(question, [u], wrong);
                break;
            case "TryCanonicalConstructor":
                // At 1 the type is found, and the comparison of its index fails.
                uint major = at == 0 ? wrong
                    : (uint)Run("OpenLocal", [u], Value(f.App(f.C("Holds"), f.Lam(f.D, f.App(f.A, f.A)))));
                RecursorMeta canonical = Recursor("Holds", holds, 0, 0);
                ask = () => Run(question, [typeof(RecursorMeta), u, u.MakeByRefType()], canonical, major, null);
                break;
            case "IsWrittenProof":
                RecursorMeta written = Recursor("Holds", holds, 0, 0);
                ask = () => Run(question, [typeof(RecursorMeta), u], written, wrong);
                break;
            default:
                RecursorMeta apart = Recursor("Box", box, 0, 1);
                ask = () => Run(question, [typeof(RecursorMeta), u, u.MakeByRefType()], apart, wrong, null);
                break;
        }

        latest.SetValue(checker, -1);
        missed.SetValue(checker, false);
        Assert.NotNull(Run("FindConstant", [typeof(NameId)], f.N("read")));
        Assert.Null(Run("FindConstant", [typeof(NameId)], f.N("missing")));
        Assert.True((bool)missed.GetValue(checker)!);
        object answer = ask();
        Assert.True(answer is false || answer.ToString() == "Unknown", $"{answer}");
        Assert.True((int)latest.GetValue(checker)! >= f.Place("read"));
        Assert.True((bool)missed.GetValue(checker)!);
    }
}
