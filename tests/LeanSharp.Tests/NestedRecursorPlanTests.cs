using System;
using System.Collections.Generic;
using LeanSharp;
using LeanSharp.Load;
using Xunit;

namespace LeanSharp.Tests;

public sealed class NestedRecursorPlanTests
{
    [Fact]
    public void Builds_the_Lean_Syntax_virtual_graph_independent_of_recursor_export_order()
    {
        var f = new Fixture();

        NestedRecursorPlanning result = f.Build();

        Assert.True(result.IsValid, result.Detail);
        NestedRecursorPlan plan = Assert.IsType<NestedRecursorPlan>(result.Plan);
        Assert.Equal(3, plan.Members.Length);
        Assert.Equal(f.PrimaryRecursor, plan.Members[0].Recursor);
        Assert.Equal(f.ArrayRecursor, plan.Members[1].Recursor);
        Assert.Equal(f.ListRecursor, plan.Members[2].Recursor);
        Assert.Equal([4, 1, 2], Array.ConvertAll(plan.Members, member => member.Cases.Length));

        AssertEdges(plan.GlobalCases[1], (2, 1));
        AssertEdges(plan.GlobalCases[4], (0, 2));
        AssertEdges(plan.GlobalCases[6], (0, 0), (1, 2));
        Assert.Empty(plan.GlobalCases[0].RecursiveEdges);
        Assert.Empty(plan.GlobalCases[2].RecursiveEdges);
        Assert.Empty(plan.GlobalCases[3].RecursiveEdges);
        Assert.Empty(plan.GlobalCases[5].RecursiveEdges);
    }

    [Fact]
    public void Rejects_missing_rule_coverage()
    {
        var f = new Fixture();
        ExportedInductive family = f.WithRecursors(
            f.ListRec([f.Rule(f.ListNil, 0)]), f.PrimaryRec(), f.ArrayRec());

        NestedRecursorPlanning result = f.Build(family);

        Assert.False(result.IsValid);
        Assert.Equal(NestedRecursorPlanFailure.RuleCoverage, result.Failure);
    }

    [Fact]
    public void Rejects_duplicate_constructor_rules()
    {
        var f = new Fixture();
        ExportedInductive family = f.WithRecursors(
            f.ListRec([f.Rule(f.ListNil, 0), f.Rule(f.ListCons, 2), f.Rule(f.ListNil, 0)]),
            f.PrimaryRec(), f.ArrayRec());

        NestedRecursorPlanning result = f.Build(family);

        Assert.False(result.IsValid);
        Assert.Equal(NestedRecursorPlanFailure.RuleCoverage, result.Failure);
    }

    [Fact]
    public void Rejects_a_rule_field_count_that_disagrees_with_constructor_metadata()
    {
        var f = new Fixture();
        ExportedInductive family = f.WithRecursors(
            f.ListRec([f.Rule(f.ListNil, 0), f.Rule(f.ListCons, 1)]),
            f.PrimaryRec(), f.ArrayRec());

        NestedRecursorPlanning result = f.Build(family);

        Assert.False(result.IsValid);
        Assert.Equal(NestedRecursorPlanFailure.RuleCoverage, result.Failure);
    }

    [Fact]
    public void Rejects_a_minor_concluding_in_the_wrong_motive()
    {
        var f = new Fixture();
        MinorShapeSpec[] minors = (MinorShapeSpec[])f.Layout.Minors.Clone();
        minors[0] = f.Minor(0, ownerMotive: 1, f.Missing, 0);

        NestedRecursorPlanning result = f.Build(layout: f.WithMinors(minors));

        Assert.False(result.IsValid);
        Assert.Equal(NestedRecursorPlanFailure.MinorConclusion, result.Failure);
    }

    [Fact]
    public void Rejects_indexed_motives_in_the_first_compilation_lane()
    {
        var f = new Fixture();
        MotiveShapeSpec[] motives = (MotiveShapeSpec[])f.Layout.Motives.Clone();
        motives[1] = new MotiveShapeSpec(1, true, 1, motives[1].MajorType);
        var layout = new MotiveShapeExtraction(
            MotiveShapeFailure.None, string.Empty, motives,
            f.Layout.NestedTypeFormers, f.Layout.Minors);

        NestedRecursorPlanning result = f.Build(layout: layout);

        Assert.False(result.IsValid);
        Assert.Equal(NestedRecursorPlanFailure.IndexedMotive, result.Failure);
    }

    [Fact]
    public void Rejects_an_indirect_induction_hypothesis()
    {
        var f = new Fixture();
        MinorShapeSpec[] minors = (MinorShapeSpec[])f.Layout.Minors.Clone();
        minors[4] = f.Minor(4, 1, f.ArrayMk, 1, indirect: true, (0, 2));

        NestedRecursorPlanning result = f.Build(layout: f.WithMinors(minors));

        Assert.False(result.IsValid);
        Assert.Equal(NestedRecursorPlanFailure.InductionHypothesis, result.Failure);
    }

    private static void AssertEdges(NestedCasePlan plan, params (int Field, int Target)[] expected)
    {
        Assert.Equal(expected.Length, plan.RecursiveEdges.Length);
        for (int i = 0; i < expected.Length; i++)
        {
            Assert.Equal(expected[i].Field, plan.RecursiveEdges[i].FieldIndex);
            Assert.Equal(expected[i].Target, plan.RecursiveEdges[i].TargetMotiveOrdinal);
        }
    }

    private sealed class Fixture
    {
        private readonly LevelArena _levels = new();
        private readonly NameId _x;
        private readonly ExprId _type;
        private readonly ExprId _syntaxType;
        private readonly ExprId _arraySyntax;
        private readonly ExprId _listSyntax;
        private readonly ExportedInductive _family;
        private readonly Dictionary<int, NestedContainerCertificate> _certificates;

        public Fixture()
        {
            Arena = new ExprArena(_levels);
            _x = Name("x");
            _type = Arena.Sort(_levels.Literal(1));
            Syntax = Name("Lean", "Syntax");
            Array = Name("Array");
            List = Name("List");
            Missing = Names.Str(Syntax, "missing");
            Node = Names.Str(Syntax, "node");
            Atom = Names.Str(Syntax, "atom");
            Ident = Names.Str(Syntax, "ident");
            ArrayMk = Names.Str(Array, "mk");
            ListNil = Names.Str(List, "nil");
            ListCons = Names.Str(List, "cons");
            PrimaryRecursor = Names.Str(Syntax, "rec");
            ArrayRecursor = Names.Str(Syntax, "rec_1");
            ListRecursor = Names.Str(Syntax, "rec_2");

            _syntaxType = Const(Syntax);
            _arraySyntax = Arena.App(Const(Array), _syntaxType);
            _listSyntax = Arena.App(Const(List), _syntaxType);

            MotiveShapeSpec[] motives =
            [
                new(0, false, 0, _syntaxType),
                new(1, true, 0, _arraySyntax),
                new(2, true, 0, _listSyntax),
            ];
            MinorShapeSpec[] minors =
            [
                Minor(0, 0, Missing, 0),
                Minor(1, 0, Node, 3, false, (2, 1)),
                Minor(2, 0, Atom, 2),
                Minor(3, 0, Ident, 4),
                Minor(4, 1, ArrayMk, 1, false, (0, 2)),
                Minor(5, 2, ListNil, 0),
                Minor(6, 2, ListCons, 2, false, (0, 0), (1, 2)),
            ];
            Layout = new MotiveShapeExtraction(
                MotiveShapeFailure.None, string.Empty, motives,
                [new(1, 0, _arraySyntax), new(2, 0, _listSyntax)], minors);

            NameId[] syntaxCtors = [Missing, Node, Atom, Ident];
            var type = new InductiveType(
                Syntax, [], _type, 0, 0, [Syntax], syntaxCtors, 2, true, false, false);
            ConstructorInfo[] ctors =
            [
                Ctor(Missing, 0, 0),
                Ctor(Node, 1, 3),
                Ctor(Atom, 2, 2),
                Ctor(Ident, 3, 4),
            ];
            _family = new ExportedInductive(
                [type], ctors, [ListRec(), PrimaryRec(), ArrayRec()]);
            _certificates = new Dictionary<int, NestedContainerCertificate>
            {
                [1] = new(NestedContainerKind.Array, Array, Name("Array", "rec"), _syntaxType),
                [2] = new(NestedContainerKind.List, List, Name("List", "rec"), _syntaxType),
            };
        }

        public NameTable Names { get; } = new();
        public ExprArena Arena { get; }
        public MotiveShapeExtraction Layout { get; }
        public NameId Syntax { get; }
        public NameId Array { get; }
        public NameId List { get; }
        public NameId Missing { get; }
        public NameId Node { get; }
        public NameId Atom { get; }
        public NameId Ident { get; }
        public NameId ArrayMk { get; }
        public NameId ListNil { get; }
        public NameId ListCons { get; }
        public NameId PrimaryRecursor { get; }
        public NameId ArrayRecursor { get; }
        public NameId ListRecursor { get; }

        public NestedRecursorPlanning Build(
            ExportedInductive? family = null,
            MotiveShapeExtraction? layout = null)
            => NestedRecursorPlanner.Build(
                family ?? _family, layout ?? Layout, _certificates, Arena, Names);

        public MotiveShapeExtraction WithMinors(MinorShapeSpec[] minors)
            => new(MotiveShapeFailure.None, string.Empty, Layout.Motives,
                Layout.NestedTypeFormers, minors);

        public ExportedInductive WithRecursors(params RecursorInfo[] recursors)
            => new(_family.Types, _family.Ctors, recursors);

        public RecursorInfo PrimaryRec()
            => Rec(PrimaryRecursor,
            [
                Rule(Missing, 0),
                Rule(Node, 3),
                Rule(Atom, 2),
                Rule(Ident, 4),
            ]);

        public RecursorInfo ArrayRec()
            => Rec(ArrayRecursor, [Rule(ArrayMk, 1)]);

        public RecursorInfo ListRec(RecursorRule[]? rules = null)
            => Rec(ListRecursor, rules ?? [Rule(ListNil, 0), Rule(ListCons, 2)]);

        public RecursorRule Rule(NameId ctor, uint fields) => new(ctor, fields, _type);

        public MinorShapeSpec Minor(
            int ordinal,
            int ownerMotive,
            NameId ctor,
            uint fields,
            bool indirect = false,
            params (int Field, int Target)[] edges)
        {
            int binderCount = checked((int)fields + edges.Length);
            ExprId ctorApplication = Const(ctor);
            if (ctor == ArrayMk || ctor == ListNil || ctor == ListCons)
                ctorApplication = Arena.App(ctorApplication, _syntaxType);
            for (int field = 0; field < fields; field++)
                ctorApplication = Arena.App(
                    ctorApplication, Arena.BVar((uint)(binderCount - 1 - field)));

            ExprId conclusion = Arena.App(
                Arena.BVar((uint)(binderCount + ordinal + (2 - ownerMotive))),
                ctorApplication);

            var domains = new ExprId[binderCount];
            for (int field = 0; field < fields; field++) domains[field] = _type;
            for (int edge = 0; edge < edges.Length; edge++)
            {
                int binder = (int)fields + edge;
                int motiveIndex = binder + ordinal + (2 - edges[edge].Target);
                int fieldIndex = binder - 1 - edges[edge].Field;
                ExprId ih = Arena.App(
                    Arena.BVar((uint)motiveIndex), Arena.BVar((uint)fieldIndex));
                domains[binder] = indirect && edge == 0
                    ? Arena.Forall(_x, _type, ih)
                    : ih;
            }

            ExprId minor = conclusion;
            for (int binder = domains.Length - 1; binder >= 0; binder--)
                minor = Arena.Forall(_x, domains[binder], minor);
            return new MinorShapeSpec(ordinal, ctor, minor);
        }

        private NameId Name(params string[] parts) => Names.FromParts(parts);
        private ExprId Const(NameId name) => Arena.Const(name, ReadOnlySpan<LevelId>.Empty);

        private ConstructorInfo Ctor(NameId name, uint cidx, uint fields)
            => new(name, [], _type, Syntax, cidx, 0, fields, false);

        private RecursorInfo Rec(NameId name, RecursorRule[] rules)
            => new(name, [], _type, [Syntax], 0, 0, 3, 7, rules, false, false);
    }
}
