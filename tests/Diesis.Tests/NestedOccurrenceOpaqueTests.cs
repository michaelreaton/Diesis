// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What a constructor may do with a field whose type is a nested occurrence. Lean puts an
/// auxiliary type in place of every occurrence it finds in the term as written and checks all
/// constructors of the enlarged family with those, so nothing that needs the container itself
/// is available. Every expected answer here is that of Lean 4.36.0 and 4.37.1 for the same
/// declaration sent to the kernel as written.
/// </summary>
public abstract class NestedOccurrenceOpaqueTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-nested-opaque-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(Env, A) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
            AddContainers();
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => A.Sort(LevelArena.Zero);
        public ExprId Type0 => A.Sort(Levels.Literal(1));
        public ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, string child) => A.Const(Sub(s, child), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint i) => A.BVar(i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Fun(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId Let(ExprId t, ExprId v, ExprId b) => A.Let(N("y"), t, v, b);
        public ExprId Fst(string s, ExprId e) => A.Proj(N(s), 0, e);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId arg in args) f = A.App(f, arg);
            return f;
        }

        public ExprId Box(ExprId t) => App(C("TBox"), t);
        public ExprId Nat => C("Nat");
        public ExprId True => C("True");
        public ExprId Zero => C("Nat", "zero");
        public ExprId One => App(C("Nat", "succ"), Zero);
        public ExprId Len(ExprId t, ExprId l) => App(C("len"), t, l);

        /// <summary><c>(fun _ : d => True) x</c>: well typed only if <c>x : d</c>, and gone after reduction.</summary>
        public ExprId Erase(ExprId d, ExprId x) => App(Fun(d, True), x);

        /// <summary><c>(fun _ : (d → True) => True) (fun _ : e => trivial)</c>: well typed only if <c>d</c> is <c>e</c>.</summary>
        public ExprId SameType(ExprId d, ExprId e)
            => App(Fun(Pi(d, True), True), Fun(e, C("True", "intro")));

        /// <summary>inductive name (α : Type) : Type, from its constructors under α.</summary>
        private void Container(string name, params (string Name, ExprId Type)[] ctors)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Pi(Type0, Type0), 1, 0,
                Array.ConvertAll(ctors, c => new ConstructorDecl(Sub(name, c.Name), Pi(Type0, c.Type)))), Sub(name, "rec"));

        private void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        private void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        private void AddContainers()
        {
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
                [new(Sub("Nat", "zero"), Nat), new(Sub("Nat", "succ"), Pi(Nat, Nat))]), Sub("Nat", "rec"));
            Tc.AddInductive(new InductiveDecl(N("True"), [], Prop, 0, 0, [new(Sub("True", "intro"), True)]), Sub("True", "rec"));
            Tc.AddInductive(new InductiveDecl(N("Box"), [], Pi(Prop, Prop), 1, 0,
                [new(Sub("Box", "mk"), Pi(Prop, Pi(V(0), App(C("Box"), V(1)))))]), Sub("Box", "rec"));
            Tc.AddInductive(new InductiveDecl(N("Same"), [], Pi(Type0, Pi(V(0), Pi(V(1), Prop))), 2, 1,
                [new(Sub("Same", "refl"), Pi(Type0, Pi(V(0), App(C("Same"), V(1), V(0), V(0)))))]), Sub("Same", "rec"));
            Container("TBox", ("mk", Pi(V(0), Box(V(1)))));
            Container("Unit", ("mk", App(C("Unit"), V(0))));
            Container("Lst", ("nil", App(C("Lst"), V(0))),
                ("cons", Pi(V(0), Pi(App(C("Lst"), V(1)), App(C("Lst"), V(2))))));
            Container("Fn", ("mk", Pi(Pi(Nat, V(1)), App(C("Fn"), V(1)))));
            Tc.AddInductive(new InductiveDecl(N("Pair"), [], Pi(Type0, Pi(Type0, Type0)), 2, 0,
                [new(Sub("Pair", "mk"), Pi(Type0, Pi(Type0, Pi(V(1), Pi(V(1), App(C("Pair"), V(3), V(2)))))))]), Sub("Pair", "rec"));
            Tc.AddInductive(new InductiveDecl(N("Vec"), [], Pi(Type0, Pi(Nat, Type0)), 1, 1,
            [
                new(Sub("Vec", "nil"), Pi(Type0, App(C("Vec"), V(0), Zero))),
                new(Sub("Vec", "cons"), Pi(Type0, Pi(Nat, Pi(V(1), Pi(App(C("Vec"), V(2), V(1)),
                    App(C("Vec"), V(3), App(C("Nat", "succ"), V(2)))))))),
            ]), Sub("Vec", "rec"));
            Tc.AddInductiveFamily(
            [
                new InductiveDecl(N("MA"), [], Pi(Type0, Type0), 1, 0,
                [
                    new(Sub("MA", "mk"), Pi(Type0, Pi(App(C("MB"), V(0)), App(C("MA"), V(1))))),
                    new(Sub("MA", "leaf"), Pi(Type0, Pi(V(0), App(C("MA"), V(1))))),
                ]),
                new InductiveDecl(N("MB"), [], Pi(Type0, Type0), 1, 0,
                    [new(Sub("MB", "mk"), Pi(Type0, Pi(App(C("MA"), V(0)), App(C("MB"), V(1)))))]),
            ], [Sub("MA", "rec"), Sub("MB", "rec")]);

            Define("IdT", Pi(Type0, Type0), Fun(Type0, V(0)));
            Define("BoxOf", Pi(Type0, Type0), Fun(Type0, Box(V(0))));
            Define("KTrue", Pi(Type0, Pi(V(0), Prop)), Fun(Type0, Fun(V(0), True)));
            Axiom("unbox", Pi(Type0, Pi(Box(V(0)), V(1))));
            Axiom("count", Pi(Type0, Pi(Box(V(0)), Nat)));
            Axiom("len", Pi(Type0, Pi(App(C("Lst"), V(0)), Nat)));
            Axiom("K", Pi(Nat, Prop));
            Axiom("K2", Pi(Type0, Nat));
            Axiom("Q", Pi(Type0, Pi(V(0), Prop)));

            // Containers whose own constructor uses the container it is nested in.
            Container("Short", ("mk", Pi(App(C("Lst"), V(0)), Pi(App(C("K"), Len(V(1), V(0))), App(C("Short"), V(2))))));
            Container("ByProj", ("mk", Pi(Box(V(0)), Pi(App(C("KTrue"), V(1), Fst("TBox", V(0))), App(C("ByProj"), V(2))))));
            Container("ByDef", ("mk", Pi(App(C("BoxOf"), V(0)), App(C("ByDef"), V(1)))));
        }

        public RecursorMeta[] Add(params InductiveDecl[] members)
            => Tc.AddInductiveFamily(members, Array.ConvertAll(members, m => Names.Str(m.Name, "rec")),
                k => Names.Str(members[0].Name, "rec_" + k));

        public InductiveDecl OneType(string name, ExprId sort, ExprId node)
            => new(N(name), [], sort, 0, 0, [new(Sub(name, "node"), node), new(Sub(name, "leaf"), C(name))]);

        /// <summary>A declaration by its name in the table below.</summary>
        public InductiveDecl[] Shape(string shape)
        {
            ExprId t = C("T"), nat = Nat, box = Box(t), lst = App(C("Lst"), t), boxBox = Box(box);
            ExprId Vec(ExprId n) => App(C("Vec"), t, n);
            ExprId unit = App(C("Unit"), t);
            ExprId Q(ExprId x) => App(C("Q"), unit, x);
            switch (shape)
            {
                case "mutual":
                case "mutual proj":
                {
                    ExprId a = C("A"), b = C("B");
                    return
                    [
                        new(N("A"), [], Type0, 0, 0,
                            [new(Sub("A", "node"), Pi(Box(b), Pi(shape == "mutual" ? True : Erase(b, Fst("TBox", V(0))), a)))]),
                        new(N("B"), [], Type0, 0, 0,
                            [new(Sub("B", "node"), Pi(Box(a), b)), new(Sub("B", "leaf"), b)]),
                    ];
                }
                case "parameter":
                case "parameter proj":
                {
                    // inductive T.{v} (α : Sort v) : Type
                    LevelId v = Levels.Param(N("v"));
                    ExprId sort = A.Sort(v), p = A.Const(N("T"), [v]);
                    ExprId h = shape == "parameter"
                        ? Erase(Box(App(p, V(1))), V(0))
                        : Erase(App(p, V(1)), Fst("TBox", V(0)));
                    return
                    [
                        new(N("T"), [N("v")], Pi(sort, Type0), 1, 0,
                        [
                            new(Sub("T", "leaf"), Pi(sort, App(p, V(0)))),
                            new(Sub("T", "node"), Pi(sort, Pi(Box(App(p, V(0))), Pi(h, App(p, V(2)))))),
                        ]),
                    ];
                }
            }

            bool prop = shape.StartsWith("prop", StringComparison.Ordinal);
            ExprId pbox = App(C("Box"), t);
            ExprId node = shape switch
            {
                "prop" => Pi(pbox, t),
                "prop proj" => Pi(pbox, Pi(Erase(t, Fst("Box", V(0))), t)),
                "proj" => Pi(box, Pi(Erase(t, Fst("TBox", V(0))), t)),
                "proj function" => Pi(box, Pi(Erase(t, App(C("unbox"), t, V(0))), t)),
                "the field itself" => Pi(box, Pi(Erase(box, V(0)), t)),
                "rebuilt field" => Pi(box, Pi(Erase(box, App(C("TBox", "mk"), t, App(C("unbox"), t, V(0)))), t)),
                "constructor as occurrence" => Pi(t, Pi(Erase(box, App(C("TBox", "mk"), t, V(0))), t)),
                "proj of constructor" => Pi(t, Pi(Erase(t, Fst("TBox", App(C("TBox", "mk"), t, V(0)))), t)),
                "unfolded at any type" => Pi(box, Pi(App(C("KTrue"), box, V(0)), t)),
                "stuck at any type" => Pi(box, Pi(App(C("Q"), box, V(0)), t)),
                "recursor" => Pi(box, Pi(App(A.Const(Sub("TBox", "rec"), [Levels.Literal(2)]), t,
                    Fun(box, Prop), Fun(t, True), V(0)), t)),
                "length erased" => Pi(lst, Pi(Erase(nat, Len(t, V(0))), t)),
                "length kept" => Pi(lst, Pi(App(C("K"), Len(t, V(0))), t)),
                "length in Same" => Pi(lst, Pi(App(C("Same"), nat, Zero, Len(t, V(0))), t)),
                "unrelated Same" => Pi(lst, Pi(App(C("Same"), nat, Zero, Zero), t)),
                "field in parameter of Same" => Pi(box, Pi(App(C("Same"), box, V(0), V(0)), t)),
                "let of the field" => Pi(box, Pi(Let(box, V(0), True), t)),
                "let of a proj" => Pi(box, Pi(Let(t, Fst("TBox", V(0)), True), t)),
                "let of the occurrence" => Pi(Let(Type0, box, V(0)), t),
                "under a pi" => Pi(Pi(nat, box), t),
                "under a pi, proj" => Pi(Pi(nat, box), Pi(Erase(t, Fst("TBox", App(V(0), Zero))), t)),
                "proj under a lambda" => Pi(Pi(nat, box),
                    Pi(Erase(Pi(nat, t), Fun(nat, Fst("TBox", App(V(1), V(0))))), t)),
                "only after beta" => Pi(App(Fun(Type0, Box(V(0))), t), t),
                "only after delta" => Pi(App(C("BoxOf"), t), t),
                "after beta, and written" => Pi(box, Pi(App(Fun(Type0, Box(V(0))), t), t)),
                "after delta, and written" => Pi(box, Pi(App(C("BoxOf"), t), t)),
                "written inside a redex" => Pi(App(Fun(Type0, V(0)), box), t),
                "written inside a definition" => Pi(App(C("IdT"), box), t),
                "parameter is a definition" => Pi(Box(App(C("IdT"), t)), t),
                "two spellings" => Pi(box, Pi(Box(App(C("IdT"), t)), t)),
                "two spellings taken for one" => Pi(box, Pi(Erase(Box(App(C("IdT"), t)), V(0)), t)),
                "two levels" => Pi(boxBox, t),
                "two levels, proj" => Pi(boxBox, Pi(Erase(box, Fst("TBox", V(0))), t)),
                "two levels, function" => Pi(boxBox, Pi(App(C("K"), App(C("count"), box, V(0))), t)),
                "two levels, the field itself" => Pi(boxBox, Pi(App(C("KTrue"), boxBox, V(0)), t)),
                "container that measures" => Pi(App(C("Short"), t), t),
                "container that projects" => Pi(App(C("ByProj"), t), t),
                "container behind a definition" => Pi(App(C("ByDef"), t), t),
                "container of functions" => Pi(App(C("Fn"), t), t),
                "index" => Pi(nat, Pi(Vec(V(0)), t)),
                "index, the field itself" => Pi(nat, Pi(Vec(V(0)), Pi(Erase(Vec(V(1)), V(0)), t))),
                "index by reduction" => Pi(Vec(One), Pi(Erase(Vec(App(Fun(nat, App(C("Nat", "succ"), V(0))), Zero)), V(0)), t)),
                "index that differs" => Pi(Vec(One), Pi(Erase(Vec(Zero), V(0)), t)),
                "occurrence in an index" => Pi(Vec(App(C("K2"), box)), t),
                "two parameters" => Pi(App(C("Pair"), t, nat), t),
                "two parameters, proj of the other" => Pi(App(C("Pair"), t, nat),
                    Pi(App(C("K"), A.Proj(N("Pair"), 1, V(0))), t)),
                "mutual container" => Pi(App(C("MB"), t), t),
                "mutual container, the field itself" => Pi(App(C("MB"), t), Pi(Erase(App(C("MB"), t), V(0)), t)),
                "same variable" => Pi(unit, Pi(unit, Pi(SameType(Q(V(0)), Q(V(0))), t))),
                "eta for units" => Pi(unit, Pi(unit, Pi(SameType(Q(V(0)), Q(V(1))), t))),
                "not positive" => Pi(Box(Pi(t, t)), t),
                _ => throw new ArgumentException(shape),
            };
            return [OneType("T", prop ? Prop : Type0, node)];
        }
    }

    public static TheoryData<string> Accepted =>
    [
        "prop", "the field itself", "proj of constructor", "unfolded at any type", "unrelated Same",
        "let of the field", "let of the occurrence", "under a pi", "written inside a redex",
        "written inside a definition", "parameter is a definition", "two spellings", "two levels",
        "two levels, the field itself", "container of functions", "index", "index, the field itself",
        "index by reduction", "two parameters", "mutual container", "mutual container, the field itself",
        "same variable", "mutual", "parameter",
    ];

    /// <summary>Accepted until the occurrences were made opaque.</summary>
    public static TheoryData<string> Refused =>
    [
        "prop proj", "proj", "proj function", "rebuilt field", "constructor as occurrence", "length erased",
        "let of a proj", "under a pi, proj", "proj under a lambda", "after beta, and written",
        "after delta, and written", "two spellings taken for one", "two levels, proj", "container that projects",
        "two parameters, proj of the other", "eta for units", "mutual proj", "parameter proj",
    ];

    /// <summary>Always refused, most of them for what is left after reduction.</summary>
    public static TheoryData<string> RefusedBefore =>
    [
        "recursor", "length kept", "length in Same", "two levels, function", "container that measures",
        "stuck at any type", "field in parameter of Same", "only after beta", "only after delta",
        "container behind a definition", "index that differs", "occurrence in an index", "not positive",
    ];

    [Theory]
    [MemberData(nameof(Accepted))]
    public void A_field_may_be_used_as_a_value_of_its_own_type(string shape)
    {
        var f = new Fixture(UseValueChecker);
        InductiveDecl[] members = f.Shape(shape);
        RecursorMeta[] recursors = f.Add(members);
        // The recursors speak of the containers, never of what stood for them.
        Assert.True(recursors.Length > members.Length || shape == "proj of constructor");
        foreach (RecursorMeta recursor in recursors)
        {
            Assert.False(f.A.HasFVar(f.Env.Get(recursor.Name).Type));
            foreach (ExprId rule in recursor.RuleRightHandSides) Assert.False(f.A.HasFVar(rule));
        }
    }

    [Theory]
    [MemberData(nameof(Refused))]
    [MemberData(nameof(RefusedBefore))]
    public void Nothing_may_look_through_it_and_a_refusal_leaves_nothing(string shape)
    {
        var f = new Fixture(UseValueChecker);
        InductiveDecl[] members = f.Shape(shape);
        int constants = f.Env.Count;
        Exception? refusal = Record.Exception(() => f.Add(members));
        Assert.True(refusal is TypeCheckException or InductiveException, shape + ": " + (refusal?.ToString() ?? "accepted"));

        Assert.Equal(constants, f.Env.Count);
        foreach (InductiveDecl member in members)
        {
            Assert.Null(f.Tc.FindInductive(member.Name));
            Assert.Null(f.Tc.FindRecursor(f.Names.Str(member.Name, "rec")));
            Assert.False(f.Tc.TryStructureConstructor(member.Name, out _));
            foreach (ConstructorDecl ctor in member.Ctors) Assert.Null(f.Tc.FindConstructor(ctor.Name));
        }
        for (int k = 1; k < 4; k++) Assert.False(f.Env.Contains(f.Names.Str(members[0].Name, "rec_" + k)));

        // The same names again, first as they were and then as something else: the answers are
        // those of a checker that never saw the refused declaration.
        if (members.Length == 1 && members[0].LevelParams.Length == 0)
        {
            Exception? again = Record.Exception(() => f.Add(members));
            Assert.Equal(refusal!.Message, again?.Message);
            RecursorMeta[] recursors = f.Add(f.Shape("the field itself"));
            var fresh = new Fixture(UseValueChecker);
            RecursorMeta[] expected = fresh.Add(fresh.Shape("the field itself"));
            Assert.Equal(expected.Length, recursors.Length);
            for (int i = 0; i < expected.Length; i++)
            {
                Assert.Equal(expected[i].NumMinors, recursors[i].NumMinors);
                Assert.Equal(expected[i].RuleRightHandSides.Length, recursors[i].RuleRightHandSides.Length);
                Assert.Equal(fresh.Env.Get(expected[i].Name).LevelParams.Length, f.Env.Get(recursors[i].Name).LevelParams.Length);
            }
        }
    }

    /// <summary>A refused family between two good ones changes neither.</summary>
    [Fact]
    public void Good_families_around_a_refused_one()
    {
        var f = new Fixture(UseValueChecker);
        InductiveDecl good = f.OneType("G", f.Type0, f.Pi(f.Box(f.C("G")), f.C("G")));
        Assert.Equal(2, f.Add(good).Length);
        foreach (string shape in (string[])["proj", "after beta, and written", "container that measures"])
            Assert.NotNull(Record.Exception(() => f.Add(f.Shape(shape))));
        // The container is as good as ever at a type that exists.
        ExprId project = f.Fun(f.Box(f.C("G")), f.Fst("TBox", f.V(0)));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(project), f.Pi(f.Box(f.C("G")), f.C("G"))));
        Assert.Equal(2, f.Add(f.OneType("T", f.Type0, f.Pi(f.Box(f.C("G")), f.Pi(f.Box(f.C("T")), f.C("T"))))).Length);
    }

    /// <summary>The driver answers with a rejection, on one thread and on several.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void The_driver_rejects(int jobs)
    {
        // node (b : NPBox T) (h : (fun _ : T => ∀ q : Prop, q → q) b.1), from the Arena's NPTree.
        // The file is complete: its recursors are the ones the family would have.
        string text = Swap(ArenaBody,
            """{"forallE":{"binderInfo":"default","body":28,"name":13,"type":29},"ie":30}""",
            """
            {"ie":901,"proj":{"idx":0,"struct":2,"typeName":1}}
            {"forallE":{"binderInfo":"default","body":4,"name":13,"type":2},"ie":903}
            {"forallE":{"binderInfo":"default","body":903,"name":13,"type":0},"ie":904}
            {"ie":905,"lam":{"binderInfo":"default","body":904,"name":13,"type":28}}
            {"app":{"arg":901,"fn":905},"ie":906}
            {"forallE":{"binderInfo":"default","body":28,"name":4,"type":906},"ie":907}
            {"forallE":{"binderInfo":"default","body":907,"name":13,"type":29},"ie":30}
            """);
        text = Swap(text,
            """{"forallE":{"binderInfo":"default","body":37,"name":13,"type":29},"ie":38}""",
            """
            {"bvar":4,"ie":920}
            {"app":{"arg":4,"fn":12},"ie":910}
            {"app":{"arg":12,"fn":34},"ie":911}
            {"app":{"arg":4,"fn":911},"ie":912}
            {"app":{"arg":912,"fn":920},"ie":913}
            {"forallE":{"binderInfo":"default","body":913,"name":18,"type":910},"ie":914}
            {"forallE":{"binderInfo":"default","body":914,"name":4,"type":906},"ie":915}
            {"forallE":{"binderInfo":"default","body":915,"name":13,"type":29},"ie":38}
            """);
        text = Swap(text, "\"name\":11,\"numFields\":1", "\"name\":11,\"numFields\":2");
        (int exit, string output) = Check(text, jobs);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains("NPTree", output, StringComparison.Ordinal);
        Assert.DoesNotContain("RecursorMismatch", output, StringComparison.Ordinal);

        if (LeanProfile.Renovated) Assert.Equal(CheckExport.ExitAccepted, Check(ArenaBody, jobs).Exit);
    }

    private static string Swap(string text, string from, string to)
    {
        Assert.Contains(from, text, StringComparison.Ordinal);
        return text.Replace(from, to, StringComparison.Ordinal);
    }

    private (int Exit, string Out) Check(string text, int jobs)
    {
        if (!LeanProfile.Renovated)
        {
            text = Regex.Replace(text, "\"(hasEta|hasLargeElim|hasProjections|isImpredicative|isK)\":(true|false),", "");
            text = text.Replace("\"isRec\":", "\"isReflexive\":false,\"isRec\":", StringComparison.Ordinal);
        }
        string path = Path.Combine(_dir, "file.ndjson");
        File.WriteAllText(path, ExportModel.InOrder(ProfileFixtures.Header + "\n" + text));
        (int exit, string output, string error) = Cli.RunWithKernel(UseValueChecker, "--check-export", path, "--jobs", jobs.ToString(System.Globalization.CultureInfo.InvariantCulture));
        return (exit, output + error);
    }

    private const string ArenaBody = """
        {"in":1,"str":{"pre":0,"str":"NPBox"}}
        {"in":2,"str":{"pre":0,"str":"p"}}
        {"ie":0,"sort":0}
        {"forallE":{"binderInfo":"default","body":0,"name":2,"type":0},"ie":1}
        {"in":3,"str":{"pre":1,"str":"mk"}}
        {"in":4,"str":{"pre":0,"str":"h"}}
        {"bvar":0,"ie":2}
        {"const":{"name":1,"us":[]},"ie":3}
        {"bvar":1,"ie":4}
        {"app":{"arg":4,"fn":3},"ie":5}
        {"forallE":{"binderInfo":"default","body":5,"name":4,"type":2},"ie":6}
        {"forallE":{"binderInfo":"implicit","body":6,"name":2,"type":0},"ie":7}
        {"in":5,"str":{"pre":1,"str":"rec"}}
        {"in":6,"str":{"pre":0,"str":"u"}}
        {"il":1,"param":6}
        {"in":7,"str":{"pre":0,"str":"motive"}}
        {"in":8,"str":{"pre":0,"str":"t"}}
        {"app":{"arg":2,"fn":3},"ie":8}
        {"ie":9,"sort":1}
        {"forallE":{"binderInfo":"default","body":9,"name":8,"type":8},"ie":10}
        {"in":9,"str":{"pre":0,"str":"mk"}}
        {"const":{"name":3,"us":[]},"ie":11}
        {"bvar":2,"ie":12}
        {"app":{"arg":12,"fn":11},"ie":13}
        {"app":{"arg":2,"fn":13},"ie":14}
        {"app":{"arg":14,"fn":4},"ie":15}
        {"forallE":{"binderInfo":"default","body":15,"name":4,"type":4},"ie":16}
        {"app":{"arg":12,"fn":3},"ie":17}
        {"app":{"arg":2,"fn":12},"ie":18}
        {"forallE":{"binderInfo":"default","body":18,"name":8,"type":17},"ie":19}
        {"forallE":{"binderInfo":"default","body":19,"name":9,"type":16},"ie":20}
        {"forallE":{"binderInfo":"implicit","body":20,"name":7,"type":10},"ie":21}
        {"forallE":{"binderInfo":"implicit","body":21,"name":2,"type":0},"ie":22}
        {"app":{"arg":2,"fn":4},"ie":23}
        {"ie":24,"lam":{"binderInfo":"default","body":23,"name":4,"type":12}}
        {"ie":25,"lam":{"binderInfo":"default","body":24,"name":9,"type":16}}
        {"ie":26,"lam":{"binderInfo":"default","body":25,"name":7,"type":10}}
        {"ie":27,"lam":{"binderInfo":"default","body":26,"name":2,"type":0}}
        {"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":1,"numParams":1,"type":7}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[6],"name":5,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":1,"rules":[{"ctor":3,"nfields":1,"rhs":27}],"type":22}],"types":[{"all":[1],"ctors":[3],"hasEta":true,"hasLargeElim":true,"hasProjections":true,"isImpredicative":false,"isK":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":1,"type":1}]}}
        {"in":10,"str":{"pre":0,"str":"NPTree"}}
        {"in":11,"str":{"pre":10,"str":"node"}}
        {"in":12,"str":{"pre":10,"str":"leaf"}}
        {"in":13,"str":{"pre":0,"str":"b"}}
        {"const":{"name":10,"us":[]},"ie":28}
        {"app":{"arg":28,"fn":3},"ie":29}
        {"forallE":{"binderInfo":"default","body":28,"name":13,"type":29},"ie":30}
        {"in":14,"str":{"pre":10,"str":"rec"}}
        {"in":15,"str":{"pre":0,"str":"motive_1"}}
        {"forallE":{"binderInfo":"default","body":0,"name":8,"type":28},"ie":31}
        {"in":16,"str":{"pre":0,"str":"motive_2"}}
        {"forallE":{"binderInfo":"default","body":0,"name":8,"type":29},"ie":32}
        {"in":17,"str":{"pre":0,"str":"node"}}
        {"in":18,"str":{"pre":0,"str":"b_ih"}}
        {"bvar":3,"ie":33}
        {"const":{"name":11,"us":[]},"ie":34}
        {"app":{"arg":4,"fn":34},"ie":35}
        {"app":{"arg":35,"fn":33},"ie":36}
        {"forallE":{"binderInfo":"default","body":36,"name":18,"type":23},"ie":37}
        {"forallE":{"binderInfo":"default","body":37,"name":13,"type":29},"ie":38}
        {"in":19,"str":{"pre":0,"str":"leaf"}}
        {"const":{"name":12,"us":[]},"ie":39}
        {"app":{"arg":39,"fn":12},"ie":40}
        {"in":20,"str":{"pre":0,"str":"h_ih"}}
        {"bvar":4,"ie":41}
        {"app":{"arg":2,"fn":41},"ie":42}
        {"app":{"arg":28,"fn":11},"ie":43}
        {"app":{"arg":4,"fn":43},"ie":44}
        {"app":{"arg":44,"fn":41},"ie":45}
        {"forallE":{"binderInfo":"default","body":45,"name":20,"type":42},"ie":46}
        {"forallE":{"binderInfo":"default","body":46,"name":4,"type":28},"ie":47}
        {"bvar":5,"ie":48}
        {"app":{"arg":2,"fn":48},"ie":49}
        {"forallE":{"binderInfo":"default","body":49,"name":8,"type":28},"ie":50}
        {"forallE":{"binderInfo":"default","body":50,"name":9,"type":47},"ie":51}
        {"forallE":{"binderInfo":"default","body":51,"name":19,"type":40},"ie":52}
        {"forallE":{"binderInfo":"default","body":52,"name":17,"type":38},"ie":53}
        {"forallE":{"binderInfo":"implicit","body":53,"name":16,"type":32},"ie":54}
        {"forallE":{"binderInfo":"implicit","body":54,"name":15,"type":31},"ie":55}
        {"in":21,"str":{"pre":10,"str":"rec_1"}}
        {"forallE":{"binderInfo":"default","body":42,"name":8,"type":29},"ie":56}
        {"forallE":{"binderInfo":"default","body":56,"name":9,"type":47},"ie":57}
        {"forallE":{"binderInfo":"default","body":57,"name":19,"type":40},"ie":58}
        {"forallE":{"binderInfo":"default","body":58,"name":17,"type":38},"ie":59}
        {"forallE":{"binderInfo":"implicit","body":59,"name":16,"type":32},"ie":60}
        {"forallE":{"binderInfo":"implicit","body":60,"name":15,"type":31},"ie":61}
        {"inductive":{"ctors":[{"cidx":0,"induct":10,"isUnsafe":false,"levelParams":[],"name":11,"numFields":1,"numParams":0,"type":30},{"cidx":1,"induct":10,"isUnsafe":false,"levelParams":[],"name":12,"numFields":0,"numParams":0,"type":28}],"recs":[{"all":[10],"isUnsafe":false,"k":false,"levelParams":[],"name":14,"numIndices":0,"numMinors":3,"numMotives":2,"numParams":0,"rules":[],"type":55},{"all":[10],"isUnsafe":false,"k":false,"levelParams":[],"name":21,"numIndices":0,"numMinors":3,"numMotives":2,"numParams":0,"rules":[],"type":61}],"types":[{"all":[10],"ctors":[11,12],"hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":true,"isUnsafe":false,"levelParams":[],"name":10,"numIndices":0,"numNested":1,"numParams":0,"type":0}]}}
        """;
}

public sealed class NestedOccurrenceOpaqueTests(ValueKernelClassGuard guard) : NestedOccurrenceOpaqueTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class NestedOccurrenceOpaqueTests_TermKernel(ValueKernelClassGuard guard) : NestedOccurrenceOpaqueTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
