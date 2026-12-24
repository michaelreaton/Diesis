// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The rule flags of a type that is nested in another inductive. An auxiliary member is
/// impredicative and small when the family is, and has no projections of its own, so an
/// impredicative proposition may be nested in a structure (lean4#17366).
/// </summary>
public abstract class NestedInductiveFlagTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private static readonly InductiveFeatures Structure = new(false, false, true, true, true);
    private static readonly InductiveFeatures Impredicative = new(true, false, false, false, false);
    private static readonly InductiveFeatures Plain = new(false, false, false, false, false);
    private const string BadFeatures = "invalid inductive feature flags";
    private const string BadNested = "invalid nested inductive flags";
    private const string BadMutual = "inconsistent mutual inductive flags";

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-nested-flags-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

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
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId Box(ExprId p) => Arena.App(C("Box"), p);

        /// <summary>inductive name (p : sort) : sort | mk (h : p)</summary>
        public void AddContainer(string name, ExprId sort, InductiveFeatures? flags, bool field = true)
        {
            ExprArena a = Arena;
            ExprId Applied(uint p) => a.App(C(name), a.BVar(p));
            Tc.AddInductive(new InductiveDecl(N(name), [], Arrow(sort, sort), 1, 0,
            [
                new ConstructorDecl(Sub(name, "mk"), a.Forall(N("p"), sort,
                    field ? a.Forall(N("h"), a.BVar(0), Applied(1)) : Applied(0))),
            ], flags), Sub(name, "rec"));
        }

        public void AddNat() => Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
        [
            new ConstructorDecl(Sub("Nat", "zero"), C("Nat")),
            new ConstructorDecl(Sub("Nat", "succ"), Arrow(C("Nat"), C("Nat"))),
        ], LeanProfile.Renovated ? new(false, false, false, false, true) : null), Sub("Nat", "rec"));

        /// <summary>A type with the constructor <c>node</c> from the given fields, and maybe <c>leaf</c>.</summary>
        public InductiveDecl Tree(string name, ExprId sort, InductiveFeatures? flags, bool leaf, params ExprId[] fields)
        {
            ExprId node = C(name);
            for (int i = fields.Length - 1; i >= 0; i--) node = Arrow(fields[i], node);
            ConstructorDecl[] ctors = leaf
                ? [new(Sub(name, "node"), node), new(Sub(name, "leaf"), C(name))]
                : [new(Sub(name, "node"), node)];
            return new InductiveDecl(N(name), [], sort, 0, 0, ctors, flags);
        }

        public RecursorMeta[] Add(params InductiveDecl[] members)
            => Tc.AddInductiveFamily(members,
                Array.ConvertAll(members, m => Names.Str(m.Name, "rec")),
                k => Names.Str(members[0].Name, "rec_" + k));

        public void Refuses(string message, InductiveErrorCode code, params InductiveDecl[] members)
        {
            var ex = Assert.Throws<InductiveException>(() => Add(members));
            Assert.Equal(code, ex.Code);
            Assert.Contains(message, ex.Message, StringComparison.Ordinal);
            foreach (InductiveDecl member in members)
            {
                Assert.False(Env.Contains(member.Name));
                Assert.Null(Tc.FindInductive(member.Name));
            }
        }

        /// <summary>Every recursor ends in a proposition: no universe of its own, every motive into Prop.</summary>
        public void AssertSmall(RecursorMeta[] recursors, int auxiliary)
        {
            foreach (RecursorMeta rec in recursors)
            {
                ConstantInfo info = Env.Get(rec.Name);
                Assert.Empty(info.LevelParams);
                Assert.False(rec.IsK);
                Assert.Empty(rec.RuleRightHandSides);
                ExprId type = info.Type;
                for (uint i = 0; i < rec.NumParams; i++) type = Arena.BindingBody(type);
                for (uint i = 0; i < rec.NumMotives; i++)
                {
                    Assert.Equal(Prop, Arena.BindingBody(Arena.BindingDomain(type)));
                    type = Arena.BindingBody(type);
                }
            }
            Assert.Equal((uint)auxiliary, Tc.FindInductive(recursors[0].InductiveName)!.NumNested);
        }

        public void AssertNoStructure(string name)
        {
            Assert.False(Tc.TryStructureConstructor(N(name), out _));
            Assert.False(Tc.TryEtaStructureConstructor(N(name), out _));
            Assert.ThrowsAny<TypeCheckException>(() => Tc.Infer(
                Arena.Lam(N("t"), C(name), Arena.Proj(N(name), 0, Arena.BVar(0)))));
        }
    }

    private Fixture WithBox(bool projections = true)
    {
        var f = new Fixture(UseValueChecker);
        f.AddContainer("Box", f.Prop, projections ? Structure : Plain);
        return f;
    }

    /// <summary>inductive T : Prop | node (b : Box T) | leaf</summary>
    [Fact]
    public void An_impredicative_proposition_may_be_nested_in_a_structure()
    {
        if (!LeanProfile.Renovated) return;
        var f = WithBox();
        RecursorMeta[] recursors = f.Add(f.Tree("T", f.Prop, Impredicative, leaf: true, f.Box(f.C("T"))));

        Assert.Equal(2, recursors.Length);
        Assert.Equal(f.N("Box"), recursors[1].InductiveName);
        f.AssertSmall(recursors, auxiliary: 1);
        f.AssertNoStructure("T");

        // Box itself keeps what its own declaration gave it, at T as at any proposition:
        // the field is a proof.
        ExprId project = f.Arena.Lam(f.N("b"), f.Box(f.C("T")), f.Arena.Proj(f.N("Box"), 0, f.Arena.BVar(0)));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(project), f.Arrow(f.Box(f.C("T")), f.C("T"))));
    }

    /// <summary>With one constructor nothing but its flags keeps T from being a structure.</summary>
    [Fact]
    public void One_constructor_and_a_data_field_give_no_way_to_read_the_data()
    {
        if (!LeanProfile.Renovated) return;
        var f = WithBox();
        f.AddNat();
        ExprId[] fields = [f.C("Nat"), f.Box(f.C("T"))];
        f.Refuses("above the inductive's universe", InductiveErrorCode.UniverseTooLarge,
            f.Tree("T", f.Prop, Plain, leaf: false, fields));
        foreach (InductiveFeatures flags in (InductiveFeatures[])
            [
                Impredicative with { Projections = true },
                Impredicative with { Projections = true, Eta = true },
                Impredicative with { LargeElim = true },
                Structure with { Impredicative = true },
            ])
            f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord, f.Tree("T", f.Prop, flags, leaf: false, fields));

        f.AssertSmall(f.Add(f.Tree("T", f.Prop, Impredicative, leaf: false, fields)), auxiliary: 1);
        f.AssertNoStructure("T");
    }

    /// <summary>Each other flag on the outer type is refused, whatever the container has.</summary>
    [Theory]
    [InlineData(true, false)]
    [InlineData(true, true)]
    [InlineData(false, false)]
    [InlineData(false, true)]
    public void No_other_flag_is_let_through(bool projections, bool leaf)
    {
        if (!LeanProfile.Renovated) return;
        var f = WithBox(projections);
        ExprId box = f.Box(f.C("T"));
        for (int bits = 1; bits < 16; bits++)
        {
            var flags = new InductiveFeatures(true, (bits & 1) != 0, (bits & 2) != 0, (bits & 4) != 0, (bits & 8) != 0);
            f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord, f.Tree("T", f.Prop, flags, leaf, box));

            // Without impredicativity one constructor may have projections, and nothing else.
            flags = flags with { Impredicative = false };
            if (flags != Plain with { Projections = true } || leaf)
                f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord, f.Tree("T", f.Prop, flags, leaf, box));
        }
        f.AssertSmall(f.Add(f.Tree("T", f.Prop, Impredicative, leaf, box)), auxiliary: 1);
    }

    /// <summary>inductive T : Prop | node (b : Box (Box T)) | leaf</summary>
    [Fact]
    public void One_level_deeper()
    {
        if (!LeanProfile.Renovated) return;
        var f = WithBox();
        ExprId deep = f.Box(f.Box(f.C("T")));
        f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord,
            f.Tree("T", f.Prop, Impredicative with { LargeElim = true }, true, deep));
        f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord,
            f.Tree("T", f.Prop, Impredicative with { Projections = true }, false, deep));
        f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord,
            f.Tree("T", f.Prop, Impredicative with { K = true }, false, deep));
        f.AssertSmall(f.Add(f.Tree("T", f.Prop, Impredicative, true, deep)), auxiliary: 2);
        f.AssertNoStructure("T");

        // A container that is itself such a type has no projections and nests as before.
        f.AssertSmall(f.Add(f.Tree("U", f.Prop, Impredicative, true, f.Box(f.C("T")), f.Box(f.C("U")))), auxiliary: 1);
    }

    /// <summary>mutual A | node (b : Box B) | leaf, B | node (b : Box A)</summary>
    [Fact]
    public void In_a_mutual_block()
    {
        if (!LeanProfile.Renovated) return;
        var f = WithBox();
        InductiveDecl[] Block(InductiveFeatures first, InductiveFeatures second) =>
        [
            f.Tree("A", f.Prop, first, true, f.Box(f.C("B"))),
            f.Tree("B", f.Prop, second, false, f.Box(f.C("A"))),
        ];
        f.Refuses(BadMutual, InductiveErrorCode.MalformedRecord, Block(Impredicative, Plain));
        f.Refuses(BadMutual, InductiveErrorCode.MalformedRecord, Block(Plain, Impredicative));
        f.Refuses(BadMutual, InductiveErrorCode.MalformedRecord,
            Block(Impredicative, Impredicative with { LargeElim = true }));
        f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord,
            Block(Impredicative with { LargeElim = true }, Impredicative with { LargeElim = true }));
        f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord,
            Block(Impredicative, Impredicative with { Projections = true }));
        f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord,
            Block(Impredicative, Impredicative with { K = true }));

        f.AssertSmall(f.Add(Block(Impredicative, Impredicative)), auxiliary: 2);
        f.AssertNoStructure("A");
        f.AssertNoStructure("B");
    }

    /// <summary>An auxiliary member still takes K from its container, and no such family may have it.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_K_container_is_still_refused(bool projections)
    {
        if (!LeanProfile.Renovated) return;
        var f = new Fixture(UseValueChecker);
        f.AddContainer("Box", f.Prop, new InductiveFeatures(false, true, projections, projections, true), field: false);
        foreach (InductiveFeatures flags in (InductiveFeatures[])[Impredicative, Plain])
            f.Refuses(BadNested, InductiveErrorCode.MalformedRecord,
                f.Tree("T", f.Prop, flags, true, f.Box(f.C("T"))));
    }

    [Fact]
    public void Only_a_proposition_is_impredicative()
    {
        if (!LeanProfile.Renovated) return;
        var f = new Fixture(UseValueChecker);
        f.AddContainer("Box", f.Type0, Structure);
        f.Refuses(BadFeatures, InductiveErrorCode.MalformedRecord,
            f.Tree("T", f.Type0, Impredicative, true, f.Box(f.C("T"))));
        Assert.Equal(2, f.Add(f.Tree("T", f.Type0, Plain with { LargeElim = true }, true, f.Box(f.C("T")))).Length);
    }

    /// <summary>inductive T : Prop | node (b : Box (T → T))</summary>
    [Fact]
    public void Positivity_is_checked_through_the_structure()
    {
        var f = new Fixture(UseValueChecker);
        f.AddContainer("Box", f.Prop, LeanProfile.Renovated ? Structure : null);
        f.Refuses("", InductiveErrorCode.NotStrictlyPositive,
            f.Tree("T", f.Prop, LeanProfile.Renovated ? Impredicative : null, false, f.Box(f.Arrow(f.C("T"), f.C("T")))));
    }

    /// <summary>
    /// Before the flags every proposition was impredicative and eliminated as such, so the same
    /// type with a data field was always accepted.
    /// </summary>
    [Fact]
    public void Without_flags_the_same_type_has_always_been_accepted()
    {
        var f = new Fixture(UseValueChecker);
        f.AddContainer("Box", f.Prop, null);
        f.AddNat();
        RecursorMeta[] recursors = f.Add(f.Tree("T", f.Prop, null, true, f.C("Nat"), f.Box(f.C("T"))));
        Assert.Equal(2, recursors.Length);
        foreach (RecursorMeta rec in recursors) Assert.Empty(f.Env.Get(rec.Name).LevelParams);
        ExprId project = f.Arena.Lam(f.N("b"), f.Box(f.C("T")), f.Arena.Proj(f.N("Box"), 0, f.Arena.BVar(0)));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(project), f.Arrow(f.Box(f.C("T")), f.C("T"))));
    }

    /// <summary>The Kernel Arena's <c>renovation/105_NPImpTree</c>, and the file with one flag changed.</summary>
    [Theory]
    [InlineData(null, CheckExport.ExitAccepted)]
    [InlineData("hasEta", CheckExport.ExitRejected)]
    [InlineData("hasLargeElim", CheckExport.ExitRejected)]
    [InlineData("hasProjections", CheckExport.ExitRejected)]
    [InlineData("isK", CheckExport.ExitRejected)]
    public void The_arena_file(string? flag, int expected)
    {
        if (!LeanProfile.Renovated) return;
        string text = ArenaBody;
        if (flag is not null)
        {
            string off = $"\"{flag}\":false";
            int at = text.LastIndexOf(off, StringComparison.Ordinal);
            Assert.True(at > text.LastIndexOf("\"types\":", StringComparison.Ordinal));
            text = text.Remove(at, off.Length).Insert(at, $"\"{flag}\":true");
        }
        string path = Path.Combine(_dir, "NPImpTree.ndjson");
        File.WriteAllText(path, ProfileFixtures.Header + "\n" + text + "\n");
        (int exit, string output, _) = Cli.RunWithKernel(UseValueChecker, "--check-export", path);
        Assert.Equal(expected, exit);
        if (flag is not null) Assert.Contains(BadFeatures, output, StringComparison.Ordinal);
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
        {"in":10,"str":{"pre":0,"str":"NPImpTree"}}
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
        {"inductive":{"ctors":[{"cidx":0,"induct":10,"isUnsafe":false,"levelParams":[],"name":11,"numFields":1,"numParams":0,"type":30},{"cidx":1,"induct":10,"isUnsafe":false,"levelParams":[],"name":12,"numFields":0,"numParams":0,"type":28}],"recs":[{"all":[10],"isUnsafe":false,"k":false,"levelParams":[],"name":14,"numIndices":0,"numMinors":3,"numMotives":2,"numParams":0,"rules":[],"type":55},{"all":[10],"isUnsafe":false,"k":false,"levelParams":[],"name":21,"numIndices":0,"numMinors":3,"numMotives":2,"numParams":0,"rules":[],"type":61}],"types":[{"all":[10],"ctors":[11,12],"hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":true,"isK":false,"isRec":true,"isUnsafe":false,"levelParams":[],"name":10,"numIndices":0,"numNested":1,"numParams":0,"type":0}]}}
        """;
}

public sealed class NestedInductiveFlagTests(ValueKernelClassGuard guard) : NestedInductiveFlagTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class NestedInductiveFlagTests_TermKernel(ValueKernelClassGuard guard) : NestedInductiveFlagTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
