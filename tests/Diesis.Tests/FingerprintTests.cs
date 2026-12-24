// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json.Nodes;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Declaration and statement fingerprints: equal for the same declarations however an export
/// numbers them, different for every change the kernel's answer can depend on.
/// </summary>
public abstract class FingerprintTestsBase : IDisposable
{
    protected abstract bool InternLoadedNodes { get; }

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-fp-").FullName;

    public void Dispose()
    {
        Directory.Delete(_dir, recursive: true);
        GC.SuppressFinalize(this);
    }

    /// <summary>Every name's declaration fingerprint and every declaration's statement fingerprint, in file order.</summary>
    private (Dictionary<string, Fingerprint> Declaration, Dictionary<string, Fingerprint> Statement) Fingerprints(string path)
    {
        ExportFile file = ExportReader.ReadFile(path, new ExportReaderOptions
        {
            RequireSequentialIndices = false,
            InternLoadedNodes = InternLoadedNodes,
        });
        var fp = new Fingerprinter(file);
        var declaration = new Dictionary<string, Fingerprint>(StringComparer.Ordinal);
        var statement = new Dictionary<string, Fingerprint>(StringComparer.Ordinal);
        foreach (ExportedDeclaration d in file.Declarations)
        {
            Fingerprint f = fp.OfDeclaration(d);
            fp.Record(d, f);
        }
        foreach (ExportedDeclaration d in file.Declarations)
        {
            void Add(NameId name, NameId[] levelParams, ExprId type)
            {
                string text = LeanName.Format(file.Names, name);
                Assert.True(fp.TryGetDeclaration(name, out Fingerprint f));
                declaration[text] = f;
                statement[text] = fp.OfStatement(levelParams, type);
            }
            switch (d)
            {
                case ExportedAxiom x: Add(x.Name, x.LevelParams, x.Type); break;
                case ExportedDefinition x: Add(x.Name, x.LevelParams, x.Type); break;
                case ExportedTheorem x: Add(x.Name, x.LevelParams, x.Type); break;
                case ExportedOpaque x: Add(x.Name, x.LevelParams, x.Type); break;
                case ExportedQuot x: Add(x.Name, x.LevelParams, x.Type); break;
                case ExportedInductive x:
                    foreach (InductiveType t in x.Types) Add(t.Name, t.LevelParams, t.Type);
                    foreach (ConstructorInfo c in x.Ctors) Add(c.Name, c.LevelParams, c.Type);
                    foreach (RecursorInfo r in x.Recs) Add(r.Name, r.LevelParams, r.Type);
                    break;
            }
        }
        AssertAcceptedFingerprints(file, fp);
        return (declaration, statement);
    }

    /// <summary>
    /// On any number of threads, of any of the constants, the gate finds the statements that
    /// hashing the whole file in order gives.
    /// </summary>
    private static void AssertAcceptedFingerprints(ExportFile file, Fingerprinter inOrder)
    {
        var constants = new List<(NameId[] LevelParams, ExprId Type, bool Positional)>();
        foreach (bool positional in new[] { false, true })
            foreach (ExportedDeclaration d in file.Declarations)
                constants.AddRange(d switch
                {
                    ExportedAxiom x => [(x.LevelParams, x.Type, positional)],
                    ExportedDefinition x => [(x.LevelParams, x.Type, positional)],
                    ExportedTheorem x => [(x.LevelParams, x.Type, positional)],
                    ExportedOpaque x => [(x.LevelParams, x.Type, positional)],
                    ExportedQuot x => [(x.LevelParams, x.Type, positional)],
                    ExportedInductive x =>
                    [
                        .. x.Types.Select(t => (t.LevelParams, t.Type, positional)),
                        .. x.Ctors.Select(c => (c.LevelParams, c.Type, positional)),
                        .. x.Recs.Select(r => (r.LevelParams, r.Type, positional)),
                    ],
                    _ => throw new InvalidOperationException("another kind of declaration"),
                });
        Fingerprint[] expected = [.. constants.Select(c => c.Positional
            ? inOrder.OfPositionalStatement(c.LevelParams, c.Type) : inOrder.OfStatement(c.LevelParams, c.Type))];

        foreach (int workers in new[] { 1, 2, 8 })
        {
            var all = new AcceptedFingerprints(file, workers);
            Assert.Equal(inOrder.RecordedCount, all.NameCount);
            Assert.Equal(expected, all.Of(constants));
        }

        // One alone: then only what it covers is hashed.
        for (int i = 0; i < constants.Count; i++)
            Assert.Equal([expected[i]], new AcceptedFingerprints(file, 2).Of([constants[i]]));
    }

    private (Dictionary<string, Fingerprint> Declaration, Dictionary<string, Fingerprint> Statement) Fingerprints(ExportText export)
        => Fingerprints(export.Write(_dir, Guid.NewGuid().ToString("N") + ".ndjson"));

    private (Dictionary<string, Fingerprint> Declaration, Dictionary<string, Fingerprint> Statement) A =>
        _a ??= Fingerprints(ExportText.FixturePath("gate-a.ndjson"));
    private (Dictionary<string, Fingerprint> Declaration, Dictionary<string, Fingerprint> Statement)? _a;

    /// <summary>
    /// The two fixtures are lean4export's closures of the same six theorems asked for in opposite
    /// orders, so the same declarations carry different indices and, where the exporter shares
    /// a term between declarations that differ only in binder names or annotations, different
    /// annotations.
    /// </summary>
    [Fact]
    public void Two_exports_of_the_same_declarations_with_different_numbering_give_the_same_fingerprints()
    {
        ExportText a = ExportText.Load("gate-a.ndjson"), b = ExportText.Load("gate-b.ndjson");
        Assert.NotEqual(a.Name("t_none"), b.Name("t_none"));
        Assert.NotEqual(a.DeclarationLine("t_none"), b.DeclarationLine("t_none"));

        var (declB, statementB) = Fingerprints(ExportText.FixturePath("gate-b.ndjson"));

        Assert.Equal(A.Declaration.Count, declB.Count);
        Assert.True(A.Declaration.Count > 30);
        foreach ((string name, Fingerprint f) in A.Declaration)
        {
            Assert.Equal(f, declB[name]);
            Assert.Equal(A.Statement[name], statementB[name]);
        }
    }

    [Fact]
    public void The_standard_axioms_have_the_pinned_statements_in_a_real_export()
    {
        foreach (string name in StandardAxioms.Names)
            Assert.Equal(StandardAxioms.Statement(name), A.Statement[name]);
    }

    [Fact]
    public void Binder_names_and_annotations_do_not_change_a_fingerprint()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        export.ReplaceEverywhere("\"binderInfo\":\"default\"", "\"binderInfo\":\"strictImplicit\"");
        export.ReplaceEverywhere("\"binderInfo\":\"implicit\"", "\"binderInfo\":\"instImplicit\"");
        for (int i = 0; i < export.Lines.Count; i++)
        {
            JsonObject o = JsonNode.Parse(export.Lines[i])!.AsObject();
            foreach (string key in new[] { "lam", "forallE" })
                if (o[key] is JsonObject binder) binder["name"] = 0;
            export.Lines[i] = o.ToJsonString();
        }

        var (declaration, statement) = Fingerprints(export);

        Assert.Equal(A.Declaration, declaration);
        Assert.Equal(A.Statement, statement);
    }

    /// <summary>One altered subterm deep inside a dependency changes the fingerprint of everything above it.</summary>
    [Fact]
    public void A_changed_dependency_changes_the_fingerprint_of_everything_that_mentions_it()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        (_, JsonObject pick) = export.Declaration("pick");
        (_, JsonObject tPropext) = export.Declaration("t_propext");
        // Any term defined earlier in the file will do: the fingerprint does not judge validity.
        pick["value"] = tPropext["value"]!.GetValue<int>();
        export.SetDeclaration("pick", "def", pick);

        var (declaration, statement) = Fingerprints(export);

        Assert.NotEqual(A.Declaration["pick"], declaration["pick"]);
        Assert.NotEqual(A.Declaration["t_choice"], declaration["t_choice"]);
        Assert.NotEqual(A.Statement["t_choice"], statement["t_choice"]);
        Assert.NotEqual(A.Declaration["Wrap"], declaration["Wrap"]);
        Assert.Equal(A.Declaration["t_none"], declaration["t_none"]);
        Assert.Equal(A.Declaration["t_propext"], declaration["t_propext"]);
    }

    [Fact]
    public void A_renamed_declaration_has_another_fingerprint_and_the_same_statement()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        export.ReplaceEverywhere("\"str\":\"t_none\"", "\"str\":\"t_other\"");

        var (declaration, statement) = Fingerprints(export);

        Assert.NotEqual(A.Declaration["t_none"], declaration["t_other"]);
        Assert.Equal(A.Statement["t_none"], statement["t_other"]);
    }

    [Fact]
    public void Renamed_universe_parameters_give_other_fingerprints()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        export.ReplaceEverywhere("\"str\":\"u\"}", "\"str\":\"w\"}");

        var (declaration, statement) = Fingerprints(export);

        Assert.NotEqual(A.Declaration["t_quot"], declaration["t_quot"]);
        Assert.NotEqual(A.Statement["t_quot"], statement["t_quot"]);
        // True.rec is universe-polymorphic in a parameter named u, so even t_none, which only
        // mentions True and True.intro, rests on a renamed parameter and must change.
        Assert.NotEqual(A.Declaration["t_none"], declaration["t_none"]);
    }

    [Fact]
    public void Hints_safety_and_kind_are_covered()
    {
        ExportText hints = ExportText.Load("gate-a.ndjson");
        (_, JsonObject pick) = hints.Declaration("pick");
        pick["hints"] = "abbrev";
        hints.SetDeclaration("pick", "def", pick);
        Assert.NotEqual(A.Declaration["pick"], Fingerprints(hints).Declaration["pick"]);

        ExportText height = ExportText.Load("gate-a.ndjson");
        (_, JsonObject pick2) = height.Declaration("pick");
        pick2["hints"] = new JsonObject { ["regular"] = 7 };
        height.SetDeclaration("pick", "def", pick2);
        Assert.NotEqual(A.Declaration["pick"], Fingerprints(height).Declaration["pick"]);

        ExportText kind = ExportText.Load("gate-a.ndjson");
        (_, JsonObject tNone) = kind.Declaration("t_none");
        tNone["hints"] = "abbrev";
        tNone["safety"] = "safe";
        kind.SetDeclaration("t_none", "def", tNone);
        Assert.NotEqual(A.Declaration["t_none"], Fingerprints(kind).Declaration["t_none"]);

        ExportText opaque = ExportText.Load("gate-a.ndjson");
        (_, JsonObject tNone2) = opaque.Declaration("t_none");
        tNone2.Remove("all");
        tNone2["isUnsafe"] = false;
        tNone2["all"] = new JsonArray(opaque.Name("t_none"));
        opaque.SetDeclaration("t_none", "opaque", tNone2);
        Assert.NotEqual(A.Declaration["t_none"], Fingerprints(opaque).Declaration["t_none"]);
    }

    // ---- literals: constants the kernel consults by name --------------------------------------

    private static string Header => ProfileFixtures.Header;

    /// <summary>
    /// <c>String : Type</c>, then <c>String.ofList</c> with the given type (or not at all, or
    /// after), then <c>s : String := "a"</c>, which mentions only <c>String</c>.
    /// </summary>
    private string StringFile(string ofListType, bool ofListFirst = true, bool withOfList = true)
    {
        var lines = new List<string>
        {
            Header,
            """{"in":1,"str":{"pre":0,"str":"String"}}""",
            """{"in":2,"str":{"pre":1,"str":"ofList"}}""",
            """{"in":3,"str":{"pre":0,"str":"s"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"strVal":"a"}""",
            """{"ie":3,"forallE":{"binderInfo":"default","body":1,"name":0,"type":1}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        };
        string ofList = $$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":{{{ofListType}}}}}""";
        string s = """{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":1,"value":2}}""";
        if (withOfList && ofListFirst) lines.Add(ofList);
        lines.Add(s);
        if (withOfList && !ofListFirst) lines.Add(ofList);
        string path = Path.Combine(_dir, Guid.NewGuid().ToString("N") + ".ndjson");
        File.WriteAllText(path, string.Join('\n', lines) + "\n");
        return path;
    }

    /// <summary>
    /// A string literal means <c>String.ofList</c> applied to its characters, whatever
    /// <c>String.ofList</c> the environment holds, though the declaration never names it. So
    /// the declaration's fingerprint covers it as the environment holds it when the
    /// declaration is checked.
    /// </summary>
    [Fact]
    public void A_string_literal_ties_the_fingerprint_to_the_string_constants_the_kernel_uses()
    {
        Fingerprint withOne = Fingerprints(StringFile("1")).Declaration["s"];
        Fingerprint withOther = Fingerprints(StringFile("3")).Declaration["s"];
        Fingerprint without = Fingerprints(StringFile("1", withOfList: false)).Declaration["s"];
        Fingerprint before = Fingerprints(StringFile("1", ofListFirst: false)).Declaration["s"];

        Assert.NotEqual(withOne, withOther);
        Assert.NotEqual(withOne, without);
        // Declared only after s, String.ofList was not there when s was checked.
        Assert.Equal(without, before);
    }

    /// <summary>
    /// A file with <c>s : String := "a"</c> after <c>U1</c> and <c>U2</c>, and <c>q : s</c> last.
    /// <c>String.ofList</c> is put at a place among them. What is <paramref name="deep"/> names U2,
    /// which names U1, and so is hashed later than what only names String.
    /// </summary>
    private string LiteralFile(int place, bool deep, string value)
    {
        var lines = new List<string>
        {
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":1}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":4}}""",
            $$$"""{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":{{{(deep ? 1 : 5)}}},"value":7}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":6}}""",
        };
        lines.Insert(place, $$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":{{{(deep ? 5 : 0)}}}}}""");
        string[] tables =
        [
            Header,
            """{"in":1,"str":{"pre":0,"str":"String"}}""",
            """{"in":2,"str":{"pre":1,"str":"ofList"}}""",
            """{"in":3,"str":{"pre":0,"str":"s"}}""",
            """{"in":4,"str":{"pre":0,"str":"U1"}}""",
            """{"in":5,"str":{"pre":0,"str":"U2"}}""",
            """{"in":6,"str":{"pre":0,"str":"q"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"strVal":"a"}""",
            """{"ie":4,"const":{"name":4,"us":[]}}""",
            """{"ie":5,"const":{"name":5,"us":[]}}""",
            """{"ie":6,"const":{"name":3,"us":[]}}""",
            value,
        ];
        string path = Path.Combine(_dir, Guid.NewGuid().ToString("N") + ".ndjson");
        File.WriteAllText(path, string.Join('\n', [.. tables, .. lines]) + "\n");
        return path;
    }

    /// <summary>
    /// The gate hashes only what a statement covers, and not in file order. A string constant that
    /// the file declares after the literal is absent for it all the same, and one declared before
    /// it is there, whichever is hashed first.
    /// </summary>
    [Theory]
    [InlineData(false, 1)]
    [InlineData(true, 3)]
    public void A_statement_covers_a_literal_with_the_string_constants_declared_before_it(bool deep, int early)
    {
        const string Literal = """{"ie":7,"strVal":"b"}""";
        Fingerprint before = Fingerprints(LiteralFile(early, deep, Literal)).Statement["q"];
        Fingerprint justBefore = Fingerprints(LiteralFile(3, deep, Literal)).Statement["q"];
        Fingerprint justAfter = Fingerprints(LiteralFile(4, deep, Literal)).Statement["q"];
        Fingerprint after = Fingerprints(LiteralFile(5, deep, Literal)).Statement["q"];

        Assert.Equal(before, justBefore);
        Assert.NotEqual(before, after);
        Assert.Equal(justAfter, after);
    }

    /// <summary>A projection names its structure, which no constant of the declaration need name.</summary>
    [Fact]
    public void A_statement_covers_the_structure_of_a_projection()
    {
        string Projection(int structure) => $$$"""{"ie":7,"proj":{"idx":0,"struct":2,"typeName":{{{structure}}}}}""";
        Fingerprint first = Fingerprints(LiteralFile(1, deep: true, Projection(4))).Statement["q"];
        Fingerprint second = Fingerprints(LiteralFile(1, deep: true, Projection(5))).Statement["q"];
        Assert.NotEqual(first, second);
    }

    [Fact]
    public void A_reference_to_a_name_not_yet_declared_never_matches_a_resolved_one()
    {
        ExportFile file = ExportReader.ReadFile(StringFile("1"), new ExportReaderOptions
        {
            RequireSequentialIndices = false,
            InternLoadedNodes = InternLoadedNodes,
        });
        var fp = new Fingerprinter(file);
        ExportedDeclaration s = file.Declarations.Single(d => file.Names.Format(d.Name) == "s");
        Fingerprint unresolved = fp.OfDeclaration(s);
        foreach (ExportedDeclaration d in file.Declarations.Where(d => !ReferenceEquals(d, s)))
            fp.Record(d, fp.OfDeclaration(d));

        Assert.NotEqual(unresolved, fp.OfDeclaration(s));
    }
}

public sealed class FingerprintTests : FingerprintTestsBase
{
    protected override bool InternLoadedNodes => false;
}

public sealed class FingerprintTests_InternedLoad : FingerprintTestsBase
{
    protected override bool InternLoadedNodes => true;
}
