// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using Diesis.Cli;
using Diesis.Load;

namespace Diesis.Tests;

/// <summary>
/// Lean 4.36's own declarations of every built-in, admitted by the kernel the way the driver
/// admits a file, so that a test can compute with the built-ins as Lean defines them.
/// </summary>
/// <remarks>
/// <para>
/// <c>tests/fixtures/lean-4.36-builtins.ndjson.gz</c> is the part of Lean 4.36.0's <c>Init</c>
/// export (lean4export 3.1.0) that the built-ins depend on: <c>Nat</c>, <c>Bool</c>, the
/// arithmetic, <c>Char.ofNat</c>, <c>String.ofList</c>, the four annotation gadgets and every
/// declaration they mention, 464 in all, in the file's order and with the file's own records.
/// Lean's core library is Apache-2.0, as Diesis is. Nothing in it is edited: it shows that the
/// checks in <c>TypeChecker.Builtins.cs</c> admit the declarations Lean itself gives.
/// </para>
/// <para>
/// Each call reads and checks the whole file afresh, which takes about a second.
/// </para>
/// </remarks>
internal sealed class LeanCorePrelude
{
    private const string Resource = "lean-4.36-builtins.ndjson.gz";

    private LeanCorePrelude(ExportFile file, Env env, TypeChecker tc)
    {
        File = file;
        Env = env;
        Tc = tc;
    }

    public ExportFile File { get; }
    public Env Env { get; }
    public TypeChecker Tc { get; }
    public NameTable Names => File.Names;
    public ExprArena Arena => File.Exprs;
    public LevelArena Levels => File.Levels;

    /// <summary>The export text, decompressed.</summary>
    public static string Text() => LeanProfile.Renovated ? ProfileFixtures.Read438("all") : ResourceText(Resource);

    /// <summary>
    /// The same part of Lean 4.34's library, decompressed: <c>tests/fixtures/lean-4.34-builtins.ndjson.gz</c>,
    /// 443 declarations taken unedited from the Arena's <c>navier-stokes-euler</c> export (Lean
    /// 4.34.0-rc2, lean4export 3.1.0). That project uses neither <c>Nat.lor</c> nor
    /// <c>Nat.xor</c>, so it declares 22 of the 24 built-ins. In Lean 4.34 <c>Decidable</c> has the constructors
    /// <c>isFalse</c> and <c>isTrue</c> where Lean 4.36 has one, <c>Decidable.intro</c>, so
    /// <c>Nat.decLe</c>, <c>Nat.decEq</c> and <c>decide</c> are built differently.
    /// </summary>
    public static string Lean434Text() => ResourceText("lean-4.34-builtins.ndjson.gz");

    private static string ResourceText(string resource)
    {
        using Stream compressed = typeof(LeanCorePrelude).Assembly.GetManifestResourceStream(resource)
            ?? throw new InvalidOperationException($"The test assembly carries no resource {resource}.");
        using var text = new StreamReader(new GZipStream(compressed, CompressionMode.Decompress));
        return LeanProfile.Renovated ? text.ReadToEnd() : ProfileFixtures.ForBuild(text.ReadToEnd());
    }

    /// <summary>Reads the fixture and admits every declaration in it, built-ins reserved first.</summary>
    public static LeanCorePrelude Load(bool useValueChecker = true)
    {
        string path = Path.Combine(Path.GetTempPath(), $"diesis-prelude-{Guid.NewGuid():N}.ndjson");
        ExportFile file;
        try
        {
            System.IO.File.WriteAllText(path, Text());
            file = ExportReader.ReadFile(path, new ExportReaderOptions { RequireSequentialIndices = false });
        }
        finally
        {
            System.IO.File.Delete(path);
        }

        var env = new Env();
        var tc = new TypeChecker(env, file.Exprs) { UseValueChecker = useValueChecker };
        tc.ReserveBuiltins(CheckExport.BuiltinNamesOf(file.Names));
        tc.EagerReduce = file.Names.FromParts("eagerReduce");
        var quot = new QuotNames(
            Quot: file.Names.FromParts("Quot"),
            Mk: file.Names.FromParts("Quot", "mk"),
            Lift: file.Names.FromParts("Quot", "lift"),
            Ind: file.Names.FromParts("Quot", "ind"),
            Eq: file.Names.FromParts("Eq"),
            EqRefl: file.Names.FromParts("Eq", "refl"));

        foreach (ExportedDeclaration decl in file.Declarations)
        {
            switch (decl)
            {
                case ExportedAxiom ax:
                    tc.AddDeclaration(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null);
                    break;
                case ExportedTheorem thm:
                    tc.AddDeclaration(ConstantKind.Theorem, thm.Name, thm.LevelParams, thm.Type, thm.Value);
                    break;
                case ExportedDefinition def:
                    tc.AddDeclaration(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value,
                        def.Hints.Kind switch
                        {
                            ReducibilityHintKind.Opaque => ReducibilityKind.Opaque,
                            ReducibilityHintKind.Abbrev => ReducibilityKind.Abbrev,
                            _ => ReducibilityKind.Regular,
                        },
                        def.Hints.Kind == ReducibilityHintKind.Regular ? def.Hints.Height : null);
                    break;
                case ExportedOpaque op:
                    tc.AddDeclaration(ConstantKind.Opaque, op.Name, op.LevelParams, op.Type, op.Value,
                        ReducibilityKind.Opaque);
                    break;
                case ExportedQuot q:
                    tc.AddQuot(quot, (QuotConstant)(int)q.Kind, q.Name, q.LevelParams, q.Type);
                    break;
                case ExportedInductive ind:
                {
                    CheckExport.GeneratedFamilyPlan plan = CheckExport.BuildFamilyPlan(ind, file.Names);
                    InductiveDecl[] declarations = plan.Declarations;
                    tc.MotiveUniverse =
                        plan.Recursors[0] is { } stated
                        && stated.LevelParams.Length > declarations[0].LevelParams.Length
                            ? stated.LevelParams[0]
                            : file.Names.FromParts("u");
                    NameId first = declarations[0].Name;
                    tc.AddInductiveFamily(declarations, plan.RecursorNames,
                        k => file.Names.Str(first, "rec_" + k.ToString(CultureInfo.InvariantCulture)));
                    break;
                }
                default:
                    throw new InvalidOperationException($"Unexpected declaration {decl.GetType().Name}.");
            }
        }

        return new LeanCorePrelude(file, env, tc);
    }

    public NameId N(params string[] parts) => Names.FromParts(parts);
    public ExprId C(params string[] parts) => Arena.Const(N(parts), ReadOnlySpan<LevelId>.Empty);
}
