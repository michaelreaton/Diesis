using System;
using System.Collections.Generic;
using System.Diagnostics;
using LeanSharp;
using LeanSharp.Load;

namespace LeanSharp.Bench;

/// <summary>
/// Drives the kernel over a real Lean export and reports what it was able to verify.
/// </summary>
/// <remarks>
/// <para>
/// M1 has no inductive types, constructors or recursors, so their exported types are admitted
/// as <b>axioms</b> rather than checked. This is deliberate and is made visible rather than
/// glossed: a theorem checked in this mode has had its proof term genuinely verified, but
/// against assumed inductive machinery, and the axiom closure says exactly that.
/// </para>
/// <para>
/// When M2 lands and inductives are checked for real, those constants stop being axioms and
/// disappear from every closure. The size of the closure is therefore a live measure of how
/// much is still taken on trust — which is the honest way to report partial progress.
/// </para>
/// </remarks>
public static class CheckExport
{
    public static int Run(string path, int reportTop)
    {
        Console.WriteLine($"Reading {path} ...");
        var swRead = Stopwatch.StartNew();
        ExportFile file = ExportReader.ReadFile(path);
        swRead.Stop();

        Console.WriteLine($"  exporter {file.Metadata.ExporterName} {file.Metadata.ExporterVersion}, " +
                          $"format {file.Metadata.FormatVersion}, lean {file.Metadata.LeanVersion}");
        Console.WriteLine($"  {file.Declarations.Count:N0} declarations, {file.Exprs.Count:N0} terms, " +
                          $"{file.Names.Count:N0} names, {file.Levels.Count:N0} levels in {swRead.Elapsed.TotalSeconds:F1}s");
        Console.WriteLine();

        var env = new Env();
        var tc = new TypeChecker(env, file.Exprs);

        // Nat and String literals are typed at these constants. FromParts interns, so this
        // resolves to the ids the export already created rather than making new ones.
        tc.SetLiteralTypes(file.Names.FromParts("Nat"), file.Names.FromParts("String"));

        int assumed = 0, checkedOk = 0, failed = 0, budget = 0;
        var failures = new List<(string Name, string Reason)>();
        var checkedTheorems = new List<NameId>();

        var sw = Stopwatch.StartNew();

        foreach (ExportedDeclaration decl in file.Declarations)
        {
            try
            {
                switch (decl)
                {
                    case ExportedAxiom ax:
                        tc.AddDeclaration(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null);
                        assumed++;
                        break;

                    case ExportedTheorem thm:
                        tc.AddDeclaration(ConstantKind.Theorem, thm.Name, thm.LevelParams, thm.Type, thm.Value);
                        checkedOk++;
                        checkedTheorems.Add(thm.Name);
                        break;

                    case ExportedDefinition def:
                        tc.AddDeclaration(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value,
                            def.Hints.Kind switch
                            {
                                ReducibilityHintKind.Opaque => ReducibilityKind.Opaque,
                                ReducibilityHintKind.Abbrev => ReducibilityKind.Abbrev,
                                _ => ReducibilityKind.Regular,
                            });
                        checkedOk++;
                        break;

                    case ExportedOpaque op:
                        tc.AddDeclaration(ConstantKind.Opaque, op.Name, op.LevelParams, op.Type, op.Value,
                            ReducibilityKind.Opaque);
                        checkedOk++;
                        break;

                    case ExportedQuot q:
                        tc.AddDeclaration(ConstantKind.Quot, q.Name, q.LevelParams, q.Type, null);
                        assumed++;
                        break;

                    case ExportedInductive ind:
                        // Not checked at M1: admitted as assumptions, and reported as such.
                        foreach (InductiveType t in ind.Types)
                        {
                            tc.AddDeclaration(ConstantKind.Axiom, t.Name, t.LevelParams, t.Type, null);
                            assumed++;
                        }
                        foreach (ConstructorInfo c in ind.Ctors)
                        {
                            tc.AddDeclaration(ConstantKind.Axiom, c.Name, c.LevelParams, c.Type, null);
                            assumed++;
                        }
                        foreach (RecursorInfo rc in ind.Recs)
                        {
                            tc.AddDeclaration(ConstantKind.Axiom, rc.Name, rc.LevelParams, rc.Type, null);
                            assumed++;
                        }
                        break;
                }
            }
            catch (BudgetExceededException)
            {
                budget++;
            }
            catch (TypeCheckException ex)
            {
                failed++;

                Categorize(ex.Message);
                if (failures.Count < reportTop)
                    failures.Add((file.Names.Format(decl.Name), Truncate(ex.Message)));
            }
            catch (InvalidOperationException ex)
            {
                failed++;

                Categorize(ex.Message);
                if (failures.Count < reportTop)
                    failures.Add((file.Names.Format(decl.Name), Truncate(ex.Message)));
            }
        }

        sw.Stop();

        int total = assumed + checkedOk + failed + budget;
        Console.WriteLine($"Checked   {checkedOk,7:N0}   definitions, theorems and opaques verified");
        Console.WriteLine($"Assumed   {assumed,7:N0}   axioms, quotients, and inductive machinery (M2)");
        Console.WriteLine($"Failed    {failed,7:N0}");
        Console.WriteLine($"Budget    {budget,7:N0}   exceeded their fuel");
        Console.WriteLine($"Total     {total,7:N0}   in {sw.Elapsed.TotalSeconds:F1}s " +
                          $"({total / Math.Max(sw.Elapsed.TotalSeconds, 1e-9):N0}/s)");
        Console.WriteLine();

        if (_categories.Count > 0)
        {
            // Grouped rather than listed. With no iota reduction the failures cascade --
            // one unchecked declaration makes every dependent report an unknown constant --
            // so a raw list is mostly noise and the shape is what carries information.
            Console.WriteLine("Failures by cause:");
            var ordered = new List<KeyValuePair<string, int>>(_categories);
            ordered.Sort((x, y) => y.Value.CompareTo(x.Value));
            foreach ((string cause, int n) in ordered)
                Console.WriteLine($"  {n,7:N0}  {cause}");
            Console.WriteLine();

            Console.WriteLine($"Examples:");
            foreach ((string name, string reason) in failures)
                Console.WriteLine($"  {name,-38} {reason}");
            Console.WriteLine();
        }

        // A concrete end-to-end result: one real theorem, with what it rests on.
        if (checkedTheorems.Count > 0)
        {
            NameId sample = checkedTheorems[checkedTheorems.Count / 2];
            NameId[] closure = env.AxiomClosure(file.Exprs, sample);
            Console.WriteLine($"Sample verified theorem: {file.Names.Format(sample)}");
            Console.WriteLine($"  axiom closure: {closure.Length} constants");
            int shown = 0;
            foreach (NameId n in closure)
            {
                if (shown++ >= 8) { Console.WriteLine("    ..."); break; }
                Console.WriteLine($"    {file.Names.Format(n)}");
            }
        }

        return failed == 0 ? 0 : 1;
    }

    private static readonly Dictionary<string, int> _categories = [];

    private static void Categorize(string message)
    {
        string cause = message switch
        {
            _ when message.Contains("projections require", StringComparison.Ordinal)
                => "structure projection (needs inductives, M2)",
            _ when message.Contains("Unknown constant", StringComparison.Ordinal)
                => "depends on a declaration that failed earlier (cascade)",
            _ when message.Contains("wrong type", StringComparison.Ordinal)
                => "argument type mismatch (usually a missing iota reduction, M2)",
            _ when message.Contains("non-function type", StringComparison.Ordinal)
                => "applied a non-function (usually a missing iota reduction, M2)",
            _ when message.Contains("Expected a type", StringComparison.Ordinal)
                => "expected a type",
            _ when message.Contains("does not have its declared type", StringComparison.Ordinal)
                => "value does not match declared type",
            _ => "other",
        };

        _categories[cause] = _categories.TryGetValue(cause, out int n) ? n + 1 : 1;
    }

    private static string Truncate(string s)
        => s.Length <= 76 ? s : s[..76] + "...";
}
