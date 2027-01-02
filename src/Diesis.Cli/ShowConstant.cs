// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// Prints what the export actually says about named constants, without checking anything.
/// </summary>
/// <remarks>
/// A kernel's special cases — literal acceleration, string expansion, the <c>Nat</c>
/// operations — encode assumptions about how the library represents things, and those
/// assumptions go stale. Lean 4.33 changed <c>String</c> from a list of characters to a byte
/// array; an expansion written against the old shape produces a well-formed term that means
/// something else. Reading the declaration costs the five seconds of a parse, and guessing
/// costs a thirteen-minute run that reports the wrong conclusion.
/// </remarks>
internal static class ShowConstant
{
    public static int Run(string path, string[] names, IResourceBudget? resourceBudget = null)
    {
        ExportFile file = ExportReader.ReadFile(
            path,
            new ExportReaderOptions
            {
                ResourceBudget = resourceBudget,
                TermTableSlots = CheckExport.TermTableSlotsForTesting,
            });
        var pp = new Printer(file.Exprs, file.Names);

        var wanted = new HashSet<int>();
        foreach (string n in names)
            wanted.Add(file.Names.FromParts(n.Split('.')).Value);

        foreach (ExportedDeclaration decl in file.Declarations)
        {
            switch (decl)
            {
                case ExportedInductive ind:
                    foreach (InductiveType t in ind.Types)
                    {
                        if (!wanted.Contains(t.Name.Value)) continue;
                        Console.WriteLine($"inductive {file.Names.Format(t.Name)}");
                        Console.WriteLine($"  params {t.NumParams}  indices {t.NumIndices}  nested {t.NumNested}");
                        Console.WriteLine($"  type   {pp.Print(t.Type)}");
                        foreach (ConstructorInfo c in ind.Ctors)
                            if (c.Induct == t.Name)
                                Console.WriteLine($"  ctor   {file.Names.Format(c.Name)} " +
                                                  $"(params {c.NumParams}, fields {c.NumFields}) : {pp.Print(c.Type)}");
                    }
                    break;

                case ExportedDefinition d when wanted.Contains(d.Name.Value):
                    Console.WriteLine($"def {file.Names.Format(d.Name)}   [hint {d.Hints.Kind}]");
                    Console.WriteLine($"  type  {pp.Print(d.Type)}");
                    Console.WriteLine($"  value {pp.Print(d.Value)}");
                    break;

                case ExportedTheorem t2 when wanted.Contains(t2.Name.Value):
                    Console.WriteLine($"theorem {file.Names.Format(t2.Name)}");
                    Console.WriteLine($"  type  {pp.Print(t2.Type)}");
                    break;

                case ExportedAxiom a when wanted.Contains(a.Name.Value):
                    Console.WriteLine($"axiom {file.Names.Format(a.Name)} : {pp.Print(a.Type)}");
                    break;

                case ExportedOpaque o when wanted.Contains(o.Name.Value):
                    Console.WriteLine($"opaque {file.Names.Format(o.Name)} : {pp.Print(o.Type)}");
                    break;
            }
        }

        return 0;
    }
}
