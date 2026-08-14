using System;
using System.Collections.Generic;
using System.IO;
using LeanSharp;
using LeanSharp.Load;

namespace LeanSharp.Cli;

/// <summary>
/// Prints the export metadata needed to implement a mutual inductive recursor, without checking it.
/// </summary>
public static class ShowInductiveBlock
{
    public static int Run(string path, string member, IResourceBudget? resourceBudget = null)
    {
        ExportFile file = ExportReader.ReadFile(
            path,
            new ExportReaderOptions { ResourceBudget = resourceBudget });
        return Write(file, member, Console.Out, Console.Error);
    }

    /// <summary>Writes one deterministic block report, returning one when the requested member is absent.</summary>
    public static int Write(ExportFile file, string member, TextWriter output, TextWriter error)
    {
        ArgumentNullException.ThrowIfNull(file);
        ArgumentNullException.ThrowIfNull(member);
        ArgumentNullException.ThrowIfNull(output);
        ArgumentNullException.ThrowIfNull(error);

        NameId wanted = file.Names.FromParts(member.Split('.'));
        ExportedInductive? block = null;
        bool foundNonInductive = false;

        foreach (ExportedDeclaration declaration in file.Declarations)
        {
            if (declaration.Name == wanted && declaration is not ExportedInductive)
                foundNonInductive = true;

            if (declaration is not ExportedInductive inductive)
                continue;

            foreach (InductiveType type in inductive.Types)
            {
                if (type.Name != wanted) continue;
                block = inductive;
                break;
            }

            if (block is not null) break;
        }

        if (block is null)
        {
            error.WriteLine(foundNonInductive
                ? $"error: '{member}' is not an inductive member"
                : $"error: inductive member '{member}' was not found");
            return 1;
        }

        output.WriteLine($"inductive-block {member}");
        output.WriteLine($"members {block.Types.Length}  constructors {block.Ctors.Length}  recursors {block.Recs.Length}");

        MotiveShapeExtraction familyExtraction =
            NestedTypeFormerExtractor.ExtractFamily(block, file.Exprs);
        if (!familyExtraction.IsValid)
        {
            error.WriteLine($"error: inductive block '{member}' motive shape " +
                $"{familyExtraction.Failure}: {familyExtraction.Detail}");
            return 1;
        }

        for (int i = 0; i < block.Types.Length; i++)
        {
            InductiveType type = block.Types[i];
            output.WriteLine($"member[{i}] {file.Names.Format(type.Name)}: " +
                $"numParams {type.NumParams}  numIndices {type.NumIndices}  numNested {type.NumNested}  " +
                $"all {FormatNames(file, type.All)}  ctors {FormatNames(file, type.Ctors)}");
        }

        for (int i = 0; i < block.Ctors.Length; i++)
        {
            ConstructorInfo ctor = block.Ctors[i];
            output.WriteLine($"ctor[{i}] {file.Names.Format(ctor.Name)}: owner {file.Names.Format(ctor.Induct)}  " +
                $"cidx {ctor.Cidx}  numParams {ctor.NumParams}  numFields {ctor.NumFields}");
        }

        int pairs = Math.Min(block.Types.Length, block.Recs.Length);
        for (int i = 0; i < pairs; i++)
            output.WriteLine($"pair[{i}] member {file.Names.Format(block.Types[i].Name)}  recursor {file.Names.Format(block.Recs[i].Name)}");

        for (int i = 0; i < block.Recs.Length; i++)
        {
            RecursorInfo recursor = block.Recs[i];
            output.WriteLine($"recursor[{i}] {file.Names.Format(recursor.Name)}: " +
                $"numParams {recursor.NumParams}  numIndices {recursor.NumIndices}  " +
                $"numMotives {recursor.NumMotives}  numMinors {recursor.NumMinors}  k {recursor.K.ToString().ToLowerInvariant()}  " +
                $"all {FormatNames(file, recursor.All)}");

            var printer = new Printer(file.Exprs, file.Names);
            foreach (MotiveShapeSpec motive in familyExtraction.Motives)
            {
                string kind = motive.IsAuxiliary ? "auxiliary" : "primary";
                output.WriteLine($"  motive[{motive.Ordinal}] {kind}  indices {motive.IndexCount}  " +
                    $"major {printer.Print(motive.MajorType)}");
            }

            if (familyExtraction.NestedTypeFormers.Length > 0)
                foreach (MinorShapeSpec minor in familyExtraction.Minors)
                    output.WriteLine($"  minor[{minor.Ordinal}] {file.Names.Format(minor.Name)}  " +
                        $"type {printer.Print(minor.Type)}");

            for (int j = 0; j < recursor.Rules.Length; j++)
            {
                RecursorRule rule = recursor.Rules[j];
                output.WriteLine($"  rule[{j}] ctor {file.Names.Format(rule.Ctor)}  nfields {rule.NFields}");
            }
        }

        var shapePrinter = new Printer(file.Exprs, file.Names);
        var certificates = new Dictionary<int, NestedContainerCertificate>();
        foreach (NestedTypeFormerSpec nested in familyExtraction.NestedTypeFormers)
        {
            NameId container = HeadConstant(file.Exprs, nested.MajorType);
            ExportedInductive? containerFamily = FindInductive(file, container);
            if (containerFamily is null)
            {
                output.WriteLine($"certificate[{nested.Ordinal}] uncertified  container declaration not found");
                continue;
            }

            NestedContainerCertification certification =
                NestedContainerCertificateExtractor.Certify(nested, containerFamily, file.Exprs, file.Names);
            if (!certification.IsCertified)
            {
                output.WriteLine($"certificate[{nested.Ordinal}] uncertified  " +
                    $"{certification.Failure}: {certification.Detail}");
                continue;
            }

            NestedContainerCertificate certificate = certification.Certificate!;
            certificates[nested.Ordinal] = certificate;
            output.WriteLine($"certificate[{nested.Ordinal}] {certificate.Kind}  " +
                $"element {shapePrinter.Print(certificate.ElementType)}  " +
                $"recursor {file.Names.Format(certificate.Recursor)}");
        }

        if (certificates.Count == familyExtraction.NestedTypeFormers.Length
            && certificates.Count > 0)
        {
            NestedRecursorPlanning planning =
                NestedRecursorPlanner.Build(block, familyExtraction, certificates, file.Exprs, file.Names);
            if (!planning.IsValid)
            {
                output.WriteLine($"virtual-plan invalid  {planning.Failure}: {planning.Detail}");
            }
            else
            {
                NestedRecursorPlan plan = planning.Plan!;
                foreach (NestedVirtualMemberPlan virtualMember in plan.Members)
                    output.WriteLine($"virtual-member[{virtualMember.MotiveOrdinal}] " +
                        $"recursor {file.Names.Format(virtualMember.Recursor)}  " +
                        $"cases {virtualMember.Cases.Length}");
                foreach (NestedCasePlan casePlan in plan.GlobalCases)
                {
                    var edges = new List<string>(casePlan.RecursiveEdges.Length);
                    foreach (NestedRecursiveEdge edge in casePlan.RecursiveEdges)
                        edges.Add($"{edge.FieldIndex}->{edge.TargetMotiveOrdinal}");
                    output.WriteLine($"virtual-case[{casePlan.MinorOrdinal}] " +
                        $"{file.Names.Format(casePlan.Constructor)}  fields {casePlan.FieldCount}  " +
                        $"recursive [{string.Join(", ", edges)}]");
                }
            }
        }

        if (block.Types.Length != block.Recs.Length)
            output.WriteLine($"pairing-warning members {block.Types.Length} != recursors {block.Recs.Length}; pair entries cover shared export-order positions only");

        return 0;
    }

    private static string FormatNames(ExportFile file, NameId[] names)
    {
        if (names.Length == 0) return "[]";

        var result = new List<string>(names.Length);
        foreach (NameId name in names)
            result.Add(file.Names.Format(name));
        return "[" + string.Join(", ", result) + "]";
    }

    private static NameId HeadConstant(ExprArena arena, ExprId expression)
    {
        while (arena.Kind(expression) == ExprKind.App)
            expression = arena.AppFn(expression);
        return arena.Kind(expression) == ExprKind.Const ? arena.ConstName(expression) : NameId.Anonymous;
    }

    private static ExportedInductive? FindInductive(ExportFile file, NameId member)
    {
        if (member.IsAnonymous) return null;
        foreach (ExportedDeclaration declaration in file.Declarations)
        {
            if (declaration is not ExportedInductive family) continue;
            foreach (InductiveType type in family.Types)
                if (type.Name == member) return family;
        }
        return null;
    }
}
