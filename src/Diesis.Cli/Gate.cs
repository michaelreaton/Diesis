using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text.Json;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// What a run of <c>--check-export</c> with gate options does besides checking: fingerprints,
/// admission from a manifest, the policy on the named targets, and the reports.
/// </summary>
/// <remarks>
/// <para>
/// The kernel's verdict comes first and the policy only after it: a file that is rejected or
/// declined keeps exit 1 or 2 whatever the policy says. Only when the kernel accepted every
/// declaration is the policy judged, and a policy failure exits
/// <see cref="CheckExport.ExitRefused"/> (3) with the verdict line <c>VERDICT   refused</c>,
/// never <c>accepted</c>.
/// </para>
/// </remarks>
internal sealed class Gate
{
    private readonly GateOptions _options;
    private readonly ManifestFile? _manifest;
    private readonly string _exportPath;
    private ExportFile? _file;
    private Env? _env;
    private TypeChecker? _tc;
    private Fingerprinter? _fingerprints;
    private Fingerprint _current;
    private bool _haveCurrent;
    private readonly Stopwatch _fingerprintTime = new();

    private Gate(GateOptions options, ManifestFile? manifest, string exportPath)
    {
        _options = options;
        _manifest = manifest;
        _exportPath = exportPath;
    }

    /// <summary>Declarations admitted from the manifest without being checked.</summary>
    public int AdmittedFromManifest { get; private set; }

    /// <summary>
    /// Loads and verifies the manifest, if any. Returns null and an exit status when the run
    /// cannot go ahead.
    /// </summary>
    public static Gate? Prepare(GateOptions options, string exportPath, out int exit)
    {
        exit = CheckExport.ExitAccepted;
        ManifestFile? manifest = null;
        if (options.ManifestPath is { } manifestPath)
        {
            try
            {
                manifest = ManifestFile.Load(manifestPath, options.ManifestSha256!.Value);
            }
            catch (ManifestFile.RefusedException ex)
            {
                Console.WriteLine($"REFUSED   the manifest {manifestPath} cannot be used: {ex.Message}");
                exit = CheckExport.ExitRefused;
                WriteBareReport(options, CheckExport.ExitRefused, ex.Message);
                return null;
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
            {
                exit = CheckExport.ReportNoInput(manifestPath, ex, Console.Error);
                return null;
            }
        }

        if (options.WriteManifestPath is not null)
        {
            // The identity must be known before anything is checked, so a run that cannot
            // write the manifest it was asked for fails now and not after an hour.
            _ = KernelIdentity.Value;
        }

        return new Gate(options, manifest, exportPath);
    }

    /// <summary>Called once the export is read and before anything is checked.</summary>
    public void Attach(ExportFile file, Env env, TypeChecker tc)
    {
        _file = file;
        _env = env;
        _tc = tc;
        _fingerprintTime.Start();
        _fingerprints = new Fingerprinter(file);
        _fingerprintTime.Stop();
        if (_manifest is not null)
            Console.WriteLine($"  manifest {_options.ManifestPath}: {_manifest.Entries.Count:N0} fingerprints, " +
                              $"SHA-256 {_manifest.FileSha256.ToHex()}, written for {_manifest.ExportName}");
    }

    /// <summary>
    /// Computes the declaration's fingerprint and, when the manifest lists it and it is a
    /// definition, theorem, opaque constant or axiom, admits it without checking. True when it
    /// was admitted; false when the caller must check it.
    /// </summary>
    public bool TryAdmit(ExportedDeclaration declaration)
    {
        _fingerprintTime.Start();
        _current = _fingerprints!.OfDeclaration(declaration);
        _fingerprintTime.Stop();
        _haveCurrent = true;

        if (_manifest is null || !_manifest.Entries.Contains(_current)) return false;

        // A built-in is always checked. The kernel computes with a built-in only after the
        // check that its declaration is the one Lean's core library gives, and that check is
        // part of admitting it in full; a built-in taken from the manifest would sit in the
        // environment unused, and every numeral above it would be computed by unfolding.
        if (declaration is ExportedAxiom or ExportedTheorem or ExportedDefinition or ExportedOpaque
            && _tc!.IsReservedName(declaration.Name))
            return false;

        switch (declaration)
        {
            case ExportedAxiom ax:
                _tc!.AdmitPreverified(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null, ReducibilityKind.Regular, null);
                break;
            case ExportedTheorem thm:
                _tc!.AdmitPreverified(ConstantKind.Theorem, thm.Name, thm.LevelParams, thm.Type, thm.Value, ReducibilityKind.Regular, null);
                break;
            case ExportedDefinition def:
                _tc!.AdmitPreverified(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value,
                    def.Hints.Kind switch
                    {
                        ReducibilityHintKind.Opaque => ReducibilityKind.Opaque,
                        ReducibilityHintKind.Abbrev => ReducibilityKind.Abbrev,
                        _ => ReducibilityKind.Regular,
                    },
                    def.Hints.Kind == ReducibilityHintKind.Regular ? def.Hints.Height : null);
                break;
            case ExportedOpaque op:
                _tc!.AdmitPreverified(ConstantKind.Opaque, op.Name, op.LevelParams, op.Type, op.Value, ReducibilityKind.Opaque, null);
                break;
            default:
                // Inductive and quotient declarations are always checked: the kernel derives
                // its recursors and reduction rules from them, and that is not skipped.
                return false;
        }

        AdmittedFromManifest++;
        return true;
    }

    /// <summary>Called after a declaration has been admitted, checked or not.</summary>
    public void Admitted(ExportedDeclaration declaration)
    {
        if (!_haveCurrent) return;
        _fingerprints!.Record(declaration, _current);
        _haveCurrent = false;
    }

    // ---- the end of the run -----------------------------------------------------------------

    private sealed record TargetResult(
        string Name,
        bool Found,
        string? Kind,
        ExpectedKind Expected,
        Fingerprint? Statement,
        Fingerprint? ExpectedStatement,
        IReadOnlyList<string> Axioms,
        IReadOnlyList<string> Disallowed,
        IReadOnlyList<string> Failures);

    private sealed record AllowedResult(string Name, string PinnedBy, Fingerprint Pinned, bool Present, Fingerprint? Actual, bool Ok);

    /// <summary>
    /// Judges the policy, prints the gate report and the verdict line, writes the JSON report
    /// and the manifest when asked, and returns the exit status.
    /// </summary>
    public int Conclude(int kernelExit, string kernelLine, int checkedCount, int assumed, int failed, int declined, int notReached)
    {
        ExportFile file = _file!;
        var failures = new List<string>();
        var targets = new List<TargetResult>();
        var allowed = new List<AllowedResult>();
        bool judged = kernelExit == CheckExport.ExitAccepted;

        Console.WriteLine();
        Console.WriteLine("Gate");
        Console.WriteLine($"  fingerprints {Fingerprinter.Scheme}: {_fingerprints!.RecordedCount:N0} names, " +
                          $"{_fingerprintTime.Elapsed.TotalSeconds:F1}s");
        if (_options.StatementScheme == "v2")
            Console.WriteLine("  statement scheme v2 (universe parameters by position)");
        if (_manifest is not null)
            Console.WriteLine($"  manifest: {AdmittedFromManifest:N0} declarations admitted without checking, " +
                              $"{checkedCount + assumed:N0} checked");

        if (judged)
        {
            var allowedIds = new HashSet<int>();
            var badStatement = new HashSet<int>();
            if (_options.AllowedAxioms is { } list)
            {
                foreach ((string name, Fingerprint? pin) in list)
                {
                    Fingerprint pinned = pin ?? StandardAxioms.Statement(name);
                    string by = pin is null ? "standard" : "explicit";
                    if (!LeanName.TryParse(file.Names, name, out NameId id))
                    {
                        failures.Add($"the allowed axiom '{name}' is not a well-formed name");
                        continue;
                    }
                    allowedIds.Add(id.Value);
                    ConstantInfo? info = _env!.Find(id);
                    if (info is null || info.Kind != ConstantKind.Axiom)
                    {
                        allowed.Add(new AllowedResult(name, by, pinned, false, null, true));
                        continue;
                    }
                    Fingerprint actual = _fingerprints.OfStatement(info.LevelParams, info.Type);
                    bool ok = actual == pinned;
                    if (!ok)
                    {
                        badStatement.Add(id.Value);
                        failures.Add($"the axiom {name} is allowed by name, but its statement {actual.ToHex()} is not the pinned {pinned.ToHex()}");
                    }
                    allowed.Add(new AllowedResult(name, by, pinned, true, actual, ok));
                }
            }

            var constructors = new Dictionary<int, NameId[]>();
            foreach (ExportedDeclaration d in file.Declarations)
                if (d is ExportedInductive family)
                    foreach (InductiveType t in family.Types) constructors[t.Name.Value] = t.Ctors;
            var deps = new AxiomDependencies(_env!, file.Exprs, constructors);

            var names = new List<(string Text, NameId? Id)>();
            var seen = new HashSet<int>();
            foreach (string text in _options.Targets)
            {
                if (LeanName.TryParse(file.Names, text, out NameId id)) { names.Add((text, id)); seen.Add(id.Value); }
                else names.Add((text, null));
            }
            if (_options.AllTheorems)
            {
                bool foundTheorem = false;
                foreach (ExportedDeclaration d in file.Declarations)
                {
                    if (d is not ExportedTheorem thm) continue;
                    foundTheorem = true;
                    if (seen.Add(thm.Name.Value))
                        names.Add((LeanName.Format(file.Names, thm.Name), thm.Name));
                }
                if (!foundTheorem) failures.Add("--all-theorems found no theorems in the export");
            }

            foreach ((string text, NameId? maybeId) in names)
            {
                ExpectedKind expected = _options.ExpectedKinds.TryGetValue(text, out ExpectedKind k) ? k : ExpectedKind.Theorem;
                Fingerprint? expectedStatement = _options.ExpectedStatements.TryGetValue(text, out Fingerprint s) ? s : null;
                var why = new List<string>();
                ConstantInfo? info = maybeId is { } id0 ? _env!.Find(id0) : null;
                if (info is null)
                {
                    why.Add(maybeId is null ? "is not a well-formed name" : "is not declared in the export");
                    targets.Add(new TargetResult(text, false, null, expected, null, expectedStatement, [], [], why));
                    failures.Add($"{text} {why[0]}");
                    continue;
                }

                NameId id = maybeId!.Value;
                string kind = KindText(info.Kind);
                if (expected != ExpectedKind.Any && !Matches(expected, info.Kind))
                    why.Add($"is {Article(kind)} {kind}, not {Article(KindText(expected))} {KindText(expected)}");

                Fingerprint statement = _options.StatementScheme == "v2"
                    ? _fingerprints.OfPositionalStatement(info.LevelParams, info.Type)
                    : _fingerprints.OfStatement(info.LevelParams, info.Type);
                if (expectedStatement is { } want && want != statement)
                    why.Add($"states {statement.ToHex()}, not the expected {want.ToHex()}");

                var axiomIds = deps.Of(id).ToList();
                var axiomNames = axiomIds.Select(a => LeanName.Format(file.Names, a)).OrderBy(n => n, StringComparer.Ordinal).ToList();
                var disallowed = new List<string>();
                if (_options.AllowedAxioms is not null)
                {
                    foreach (NameId a in axiomIds)
                    {
                        if (!allowedIds.Contains(a.Value))
                            disallowed.Add(LeanName.Format(file.Names, a));
                        else if (badStatement.Contains(a.Value))
                            disallowed.Add(LeanName.Format(file.Names, a) + " (statement is not the pinned one)");
                    }
                    disallowed.Sort(StringComparer.Ordinal);
                    if (disallowed.Count > 0)
                        why.Add($"depends on {(disallowed.Count == 1 ? "an axiom" : "axioms")} not allowed: {string.Join(", ", disallowed)}");
                }

                foreach (string w in why) failures.Add($"{text} {w}");
                targets.Add(new TargetResult(text, true, kind, expected, statement, expectedStatement, axiomNames, disallowed, why));
            }

            foreach (TargetResult t in targets)
            {
                Console.WriteLine($"  target {t.Name}");
                if (t.Found)
                {
                    Console.WriteLine($"    kind       {t.Kind}");
                    Console.WriteLine($"    statement  {t.Statement!.Value.ToHex()}");
                    Console.WriteLine($"    axioms     {(t.Axioms.Count == 0 ? "(none)" : string.Join(", ", t.Axioms))}");
                }
                if (t.Failures.Count == 0) Console.WriteLine("    ok");
                foreach (string f in t.Failures) Console.WriteLine($"    REFUSED: {t.Name} {f}");
            }
            foreach (AllowedResult a in allowed)
                Console.WriteLine($"  allowed axiom {a.Name}: " +
                                  (!a.Present ? "not in the export" : a.Ok ? $"statement is the {a.PinnedBy} pin" : $"statement {a.Actual!.Value.ToHex()} is not the {a.PinnedBy} pin {a.Pinned.ToHex()}"));
            foreach (string f in failures.Where(f => targets.All(t => !f.StartsWith(t.Name + " ", StringComparison.Ordinal))))
                Console.WriteLine($"  REFUSED: {f}");
        }
        else
        {
            Console.WriteLine("  policy not judged: the kernel did not accept every declaration");
        }

        // The manifest records only what this run checked, and only when it accepted the file.
        Fingerprint? written = null;
        string exportSha = "";
        if (_options.WriteManifestPath is not null || _options.JsonPath is not null)
            exportSha = FileDigest.Of(_exportPath).ToHex();
        if (_options.WriteManifestPath is { } manifestOut)
        {
            if (kernelExit == CheckExport.ExitAccepted)
            {
                written = ManifestFile.Write(manifestOut, _fingerprints.RecordedDeclarations(),
                    Path.GetFileName(_exportPath), exportSha, file.Metadata.LeanVersion);
                Console.WriteLine($"  manifest written to {manifestOut}: {_fingerprints.RecordedDeclarations().Count:N0} fingerprints, SHA-256 {written.Value.ToHex()}");
            }
            else
            {
                Console.WriteLine("  manifest not written: the kernel did not accept every declaration");
            }
        }

        int exit = kernelExit;
        string line = kernelLine;
        if (judged)
        {
            string counted = _manifest is null
                ? "every declaration was checked"
                : $"{checkedCount + assumed:N0} declarations checked and {AdmittedFromManifest:N0} admitted from the manifest {_manifest.FileSha256.ToHex()}";
            if (failures.Count > 0)
            {
                exit = CheckExport.ExitRefused;
                line = $"VERDICT   refused: the kernel accepted the file ({counted}), and the policy refused it: " +
                       $"{failures.Count:N0} failure(s)";
            }
            else
            {
                line = $"VERDICT   accepted: {counted}" +
                       (_options.HasPolicy ? ", and every target met the policy" : "");
            }
        }

        if (_options.JsonPath is { } jsonPath)
        {
            WriteJson(jsonPath, exit, file, exportSha, checkedCount, assumed, failed, declined, notReached, targets, allowed, failures, written, judged);
            _options.ReportWritten = true;
        }

        Console.WriteLine(line);
        return exit;
    }

    private static bool Matches(ExpectedKind expected, ConstantKind actual) => expected switch
    {
        ExpectedKind.Theorem => actual == ConstantKind.Theorem,
        ExpectedKind.Definition => actual == ConstantKind.Definition,
        ExpectedKind.Opaque => actual == ConstantKind.Opaque,
        ExpectedKind.Axiom => actual == ConstantKind.Axiom,
        ExpectedKind.Quot => actual == ConstantKind.Quot,
        ExpectedKind.Inductive => actual == ConstantKind.Inductive,
        ExpectedKind.Constructor => actual == ConstantKind.Constructor,
        ExpectedKind.Recursor => actual == ConstantKind.Recursor,
        _ => true,
    };

    private static string KindText(ConstantKind kind) => kind switch
    {
        ConstantKind.Axiom => "axiom",
        ConstantKind.Definition => "definition",
        ConstantKind.Theorem => "theorem",
        ConstantKind.Opaque => "opaque",
        ConstantKind.Quot => "quot",
        ConstantKind.Inductive => "inductive",
        ConstantKind.Constructor => "constructor",
        ConstantKind.Recursor => "recursor",
        _ => kind.ToString().ToLowerInvariant(),
    };

    private static string KindText(ExpectedKind kind) => kind.ToString().ToLowerInvariant();

    private static string Article(string word) => word.Length > 0 && "aeiou".Contains(word[0], StringComparison.Ordinal) ? "an" : "a";

    internal static string VerdictText(int exit) => exit switch
    {
        CheckExport.ExitAccepted => "accepted",
        CheckExport.ExitRejected => "rejected",
        CheckExport.ExitDeclined => "declined",
        CheckExport.ExitRefused => "refused",
        CheckExport.ExitNoInput => "no-input",
        CheckExport.ExitInternalError => "internal-error",
        ResourceGuard.ResourceLimitExitCode => "resource-limit",
        _ => "error",
    };

    // Exit 1 and exit 3 each cover two outcomes. Only a completed check can
    // reject a declaration or refuse a target after judging its policy.
    private static void WriteHeader(Utf8JsonWriter w, int exit, bool judged, bool completed)
    {
        w.WriteString("schema", ReportSchema);
        w.WriteString("verdict", VerdictText(exit));
        w.WriteNumber("exitCode", exit);
        w.WriteString("reason", exit switch
        {
            CheckExport.ExitRejected => completed ? "kernel-rejected" : "malformed-export",
            CheckExport.ExitRefused => judged ? "policy-refused" : "manifest-refused",
            CheckExport.ExitUsage => "usage",
            _ => VerdictText(exit),
        });
        w.WriteBoolean("policyJudged", judged);
        w.WriteString("kernel", KernelIdentity.Value);
    }

    private void WriteJson(
        string path, int exit, ExportFile file, string exportSha,
        int checkedCount, int assumed, int failed, int declined, int notReached,
        List<TargetResult> targets, List<AllowedResult> allowed, List<string> failures,
        Fingerprint? written, bool judged)
    {
        using FileStream stream = File.Create(path);
        using var w = new Utf8JsonWriter(stream, new JsonWriterOptions { Indented = true });
        w.WriteStartObject();
        WriteHeader(w, exit, judged && _options.HasPolicy, completed: true);
        w.WriteString("fingerprintScheme", Fingerprinter.Scheme);
        w.WriteString("statementScheme", _options.StatementScheme);
        w.WriteStartObject("export");
        w.WriteString("path", _exportPath);
        w.WriteString("sha256", exportSha);
        w.WriteString("lean", file.Metadata.LeanVersion);
        w.WriteString("exporter", file.Metadata.ExporterName + " " + file.Metadata.ExporterVersion);
        w.WriteString("format", file.Metadata.FormatVersion);
        w.WriteEndObject();
        w.WriteStartObject("declarations");
        w.WriteNumber("total", file.Declarations.Count);
        w.WriteNumber("checked", checkedCount);
        w.WriteNumber("assumedAxiomsChecked", assumed);
        w.WriteNumber("admittedFromManifest", AdmittedFromManifest);
        w.WriteNumber("failed", failed);
        w.WriteNumber("declined", declined);
        w.WriteNumber("notReached", notReached);
        w.WriteEndObject();
        if (_manifest is not null)
        {
            w.WriteStartObject("manifest");
            w.WriteString("path", _options.ManifestPath);
            w.WriteString("sha256", _manifest.FileSha256.ToHex());
            w.WriteNumber("entries", _manifest.Entries.Count);
            w.WriteEndObject();
        }
        else
        {
            w.WriteNull("manifest");
        }
        if (written is { } m)
            w.WriteString("manifestWritten", m.ToHex());
        if (_options.AllowedAxioms is null)
        {
            w.WriteNull("allowedAxioms");
        }
        else
        {
            w.WriteStartArray("allowedAxioms");
            foreach (AllowedResult a in allowed)
            {
                w.WriteStartObject();
                w.WriteString("name", a.Name);
                w.WriteString("pinnedBy", a.PinnedBy);
                w.WriteString("pinnedStatement", a.Pinned.ToHex());
                w.WriteBoolean("present", a.Present);
                if (a.Actual is { } act) w.WriteString("statement", act.ToHex()); else w.WriteNull("statement");
                w.WriteBoolean("ok", a.Ok);
                w.WriteEndObject();
            }
            w.WriteEndArray();
        }
        w.WriteStartArray("targets");
        foreach (TargetResult t in targets)
        {
            w.WriteStartObject();
            w.WriteString("name", t.Name);
            w.WriteBoolean("found", t.Found);
            if (t.Kind is null) w.WriteNull("kind"); else w.WriteString("kind", t.Kind);
            w.WriteString("expectedKind", KindText(t.Expected));
            if (t.Statement is { } st) w.WriteString("statement", st.ToHex()); else w.WriteNull("statement");
            if (t.ExpectedStatement is { } es) w.WriteString("expectedStatement", es.ToHex()); else w.WriteNull("expectedStatement");
            w.WriteStartArray("axioms");
            foreach (string a in t.Axioms) w.WriteStringValue(a);
            w.WriteEndArray();
            w.WriteStartArray("disallowedAxioms");
            foreach (string a in t.Disallowed) w.WriteStringValue(a);
            w.WriteEndArray();
            w.WriteBoolean("passed", t.Failures.Count == 0);
            w.WriteStartArray("failures");
            foreach (string f in t.Failures) w.WriteStringValue(f);
            w.WriteEndArray();
            w.WriteEndObject();
        }
        w.WriteEndArray();
        w.WriteStartArray("failures");
        foreach (string f in failures) w.WriteStringValue(f);
        w.WriteEndArray();
        w.WriteEndObject();
    }

    /// <summary>The <c>schema</c> value of the JSON report.</summary>
    public const string ReportSchema = "diesis-gate-report-1";

    /// <summary>
    /// The JSON report of a run that ended before the gate judged it: a manifest that cannot
    /// be used, an export that cannot be read or is not well formed, a resource stop or a
    /// fault in the checker. Asking for a report always leaves one that matches the exit
    /// status, so a report from an earlier run is never mistaken for this run's.
    /// </summary>
    internal static void WriteBareReport(GateOptions options, int exit, string reason)
    {
        if (options.JsonPath is not { } path) return;
        using (FileStream stream = File.Create(path))
        using (var w = new Utf8JsonWriter(stream, new JsonWriterOptions { Indented = true }))
        {
            w.WriteStartObject();
            WriteHeader(w, exit, judged: false, completed: false);
            w.WriteStartArray("failures");
            w.WriteStringValue(reason);
            w.WriteEndArray();
            w.WriteEndObject();
        }
        options.ReportWritten = true;
    }
}
