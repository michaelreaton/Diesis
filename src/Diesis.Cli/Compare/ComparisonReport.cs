using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.Json;
using Diesis.Load;

namespace Diesis.Cli.Compare;

/// <summary>A declaration of the old export that the new one does not have, or has with another meaning.</summary>
/// <param name="Theorems">How many compared theorems mean something else because of it, itself left out.</param>
internal sealed record Difference(string Kind, string Name, string Change, string? Note,
    IReadOnlyList<TextPair> Texts, IReadOnlyList<string> Details, int Theorems, IReadOnlyList<string> TheoremNames)
{
    public bool Removed => Change == Gone;

    public const string Gone = "is not in the new export";
}

/// <summary>A compared theorem that did not come through, and every reason why.</summary>
internal sealed record Loss(string Kind, string Name, string ShownName, IReadOnlyList<string> Reasons,
    IReadOnlyList<string> Causes, bool MoreCauses, IReadOnlyList<string> Axioms, int AxiomCount);

/// <summary>
/// What a comparison found, as text ready to show. It holds no term, so both exports can be let
/// go of, and no list longer than the caller asked for, only its true length.
/// </summary>
internal sealed class ComparisonReport
{
    public const string Schema = "diesis-compare-report-1";

    public int Declarations { get; private init; }
    public int Axioms { get; private init; }

    /// <summary>Theorems of the old export that were not compared: private ones and the compiler's own.</summary>
    public int HelpersLeftOut { get; private init; }

    /// <summary>Lemmas the old proofs used that the new export does not hold. Not compared unless asked for.</summary>
    public int GoneLemmaCount { get; private init; }
    public List<string> GoneLemmas { get; } = [];

    public bool Named { get; private init; }
    public int Compared { get; private init; }
    public int Kept { get; private init; }
    public int DifferenceCount { get; private init; }
    public List<Difference> Differences { get; } = [];
    public List<Loss> Losses { get; } = [];
    public int RewrittenCount { get; private init; }
    public List<string> Rewritten { get; } = [];
    public int FinishedCount { get; private init; }
    public List<string> Finished { get; } = [];
    public int UnfinishedCount { get; private init; }
    public List<string> Unfinished { get; } = [];

    /// <summary>Reasons to refuse that belong to no compared theorem.</summary>
    public List<string> Failures { get; } = [];

    public bool Accepted => Failures.Count == 0 && Kept == Compared;

    private const string Sorry = "sorryAx";

    // ---- building -------------------------------------------------------------------------------

    public static ComparisonReport Build(ExportFile oldFile, ExportFile newFile, TypeChecker checker, CompareOptions options, IResourceBudget? budget)
    {
        var numbers = new StructuralNumbers();
        var old = new ExportSide(oldFile, numbers);
        var @new = new ExportSide(newFile, numbers);
        var failures = new List<string>();

        string OldName(int constant) => SafeText.Cut(SafeText.Name(oldFile.Names, old.Constants[constant].Name), options.Width);
        string NewName(int constant) => SafeText.Cut(SafeText.Name(newFile.Names, @new.Constants[constant].Name), options.Width);

        var targets = new List<int>();
        int helpers = 0;
        if (options.Named)
        {
            foreach (string text in options.Shared.Targets)
            {
                int at = LeanName.TryParse(oldFile.Names, text, out NameId id) ? old.Find(old.NameNumber(id)) : -1;
                if (at < 0) failures.Add($"{SafeText.Cut(SafeText.Of(text), options.Width)} is not declared in the old export");
                else if (!targets.Contains(at)) targets.Add(at);
            }
        }
        else
        {
            for (int i = 0; i < old.Constants.Count; i++)
            {
                if (old.Constants[i].Kind != ConstantKind.Theorem) continue;
                if (!options.Every && IsHelper(oldFile.Names, old.Constants[i].Name)) helpers++;
                else targets.Add(i);
            }
            if (targets.Count == 0) failures.Add("the old export has no theorem to compare");
        }

        budget?.Check("collecting axioms", 0);
        // The axioms the proofs rest on are compared as well as what the statements mean.
        Dictionary<int, int[]> oldAxioms = old.AxiomsOf(targets);
        var steps = new List<int>();
        if (!options.Named && !options.Every)
        {
            // An export of some theorems holds the lemmas their proofs use and no others. A
            // lemma that went with an old proof is no loss of what the file was made to show.
            bool Missing(int target) => @new.Find(old.NameNumber(old.Constants[target].Name)) < 0;
            HashSet<int> lemmas = old.LemmasAmong(targets.FindAll(Missing), targets.Where(t => !Missing(t)));
            steps = targets.FindAll(lemmas.Contains);
            targets.RemoveAll(lemmas.Contains);
        }
        var roots = new List<int>(targets);
        var axiomNames = new HashSet<int>();
        foreach (int target in targets) axiomNames.UnionWith(oldAxioms[target]);
        foreach (int name in axiomNames) roots.Add(old.Find(name));

        budget?.Check("reading the allowed axioms", 0);
        IReadOnlySet<int>? allowed = AllowedAxioms(@new, options, failures);
        var comparison = new ExportComparison(old, @new, new RewriteProver(checker, old, @new, options.Steps), roots);
        budget?.Check("judging theorems", 0);
        List<TargetComparison> results = comparison.Judge(targets, oldAxioms, allowed);

        budget?.Check("finding causes", 0);
        HashSet<int> reached = comparison.AffectedFrom(targets.Select(t => old.Constants[t].Declaration));
        List<int> causes = comparison.Causes(reached);
        // A compared theorem that is gone and that no other statement uses is said once, as lost.
        var compared = new HashSet<int>(targets.Select(t => old.Constants[t].Declaration));
        causes.RemoveAll(c => compared.Contains(c) && comparison.ChangeOf(c) == DeclarationChange.Removed && !comparison.HasUsers(c));
        int sorry = numbers.Of(Tag.NameText, 0, numbers.OfText(Sorry));
        var finished = results.FindAll(r => r.DroppedAxioms.Contains(sorry));
        var unfinished = results.FindAll(r => r.Present && !r.DroppedAxioms.Contains(sorry) && !r.GainedAxioms.Contains(sorry)
            && !r.RefusedAxioms.Contains(sorry) && Array.BinarySearch(oldAxioms[r.Constant], sorry) >= 0);
        var rewritten = comparison.Relevant.Where(d => comparison.ChangeOf(d) == DeclarationChange.Rewritten).ToList();

        var report = new ComparisonReport
        {
            Declarations = newFile.Declarations.Count,
            Axioms = newFile.Declarations.Count(d => d is ExportedAxiom),
            HelpersLeftOut = helpers,
            GoneLemmaCount = steps.Count,
            Named = options.Named,
            Compared = targets.Count,
            Kept = results.Count(r => r.Kept),
            DifferenceCount = causes.Count,
            RewrittenCount = rewritten.Count,
            FinishedCount = finished.Count,
            UnfinishedCount = unfinished.Count,
        };
        report.Failures.AddRange(failures);

        string DeclarationName(int node)
        {
            int absent = comparison.AbsentName(node);
            return absent >= 0 ? NewName(@new.Find(absent)) : SafeText.Cut(SafeText.Name(oldFile.Names, oldFile.Declarations[node].Name), options.Width);
        }

        report.GoneLemmas.AddRange(steps.Take(options.List).Select(OldName));
        report.Rewritten.AddRange(rewritten.Take(options.List).Select(DeclarationName));
        report.Finished.AddRange(finished.Take(options.List).Select(r => OldName(r.Constant)));
        report.Unfinished.AddRange(unfinished.Take(options.List).Select(r => OldName(r.Constant)));

        budget?.Check("writing the comparison", 0);
        var writer = new TermDifference(old, @new, options.Width);
        foreach (int cause in causes.Take(options.List))
        {
            HashSet<int> users = comparison.UsersOf(cause);
            var theorems = targets.FindAll(t => old.Constants[t].Declaration != cause && users.Contains(old.Constants[t].Declaration));
            report.Differences.Add(Describe(old, @new, comparison, writer, cause, DeclarationName(cause), options,
                theorems.Count, [.. theorems.Take(options.List).Select(OldName)]));
        }

        foreach (TargetComparison r in results.Where(r => !r.Kept).Take(options.List))
        {
            var reasons = new List<string>();
            Constant before = old.Constants[r.Constant];
            var names = new List<string>();
            bool more = false;
            if (!r.Present)
            {
                reasons.Add(Difference.Gone + (r.SameStatement >= 0 ? $", where {NewName(r.SameStatement)} states the same" : ""));
            }
            else
            {
                DeclarationChange own = comparison.ChangeOf(before.Declaration);
                if (!r.KindKept)
                    reasons.Add($"was {Article(KindText(before.Kind))} and is now {Article(KindText(@new.Constants[r.NewConstant].Kind))}");
                // A declaration of another kind is a change already said.
                if (!r.MeaningKept && (r.KindKept || own != DeclarationChange.Changed))
                {
                    names = [.. comparison.CausesOf(before.Declaration, options.List, out more).Where(c => c != before.Declaration).Select(DeclarationName)];
                    string what = before.Kind is ConstantKind.Theorem or ConstantKind.Axiom ? "states" : "says";
                    reasons.Add(own == DeclarationChange.Changed
                        ? $"{what} something else"
                        : $"{(before.Kind == ConstantKind.Theorem ? "reads the same and means" : "is written the same and means")} something else");
                }
            }
            string[] axioms = [.. r.RefusedAxioms.Take(options.List).Select(a => NewName(@new.Find(a)))];
            if (r.RefusedAxioms.Count > 0)
                reasons.Add((options.Shared.AllowedAxioms is null ? "now also rests on " : "rests on axioms not allowed: ")
                    + JoinNames([.. r.RefusedAxioms.Take(options.List).Select(a => NewName(@new.Find(a)) + AxiomNote(a))], r.RefusedAxioms.Count));
            report.Losses.Add(new Loss(KindText(before.Kind), LeanName.Format(oldFile.Names, before.Name), OldName(r.Constant),
                reasons, names, more, axioms, r.RefusedAxioms.Count));
        }

        string AxiomNote(int axiom)
        {
            if (axiom == sorry) return " (an unfinished proof)";
            int before = old.Find(axiom);
            if (before < 0) return "";
            if (old.Constants[before].Kind != ConstantKind.Axiom) return $" ({Article(KindText(old.Constants[before].Kind))} before)";
            return comparison.IsAffected(old.Constants[before].Declaration) ? " (an axiom that says something else now)" : "";
        }

        return report;
    }

    /// <summary>
    /// Lean's own rule for names nobody wrote (<c>Name.isInternalDetail</c>), which private names
    /// also meet, and the names it gives the proofs inside a definition.
    /// </summary>
    internal static bool IsHelper(NameTable names, NameId name)
    {
        bool last = true;
        while (names.TryDecompose(name, out NameId prefix, out string? text, out _))
        {
            if (text is null || text.StartsWith('_')) return true;
            if (last && (Numbered(text, "eq_") || Numbered(text, "match_") || Numbered(text, "omega_") || Numbered(text, "proof_"))) return true;
            last = false;
            name = prefix;
        }
        return false;
    }

    private static bool Numbered(string text, string prefix)
        => text.Length > prefix.Length && text.StartsWith(prefix, StringComparison.Ordinal)
           && text.AsSpan(prefix.Length).IndexOfAnyExceptInRange('0', '9') < 0;

    /// <summary>
    /// The axioms <c>--allow-axioms</c> names, each only if the new export gives it the pinned
    /// statement. The pins are those of <c>--check-export</c>.
    /// </summary>
    private static HashSet<int>? AllowedAxioms(ExportSide side, CompareOptions options, List<string> failures)
    {
        if (options.Shared.AllowedAxioms is not { } list) return null;
        var allowed = new HashSet<int>();
        foreach ((string text, Fingerprint? pin) in list)
        {
            string shown = SafeText.Cut(SafeText.Of(text), options.Width);
            if (!LeanName.TryParse(side.File.Names, text, out NameId id))
            {
                failures.Add($"the allowed axiom '{shown}' is not a well-formed name");
                continue;
            }
            int name = side.NameNumber(id), at = side.Find(name);
            if (at < 0 || side.Constants[at].Kind != ConstantKind.Axiom) continue;
            Fingerprint pinned = pin ?? StandardAxioms.Statement(text), actual = StatementFingerprint(side, at);
            if (actual == pinned) allowed.Add(name);
            else failures.Add($"the axiom {shown} is allowed by name, but its statement {actual.ToHex()} is not the pinned {pinned.ToHex()}");
        }
        return allowed;
    }

    /// <summary>The statement fingerprint the gate would give a constant, from the declarations it covers alone.</summary>
    private static Fingerprint StatementFingerprint(ExportSide side, int constant)
    {
        var needed = new SortedSet<int>();
        var stack = new Stack<int>();
        stack.Push(side.Constants[constant].Declaration);
        while (stack.TryPop(out int d))
            if (needed.Add(d))
                foreach (int name in side.EverythingNamedBy(d))
                    if (side.Find(name) is >= 0 and int at) stack.Push(side.Constants[at].Declaration);

        var fingerprints = new Fingerprinter(side.File, sparse: true);
        foreach (int d in needed)
        {
            ExportedDeclaration declaration = side.File.Declarations[d];
            fingerprints.Record(declaration, fingerprints.OfDeclaration(declaration));
        }
        return fingerprints.OfStatement(side.Constants[constant].LevelParams, side.Constants[constant].Type);
    }

    private static Difference Describe(ExportSide old, ExportSide @new, ExportComparison comparison, TermDifference writer,
        int node, string name, CompareOptions options, int theorems, IReadOnlyList<string> theoremNames)
    {
        var texts = new List<TextPair>();
        var details = new List<string>();
        if (comparison.AbsentName(node) >= 0)
            return new Difference("constant", name, "is new: the old export uses it without declaring it", null, texts, details, theorems, theoremNames);

        ExportedDeclaration before = old.File.Declarations[node];
        string kind = KindText(before);
        if (comparison.ChangeOf(node) == DeclarationChange.Removed)
            return new Difference(kind, name, Difference.Gone, null, texts, details, theorems, theoremNames);

        ExportedDeclaration after = @new.File.Declarations[@new.Constants[@new.Find(old.NameNumber(before.Name))].Declaration];
        void Text(string part, ExprId b, ExprId a)
        {
            if (writer.Between(part, b, a) is { } pair) texts.Add(pair);
        }
        void Detail(string text)
        {
            if (details.Count < options.List) details.Add(text);
            else if (details.Count == options.List) details.Add("more is different than is shown (--list)");
        }

        if (before.GetType() != after.GetType())
            return new Difference(kind, name, $"is now {Article(KindText(after))}", null, texts, details, theorems, theoremNames);
        if (before.LevelParams.Length != after.LevelParams.Length)
            Detail($"universe parameters: {before.LevelParams.Length} before, {after.LevelParams.Length} after");

        string change = "says something else";
        switch (before, after)
        {
            case (ExportedDefinition b, ExportedDefinition a): Text("type", b.Type, a.Type); Text("value", b.Value, a.Value); break;
            case (ExportedOpaque b, ExportedOpaque a): Text("type", b.Type, a.Type); Text("value", b.Value, a.Value); break;
            case (ExportedTheorem b, ExportedTheorem a): change = "states something else"; Text("statement", b.Type, a.Type); break;
            case (ExportedAxiom b, ExportedAxiom a): change = "states something else"; Text("statement", b.Type, a.Type); break;
            case (ExportedQuot b, ExportedQuot a): Text("type", b.Type, a.Type); break;
            case (ExportedInductive b, ExportedInductive a):
            {
                string Name(ExportSide side, NameId id) => SafeText.Cut(SafeText.Name(side.File.Names, id), options.Width);
                // Types and constructors are matched by name; the record has no other key for them.
                void Members<T>(IReadOnlyList<T> was, IReadOnlyList<T> now, string what, Func<T, NameId> nameOf, Func<T, ExprId> typeOf)
                {
                    var byName = new Dictionary<int, T>();
                    foreach (T t in now) byName.TryAdd(@new.NameNumber(nameOf(t)), t);
                    foreach (T t in was)
                    {
                        if (!byName.Remove(old.NameNumber(nameOf(t)), out T? same)) Detail($"{what} {Name(old, nameOf(t))} is gone");
                        else if (old.TermNumber(typeOf(t)) == @new.TermNumber(typeOf(same))) { }
                        else if (texts.Count < options.List) Text($"{what} {Name(old, nameOf(t))}", typeOf(t), typeOf(same));
                        else Detail($"{what} {Name(old, nameOf(t))} has another type");
                    }
                    foreach (T t in now)
                        if (byName.ContainsKey(@new.NameNumber(nameOf(t)))) Detail($"{what} {Name(@new, nameOf(t))} is new: {writer.New(typeOf(t))}");
                }
                Members(b.Types, a.Types, "type", t => t.Name, t => t.Type);
                Members(b.Ctors, a.Ctors, "constructor", c => c.Name, c => c.Type);
                // Types and constructors settle the recursors, so these are worth a word only alone.
                if (texts.Count == 0 && details.Count == 0)
                {
                    Members(b.Recs, a.Recs, "recursor", r => r.Name, r => r.Type);
                    foreach (RecursorInfo was in b.Recs)
                    {
                        if (Array.Find(a.Recs, r => @new.NameNumber(r.Name) == old.NameNumber(was.Name)) is not { } now) continue;
                        if (was.Rules.Length != now.Rules.Length)
                            Detail($"recursor {Name(old, was.Name)}: {was.Rules.Length} reduction rules before, {now.Rules.Length} after");
                        else if (was.Rules.Zip(now.Rules).Any(p => old.TermNumber(p.First.Rhs) != @new.TermNumber(p.Second.Rhs)))
                            Detail($"recursor {Name(old, was.Name)} reduces to something else");
                    }
                }
                if (texts.Count == 0 && details.Count == 0) Detail("the order of its parts or a flag of its record differs");
                break;
            }
        }
        if (texts.Count == 0 && details.Count == 0) Detail("a flag of its record differs");

        string? note = comparison.AnswerFor(node) switch
        {
            RewriteAnswer.NotEqual => "the kernel does not find the two equal by definition",
            RewriteAnswer.Undecided => "the kernel did not settle whether the two are equal by definition"
                + (options.Steps == TypeChecker.NoLimit ? "" : $" within {options.Steps.ToString("N0", CultureInfo.InvariantCulture)} step{(options.Steps == 1 ? "" : "s")} (--steps)"),
            null => "it also uses something that changed, so the kernel was not asked whether the two are equal",
            _ => null,
        };
        return new Difference(kind, name, change, note, texts, details, theorems, theoremNames);
    }

    private static string KindText(ExportedDeclaration d) => d switch
    {
        ExportedAxiom => "axiom",
        ExportedDefinition => "definition",
        ExportedTheorem => "theorem",
        ExportedOpaque => "opaque constant",
        ExportedQuot => "quotient constant",
        _ => "inductive type",
    };

    private static string KindText(ConstantKind kind) => kind switch
    {
        ConstantKind.Axiom => "axiom",
        ConstantKind.Definition => "definition",
        ConstantKind.Theorem => "theorem",
        ConstantKind.Opaque => "opaque constant",
        ConstantKind.Quot => "quotient constant",
        ConstantKind.Inductive => "inductive type",
        ConstantKind.Constructor => "constructor",
        _ => "recursor",
    };

    private static string Article(string noun) => ("aeiou".Contains(noun[0], StringComparison.Ordinal) ? "an " : "a ") + noun;

    private static string JoinNames(IReadOnlyList<string> shown, int count)
        => string.Join(", ", shown) + (count > shown.Count ? $" and {N(count - shown.Count)} more" : "");

    // ---- printing -------------------------------------------------------------------------------

    private static string N(int number) => number.ToString("N0", CultureInfo.InvariantCulture);

    private static string Count(int number, string noun) => $"{N(number)} {noun}{(number == 1 ? "" : "s")}";

    /// <summary>What is compared, for a sentence: theorems, or whatever was named.</summary>
    private string Things(int number) => Count(number, Named ? "target" : "theorem");

    public void Print(TextWriter o, string oldShown)
    {
        o.WriteLine($"Kernel     accepted the new export: {Count(Declarations, "declaration")} checked, {Count(Axioms, "axiom")} among them");
        o.WriteLine($"Compared   {Things(Compared)} of {oldShown}" +
                    (HelpersLeftOut > 0 ? $"; {Count(HelpersLeftOut, "private or generated helper")} left out" : ""));
        if (DifferenceCount > 0 || Losses.Count > 0) o.WriteLine();

        foreach (Difference d in Differences)
        {
            o.WriteLine($"{(d.Removed ? "REMOVED" : "CHANGED")}    {d.Kind} {d.Name} {d.Change}");
            foreach (string detail in d.Details) o.WriteLine($"             {detail}");
            foreach (TextPair t in d.Texts)
            {
                o.WriteLine($"             {t.Part}");
                o.WriteLine($"               before  {t.Before}");
                o.WriteLine($"               after   {t.After}");
            }
            if (d.Note is not null) o.WriteLine($"             {d.Note}");
            if (d.Theorems > 0) o.WriteLine($"             under {Things(d.Theorems)}: {JoinNames(d.TheoremNames, d.Theorems)}");
        }
        if (DifferenceCount > Differences.Count)
            o.WriteLine($"           {Count(DifferenceCount - Differences.Count, "more changed declaration")} not shown (--list)");

        foreach (Loss l in Losses)
        {
            string because = l.Causes.Count == 0 ? "" : $" (because of {string.Join(", ", l.Causes)}{(l.MoreCauses ? " and more" : "")})";
            o.WriteLine($"LOST       {l.Kind} {l.ShownName} {string.Join("; ", l.Reasons)}{because}");
        }
        if (Compared - Kept > Losses.Count)
            o.WriteLine($"           {N(Compared - Kept - Losses.Count)} more lost {(Named ? "targets" : "theorems")} not shown (--list)");
        foreach (string f in Failures) o.WriteLine($"REFUSED    {f}");

        if (DifferenceCount > 0 || Losses.Count > 0) o.WriteLine();
        if (RewrittenCount > 0)
            o.WriteLine($"Rewritten  {Count(RewrittenCount, "declaration")} the kernel proved equal to the old by definition: {JoinNames(Rewritten, RewrittenCount)}");
        if (FinishedCount > 0)
            o.WriteLine($"Finished   {Things(FinishedCount)} no longer resting on {Sorry}: {JoinNames(Finished, FinishedCount)}");
        if (UnfinishedCount > 0)
            o.WriteLine($"Unfinished {Things(UnfinishedCount)} resting on {Sorry} in both exports: {JoinNames(Unfinished, UnfinishedCount)}");
        if (GoneLemmaCount > 0)
            o.WriteLine($"Gone       {Count(GoneLemmaCount, "lemma")} the old proofs used, not compared: {JoinNames(GoneLemmas, GoneLemmaCount)}");
        o.WriteLine($"Kept       {N(Kept)} of {Things(Compared)}");
        o.WriteLine();
        o.WriteLine(Accepted
            ? $"VERDICT   accepted: every declaration was checked, and the {Things(Compared)} compared kept {(Compared == 1 ? "its" : "their")} meaning and axioms"
            : $"VERDICT   refused: the kernel accepted the new export, and {(Compared > Kept ? $"{N(Compared - Kept)} of {Things(Compared)} did not keep their meaning and axioms" : $"the comparison failed: {Count(Failures.Count, "reason")}")}");
    }

    public void WriteJson(Utf8JsonWriter w)
    {
        static void Strings(Utf8JsonWriter w, string name, IEnumerable<string> values)
        {
            w.WriteStartArray(name);
            foreach (string value in values) w.WriteStringValue(value);
            w.WriteEndArray();
        }

        w.WriteStartObject("counts");
        w.WriteNumber("declarationsChecked", Declarations);
        w.WriteNumber("axiomsChecked", Axioms);
        w.WriteNumber("compared", Compared);
        w.WriteNumber("kept", Kept);
        w.WriteNumber("lost", Compared - Kept);
        w.WriteNumber("helpersLeftOut", HelpersLeftOut);
        w.WriteNumber("goneLemmas", GoneLemmaCount);
        w.WriteNumber("changedDeclarations", DifferenceCount);
        w.WriteNumber("rewrittenDeclarations", RewrittenCount);
        w.WriteNumber("finished", FinishedCount);
        w.WriteNumber("unfinished", UnfinishedCount);
        w.WriteEndObject();
        w.WriteStartArray("changed");
        foreach (Difference d in Differences)
        {
            w.WriteStartObject();
            w.WriteString("kind", d.Kind);
            w.WriteString("name", d.Name);
            w.WriteString("change", d.Change);
            if (d.Note is null) w.WriteNull("note"); else w.WriteString("note", d.Note);
            w.WriteStartArray("texts");
            foreach (TextPair t in d.Texts)
            {
                w.WriteStartObject();
                w.WriteString("part", t.Part);
                w.WriteString("before", t.Before);
                w.WriteString("after", t.After);
                w.WriteEndObject();
            }
            w.WriteEndArray();
            Strings(w, "details", d.Details);
            w.WriteNumber("affectedCount", d.Theorems);
            Strings(w, "affected", d.TheoremNames);
            w.WriteEndObject();
        }
        w.WriteEndArray();
        w.WriteStartArray("lost");
        foreach (Loss l in Losses)
        {
            w.WriteStartObject();
            w.WriteString("kind", l.Kind);
            w.WriteString("name", l.Name);
            Strings(w, "reasons", l.Reasons);
            Strings(w, "causes", l.Causes);
            w.WriteBoolean("moreCauses", l.MoreCauses);
            Strings(w, "axioms", l.Axioms);
            w.WriteNumber("axiomCount", l.AxiomCount);
            w.WriteEndObject();
        }
        w.WriteEndArray();
        Strings(w, "goneLemmas", GoneLemmas);
        Strings(w, "rewritten", Rewritten);
        Strings(w, "finished", Finished);
        Strings(w, "unfinished", Unfinished);
        Strings(w, "failures", Failures);
    }
}
