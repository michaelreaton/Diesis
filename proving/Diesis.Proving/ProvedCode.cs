// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using Diesis.Cli;
using Diesis.Load;

namespace Diesis.Proving;

/// <summary>What a theorem of a proof file says about compiled code.</summary>
/// <param name="Text">The statement for a person, and below it the definitions it uses that are neither models nor part of the library.</param>
/// <param name="Fingerprint">Stands for the exact statement. A model counts by its name only, so it does not change when the code does.</param>
/// <param name="Models">The names of the models that it speaks about, directly or through a definition.</param>
/// <param name="Named">Those that it names itself, or through a definition that is not a model. The others are only called by these.</param>
/// <param name="Owners">The types that these belong to, or are, without the name before all models.</param>
/// <param name="Axioms">The axioms its proof rests on that are not among Lean's three.</param>
internal sealed record StatementAboutCode(string Text, string Fingerprint, IReadOnlyList<string> Models, IReadOnlyList<string> Named, IReadOnlyList<string> Owners,
    IReadOnlyList<string> Axioms)
{
    /// <summary>The text in lines that fit into a file of tests. A test may break them elsewhere: only the words are compared.</summary>
    /// <param name="before">What each line begins with.</param>
    public string InLines(string before)
    {
        const int Most = 120;
        var text = new StringBuilder();
        foreach (string line in Text.Split('\n'))
        {
            if (text.Length > 0) text.Append('\n');
            int length = before.Length;
            text.Append(before);
            foreach (string word in line.Split(' '))
            {
                if (length + word.Length >= Most)
                {
                    text.Append('\n').Append(before).Append("    ");
                    length = before.Length + 4;
                }
                else if (length > before.Length)
                {
                    text.Append(' ');
                    length++;
                }
                text.Append(word);
                length += word.Length;
            }
        }
        return text.ToString();
    }
}

/// <summary>
/// A proof file that the kernel has accepted, with the questions a test asks of it. The kernel has checked every
/// declaration in the file before there is an object of this class.
/// </summary>
internal sealed class ProvedCode
{
    private readonly AcceptedExport _export;
    private readonly ExportFile _file;
    private readonly IReadOnlyDictionary<string, Fingerprint> _pins;
    private readonly Fingerprinter _withoutCode;
    private readonly HashSet<int> _recordedWithoutCode = [];
    private readonly HashSet<string> _comparedPins = [];

    /// <param name="export">The export, which the kernel has accepted.</param>
    /// <param name="pins">The fingerprints of the library in this version of Lean.</param>
    public ProvedCode(AcceptedExport export, IReadOnlyDictionary<string, Fingerprint> pins)
    {
        _pins = pins;
        _export = export;
        _file = export.File;
        _withoutCode = new Fingerprinter(_file, sparse: true);
    }

    /// <summary>How many of the two kernels of Diesis have accepted every declaration of the file.</summary>
    public int Kernels => _export.CheckedTwice ? 2 : 1;

    /// <summary>The day on which the second kernel accepted this file, when that was not in this run.</summary>
    public string? SecondAcceptedOn { get; init; }

    /// <summary>The same in a sentence, with the reason when it is only one.</summary>
    public string CheckedBy => _export.CheckedTwice
        ? "Both kernels of Diesis have checked the proofs." + (SecondAcceptedOn is { } day ? $" The second one, which is slow, did so on {day} for this very file." : "")
        : $"Only one kernel of Diesis has checked the proofs. The second opinion: {_export.SecondOpinion}";

    /// <summary>The theorems of the file whose own statement names a model, in the order of the file.</summary>
    public IEnumerable<string> TheoremsAboutCode()
    {
        for (int d = 0; d < _file.Declarations.Count; d++)
        {
            // Lean gives the parts that it makes itself, such as the proofs inside a definition, a name with an underscore.
            if (_file.Declarations[d] is ExportedTheorem && !NameOf(d).Split('.').Any(static p => p.StartsWith('_'))
                && _export.NamedIn(d).Any(n => IsModel(LeanName.Format(_file.Names, n))))
                yield return NameOf(d);
        }
    }

    /// <summary>Those of some theorems that nothing else in the file uses: what was to be proved, and not a step on the way.</summary>
    public IReadOnlyList<string> WithoutSteps(IEnumerable<string> theorems)
    {
        var steps = new HashSet<string>();
        for (int d = 0; d < _file.Declarations.Count; d++)
            foreach (NameId used in _export.UsedIn(d))
                if (_export.PlaceOf(used) is >= 0 and int place && place != d && _file.Declarations[place] is ExportedTheorem) steps.Add(NameOf(place));
        return [.. theorems.Where(t => !steps.Contains(t))];
    }

    /// <summary>What a theorem says, or null when the file has no theorem of that name.</summary>
    public StatementAboutCode? Statement(string theorem)
    {
        if (PlaceOf(theorem) is not (>= 0 and int place) || _file.Declarations[place] is not ExportedTheorem declaration) return null;
        List<int> read = Beneath(place);
        string[] models = [.. ModelsAmong(read).Select(LeanNames.AsWritten)];
        string[] named = [.. ModelsAmong(Beneath(place, d => IsModel(NameOf(d)))).Select(LeanNames.AsWritten)];
        var text = new StringBuilder(Text().Of(declaration.Type));
        foreach (int d in read)
            if (Describe(_file.Declarations[d]) is { } own) text.Append("\nwhere ").Append(own);

        foreach (int d in read)
        {
            if (!_recordedWithoutCode.Add(d)) continue;
            ExportedDeclaration part = _file.Declarations[d];
            if (!IsModel(NameOf(d))) RecordMeaning(part);
            else if (part is ExportedDefinition model) _withoutCode.Record(model.Name, model.Type, NameOnly(part));
            else _withoutCode.Record(part, NameOnly(part));
        }
        string[] axioms = [.. _export.OwnAxiomsOf(declaration.Name).Select(a => LeanName.Format(_file.Names, a))];
        return new StatementAboutCode(text.ToString(), _withoutCode.OfStatement(declaration.LevelParams, declaration.Type).ToHex(), models, named, [.. named.Select(OwnerOf).Distinct()], axioms);
    }

    /// <summary>The type of a method, and a type itself, as the code calls it.</summary>
    private string OwnerOf(string model)
    {
        string plain = DeclarationOf(LeanNames.WithoutCondition(model)) is null ? model : LeanNames.WithoutCondition(model);
        // A method can be called `inMemory` too. Only a model of the other kind begins with a memory.
        return OwnerOfMethod(LeanNames.WithoutMemory(plain) is { } method && DeclarationOf(plain) is ExportedDefinition known && DomainAt(known.Type, 0) == "Dotnet.Memory" ? method : plain);
    }

    private string OwnerOfMethod(string model)
        => model[(LeanNames.Models.Length + 1)..(DeclarationOf(model) is ExportedInductive ? model.Length : Math.Max(model.LastIndexOf('.'), LeanNames.Models.Length + 1))];

    private Fingerprint NameOnly(ExportedDeclaration model) => Fingerprint.Of(Encoding.UTF8.GetBytes(WithoutCode(model)));

    private string[] ModelsAmong(IEnumerable<int> declarations) => [.. declarations.Select(NameOf).Where(IsModel).Select(ModelOf).Distinct()];

    /// <summary>
    /// Compares models that were made from the code with those of the file. Null when they are the same, else what differs, in words.
    /// </summary>
    /// <remarks>
    /// Whether a variable is written as <c>(x)</c> or <c>{x}</c> says nothing about the code, and the exporter does not keep it: of two terms that differ only there it writes the first for both.
    /// </remarks>
    public string? Differs(IReadOnlyCollection<LeanStructure> structures, IReadOnlyList<LeanDefinition> definitions)
    {
        var terms = new KernelTerms(_file.Exprs, _file.Names);
        foreach (LeanStructure structure in structures)
        {
            if (DeclarationOf(structure.Name) is not ExportedInductive known) return $"The proof file has nothing for the {structure.Record.About}.";
            if (!IsSame(structure, known, terms))
                return $"The {structure.Record.About} is not the one that the proof is about.\n  in the proof: {FieldText(known)}\n"
                    + $"  in the code:  {string.Join(", ", structure.Fields.Select(static f => $"{f.Name} : {f.Type.Write()}"))}"
                    + (PerhapsNullNow.Say(structure, name => FieldTypes(known).FirstOrDefault(f => f.Name == name).Type) is { } fields ? "\n" + fields : "");
        }
        foreach (LeanDefinition definition in definitions)
        {
            ExprId type = terms.Of(definition.Type);
            ExprId value = terms.Of(definition.Value);
            if (DeclarationOf(definition.Name) is not ExportedDefinition known)
                return $"The proof file has no model of {definition.About}.";
            if (known.LevelParams.Length == 0 && known.Safety == DefinitionSafety.Safe
                && _file.Exprs.StructurallyEqualIgnoringBinderInfo(type, known.Type) && _file.Exprs.StructurallyEqualIgnoringBinderInfo(value, known.Value)) continue;
            return $"{definition.About} is not the code that the proof is about.\n"
                + $"  in the proof: {Text().Of(known.Value)}\n  in the code:  {Text().Of(value)}"
                + (PerhapsNullNow.Say(definition, i => DomainAt(known.Type, i)) is { } parameters ? "\n" + parameters : "");
        }

        foreach (string name in terms.Constants)
        {
            // Those of the code are compared above.
            if (name.StartsWith(LeanNames.Models + ".", StringComparison.Ordinal) || !_comparedPins.Add(name)) continue;
            if (!_pins.TryGetValue(name, out Fingerprint pin)) throw new InvalidOperationException($"The library table lacks {name}.");
            if (FingerprintOf(name) is { } found && found == pin) continue;
            _comparedPins.Remove(name);
            return $"The proof file has another {name} than Lean {_file.Metadata.LeanVersion} with the library of this version of Diesis.";
        }
        return null;
    }

    /// <summary>Whether a structure of the file has these fields and no others, in this order, and each field's name reads this field.</summary>
    private bool IsSame(LeanStructure structure, ExportedInductive known, KernelTerms terms)
    {
        if (known.Types.Length != 1 || known.Ctors.Length != 1 || known.LevelParams.Length != 0 || known.Types[0].NumParams != 0 || known.Types[0].NumIndices != 0
            || known.Types[0].IsUnsafe || known.Ctors[0].Name != terms.Name(structure.Name + ".mk")) return false;
        LeanTerm self = LeanTerm.Const(structure.Name);
        LeanBinder[] fields = [.. structure.Fields.Select(static f => new LeanBinder(f.Name, f.Type))];
        ExprArena all = _file.Exprs;
        if (!all.StructurallyEqualIgnoringBinderInfo(terms.Of(LeanTerm.Arrow(fields, self)), known.Ctors[0].Type) || !FieldsOf(known).SequenceEqual(structure.Fields.Select(f => terms.Name(f.Name))))
            return false;
        for (int i = 0; i < fields.Length; i++)
        {
            // A field is read by a function with its name. A file has none for a field that nothing in it reads.
            if (DeclarationOf($"{structure.Name}.{fields[i].Name}") is not { } reader) continue;
            var from = new LeanBinder("self", self);
            if (reader is not ExportedDefinition { LevelParams.Length: 0, Safety: DefinitionSafety.Safe } reads
                || !all.StructurallyEqualIgnoringBinderInfo(terms.Of(LeanTerm.Arrow([from], fields[i].Type)), reads.Type)
                || !all.StructurallyEqualIgnoringBinderInfo(all.Lam(terms.Name("self"), terms.Of(self), all.Proj(terms.Name(structure.Name), (uint)i, all.BVar(0))), reads.Value)) return false;
        }
        return true;
    }

    /// <summary>The names of the fields as they are written in Lean. The exporter keeps them as the names of the constructor's variables.</summary>
    private IEnumerable<NameId> FieldsOf(ExportedInductive structure)
    {
        for (ExprId type = structure.Ctors[0].Type; _file.Exprs.Kind(type) == ExprKind.ForallE; type = _file.Exprs.BindingBody(type))
            yield return _file.Exprs.BinderName(type);
    }

    private IEnumerable<string> FieldNames(ExportedInductive structure) => FieldsOf(structure).Select(name => LeanName.Format(_file.Names, name));

    private string FieldText(ExportedInductive structure)
        => structure.Ctors.Length != 1 ? "another kind of type" : string.Join(", ", FieldTypes(structure).Select(static f => $"{f.Name} : {f.Type}"));

    /// <summary>The fields of a structure with one constructor. What comes from a file may have none.</summary>
    private IEnumerable<(string Name, string Type)> FieldTypes(ExportedInductive structure)
    {
        if (structure.Ctors.Length != 1) yield break;
        for (ExprId type = structure.Ctors[0].Type; _file.Exprs.Kind(type) == ExprKind.ForallE; type = _file.Exprs.BindingBody(type))
            yield return (LeanName.Format(_file.Names, _file.Exprs.BinderName(type)), Text().Of(_file.Exprs.BindingDomain(type)));
    }

    /// <summary>The type of a parameter by its number, or null when there are not so many.</summary>
    private string? DomainAt(ExprId type, int number)
    {
        for (; number > 0 && _file.Exprs.Kind(type) == ExprKind.ForallE; number--) type = _file.Exprs.BindingBody(type);
        return _file.Exprs.Kind(type) == ExprKind.ForallE ? Text().Of(_file.Exprs.BindingDomain(type)) : null;
    }

    private StatementText Text() => new(_file.Exprs, _file.Names, _export.TypeOf);

    private ExportedDeclaration? DeclarationOf(string name) => PlaceOf(name) is >= 0 and int place ? _file.Declarations[place] : null;

    private string NameOf(int declaration) => LeanName.Format(_file.Names, _file.Declarations[declaration].Name);

    /// <summary>Whether a declaration is made from code: a method, or a structure for the fields of a type, or what reads one of them.</summary>
    private bool IsModel(string name) => name.StartsWith(LeanNames.Models + ".", StringComparison.Ordinal)
        && !(StructureOf(name) is not null && CodeTypes.ReservedNames.Contains(name[(name.LastIndexOf('.') + 1)..]));

    /// <summary>The structure that a name with one more part belongs to, or null.</summary>
    private ExportedInductive? StructureOf(string name)
        => name.LastIndexOf('.') is > 0 and int dot ? DeclarationOf(name[..dot]) as ExportedInductive : null;

    /// <summary>The name of the structure for one of its fields, else the name itself.</summary>
    private string ModelOf(string name)
        => StructureOf(name) is { } structure && FieldNames(structure).Contains(name[(name.LastIndexOf('.') + 1)..]) ? name[..name.LastIndexOf('.')] : name;

    /// <summary>
    /// What a statement says when it names a part of the code. For a structure these are the names of its fields too: a term can name a field by its number.
    /// </summary>
    private string WithoutCode(ExportedDeclaration part)
    {
        string name = LeanName.Format(_file.Names, part.Name);
        return part is ExportedInductive { Ctors.Length: 1 } structure ? $"compiled fields {name} {string.Join(' ', FieldNames(structure))}" : "compiled code " + name;
    }

    private int PlaceOf(string name) => LeanName.TryParse(_file.Names, name, out NameId id) ? _export.PlaceOf(id) : -1;

    private Fingerprint? FingerprintOf(string name) => LeanName.TryParse(_file.Names, name, out NameId id) ? _export.FingerprintOf(id) : null;

    /// <summary>Records what a declaration says. The kernel has checked the proof of a theorem, so it does not count.</summary>
    private void RecordMeaning(ExportedDeclaration declaration)
    {
        if (declaration is ExportedTheorem theorem) _withoutCode.Record(theorem.Name, theorem.Type, _withoutCode.OfStatement(theorem.LevelParams, theorem.Type));
        else _withoutCode.Record(declaration, _withoutCode.OfDeclaration(declaration));
    }

    /// <summary>The declarations that the meaning of one leads to, with all that these lead to, in the order of the file.</summary>
    /// <param name="declaration">Its place in the file.</param>
    /// <param name="end">Whether a declaration is not followed, or null to follow each.</param>
    private List<int> Beneath(int declaration, Func<int, bool>? end = null)
    {
        var found = new SortedSet<int>();
        var open = new Stack<int>(_export.NamedIn(declaration).Select(_export.PlaceOf));
        while (open.TryPop(out int d))
            if (found.Add(d) && end?.Invoke(d) != true)
                foreach (NameId name in _export.NamedIn(d))
                    if (_export.PlaceOf(name) is var next && !found.Contains(next)) open.Push(next);
        return [.. found];
    }

    /// <summary>A definition that a reader has to know to understand a statement, or null for models, the library, and what comes with Lean.</summary>
    private string? Describe(ExportedDeclaration declaration)
    {
        string name = LeanName.Format(_file.Names, declaration.Name);
        if (declaration is ExportedTheorem or ExportedQuot || IsModel(name) || LibraryPins.ComesWithLean(name)
            || (_pins.TryGetValue(name, out Fingerprint pin) && FingerprintOf(name) == pin)) return null;
        switch (declaration)
        {
            case ExportedDefinition definition:
                return $"{name} : {Text().Of(definition.Type)} := {Text().Of(definition.Value)}";
            case ExportedInductive family:
                return string.Join("; ", family.Ctors.Select(c => $"{LeanName.Format(_file.Names, c.Name)} : {Text().Of(c.Type)}")
                    .Prepend($"inductive {name} : {Text().Of(family.Types[0].Type)}"));
            case ExportedAxiom axiom:
                return $"axiom {name} : {Text().Of(axiom.Type)}";
            case ExportedOpaque opaque:
                return $"opaque {name} : {Text().Of(opaque.Type)}";
            default:
                return name;
        }
    }
}
