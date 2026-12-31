// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;

namespace Diesis.Tests;

/// <summary>
/// Writes a small export line by line. What a caller names without declaring it is taken from
/// wherever the export is read, as a question to a session takes it from the base.
/// </summary>
internal sealed class ExportBuilder
{
    private readonly List<string> _lines = [ProfileFixtures.Header];
    private readonly Dictionary<string, int> _names = new() { [""] = 0 };
    private int _terms, _levels = 1;

    public ExportBuilder()
    {
        One = Succ(0);
    }

    /// <summary>Universe level 1, that of <c>Nat : Type</c>.</summary>
    public int One { get; }

    public string Text => string.Join('\n', _lines) + "\n";

    public Stream Stream => new MemoryStream(Encoding.UTF8.GetBytes(Text));

    /// <summary>A name from its components, which are separated by dots.</summary>
    public int Name(string dotted)
    {
        if (_names.TryGetValue(dotted, out int known)) return known;
        int dot = dotted.LastIndexOf('.');
        int prefix = dot < 0 ? 0 : Name(dotted[..dot]), index = _names.Count;
        _lines.Add($$$"""{"in":{{{index}}},"str":{"pre":{{{prefix}}},"str":"{{{dotted[(dot + 1)..]}}}"}}""");
        _names.Add(dotted, index);
        return index;
    }

    private int Level(string body)
    {
        _lines.Add($$$"""{"il":{{{_levels}}},"{{{body}}}}""");
        return _levels++;
    }

    public int Succ(int level) => Level($"succ\":{level}");

    public int Parameter(string name) => Level($"param\":{Name(name)}");

    private int Term(string body)
    {
        _lines.Add($$$"""{"ie":{{{_terms}}},"{{{body}}}}""");
        return _terms++;
    }

    public int Sort(int level) => Term($"sort\":{level}");

    public int Var(int index) => Term($"bvar\":{index}");

    /// <summary>So many terms that say nothing, for a test that needs a large file.</summary>
    public void BareVariables(int count)
    {
        if (count <= 0) return;
        var text = new StringBuilder(count * 24);
        for (int i = 0; i < count; i++) text.Append("{\"bvar\":0,\"ie\":").Append(_terms++).Append("}\n");
        _lines.Add(text.ToString(0, text.Length - 1));
    }

    public int Nat(string digits) => Term($"natVal\":\"{digits}\"");

    public int Const(string name, params int[] levels)
        => Term($$$""""const":{"name":{{{Name(name)}}},"us":[{{{string.Join(',', levels)}}}]}"""");

    public int App(int function, params int[] arguments)
        => arguments.Aggregate(function, (f, a) => Term($$$""""app":{"arg":{{{a}}},"fn":{{{f}}}}""""));

    private int Binder(string kind, int type, int body)
        => Term($$$""""{{{kind}}}":{"binderInfo":"default","body":{{{body}}},"name":{{{Name("x")}}},"type":{{{type}}}}"""");

    public int Lam(int type, int body) => Binder("lam", type, body);

    public int Pi(int type, int body) => Binder("forallE", type, body);

    public int Let(int type, int value, int body)
        => Term($$$""""letE":{"body":{{{body}}},"name":{{{Name("x")}}},"nondep":false,"type":{{{type}}},"value":{{{value}}}}"""");

    public int Proj(string structure, int field, int of) => Term($$$""""proj":{"idx":{{{field}}},"struct":{{{of}}},"typeName":{{{Name(structure)}}}}"""");

    /// <summary>A term with an annotation, which means nothing to a kernel.</summary>
    public int Annotated(int term) => Term($$$""""mdata":{"data":{},"expr":{{{term}}}}"""");

    /// <summary><c>@Eq.{1} type left right</c>.</summary>
    public int Equal(int type, int left, int right) => App(Const("Eq", One), type, left, right);

    /// <summary><c>@Eq.refl.{1} type value</c>.</summary>
    public int Refl(int type, int value) => App(Const("Eq.refl", One), type, value);

    private string Names(IEnumerable<string> names) => string.Join(',', names.Select(Name));

    public ExportBuilder Axiom(string name, int type, params string[] levelParams)
    {
        _lines.Add($$$"""{"axiom":{"isUnsafe":false,"levelParams":[{{{Names(levelParams)}}}],"name":{{{Name(name)}}},"type":{{{type}}}}}""");
        return this;
    }

    public ExportBuilder Definition(string name, int type, int value, params string[] levelParams)
    {
        int n = Name(name);
        _lines.Add($$$"""{"def":{"all":[{{{n}}}],"hints":"abbrev","levelParams":[{{{Names(levelParams)}}}],"name":{{{n}}},"safety":"safe","type":{{{type}}},"value":{{{value}}}}}""");
        return this;
    }

    public ExportBuilder Opaque(string name, int type, int value)
    {
        int n = Name(name);
        _lines.Add($$$"""{"opaque":{"all":[{{{n}}}],"isUnsafe":false,"levelParams":[],"name":{{{n}}},"type":{{{type}}},"value":{{{value}}}}}""");
        return this;
    }

    public ExportBuilder Theorem(string name, int type, int value, params string[] levelParams)
    {
        int n = Name(name);
        _lines.Add($$$"""{"thm":{"all":[{{{n}}}],"levelParams":[{{{Names(levelParams)}}}],"name":{{{n}}},"type":{{{type}}},"value":{{{value}}}}}""");
        return this;
    }

    /// <summary>
    /// <c>inductive name : Type | c1 | c2 …</c> with constructors without arguments, and its
    /// recursor. With <paramref name="wrongRule"/> the recursor maps the first constructor to
    /// the case of the last one.
    /// </summary>
    public ExportBuilder Enumeration(string name, string[] constructors, bool wrongRule = false)
    {
        int type = Sort(One), it = Const(name), motiveSort = Sort(Parameter("u")), motive = Pi(it, motiveSort);
        int[] made = [.. constructors.Select(c => Const(name + "." + c))];
        int count = made.Length;
        // {motive : name → Sort u} → motive c1 → … → (t : name) → motive t
        int recursor = Pi(it, App(Var(count + 1), Var(0)));
        for (int i = count - 1; i >= 0; i--) recursor = Pi(App(Var(i), made[i]), recursor);
        recursor = Pi(motive, recursor);
        int Rule(int which)
        {
            int body = Var(count - 1 - which);
            for (int i = count - 1; i >= 0; i--) body = Lam(App(Var(i), made[i]), body);
            return Lam(motive, body);
        }

        int n = Name(name);
        string built = string.Join(',', constructors.Select((c, i) =>
            $$$"""{"cidx":{{{i}}},"induct":{{{n}}},"isUnsafe":false,"levelParams":[],"name":{{{Name(name + "." + c)}}},"numFields":0,"numParams":0,"type":{{{it}}}}"""));
        string rules = string.Join(',', constructors.Select((c, i) =>
            $$$"""{"ctor":{{{Name(name + "." + c)}}},"nfields":0,"rhs":{{{Rule(wrongRule && i == 0 ? count - 1 : i)}}}}"""));
        string one = count == 1 ? "true" : "false";
        string features = LeanProfile.Renovated
            ? "\"" + $$""""hasEta":{{one}},"hasLargeElim":true,"hasProjections":{{one}},"isImpredicative":false,"isK":false,"isRec":false""""
            : """
              "isRec":false,"isReflexive":false
              """;
        _lines.Add("{\"inductive\":{\"ctors\":[" + built + "],\"recs\":[{\"" +
            $$""""all":[{{n}}],"isUnsafe":false,"k":false,"levelParams":[{{Name("u")}}],"name":{{Name(name + ".rec")}},"numIndices":0,"numMinors":{{count}},"numMotives":1,"numParams":0,"rules":[{{rules}}],"type":{{recursor}}}"""" +
            $$$"""],"types":[{"all":[{{{n}}}],"ctors":[{{{Names(constructors.Select(c => name + "." + c))}}}],{{{features}}},"isUnsafe":false,"levelParams":[],"name":{{{n}}},"numIndices":0,"numNested":0,"numParams":0,"type":{{{type}}}}]}}""");
        return this;
    }
}
