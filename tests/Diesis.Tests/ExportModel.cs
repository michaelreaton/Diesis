// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;

namespace Diesis.Tests;

/// <summary>
/// An export as what its lines mean: every index is a reference to the name, level or term it
/// stands for. Written again after an edit, the lines are numbered afresh in the order in which
/// they are needed, as an exporter that runs again numbers them.
/// </summary>
internal sealed class ExportModel
{
    /// <summary>One line: its text around the references, and what it refers to.</summary>
    internal sealed class Node(char table, List<string> text, List<Node?> parts)
    {
        /// <summary><c>n</c>, <c>l</c> or <c>e</c>, and <c>d</c> for a declaration.</summary>
        public char Table { get; } = table;

        /// <summary>One piece more than there are parts.</summary>
        public List<string> Text { get; } = text;

        /// <summary>Null is the index of the line itself.</summary>
        public List<Node?> Parts { get; } = parts;

        public Node Copy() => new(Table, [.. Text], [.. Parts]);

        public string Whole => string.Join('#', Text);

        /// <summary>Where the reference after a key stands among the parts, for the last such key in the line.</summary>
        public int At(string key) => Text.FindLastIndex(t => t.EndsWith($"\"{key}\":", StringComparison.Ordinal));

        public Node this[string key]
        {
            get => Parts[At(key)]!;
            set => Parts[At(key)] = value;
        }
    }

    // The empty name and level 0 have no line. They are index 0.
    private readonly Node _noName = new('n', ["0"], []), _zero = new('l', ["0"], []);

    public string Header { get; set; } = "";
    public List<Node> Declarations { get; } = [];
    public List<Node> Names { get; } = [];
    public List<Node> Terms { get; } = [];

    /// <summary>Whether the parts of a line are written from the last to the first.</summary>
    public bool PartsBackwards { get; set; }

    public static ExportModel Load(string path) => Parse(File.ReadAllText(path));

    /// <summary>The same declarations with the numbers in the order of the lines, as Lean 4.38 wants them.</summary>
    public static string InOrder(string export) => Parse(export).Write();

    public static ExportModel Parse(string export)
    {
        string[] lines = export.TrimEnd('\n').Split('\n');
        var model = new ExportModel { Header = lines[0] };
        // The lines of a file written by hand may have any numbers.
        Dictionary<int, Node> names = new() { [0] = model._noName }, levels = new() { [0] = model._zero }, terms = [];
        foreach (string line in lines.Skip(1))
        {
            char table = line.Contains("\"in\":", StringComparison.Ordinal) ? 'n'
                : line.Contains("\"il\":", StringComparison.Ordinal) ? 'l'
                : line.Contains("\"ie\":", StringComparison.Ordinal) ? 'e' : 'd';
            var node = new Node(table, [], []);
            string key = "";
            int from = 0, number = 0;
            for (int p = 0; p < line.Length;)
            {
                if (line[p] == '"')
                {
                    int end = p + 1;
                    while (line[end] != '"') end += line[end] == '\\' ? 2 : 1;
                    if (line[end + 1] == ':') key = line[(p + 1)..end];
                    p = end + 1;
                    continue;
                }
                if (!char.IsAsciiDigit(line[p]))
                {
                    p++;
                    continue;
                }
                int stop = p;
                while (char.IsAsciiDigit(line[stop])) stop++;
                bool own = key is "in" or "il" or "ie";
                Dictionary<int, Node>? refersTo = key switch
                {
                    "arg" or "fn" or "body" or "type" or "value" or "struct" or "rhs" => terms,
                    "name" or "typeName" or "pre" or "all" or "ctors" or "ctor" or "induct" or "levelParams" or "param" => names,
                    "us" or "sort" or "succ" or "max" or "imax" => levels,
                    _ => null,
                };
                if (own || refersTo is not null)
                {
                    int index = int.Parse(line[p..stop], System.Globalization.CultureInfo.InvariantCulture);
                    if (own) number = index;
                    node.Text.Add(line[from..p]);
                    node.Parts.Add(own ? null : refersTo![index]);
                    from = stop;
                }
                p = stop;
            }
            node.Text.Add(line[from..]);
            switch (table)
            {
                case 'n':
                    names[number] = node;
                    model.Names.Add(node);
                    break;
                case 'l':
                    levels[number] = node;
                    break;
                case 'e':
                    terms[number] = node;
                    model.Terms.Add(node);
                    break;
                default:
                    model.Declarations.Add(node);
                    break;
            }
        }
        return model;
    }

    public string Write()
    {
        var o = new StringBuilder(Header).Append('\n');
        var index = new Dictionary<Node, int>(ReferenceEqualityComparer.Instance) { [_noName] = 0, [_zero] = 0 };
        int names = 1, levels = 1, terms = 0;
        void Emit(Node node)
        {
            if (index.ContainsKey(node)) return;
            for (int i = 0; i < node.Parts.Count; i++)
                if (node.Parts[PartsBackwards ? node.Parts.Count - 1 - i : i] is { } part) Emit(part);
            int own = node.Table switch { 'n' => names++, 'l' => levels++, 'e' => terms++, _ => 0 };
            index.Add(node, own);
            for (int i = 0; i < node.Parts.Count; i++)
                o.Append(node.Text[i]).Append(node.Parts[i] is { } part ? index[part] : own);
            o.Append(node.Text[^1]).Append('\n');
        }
        // A declaration may stand in the list twice.
        foreach (Node declaration in Declarations) Emit(index.ContainsKey(declaration) ? declaration.Copy() : declaration);
        return o.ToString();
    }

    public string Write(string path)
    {
        File.WriteAllText(path, Write());
        return path;
    }

    // ---- finding and making things ---------------------------------------------------------

    private string FullName(Node name)
    {
        if (ReferenceEquals(name, _noName)) return "";
        string prefix = FullName(name["pre"]);
        string last = name.Text[^1].TrimEnd('}');
        // {"in":1,"str":{"pre":0,"str":"x"}} or {"in":1,"num":{"i":3,"pre":0}}
        last = last.Length > 0 ? last[(last.IndexOf(':', StringComparison.Ordinal) + 2)..^1]
            : name.Text[^2][(name.Text[^2].IndexOf("\"i\":", StringComparison.Ordinal) + 4)..].Split(',')[0];
        return prefix.Length == 0 ? last : prefix + "." + last;
    }

    public string NameOf(Node declaration) => FullName(declaration["name"]);

    public static string KindOf(Node declaration) => declaration.Text[0][2..declaration.Text[0].IndexOf('"', 2)];

    public int IndexOf(string name) => Declarations.FindIndex(d => NameOf(d) == name);

    public Node Declaration(string name) => Declarations[IndexOf(name)];

    public Node Name(string component, Node? prefix = null)
        => new('n', ["{\"in\":", ",\"str\":{\"pre\":", $",\"str\":\"{component}\"}}}}"], [null, prefix ?? _noName]);

    public static Node Variable(int index) => new('e', [$"{{\"bvar\":{index},\"ie\":", "}"], [null]);

    public static Node Apply(Node function, Node argument)
        => new('e', ["{\"app\":{\"arg\":", ",\"fn\":", "},\"ie\":", "}"], [argument, function, null]);

    public static Node Constant(Node name) => new('e', ["{\"const\":{\"name\":", ",\"us\":[]},\"ie\":", "}"], [name, null]);

    public Node Lambda(Node type, Node body, Node? name = null)
        => new('e', ["{\"ie\":", ",\"lam\":{\"binderInfo\":\"default\",\"body\":", ",\"name\":", ",\"type\":", "}}"],
            [null, body, name ?? _noName, type]);

    /// <summary>What the names of the theorems begin with that <see cref="Pad"/> adds.</summary>
    public const string Padding = "padding";

    /// <summary>
    /// Makes the export longer than several leaves with theorems that nothing rests on, so that an
    /// edit behind them leaves a common beginning.
    /// </summary>
    public void Pad(int at = 1, int count = 600)
    {
        Node from = Declaration("t_none");
        for (int i = 0; i < count; i++)
        {
            Node theorem = from.Copy(), name = Name($"{Padding}{i}" + new string('x', 250));
            for (int k = 0; k < theorem.Parts.Count; k++)
                if (ReferenceEquals(theorem.Parts[k], from["name"])) theorem.Parts[k] = name;
            Declarations.Insert(at + i, theorem);
        }
    }

    /// <summary>The identity function on the type of a declaration.</summary>
    public Node IdentityOn(Node type) => Lambda(type, Variable(0));

    /// <summary>Another proof of a theorem, or another value of a definition, as good as the one it had.</summary>
    public void Rewrite(string name)
    {
        Node declaration = Declaration(name);
        declaration["value"] = Apply(IdentityOn(declaration["type"]), declaration["value"]);
    }

    /// <summary>Gives a theorem a proof of something else.</summary>
    public void Break(string name)
    {
        Node declaration = Declaration(name);
        declaration["value"] = IdentityOn(declaration["type"]);
    }

    public static Node Axiom(Node name, Node levelParamsOf, Node type)
    {
        // {"thm":{"all":[n],"levelParams":[..],"name":n,"type":t,"value":v}}
        int first = levelParamsOf.Text.FindIndex(t => t.Contains("\"levelParams\":[", StringComparison.Ordinal));
        int last = levelParamsOf.At("name");
        List<string> text = [.. levelParamsOf.Text[first..(last + 1)]];
        text[0] = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[" + text[0][(text[0].IndexOf("\"levelParams\":[", StringComparison.Ordinal) + 15)..];
        return new Node('d', [.. text, ",\"type\":", "}}"], [.. levelParamsOf.Parts[first..last], name, type]);
    }

    /// <summary>Makes an axiom of a theorem.</summary>
    public void Assume(string name)
    {
        int at = IndexOf(name);
        Declarations[at] = Axiom(Declarations[at]["name"], Declarations[at], Declarations[at]["type"]);
    }
}
