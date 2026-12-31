// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;

namespace Diesis.Second;

/// <summary>
/// Reads an export file (LeanExport/Parse.lean, and Scan/Records.lean of Lean 4.38). Nothing is
/// checked here but the format: an index that is missing or taken, a key that is unknown, missing or
/// there twice, a name declared twice.
/// </summary>
internal sealed class Reader
{
    private readonly Dictionary<BigInteger, Name> _names = [];
    private readonly Dictionary<BigInteger, Level> _levels = [];
    private readonly Dictionary<BigInteger, Expr> _exprs = [];
    private readonly Terms _terms;
    private readonly bool _flags;
    private readonly int _rules;
    private long _line = 1;

    private Reader(Terms terms, Header header)
    {
        _terms = terms;
        _flags = header.Flags;
        _rules = header.Rules;
        _names.Add(0, terms.Names.Anonymous);
        _levels.Add(0, terms.Levels.Zero);
    }

    /// <summary>The constants of the file in its order.</summary>
    public Dictionary<Name, Constant> Constants { get; } = [];

    /// <summary>What Diesis asks of a record and Lean does not, if one breaks it.</summary>
    public string? Stricter { get; private set; }

    /// <summary>What the first line says.</summary>
    /// <param name="Lean">The version of Lean that wrote the file.</param>
    /// <param name="Flags">Whether inductive types come with the flags of Lean 4.38.</param>
    public sealed record Header(string Lean, bool Flags)
    {
        /// <summary>
        /// The kernel whose rules apply: 36, 37 or 38. The format decides first, because only the
        /// kernel of 4.38 knows the flags. Older kernels are not covered and get the rules of 4.36.
        /// </summary>
        public int Rules => Flags ? 38 : Lean.StartsWith("4.37.", StringComparison.Ordinal) ? 37 : 36;

        /// <summary>
        /// Whether the kernel of this version may run compiled code, see <see cref="NativeReduction"/>. The ones named here
        /// do not. Any other version counts as one that does.
        /// </summary>
        public bool MayRunNativeCode => Lean is not ("4.35.0" or "4.36.0" or "4.37.0" or "4.37.1" or "4.38.0-rc1"
            or "4.38.0, commit a8ad4dbebef375bdba9a6233afdb8ad52dbb16cd");
    }

    public static Header ReadHeader(byte[] line)
    {
        object? first;
        try
        {
            first = new Json(line, 36).Read();
        }
        catch (RefusedException e)
        {
            // Only the line itself says which version it is for, and Lean 4.36 and 4.37 do not look at it.
            throw new CannotFinishException("the first line cannot be read: " + e.Message);
        }

        if (first is Json.Members { Count: 1 } top && top.TryGetValue("meta", out object? value)
            && value is Json.Members meta)
        {
            string format = Version(meta, "format");
            if (format.Split('.') is not ["3", "1" or "2", _])
            {
                throw new CannotFinishException($"format '{format}' is not known here, only 3.1 and 3.2");
            }

            Header header = new(Version(meta, "lean"), format.StartsWith("3.2.", StringComparison.Ordinal));
            new Json(line, header.Rules).Read();
            return header;
        }

        throw new RefusedException("line 1: the first line is not the 'meta' header");

        static string Version(Json.Members meta, string of) =>
            meta.TryGetValue(of, out object? part) && part is Json.Members m
            && m.TryGetValue("version", out object? version) && version is string text
                ? text
                : throw new CannotFinishException($"the header does not say the version of '{of}'");
    }

    /// <summary>The lines of a file without their line ends.</summary>
    public static IEnumerable<byte[]> Lines(Stream file)
    {
        byte[] buffer = new byte[1 << 16];
        MemoryStream line = new();
        int read;
        while ((read = file.Read(buffer)) > 0)
        {
            int from = 0;
            for (int end; (end = Array.IndexOf(buffer, (byte)'\n', from, read - from)) >= 0; from = end + 1)
            {
                line.Write(buffer, from, end - from);
                yield return line.ToArray();
                line.SetLength(0);
            }

            line.Write(buffer, from, read - from);
        }

        if (line.Length > 0)
        {
            yield return line.ToArray();
        }
    }

    /// <summary>Reads everything after the header.</summary>
    public static Reader Read(IEnumerable<byte[]> lines, Terms terms, Header header, Action pause)
    {
        Reader reader = new(terms, header);
        foreach (byte[] line in lines)
        {
            pause();
            reader._line++;
            try
            {
                reader.Line(line);
            }
            catch (RefusedException e)
            {
                throw new RefusedException($"line {reader._line}: {e.Message}");
            }
        }

        return reader;
    }

    private static RefusedException Bad(string what) => new(what);

    /// <summary>An object that is read and not skipped, so each key must be there once.</summary>
    private static Json.Members Object(object? value) => value is not Json.Members members ? throw Bad("an object expected")
        : members.Twice is { } key ? throw Bad($"the key '{key}' occurs twice")
        : members;

    /// <summary>An object with exactly these keys. Before format 3.2 Lean did not mind others.</summary>
    private Json.Members Fields(object? value, params ReadOnlySpan<string> keys)
    {
        Json.Members members = Object(value);
        foreach (string key in keys)
        {
            if (!members.ContainsKey(key))
            {
                throw Bad($"the key '{key}' is missing");
            }
        }

        return !_flags || members.Count == keys.Length ? members : throw Bad("unknown key among " + string.Join(", ", members.Keys));
    }

    private static BigInteger Number(object? value) => value is BigInteger n ? n : throw Bad("a number expected");

    /// <summary>A number that is compared or counted to. One beyond this range behaves like the largest.</summary>
    private static int Small(object? value) => (int)BigInteger.Min(Number(value), int.MaxValue / 2);

    private static string Text(object? value) => value as string ?? throw Bad("a string expected");

    private static bool Flag(object? value) => value is bool b ? b : throw Bad("true or false expected");

    private static List<object?> List(object? value) => value as List<object?> ?? throw Bad("a list expected");

    private static T At<T>(Dictionary<BigInteger, T> table, object? index, string what) =>
        table.TryGetValue(Number(index), out T? found) ? found : throw Bad($"{what} {index} is not known");

    private Name NameAt(object? index) => At(_names, index, "name");

    private Name[] NamesAt(object? list) => List(list).Select(NameAt).ToArray();

    private Level LevelAt(object? index) => At(_levels, index, "level");

    private Expr ExprAt(object? index) => At(_exprs, index, "expression");

    private void Put<T>(Dictionary<BigInteger, T> table, object? index, T value, string what)
    {
        // Lean 4.38 wants every index in order, earlier versions want each once.
        if ((_flags && Number(index) != table.Count) || !table.TryAdd(Number(index), value))
        {
            throw Bad($"{what} {index} is out of order or there twice");
        }
    }

    private void Line(byte[] line)
    {
        Json.Members top = Object(new Json(line, _rules).Read());

        if (top.Count == 1)
        {
            KeyValuePair<string, object?> only = top.First();
            Declaration(only.Key, only.Value);
            return;
        }

        string? index = top.Count == 2 ? top.Keys.FirstOrDefault(k => k is "in" or "il" or "ie") : null;
        if (index is null)
        {
            throw Bad("unknown keys " + string.Join(", ", top.Keys));
        }

        (string kind, object? value) = top.First(p => p.Key != index);
        switch (index)
        {
            case "in":
                Put(_names, top[index], ReadName(kind, value), "name");
                break;
            case "il":
                Put(_levels, top[index], ReadLevel(kind, value), "level");
                break;
            default:
                Put(_exprs, top[index], ReadExpr(kind, value), "expression");
                break;
        }
    }

    private Name ReadName(string kind, object? value)
    {
        switch (kind)
        {
            case "str":
                Json.Members s = Fields(value, "pre", "str");
                return _terms.Names.Str(NameAt(s["pre"]), Text(s["str"]));
            case "num":
                Json.Members n = Fields(value, "pre", "i");
                return _terms.Names.Num(NameAt(n["pre"]), Number(n["i"]));
            default:
                throw Bad($"unknown kind of name '{kind}'");
        }
    }

    private Level ReadLevel(string kind, object? value)
    {
        switch (kind)
        {
            case "succ":
                return _terms.Levels.Succ(LevelAt(value));
            case "param":
                return _terms.Levels.Param(NameAt(value));
            case "max" or "imax":
                List<object?> two = List(value);
                if (two.Count != 2)
                {
                    throw Bad("two levels expected");
                }

                Level a = LevelAt(two[0]), b = LevelAt(two[1]);
                return kind == "max" ? _terms.Levels.RawMax(a, b) : _terms.Levels.RawIMax(a, b);
            default:
                throw Bad($"unknown kind of level '{kind}'");
        }
    }

    private Expr ReadExpr(string kind, object? value)
    {
        switch (kind)
        {
            case "bvar":
                return _terms.BVar(Small(value));
            case "sort":
                return _terms.Sort(LevelAt(value));
            case "const":
                Json.Members c = Fields(value, "name", "us");
                return _terms.Const(NameAt(c["name"]), List(c["us"]).Select(LevelAt).ToArray());
            case "app":
                Json.Members f = Fields(value, "fn", "arg");
                return _terms.App(ExprAt(f["fn"]), ExprAt(f["arg"]));
            case "lam" or "forallE":
                Json.Members b = Fields(value, "name", "type", "body", "binderInfo");
                NameAt(b["name"]);
                if (Text(b["binderInfo"]) is not ("default" or "implicit" or "strictImplicit" or "instImplicit"))
                {
                    throw Bad("unknown binderInfo");
                }

                return _terms.Bind(kind == "lam" ? ExprKind.Lambda : ExprKind.Pi, ExprAt(b["type"]), ExprAt(b["body"]));
            case "letE":
                Json.Members l = Fields(value, "name", "type", "value", "body", "nondep");
                NameAt(l["name"]);
                return _terms.Let(ExprAt(l["type"]), ExprAt(l["value"]), ExprAt(l["body"]), Flag(l["nondep"]) ? 1 : 0);
            case "proj":
                Json.Members p = Fields(value, "typeName", "idx", "struct");
                return _terms.Proj(NameAt(p["typeName"]), Small(p["idx"]), ExprAt(p["struct"]));
            case "mdata":
                Json.Members m = Fields(value, "expr", "data");
                return m["data"] is Json.Members ? _terms.MData(ExprAt(m["expr"])) : throw Bad("mdata without an object");
            case "natVal":
                return _terms.Nat(Numeral(Text(value)));
            case "strVal":
                return _terms.String(Text(value));
            case "byteArrayVal" when _flags:
                string hex = Text(value);
                return hex.Length % 2 == 0 && hex.All(char.IsAsciiHexDigitLower)
                    ? _terms.Bytes(Convert.FromHexString(hex))
                    : throw Bad("byteArrayVal is not pairs of lowercase hexadecimal digits");
            default:
                throw Bad($"unknown kind of expression '{kind}'");
        }
    }

    /// <summary>String.toNat? up to 4.37, which takes one <c>_</c> between two digits, and decimalValue? from 4.38 on.</summary>
    private BigInteger Numeral(string text)
    {
        string[] groups = _rules < 38 ? text.Split('_') : [text];
        return groups.All(g => g.Length > 0 && g.All(char.IsAsciiDigit))
            ? BigInteger.Parse(string.Concat(groups), NumberStyles.None, CultureInfo.InvariantCulture)
            : throw Bad("natVal is not a decimal number");
    }

    private void Add(Constant c)
    {
        c.Line = _line;
        if (!Constants.TryAdd(c.Name, c))
        {
            throw Bad($"'{c.Name}' is declared twice");
        }
    }

    private void Declaration(string kind, object? value)
    {
        Json.Members d;
        switch (kind)
        {
            case "axiom":
                d = Fields(value, "name", "levelParams", "type", "isUnsafe");
                Add(new Axiom
                {
                    Name = NameAt(d["name"]),
                    Params = NamesAt(d["levelParams"]),
                    Type = ExprAt(d["type"]),
                    Skipped = Flag(d["isUnsafe"]),
                });
                break;
            case "def":
                d = Fields(value, "name", "levelParams", "type", "value", "hints", "safety", "all");
                NamesAt(d["all"]);
                Add(new Definition
                {
                    Name = NameAt(d["name"]),
                    Params = NamesAt(d["levelParams"]),
                    Type = ExprAt(d["type"]),
                    Value = ExprAt(d["value"]),
                    Hint = d["hints"] switch
                    {
                        "opaque" => Definition.Last,
                        "abbrev" => Definition.Abbreviation,
                        object hint => (long)(Number(Fields(hint, "regular")["regular"]) & uint.MaxValue),
                        _ => throw Bad("unknown hints"),
                    },
                    Skipped = Text(d["safety"]) switch
                    {
                        "safe" => false,
                        "unsafe" or "partial" => true,
                        _ => throw Bad("unknown safety"),
                    },
                });
                break;
            case "thm":
                d = Fields(value, "name", "levelParams", "type", "value", "all");
                NamesAt(d["all"]);
                Add(new Definition
                {
                    Name = NameAt(d["name"]),
                    Params = NamesAt(d["levelParams"]),
                    Type = ExprAt(d["type"]),
                    Value = ExprAt(d["value"]),
                    IsTheorem = true,
                });
                break;
            case "opaque":
                // Early exporters left isUnsafe out here (LeanExport/Parse.lean of 4.37, parseOpaqueInfo).
                d = _flags
                    ? Fields(value, "name", "levelParams", "type", "value", "isUnsafe", "all")
                    : Fields(value, "name", "levelParams", "type", "value", "all");
                NamesAt(d["all"]);
                Add(new Definition
                {
                    Name = NameAt(d["name"]),
                    Params = NamesAt(d["levelParams"]),
                    Type = ExprAt(d["type"]),
                    Value = ExprAt(d["value"]),
                    IsOpaque = true,
                    Skipped = d.TryGetValue("isUnsafe", out object? isUnsafe) && Flag(isUnsafe),
                });
                break;
            case "quot":
                d = Fields(value, "name", "levelParams", "type", "kind");
                Add(new Quotient
                {
                    Name = NameAt(d["name"]),
                    Params = NamesAt(d["levelParams"]),
                    Type = ExprAt(d["type"]),
                    Role = d["kind"] is "type" or "ctor" or "lift" or "ind" ? Text(d["kind"]) : throw Bad("unknown kind of quot"),
                });
                break;
            case "inductive":
                d = Fields(value, "types", "ctors", "recs");
                Name[] types = List(d["types"]).Select(AddInductive).ToArray();
                if (Array.Find(types, t => !((Inductive)Constants[t]).All.AsSpan().SequenceEqual(types)) is { } other)
                {
                    Stricter ??= $"the record of '{other}' does not hold the types of one family in the order it lists them";
                }

                List(d["ctors"]).ForEach(AddConstructor);
                List(d["recs"]).ForEach(AddRecursor);
                break;
            default:
                throw Bad($"unknown record '{kind}'");
        }
    }

    private Name AddInductive(object? value)
    {
        Json.Members d = _flags
            ? Fields(value, "name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested", "isRec",
                "isUnsafe", "isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim")
            : Fields(value, "name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested", "isRec",
                "isUnsafe", "isReflexive");
        Name name = NameAt(d["name"]);
        Add(new Inductive
        {
            Name = name,
            Params = NamesAt(d["levelParams"]),
            Type = ExprAt(d["type"]),
            NumParams = Small(d["numParams"]),
            NumIndices = Small(d["numIndices"]),
            All = NamesAt(d["all"]),
            Constructors = NamesAt(d["ctors"]),
            NumNested = Small(d["numNested"]),
            IsRecursive = Flag(d["isRec"]),
            Skipped = Flag(d["isUnsafe"]),
            IsReflexive = !_flags && Flag(d["isReflexive"]),
            IsImpredicative = _flags && Flag(d["isImpredicative"]),
            IsK = _flags && Flag(d["isK"]),
            HasProjections = _flags && Flag(d["hasProjections"]),
            HasEta = _flags && Flag(d["hasEta"]),
            HasLargeElim = _flags && Flag(d["hasLargeElim"]),
        });
        return name;
    }

    private void AddConstructor(object? value)
    {
        Json.Members d = Fields(value, "name", "levelParams", "type", "induct", "cidx", "numParams", "numFields", "isUnsafe");
        Add(new Constructor
        {
            Name = NameAt(d["name"]),
            Params = NamesAt(d["levelParams"]),
            Type = ExprAt(d["type"]),
            Inductive = NameAt(d["induct"]),
            Index = Small(d["cidx"]),
            NumParams = Small(d["numParams"]),
            NumFields = Small(d["numFields"]),
            Skipped = Flag(d["isUnsafe"]),
        });
    }

    private void AddRecursor(object? value)
    {
        Json.Members d = Fields(value, "name", "levelParams", "type", "all", "numParams", "numIndices", "numMotives",
            "numMinors", "rules", "k", "isUnsafe");
        Add(new Recursor
        {
            Name = NameAt(d["name"]),
            Params = NamesAt(d["levelParams"]),
            Type = ExprAt(d["type"]),
            All = NamesAt(d["all"]),
            NumParams = Small(d["numParams"]),
            NumIndices = Small(d["numIndices"]),
            NumMotives = Small(d["numMotives"]),
            NumMinors = Small(d["numMinors"]),
            Rules = List(d["rules"]).Select(ReadRule).ToArray(),
            IsK = Flag(d["k"]),
            Skipped = Flag(d["isUnsafe"]),
        });
    }

    private Rule ReadRule(object? value)
    {
        Json.Members d = Fields(value, "ctor", "nfields", "rhs");
        return new Rule(NameAt(d["ctor"]), Small(d["nfields"]), ExprAt(d["rhs"]));
    }
}
