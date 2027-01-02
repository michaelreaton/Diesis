// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text;
using System.Text.Json;
using System.Text.Unicode;

namespace Diesis.Largo;

/// <summary>A file that says something which cannot be true, or that is not in the format.</summary>
public sealed class RejectedException(string message) : Exception(message);

/// <summary>A file with something that this checker does not support.</summary>
public sealed class DeclinedException(string message) : Exception(message);

/// <summary>A declaration without a promise that it is safe. The check has none of this kind.</summary>
internal sealed class UnsafeException(string message, params int[] names) : Exception(message)
{
    public int[] Names { get; } = names;
}

/// <summary>Reads what lean4export writes (format 3) and makes a tree of each declaration. Nothing is proved about this class.</summary>
/// <remarks>
/// What is compared here, and what is left to the check, is decided as in con-leche's own reader (ConLeche/Frontend/ExportC.lean), so that both give the same trees.
/// Some lines that it takes are refused by Lean, and so this reader refuses them, too: where a recursor of nested types has wrong counts, and where the name of a variable or a name in <c>all</c> is not there.
/// </remarks>
public sealed class ExportFile
{
    private static readonly string[] s_common = ["levelParams", "name", "type"];
    private static readonly string[] s_flags = ["isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"];

    private readonly Trees _trees;
    private readonly Places _names = new();
    private readonly Places _levels = new();
    private readonly Places _terms = new();
    private readonly List<int> _declarations = [];
    private readonly HashSet<int> _unsafe = [];

    private ExportFile(Trees trees)
    {
        _trees = trees;
        _names.TryAdd(0, trees.Tree(0));
        _levels.TryAdd(0, trees.Tree(0));
    }

    /// <summary>The declarations of the file, in their order.</summary>
    /// <param name="allLinesAlike">Whether no line takes the fast way. That is for tests.</param>
    public static List<int> Read(Trees trees, string path, bool allLinesAlike = false)
    {
        var file = new ExportFile(trees);
        int number = 0;
        string? unsupported = null;
        foreach (ReadOnlyMemory<byte> line in Lines(path))
        {
            number++;
            try
            {
                if (number > 1 && !allLinesAlike && file.TryPlainLine(line.Span)) continue;
                CheckTexts(line.Span);
                using JsonDocument document = JsonDocument.Parse(line, new JsonDocumentOptions { MaxDepth = int.MaxValue });
                file.Line(document.RootElement, number == 1);
            }
            catch (UnsafeException error)
            {
                // It says what the file is only if nothing in the rest is wrong.
                unsupported ??= error.Message;
                file._unsafe.UnionWith(error.Names);
            }
            catch (Exception error) when (error is JsonException or InvalidOperationException or FormatException or RejectedException)
            {
                throw new RejectedException($"line {number}: {error.Message}");
            }
        }
        // con-leche accepts it. But a file without a single line may have been cut off.
        if (number == 0) throw new DeclinedException("The file is empty.");
        if (unsupported is null) return file._declarations;
        // Lean refuses every safe declaration that speaks about such a constant.
        throw new DeclarationOrder(trees).UsesOneOf(file._declarations, file._unsafe) ? new RejectedException($"{unsupported}, and a safe declaration uses it") : new DeclinedException(unsupported);
    }

    /// <summary>The lines of a file. Only a line feed ends one, and the last line may have none. A line is good until the next one is asked for.</summary>
    private static IEnumerable<ReadOnlyMemory<byte>> Lines(string path)
    {
        using FileStream file = File.OpenRead(path);
        byte[] buffer = new byte[1 << 16];
        int begin = 0;
        int end = 0;
        while (true)
        {
            int searched = 0;
            int length;
            while ((length = buffer.AsSpan(begin + searched, end - begin - searched).IndexOf((byte)'\n')) < 0)
            {
                searched = end - begin;
                if (begin > 0) buffer.AsSpan(begin, searched).CopyTo(buffer);
                (begin, end) = (0, searched);
                if (end == buffer.Length) Array.Resize(ref buffer, checked(2 * buffer.Length));
                int read = file.Read(buffer, end, buffer.Length - end);
                if (read == 0)
                {
                    if (end > 0) yield return buffer.AsMemory(0, end);
                    yield break;
                }
                end += read;
            }
            yield return buffer.AsMemory(begin, searched + length);
            begin += searched + length + 1;
        }
    }

    /// <summary>Looks at every text and every number of a line, those that nobody asks for as well. A text that is none is refused and not replaced, because two names could become one.</summary>
    private static void CheckTexts(ReadOnlySpan<byte> line)
    {
        if (!Utf8.IsValid(line)) throw new RejectedException("these bytes are no UTF-8");
        var reader = new Utf8JsonReader(line, new JsonReaderOptions { MaxDepth = int.MaxValue });
        while (reader.Read())
        {
            // This throws at half of a surrogate pair.
            if (reader.TokenType is JsonTokenType.PropertyName or JsonTokenType.String) reader.GetString();
            if (reader.TokenType == JsonTokenType.Number && reader.ValueSpan.IndexOfAny((byte)'.', (byte)'e', (byte)'E') >= 0) throw new RejectedException("the format has no fractions and no exponents");
        }
    }

    private void Line(JsonElement line, bool first)
    {
        if (line.ValueKind != JsonValueKind.Object) throw new RejectedException("this is no object");
        List<JsonProperty> members = [.. line.EnumerateObject()];
        bool isHeader = members.Count == 1 && members[0].Name == "meta" && members[0].Value.ValueKind == JsonValueKind.Object;
        if (isHeader != first) throw new RejectedException("the header is the first line, and no other line is one");
        if (isHeader) return;
        if (members.Count == 1)
        {
            _declarations.Add(Declaration(members[0].Name, members[0].Value));
            return;
        }
        if (members.Count != 2) throw new RejectedException("this is no line of the format");
        int place = members.FindIndex(m => m.Name is "in" or "il" or "ie");
        if (place < 0) throw new RejectedException("a line without an index");
        BigInteger index = Number(members[place].Value);
        JsonProperty content = members[1 - place];
        (Places table, int value) = members[place].Name switch
        {
            "in" => (_names, Name(content)),
            "il" => (_levels, Level(content)),
            _ => (_terms, Term(content)),
        };
        if (!table.TryAdd(index, value)) throw new RejectedException($"index {index} is already there");
    }

    // The lines of which a file has very many, as lean4export writes them.

    /// <summary>Reads the line if it is one of these and nothing is wrong with it. If not, nothing has changed, and the other way says what is wrong.</summary>
    private bool TryPlainLine(ReadOnlySpan<byte> text)
    {
        var line = new LineReader(text);
        int one, two, three, index;
        if (line.Is("{\"app\":{\"arg\":"u8))
        {
            return line.Number(out one) && line.Is(",\"fn\":"u8) && line.Number(out two) && IsLast(ref line, out index)
                && _terms.TryFind(one, out one) && _terms.TryFind(two, out two) && _terms.TryAdd(index, _trees.Tree(4, two, one));
        }
        if (line.Is("{\"forallE\":"u8)) return Binder(ref line, out one, out two) && IsLast(ref line, out index) && _terms.TryAdd(index, _trees.Tree(6, one, two));
        if (line.Is("{\"const\":{\"name\":"u8))
        {
            if (!line.Number(out one) || !line.Is(",\"us\":["u8) || !_names.TryFind(one, out one)) return false;
            List<int> levels = [];
            if (!line.Is("]"u8))
            {
                do
                {
                    if (!line.Number(out two) || !_levels.TryFind(two, out two)) return false;
                    levels.Add(two);
                } while (line.Is(","u8));
                if (!line.Is("]"u8)) return false;
            }
            return IsLast(ref line, out index) && _terms.TryAdd(index, _trees.Tree(3, one, _trees.List(levels)));
        }
        if (line.Is("{\"in\":"u8))
        {
            if (!line.Number(out index)) return false;
            if (line.Is(",\"str\":{\"pre\":"u8))
            {
                return line.Number(out one) && line.Is(",\"str\":\""u8) && line.Text(out ReadOnlySpan<byte> last) && line.Is("}}"u8) && line.IsAtEnd
                    && _names.TryFind(one, out one) && _names.TryAdd(index, _trees.Tree(1, one, _trees.Text(Encoding.ASCII.GetString(last))));
            }
            return line.Is(",\"num\":{\"i\":"u8) && line.Number(out one) && line.Is(",\"pre\":"u8) && line.Number(out two) && line.Is("}}"u8) && line.IsAtEnd
                && _names.TryFind(two, out two) && _names.TryAdd(index, _trees.Tree(2, two, Trees.SmallNumber(one)));
        }
        if (!line.Is("{\"ie\":"u8) || !line.Number(out index)) return false;
        if (line.Is(",\"lam\":"u8)) return Binder(ref line, out one, out two) && line.Is("}}"u8) && line.IsAtEnd && _terms.TryAdd(index, _trees.Tree(5, one, two));
        if (!line.Is(",\"letE\":{\"body\":"u8) || !line.Number(out one) || !line.Is(",\"name\":"u8) || !line.Number(out int name) || !(line.Is(",\"nondep\":false,\"type\":"u8) || line.Is(",\"nondep\":true,\"type\":"u8))) return false;
        return line.Number(out two) && line.Is(",\"value\":"u8) && line.Number(out three) && line.Is("}}"u8) && line.IsAtEnd
            && _terms.TryFind(one, out one) && _terms.TryFind(two, out two) && _terms.TryFind(three, out three) && _names.TryFind(name, out _) && _terms.TryAdd(index, _trees.Tree(7, two, three, one));
    }

    /// <summary>The end of a line about a term, with the index of the term.</summary>
    private static bool IsLast(ref LineReader line, out int index)
    {
        index = 0;
        return line.Is("},\"ie\":"u8) && line.Number(out index) && line.Is("}"u8) && line.IsAtEnd;
    }

    /// <summary>What a binder has, up to the end of its object.</summary>
    private bool Binder(ref LineReader line, out int type, out int body)
    {
        (type, body) = (0, 0);
        return line.Is("{\"binderInfo\":\""u8) && (line.Is("default"u8) || line.Is("implicit"u8) || line.Is("strictImplicit"u8) || line.Is("instImplicit"u8))
            && line.Is("\",\"body\":"u8) && line.Number(out body) && line.Is(",\"name\":"u8) && line.Number(out int name) && line.Is(",\"type\":"u8) && line.Number(out type)
            && _terms.TryFind(body, out body) && _terms.TryFind(type, out type) && _names.TryFind(name, out _);
    }

    // Names, levels and terms.

    private int Name(JsonProperty content)
    {
        Members m;
        switch (content.Name)
        {
            case "str":
                m = new Members(content.Value, ["pre", "str"]);
                return _trees.Tree(1, Name(m["pre"]), _trees.Text(Text(m["str"])));
            case "num":
                m = new Members(content.Value, ["pre", "i"]);
                return _trees.Tree(2, Name(m["pre"]), _trees.Number(Number(m["i"])));
            default:
                throw new RejectedException($"no name is made by {content.Name}");
        }
    }

    private int Level(JsonProperty content)
    {
        int Two(int tag)
        {
            List<int> both = Levels(content.Value);
            if (both.Count != 2) throw new RejectedException("two levels are needed");
            return _trees.Tree(tag, both[0], both[1]);
        }
        return content.Name switch
        {
            "succ" => _trees.Tree(1, Level(content.Value)),
            "max" => Two(2),
            "imax" => Two(3),
            "param" => _trees.Tree(4, Name(content.Value)),
            _ => throw new RejectedException($"no level is made by {content.Name}"),
        };
    }

    private int Term(JsonProperty content)
    {
        JsonElement value = content.Value;
        Members m;
        switch (content.Name)
        {
            case "bvar":
                return _trees.Tree(0, _trees.Number(Number(value)));
            case "sort":
                return _trees.Tree(2, Level(value));
            case "const":
                m = new Members(value, ["name", "us"]);
                return _trees.Tree(3, Name(m["name"]), _trees.List(Levels(m["us"])));
            case "app":
                m = new Members(value, ["fn", "arg"]);
                return _trees.Tree(4, Term(m["fn"]), Term(m["arg"]));
            case "lam":
            case "forallE":
                m = new Members(value, ["binderInfo", "body", "name", "type"]);
                if (Text(m["binderInfo"]) is not ("default" or "implicit" or "strictImplicit" or "instImplicit")) throw new RejectedException("an unknown kind of binder");
                Name(m["name"]);
                return _trees.Tree(content.Name == "lam" ? 5 : 6, Term(m["type"]), Term(m["body"]));
            case "letE":
                m = new Members(value, ["body", "name", "type", "value"], ["nondep"]);
                Name(m["name"]);
                return _trees.Tree(7, Term(m["type"]), Term(m["value"]), Term(m["body"]));
            case "proj":
                m = new Members(value, ["idx", "struct", "typeName"]);
                return _trees.Tree(9, Name(m["typeName"]), _trees.Number(Number(m["idx"])), Term(m["struct"]));
            case "natVal":
                string digits = Text(value);
                if (digits.Length == 0 || !digits.All(char.IsAsciiDigit)) throw new RejectedException("this is no number");
                return _trees.Tree(8, _trees.Tree(0, _trees.Number(BigInteger.Parse(digits))));
            case "strVal":
                return _trees.Tree(8, _trees.Tree(1, _trees.Text(Text(value))));
            case "byteArrayVal":
                string pairs = Text(value);
                if (!pairs.All(c => c is >= '0' and <= '9' or >= 'a' and <= 'f')) throw new RejectedException("these are no bytes");
                int[] bytes = [.. Convert.FromHexString(pairs).Select(b => _trees.Boxed(3, b))];
                return _trees.Tree(8, _trees.Tree(2, _trees.Tree(0, _trees.Tree(0, _trees.List(bytes)))));
            default:
                throw new RejectedException($"no term is made by {content.Name}");
        }
    }

    // Declarations.

    /// <remarks>What is looked up before the question whether it is safe, and what after, is as in con-leche: it decides between rejected and declined.</remarks>
    private int Declaration(string kind, JsonElement value)
    {
        Members m;
        int constant;
        switch (kind)
        {
            case "axiom":
                m = new Members(value, [.. s_common, "isUnsafe"]);
                constant = Constant(m);
                if (m.Truth("isUnsafe") == true) throw new UnsafeException("an unsafe axiom", _trees.Part(constant, 0));
                return _trees.Tree(0, constant);
            case "def":
                m = new Members(value, [.. s_common, "safety", "value"], ["all", "hints"]);
                int hint = Hint(m);
                constant = Constant(m);
                string safety = Text(m["safety"]);
                if (safety is not ("safe" or "unsafe" or "partial")) throw new RejectedException("an unknown kind of safety");
                LookUpAll(m);
                if (safety != "safe") throw new UnsafeException("a definition that is not safe", _trees.Part(constant, 0));
                return _trees.Tree(1, constant, Term(m["value"]), hint);
            case "thm":
                m = new Members(value, [.. s_common, "value"], ["all"]);
                LookUpAll(m);
                return _trees.Tree(2, Constant(m), Term(m["value"]));
            case "opaque":
                m = new Members(value, [.. s_common, "isUnsafe", "value"], ["all"]);
                constant = Constant(m);
                LookUpAll(m);
                if (m.Truth("isUnsafe") == true) throw new UnsafeException("an unsafe opaque constant", _trees.Part(constant, 0));
                return _trees.Tree(3, constant, Term(m["value"]));
            case "quot":
                m = new Members(value, [.. s_common, "kind"]);
                int which = Array.IndexOf(["type", "ctor", "lift", "ind"], Text(m["kind"]));
                if (which < 0) throw new RejectedException("an unknown part of the quotient types");
                return _trees.Tree(5, _trees.Tree(which), Constant(m));
            case "inductive":
                return Block(new Members(value, ["ctors", "recs", "types"], ["all", "isUnsafe"]));
            default:
                throw new RejectedException($"no declaration is a {kind}");
        }
    }

    /// <summary>Nobody uses the list of what was declared together, but Lean asks whether its names are there.</summary>
    private void LookUpAll(Members m)
    {
        if (m.Has("all")) Names(m, "all");
    }

    private int Constant(Members m) => _trees.Tree(0, Name(m["name"]), _trees.List(Names(m, "levelParams")), Term(m["type"]));

    private int Hint(Members m)
    {
        if (!m.Has("hints")) return _trees.Tree(2, _trees.Number(0));
        JsonElement hints = m["hints"];
        if (hints.ValueKind == JsonValueKind.Object) return _trees.Tree(2, _trees.Number(Number(new Members(hints, ["regular"])["regular"])));
        return Text(hints) switch
        {
            "opaque" => _trees.Tree(0),
            "abbrev" => _trees.Tree(1),
            _ => throw new RejectedException("an unknown hint"),
        };
    }

    /// <summary>Inductive types with their constructors and recursors.</summary>
    private int Block(Members m)
    {
        Members[] types = [.. Objects(m["types"]).Select(t => new Members(t, [.. s_common, "all", "ctors", "isRec", "isUnsafe", "numIndices", "numNested", "numParams"], ["isReflexive", .. s_flags]))];
        Members[] constructors = [.. Objects(m["ctors"]).Select(c => new Members(c, [.. s_common, "isUnsafe", "numFields", "numParams"], ["cidx", "induct"]))];
        Members[] recursors = [.. Objects(m["recs"]).Select(r => new Members(r, [.. s_common, "all", "isUnsafe", "k", "numIndices", "numMinors", "numMotives", "numParams", "rules"]))];
        Members[][] rulesOf = [.. recursors.Select(r => Objects(r["rules"]).Select(one => new Members(one, ["ctor", "nfields", "rhs"])).ToArray())];
        foreach (JsonElement constructor in types.SelectMany(t => Objects(t["ctors"]))) Number(constructor);
        if (types.Any(t => t.Truth("isUnsafe") == true)) throw new UnsafeException("an unsafe inductive type", [.. types.Concat(constructors).Concat(recursors).Select(x => Name(x["name"]))]);
        int[] flags = [.. types.Select(t => s_flags.Count(t.Has))];
        if (flags.Any(f => f != 0 && f != s_flags.Length) || flags.Distinct().Count() > 1) throw new RejectedException("the inductive types have not all the same flags");
        BigInteger[] counts = [.. types.Select(t => Number(t["numParams"])).Distinct()];
        if (counts.Length > 1) throw new DeclinedException("inductive types that do not agree on the number of parameters");
        BigInteger parameters = counts.Length == 0 ? 0 : counts[0];

        int[] typeNames = [.. types.Select(t => Name(t["name"]))];
        if (types.Concat(recursors).Any(x => !Names(x, "all").SequenceEqual(typeNames))) throw new RejectedException("a field 'all' does not name the types of the block");
        List<int>[] listed = [.. types.Select(t => Names(t, "ctors"))];
        if (listed.Sum(l => l.Count) != constructors.Length || listed.SelectMany(l => l).Distinct().Count() != constructors.Length) throw new RejectedException("the constructors are not the ones that the types list");
        Dictionary<int, Members> byName = [];
        foreach (Members c in constructors) byName[Name(c["name"])] = c;

        List<int> block = [];
        foreach (Members t in types) block.Add(_trees.Tree(3, Constant(t), Abilities(t)));
        for (int i = 0; i < types.Length; i++)
        {
            for (int j = 0; j < listed[i].Count; j++)
            {
                if (!byName.TryGetValue(listed[i][j], out Members? c)) throw new RejectedException("there is no such constructor");
                if (c.Has("cidx") && Number(c["cidx"]) != j) throw new RejectedException("a constructor has another place than it says");
                if (c.Has("induct") && Name(c["induct"]) != typeNames[i]) throw new RejectedException("a constructor belongs to another type than it says");
                if (parameters + Number(c["numFields"]) != Binders(Term(c["type"])).Count) throw new RejectedException("a constructor has another number of fields than it says");
                block.Add(_trees.Tree(4, Constant(c), _trees.Number(Number(c["numParams"])), _trees.Number(Number(c["numFields"])), typeNames[i]));
            }
        }
        bool isNested = types.Any(t => !Number(t["numNested"]).IsZero);
        for (int i = 0; i < recursors.Length; i++)
        {
            Members r = recursors[i];
            BigInteger motives = Number(r["numMotives"]);
            BigInteger minors = Number(r["numMinors"]);
            BigInteger indices = Number(r["numIndices"]);
            BigInteger before = Number(r["numParams"]) + motives + minors;
            // Each nested type has a recursor of its own, so there are as many motives as recursors. How many minor premises it brings is not in the file: the check finds the sum of the three.
            // Lean does not look at a recursor that says it is unsafe, and how the sum is divided changes nothing that is checked here.
            if (r.Truth("isUnsafe") != true && (Number(r["numParams"]) != parameters || motives != recursors.Length)) throw new RejectedException("a recursor has other counts than its block");
            if (!isNested) CheckCounts(r, parameters, motives, minors, indices, types, typeNames, constructors.Length);
            List<int> rules = [];
            foreach (Members rule in rulesOf[i])
            {
                rules.Add(_trees.Tree(0, Name(rule["ctor"]), _trees.Number(Number(rule["nfields"])), _trees.Tree(0), Term(rule["rhs"])));
            }
            block.Add(_trees.Tree(5, Constant(r), _trees.Number(before + indices), _trees.Number(before), _trees.Truth(r.Truth("k")!.Value), _trees.List(rules)));
        }
        return _trees.Tree(4, _trees.List(block), _trees.Number(parameters));
    }

    private void CheckCounts(Members recursor, BigInteger parameters, BigInteger motives, BigInteger minors, BigInteger indices, Members[] types, int[] typeNames, int constructors)
    {
        if (Number(recursor["numParams"]) != parameters || motives != types.Length || minors != constructors) throw new RejectedException("a recursor has other counts than its block");
        int name = Name(recursor["name"]);
        if (_trees.Tag(name) != 1 || _trees.Part(name, 1) != _trees.Text("rec")) return;
        for (int i = 0; i < types.Length; i++)
        {
            if (typeNames[i] != _trees.Part(name, 0)) continue;
            (int count, int end) = Binders(Term(types[i]["type"]));
            if (_trees.Tag(end) == 2 && parameters + indices != count) throw new RejectedException("a recursor has another number of indices than its type");
        }
    }

    /// <summary>What a type says about itself. The flags are what the file has, the rest is found by the check.</summary>
    private int Abilities(Members type)
    {
        int no = _trees.Truth(false);
        int none = _trees.Tree(0);
        int flags = type.Has(s_flags[0]) ? _trees.Tree(1, _trees.Tree(0, [.. s_flags.Select(f => _trees.Truth(type.Truth(f)!.Value))])) : none;
        return _trees.Tree(0, no, none, _trees.Number(0), _trees.Number(0), none, no, flags);
    }

    private (int Count, int End) Binders(int term)
    {
        int count = 0;
        for (; _trees.Tag(term) == 6; term = _trees.Part(term, 1)) count++;
        return (count, term);
    }

    // Parts of a line.

    private int Name(JsonElement index) => Find(_names, index);

    private int Level(JsonElement index) => Find(_levels, index);

    private int Term(JsonElement index) => Find(_terms, index);

    private static int Find(Places table, JsonElement index) =>
        table.TryFind(Number(index), out int value) ? value : throw new RejectedException($"nothing has the index {index}");

    private List<int> Levels(JsonElement list) => [.. Objects(list).Select(Level)];

    private List<int> Names(Members m, string key) => [.. Objects(m[key]).Select(Name)];

    private static JsonElement.ArrayEnumerator Objects(JsonElement list) => list.EnumerateArray();

    private static string Text(JsonElement value) => value.GetString() ?? throw new RejectedException("a text is needed");

    /// <summary>A natural number. JSON allows <c>-0</c> as well, and it is one.</summary>
    private static BigInteger Number(JsonElement value)
    {
        string text = value.ValueKind == JsonValueKind.Number ? value.GetRawText() : "";
        if (text == "-0") return BigInteger.Zero;
        return text.Length > 0 && text.All(char.IsAsciiDigit) ? BigInteger.Parse(text) : throw new RejectedException("a natural number is needed");
    }

    /// <summary>The members of an object: each needed one once, others only if they are allowed. Each has a value of the right kind, whether somebody uses it or not.</summary>
    private sealed class Members
    {
        private static readonly HashSet<string> s_numbers =
        [
            "arg", "body", "cidx", "ctor", "fn", "i", "idx", "induct", "name", "nfields", "numFields", "numIndices", "numMinors", "numMotives", "numNested", "numParams",
            "pre", "regular", "rhs", "struct", "type", "typeName", "value",
        ];

        private static readonly HashSet<string> s_lists = ["all", "levelParams", "us"];
        private static readonly HashSet<string> s_truths = ["isRec", "isReflexive", "isUnsafe", "k", "nondep", .. s_flags];

        private readonly Dictionary<string, JsonElement> _values = [];

        public Members(JsonElement value, string[] needed, string[]? allowed = null)
        {
            foreach (JsonProperty member in value.EnumerateObject())
            {
                if (!needed.Contains(member.Name) && allowed?.Contains(member.Name) != true) throw new RejectedException($"an unknown member {member.Name}");
                if (!_values.TryAdd(member.Name, member.Value)) throw new RejectedException($"two members {member.Name}");
                if (s_numbers.Contains(member.Name)) Number(member.Value);
                if (s_lists.Contains(member.Name)) foreach (JsonElement one in Objects(member.Value)) Number(one);
                if (s_truths.Contains(member.Name)) member.Value.GetBoolean();
            }
            foreach (string name in needed) if (!Has(name)) throw new RejectedException($"no member {name}");
        }

        public JsonElement this[string name] => _values[name];

        public bool Has(string name) => _values.ContainsKey(name);

        public bool? Truth(string name) => Has(name) ? _values[name].GetBoolean() : null;
    }

    /// <summary>What has which index. The indexes mostly come one after the other.</summary>
    private sealed class Places
    {
        private const int Nothing = int.MinValue;

        /// <summary>For the indexes that are at most twice as large as the number of them, and the others.</summary>
        private int[] _values = new int[1 << 10];
        private readonly Dictionary<BigInteger, int> _others = [];
        private int _count;

        public Places() => Array.Fill(_values, Nothing);

        public bool TryFind(int index, out int value)
        {
            if ((uint)index >= (uint)_values.Length) return _others.TryGetValue(index, out value);
            value = _values[index];
            return value != Nothing || (_others.Count > 0 && _others.TryGetValue(index, out value));
        }

        public bool TryFind(BigInteger index, out int value) => index <= int.MaxValue ? TryFind((int)index, out value) : _others.TryGetValue(index, out value);

        /// <summary>Whether nothing had this index before. If something had, nothing changes.</summary>
        public bool TryAdd(int index, int value)
        {
            if (TryFind(index, out _)) return false;
            while (index >= _values.Length && index < 2 * (long)_count + (1 << 10) && _values.Length < 1 << 30)
            {
                int length = _values.Length;
                Array.Resize(ref _values, 2 * length);
                Array.Fill(_values, Nothing, length, length);
            }
            if (index < _values.Length) _values[index] = value;
            else _others[index] = value;
            _count++;
            return true;
        }

        public bool TryAdd(BigInteger index, int value) => index <= int.MaxValue ? TryAdd((int)index, value) : _others.TryAdd(index, value);
    }
}
