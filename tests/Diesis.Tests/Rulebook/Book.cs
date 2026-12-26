// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Text;
using System.Text.Json;

namespace Diesis.Tests.Rulebook;

/// <summary>A universe level as a file writes it.</summary>
internal abstract record Lv
{
    public static readonly Lv Zero = new LZero();
    public static readonly Lv One = new LSucc(Zero);
    public static readonly Lv Two = new LSucc(One);
    public static Lv P(string name) => new LParam(name);
    public static Lv S(Lv l) => new LSucc(l);
    public static Lv Max(Lv a, Lv b) => new LMax(a, b);
    public static Lv IMax(Lv a, Lv b) => new LIMax(a, b);
}

internal sealed record LZero : Lv;
internal sealed record LSucc(Lv Of) : Lv;
internal sealed record LMax(Lv A, Lv B) : Lv;
internal sealed record LIMax(Lv A, Lv B) : Lv;
internal sealed record LParam(string Name) : Lv;

/// <summary>
/// A term. Variables under a binder are written with <see cref="Local"/> and closed by
/// <see cref="Pi"/> and <see cref="Lam"/>; <see cref="Var"/> writes an index directly.
/// </summary>
internal abstract class T
{
    public static T Prop { get; } = new TSort(Lv.Zero);
    public static T Type0 { get; } = new TSort(Lv.One);
    public static T Sort(Lv l) => new TSort(l);
    public static T C(string name, params Lv[] levels) => new TConst(name, levels);
    public static T Var(int index) => new TVar(index);
    public static T Nat(string digits) => new TNat(digits);
    public static T Str(string text) => new TStr(text);
    /// <summary>A byte array literal, which files from 4.38 on have, by its hexadecimal digits.</summary>
    public static T Hex(string digits) => new TBytes(digits);
    public static T Proj(string structure, string index, T of) => new TProj(structure, index, of);
    public static T Let(string name, T type, T value, T body) => new TLet(name, type, value, body);
    public static TLocal Local(string name, T type) => new(name, type);

    public T this[params T[] args] => args.Aggregate(this, static (f, a) => new TApp(f, a));

    /// <summary>The function type over the locals, outermost first.</summary>
    public static T Pi(IEnumerable<TLocal> locals, T body) => Close(locals, body, pi: true);
    public static T Pi(TLocal local, T body) => Close([local], body, pi: true);
    public static T Lam(IEnumerable<TLocal> locals, T body) => Close(locals, body, pi: false);
    public static T Lam(TLocal local, T body) => Close([local], body, pi: false);
    public static T Arrow(T from, T to) => new TBind(true, "a", from, to.Lift(0, 1));
    /// <summary>The term with an annotation around it, as a file keeps it from <c>--export-mdata</c>.</summary>
    public static T Meta(T of) => new TMeta(of);
    public static T LetIn(TLocal local, T value, T body) => new TLet(local.Name, local.Type, value, body.Abstract(local, 0));

    private static T Close(IEnumerable<TLocal> locals, T body, bool pi)
        => locals.Reverse().Aggregate(body, (b, x) => new TBind(pi, x.Name, x.Type, b.Abstract(x, 0)));

    /// <summary>Replaces parts of a term from the top; <paramref name="f"/> gets the binders passed.</summary>
    public T Map(int depth, Func<T, int, T?> f) => f(this, depth) ?? this switch
    {
        TApp a => new TApp(a.F.Map(depth, f), a.A.Map(depth, f)),
        TBind b => new TBind(b.IsPi, b.Name, b.Type.Map(depth, f), b.Body.Map(depth + 1, f)),
        TLet l => new TLet(l.Name, l.Type.Map(depth, f), l.Value.Map(depth, f), l.Body.Map(depth + 1, f)),
        TProj p => new TProj(p.Structure, p.Index, p.Of.Map(depth, f)),
        TMeta m => new TMeta(m.Of.Map(depth, f)),
        _ => this,
    };

    public T Lift(int from, int by) => Map(from, (t, d) => t is TVar v ? v.Index >= d ? new TVar(v.Index + by) : v : null);
    public T Abstract(TLocal x, int depth) => Map(depth, (t, d) => ReferenceEquals(t, x) ? new TVar(d) : null);
    public T Instantiate(T value) => Map(0, (t, d) => t is not TVar v ? null
        : v.Index == d ? value.Lift(0, d) : v.Index > d ? new TVar(v.Index - 1) : v);

    public bool Mentions(Func<T, bool> what)
    {
        bool found = false;
        Map(0, (t, _) => { found |= what(t); return found ? t : null; });
        return found;
    }

    public (T Head, List<T> Args) Spine()
    {
        var args = new List<T>();
        T t = this;
        for (; t is TApp a; t = a.F) args.Insert(0, a.A);
        return (t, args);
    }

    /// <summary>Equality as written, binder names aside.</summary>
    public static bool Same(T a, T b) => ReferenceEquals(a, b) || (a, b) switch
    {
        (TVar x, TVar y) => x.Index == y.Index,
        (TSort x, TSort y) => x.Level == y.Level,
        (TConst x, TConst y) => x.Name == y.Name && x.Levels.SequenceEqual(y.Levels),
        (TApp x, TApp y) => Same(x.F, y.F) && Same(x.A, y.A),
        (TBind x, TBind y) => x.IsPi == y.IsPi && Same(x.Type, y.Type) && Same(x.Body, y.Body),
        (TLet x, TLet y) => Same(x.Type, y.Type) && Same(x.Value, y.Value) && Same(x.Body, y.Body),
        (TProj x, TProj y) => x.Structure == y.Structure && x.Index == y.Index && Same(x.Of, y.Of),
        (TMeta x, TMeta y) => Same(x.Of, y.Of),
        (TNat x, TNat y) => x.Digits == y.Digits,
        (TStr x, TStr y) => x.Text == y.Text,
        (TBytes x, TBytes y) => x.Digits == y.Digits,
        _ => false,
    };
}

internal sealed class TVar(int index) : T { public int Index { get; } = index; }
internal sealed class TSort(Lv level) : T { public Lv Level { get; } = level; }
internal sealed class TConst(string name, Lv[] levels) : T { public string Name { get; } = name; public Lv[] Levels { get; } = levels; }
internal sealed class TApp(T f, T a) : T { public T F { get; } = f; public T A { get; } = a; }
internal sealed class TNat(string digits) : T { public string Digits { get; } = digits; }
internal sealed class TStr(string text) : T { public string Text { get; } = text; }
internal sealed class TBytes(string digits) : T { public string Digits { get; } = digits; }
internal sealed class TLocal(string name, T type) : T { public string Name { get; } = name; public T Type { get; } = type; }
internal sealed class TBind(bool isPi, string name, T type, T body) : T
{
    public bool IsPi { get; } = isPi;
    public string Name { get; } = name;
    public T Type { get; } = type;
    public T Body { get; } = body;
    public string Info { get; init; } = "default";
}
internal sealed class TLet(string name, T type, T value, T body) : T
{
    public string Name { get; } = name;
    public T Type { get; } = type;
    public T Value { get; } = value;
    public T Body { get; } = body;
}
internal sealed class TMeta(T of) : T { public T Of { get; } = of; }
internal sealed class TProj(string structure, string index, T of) : T
{
    public string Structure { get; } = structure;
    public string Index { get; } = index;
    public T Of { get; } = of;
}

/// <summary>A constructor as declared; the fields that a file states apart can be made to lie.</summary>
internal sealed class Ctor(string name, T type)
{
    public string Name { get; set; } = name;
    public T Type { get; set; } = type;

    /// <summary>What the record says in place of the truth, by member name, as JSON.</summary>
    public Dictionary<string, string> Lies { get; } = [];
}

/// <summary>A type of a family. <see cref="Applied"/> is set for one that stands for a nested occurrence.</summary>
internal sealed class Member(string name, T type, params Ctor[] ctors)
{
    public string Name { get; } = name;
    public T Type { get; set; } = type;
    public List<Ctor> Ctors { get; } = [.. ctors];
    public Dictionary<string, string> Lies { get; } = [];

    /// <summary>
    /// For a nested occurrence, <c>J As</c> as a function of the family's parameters. Type and
    /// constructor types are then those of <c>J</c> at <c>As</c>, still under the parameters.
    /// </summary>
    public Func<T[], T>? Applied { get; init; }

    /// <summary>For a nested occurrence, the constructor at <c>As</c>, by its name.</summary>
    public Func<string, T[], T>? CtorApplied { get; init; }
}

internal sealed class Rule(string ctor, int fields, T rhs)
{
    public string Ctor { get; set; } = ctor;
    public int Fields { get; set; } = fields;
    public T Rhs { get; set; } = rhs;
}

internal sealed class Recursor(string name)
{
    public string Name { get; set; } = name;
    public List<string> LevelParams { get; set; } = [];
    public T Type { get; set; } = T.Prop;
    public int Params { get; set; }
    public int Indices { get; set; }
    public int Motives { get; set; }
    public int Minors { get; set; }
    public bool K { get; set; }
    public List<Rule> Rules { get; } = [];
    public Dictionary<string, string> Lies { get; } = [];
}

/// <summary>
/// An inductive family, with the recursors Lean derives for it.
/// </summary>
/// <remarks>
/// The recursors are made here, after <c>mk_rec_infos</c> and <c>mk_rec_rules</c> of Lean's
/// <c>inductive.cpp</c>, and not by the kernel under test. Lean's own checker has compared them
/// with its own for every file that is to be accepted.
/// </remarks>
internal sealed class Family
{
    public List<string> LevelParams { get; init; } = [];
    public string NumParams { get; set; } = "0";
    public int Params { get; init; }
    public List<Member> Types { get; init; } = [];
    public List<Member> Nested { get; init; } = [];

    /// <summary>Whether the recursors eliminate into every universe, and whether by rule K.</summary>
    public bool Large { get; init; } = true;
    public bool K { get; init; }

    /// <summary>Large elimination where Lean calculates it, whatever <see cref="Large"/> chooses from 4.38 on.</summary>
    public bool LargeUnflagged { get; init; }
    public bool Impredicative { get; init; }

    /// <summary>What Lean's <c>whnf</c> does to the types of this family, where it does anything.</summary>
    public Func<T, T> Whnf { get; init; } = static t => t;

    /// <summary>Changes the recursors before they are written.</summary>
    public Action<List<Recursor>>? Edit { get; init; }

    /// <summary>Whether the record lists its constructors and recursors from the last to the first.</summary>
    public bool Backwards { get; init; }

    /// <summary>Whether the record lists its types in another order than their <c>all</c>.</summary>
    public bool TypesBackwards { get; init; }

    /// <summary>A name for the motive's universe other than Lean's.</summary>
    public string? MotiveName { get; init; }

    public string MotiveUniverse
    {
        get
        {
            if (MotiveName is not null) return MotiveName;
            string u = "u";
            for (int i = 1; LevelParams.Contains(u); i++) u = "u_" + i.ToString(CultureInfo.InvariantCulture);
            return u;
        }
    }

    private Lv[] Levels => [.. LevelParams.Select(Lv.P)];

    public int IndicesOf(Member m)
    {
        T t = Whnf(m.Type);
        int n = -Params;
        for (; t is TBind { IsPi: true } b; n++) t = Whnf(b.Body);
        return Math.Max(n, 0);
    }

    public static int FieldsOf(Ctor c, int parameters)
    {
        int n = -parameters;
        for (T t = c.Type; t is TBind { IsPi: true } b; t = b.Body) n++;
        return Math.Max(n, 0);
    }

    public bool IsRecursive => Types.Any(m => m.Ctors.Any(c =>
    {
        for (T t = c.Type; t is TBind { IsPi: true } b; t = b.Body)
            if (b.Type.Mentions(x => x is TConst k && Types.Exists(o => o.Name == k.Name))) return true;
        return false;
    }));

    public List<Recursor> Recursors(bool flags = false)
    {
        bool Large = this.Large || (LargeUnflagged && !flags);
        List<Member> members = [.. Types, .. Nested];
        var parameters = new List<TLocal>();
        Open(Types[0].Type, Params, parameters, whnf: true);
        T[] ps = [.. parameters];
        T Applied(Member m) => m.Applied is { } f ? f(ps) : T.C(m.Name, Levels)[ps];

        Lv elim = Large ? Lv.P(MotiveUniverse) : Lv.Zero;
        var motives = new List<TLocal>();
        var indices = new List<List<TLocal>>();
        var majors = new List<TLocal>();
        foreach (Member m in members)
        {
            var own = new List<TLocal>();
            Open(AfterParams(m.Type, ps, whnf: true), int.MaxValue, own, whnf: true);
            TLocal major = T.Local("t", Applied(m)[[.. own]]);
            motives.Add(T.Local("motive", T.Pi(own, T.Pi(major, T.Sort(elim)))));
            indices.Add(own);
            majors.Add(major);
        }

        (int Target, List<T> Indices)? Occurrence(T t)
        {
            (T head, List<T> args) = t.Spine();
            for (int i = 0; i < members.Count; i++)
            {
                (T wanted, List<T> first) = Applied(members[i]).Spine();
                if (T.Same(head, wanted) && args.Count == first.Count + indices[i].Count
                    && first.Zip(args).All(p => T.Same(p.First, p.Second)))
                    return (i, args.GetRange(first.Count, args.Count - first.Count));
            }

            return null;
        }

        var minors = new List<TLocal>();
        var perCtor = new List<(int Owner, Ctor Ctor, List<TLocal> Fields, List<(TLocal Field, List<TLocal> Xs, int Target, List<T> Indices)> Recursive)>();
        for (int o = 0; o < members.Count; o++)
            foreach (Ctor c in members[o].Ctors)
            {
                var fields = new List<TLocal>();
                T conclusion = Open(AfterParams(c.Type, ps, whnf: false), int.MaxValue, fields, whnf: false);
                var recursive = new List<(TLocal, List<TLocal>, int, List<T>)>();
                foreach (TLocal field in fields)
                {
                    var xs = new List<TLocal>();
                    if (Occurrence(Open(field.Type, int.MaxValue, xs, whnf: true)) is { } hit)
                        recursive.Add((field, xs, hit.Target, hit.Indices));
                }

                T made = (members[o].CtorApplied is { } f ? f(c.Name, ps) : T.C(c.Name, Levels)[ps])[[.. fields]];
                List<T> at = Occurrence(conclusion)?.Indices ?? [];
                T minor = motives[o][[.. at]][made];
                IEnumerable<TLocal> hypotheses = recursive.Select(r => T.Local("ih",
                    T.Pi(r.Item2, motives[r.Item3][[.. r.Item4]][r.Item1[[.. r.Item2]]])));
                minors.Add(T.Local(c.Name[(c.Name.LastIndexOf('.') + 1)..], T.Pi(fields, T.Pi(hypotheses, minor))));
                perCtor.Add((o, c, fields, recursive));
            }

        string RecName(int i) => i < Types.Count ? Types[i].Name + ".rec"
            : Types[0].Name + ".rec_" + (i - Types.Count + 1).ToString(CultureInfo.InvariantCulture);
        List<string> levelParams = Large ? [MotiveUniverse, .. LevelParams] : [.. LevelParams];
        Lv[] levels = [.. levelParams.Select(Lv.P)];
        TLocal[] prefix = [.. parameters, .. motives, .. minors];
        var result = new List<Recursor>();
        for (int o = 0; o < members.Count; o++)
        {
            var rec = new Recursor(RecName(o))
            {
                LevelParams = [.. levelParams],
                Type = T.Pi([.. prefix, .. indices[o], majors[o]], motives[o][[.. indices[o]]][majors[o]]),
                Params = Params, Indices = indices[o].Count, Motives = members.Count, Minors = minors.Count, K = K,
            };
            for (int m = 0; m < perCtor.Count; m++)
            {
                (int owner, Ctor c, List<TLocal> fields, var recursive) = perCtor[m];
                if (owner != o) continue;
                IEnumerable<T> hypotheses = recursive.Select(r => T.Lam(r.Xs,
                    T.C(RecName(r.Target), levels)[prefix][[.. r.Indices]][r.Field[[.. r.Xs]]]));
                rec.Rules.Add(new Rule(c.Name, fields.Count,
                    T.Lam(prefix, T.Lam(fields, minors[m][[.. fields]][[.. hypotheses]]))));
            }

            result.Add(rec);
        }

        Edit?.Invoke(result);
        return result;
    }

    private T Open(T t, int count, List<TLocal> into, bool whnf)
    {
        for (int i = 0; i < count; i++)
        {
            if (whnf) t = Whnf(t);
            if (t is not TBind { IsPi: true } b) break;
            TLocal x = T.Local(b.Name, b.Type);
            into.Add(x);
            t = b.Body.Instantiate(x);
        }

        return whnf ? Whnf(t) : t;
    }

    private T AfterParams(T t, T[] ps, bool whnf)
    {
        foreach (T p in ps)
        {
            if (whnf) t = Whnf(t);
            if (t is not TBind { IsPi: true } b) break;
            t = b.Body.Instantiate(p);
        }

        return t;
    }
}

/// <summary>Writes an export file record by record.</summary>
internal sealed class Book
{
    private readonly StringBuilder _text = new();
    private readonly Dictionary<string, int> _names = new() { [""] = 0 }, _levels = [], _terms = [];

    public Book(string lean)
    {
        Lean = lean;
        (string format, string hash) = lean switch
        {
            "4.36.0" => ("3.1.0", "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"),
            "4.37.0" => ("3.1.0", "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"),
            "4.37.1" => ("3.1.0", "6be762c4573d467cf3159beda61a8e74cc269a36"),
            "4.38.0-rc1" => ("3.2.0", "4b0b4e960f459d46bcc702df65fcda065cba602f"),
            _ => throw new ArgumentException("no such version", nameof(lean)),
        };
        Line("{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"" + format + "\"},\"format\":{\"version\":\"" + format
            + "\"},\"lean\":{\"githash\":\"" + hash + "\",\"version\":\"" + lean + "\"}}}");
    }

    public string Lean { get; }
    /// <summary>What the next definitions say of their height.</summary>
    public string Hints { get; set; } = "\"abbrev\"";
    /// <summary>What the next definitions and theorems say of the declarations made together with them.</summary>
    public string[]? All { get; set; }
    public bool HasFlags => Lean.StartsWith("4.38", StringComparison.Ordinal);
    public string Text => _text.ToString();

    public void Line(string record) => _text.Append(record).Append('\n');

    /// <summary>A name by its parts, separated by points; a part <c>#7</c> is the number 7.</summary>
    public int Name(string name)
    {
        if (_names.TryGetValue(name, out int id)) return id;
        int point = name.LastIndexOf('.');
        int prefix = Name(point < 0 ? "" : name[..point]);
        string part = name[(point + 1)..];
        id = _names[name] = _names.Count;
        Line(part.StartsWith('#')
            ? $$$"""{"in":{{{id}}},"num":{"i":{{{part[1..]}}},"pre":{{{prefix}}}}}"""
            : $$$"""{"in":{{{id}}},"str":{"pre":{{{prefix}}},"str":{{{Quote(part)}}}}}""");
        return id;
    }

    public static string Quote(string text) => JsonSerializer.Serialize(text, Plain);
    private static readonly JsonSerializerOptions Plain = new()
    {
        Encoder = System.Text.Encodings.Web.JavaScriptEncoder.UnsafeRelaxedJsonEscaping,
    };

    public int Level(Lv l) => l switch
    {
        LZero => 0,
        LSucc s => Record(_levels, "il", $"\"succ\":{Level(s.Of)}", 1),
        LMax m => Record(_levels, "il", $"\"max\":[{Level(m.A)},{Level(m.B)}]", 1),
        LIMax m => Record(_levels, "il", $"\"imax\":[{Level(m.A)},{Level(m.B)}]", 1),
        LParam p => Record(_levels, "il", $"\"param\":{Name(p.Name)}", 1),
        _ => throw new ArgumentException("not a level", nameof(l)),
    };

    private readonly Dictionary<T, int> _written = new(ReferenceEqualityComparer.Instance);

    /// <summary>The number of a term, written with its parts if it is new. A shared part is visited once.</summary>
    public int Term(T t) => _written.TryGetValue(t, out int id) ? id : _written[t] = Write(t);

    private int Write(T t) => t switch
    {
        TVar v => Raw($"\"bvar\":{v.Index}"),
        TSort s => Raw($"\"sort\":{Level(s.Level)}"),
        TConst c => Raw($"\"const\":{{\"name\":{Name(c.Name)},\"us\":[{Join(c.Levels.Select(Level))}]}}"),
        TApp a => Raw($"\"app\":{{\"arg\":{Term(a.A)},\"fn\":{Term(a.F)}}}"),
        TBind b => Raw($"\"{(b.IsPi ? "forallE" : "lam")}\":{{\"binderInfo\":\"{b.Info}\",\"body\":{Term(b.Body)},\"name\":{Name(b.Name)},\"type\":{Term(b.Type)}}}"),
        TLet l => Raw($"\"letE\":{{\"body\":{Term(l.Body)},\"name\":{Name(l.Name)},\"nondep\":false,\"type\":{Term(l.Type)},\"value\":{Term(l.Value)}}}"),
        TProj p => Raw($"\"proj\":{{\"idx\":{p.Index},\"struct\":{Term(p.Of)},\"typeName\":{Name(p.Structure)}}}"),
        TMeta m => Raw($"\"mdata\":{{\"data\":{{}},\"expr\":{Term(m.Of)}}}"),
        TNat n => Raw($"\"natVal\":\"{n.Digits}\""),
        TStr s => Raw($"\"strVal\":{Quote(s.Text)}"),
        TBytes d => Raw($"\"byteArrayVal\":\"{d.Digits}\""),
        _ => throw new ArgumentException("a variable was left open: " + (t as TLocal)?.Name, nameof(t)),
    };

    private int Raw(string body) => Record(_terms, "ie", body, 0);

    private int Record(Dictionary<string, int> table, string index, string body, int first)
    {
        if (table.TryGetValue(body, out int id)) return id;
        id = table[body] = table.Count + first;
        // The exporter writes the members in alphabetical order.
        Line(string.CompareOrdinal(body, 1, index, 0, 2) < 0
            ? $"{{{body},\"{index}\":{id}}}" : $"{{\"{index}\":{id},{body}}}");
        return id;
    }

    private static string Join(IEnumerable<int> ids) => string.Join(',', ids);
    private string Names(IEnumerable<string> names) => $"[{Join(names.Select(Name).ToArray())}]";
    private static string Bool(bool b) => b ? "true" : "false";

    public Book Axiom(string name, T type, params string[] levels) => Axiom(name, type, false, levels);
    public Book Axiom(string name, T type, bool isUnsafe, string[] levels)
        => Declare("axiom", new() { ["isUnsafe"] = Bool(isUnsafe), ["levelParams"] = Names(levels), ["name"] = $"{Name(name)}", ["type"] = $"{Term(type)}" });

    public Book Def(string name, T type, T value, params string[] levels) => Def(name, type, value, "safe", levels);
    public Book Def(string name, T type, T value, string safety, string[] levels)
        => Declare("def", new()
        {
            ["all"] = Names(All ?? [name]), ["hints"] = Hints, ["levelParams"] = Names(levels), ["name"] = $"{Name(name)}",
            ["safety"] = Quote(safety), ["type"] = $"{Term(type)}", ["value"] = $"{Term(value)}",
        });

    public Book Thm(string name, T type, T value, params string[] levels)
        => Declare("thm", new() { ["all"] = Names(All ?? [name]), ["levelParams"] = Names(levels), ["name"] = $"{Name(name)}", ["type"] = $"{Term(type)}", ["value"] = $"{Term(value)}" });

    public Book Opaque(string name, T type, T value, params string[] levels)
        => Declare("opaque", new() { ["all"] = Names([name]), ["isUnsafe"] = "false", ["levelParams"] = Names(levels), ["name"] = $"{Name(name)}", ["type"] = $"{Term(type)}", ["value"] = $"{Term(value)}" });

    public Book Quot(string kind, string name, T type, params string[] levels)
        => Declare("quot", new() { ["kind"] = Quote(kind), ["levelParams"] = Names(levels), ["name"] = $"{Name(name)}", ["type"] = $"{Term(type)}" });

    private Book Declare(string kind, SortedDictionary<string, string> members)
    {
        Line($"{{\"{kind}\":{Members(members)}}}");
        return this;
    }

    private static string Members(SortedDictionary<string, string> members, Dictionary<string, string>? lies = null)
    {
        foreach ((string member, string lie) in lies ?? [])
            if (lie.Length == 0) members.Remove(member); else members[member] = lie;
        return "{" + string.Join(',', members.Select(m => $"\"{m.Key}\":{m.Value}")) + "}";
    }

    public Book Inductive(Family f) => Together(f);

    /// <summary>One record for the families; Lean writes one record for each.</summary>
    public Book Together(params ReadOnlySpan<Family> families)
    {
        List<string> types = [], ctors = [], recs = [];
        foreach (Family f in families) Add(f, types, ctors, recs);
        Line($"{{\"inductive\":{{\"ctors\":[{string.Join(',', ctors)}],\"recs\":[{string.Join(',', recs)}],\"types\":[{string.Join(',', types)}]}}}}");
        return this;
    }

    private void Add(Family f, List<string> types, List<string> ctors, List<string> recs)
    {
        string levels = Names(f.LevelParams), all = Names(f.Types.Select(t => t.Name));
        bool rec = f.IsRecursive;
        foreach (Member m in f.Types)
        {
            string own = Names(m.Ctors.Select(c => c.Name));
            bool projections = m.Ctors.Count == 1 && f.IndicesOf(m) == 0 && !f.Impredicative;
            var type = new SortedDictionary<string, string>(StringComparer.Ordinal)
            {
                ["all"] = all, ["ctors"] = own, ["isRec"] = Bool(rec), ["isUnsafe"] = "false", ["levelParams"] = levels,
                ["name"] = $"{Name(m.Name)}", ["numIndices"] = $"{f.IndicesOf(m)}", ["numNested"] = $"{f.Nested.Count}",
                ["numParams"] = f.NumParams, ["type"] = $"{Term(m.Type)}",
            };
            if (HasFlags)
            {
                type["isK"] = Bool(f.K);
                type["isImpredicative"] = Bool(f.Impredicative);
                type["hasLargeElim"] = Bool(f.Large);
                type["hasProjections"] = Bool(projections);
                type["hasEta"] = Bool(projections && !rec);
            }
            else
            {
                type["isReflexive"] = Bool(m.Ctors.Any(c => Reflexive(f, c)));
            }

            types.Add(Members(type, m.Lies));
            for (int i = 0; i < m.Ctors.Count; i++)
            {
                Ctor c = m.Ctors[i];
                ctors.Add(Members(new SortedDictionary<string, string>(StringComparer.Ordinal)
                {
                    ["cidx"] = $"{i}", ["induct"] = $"{Name(m.Name)}", ["isUnsafe"] = "false", ["levelParams"] = levels,
                    ["name"] = $"{Name(c.Name)}", ["numFields"] = $"{Family.FieldsOf(c, f.Params)}", ["numParams"] = f.NumParams,
                    ["type"] = $"{Term(c.Type)}",
                }, c.Lies));
            }
        }

        foreach (Recursor r in f.Recursors(HasFlags))
        {
            // From 4.38 a recursor that eliminates only into Prop has no rules (mk_rec_rules).
            if (HasFlags && !f.Large) r.Rules.Clear();
            recs.Add(Members(new SortedDictionary<string, string>(StringComparer.Ordinal)
            {
                ["all"] = all, ["isUnsafe"] = "false", ["k"] = Bool(r.K), ["levelParams"] = Names(r.LevelParams),
                ["name"] = $"{Name(r.Name)}", ["numIndices"] = $"{r.Indices}", ["numMinors"] = $"{r.Minors}",
                ["numMotives"] = $"{r.Motives}", ["numParams"] = $"{r.Params}",
                ["rules"] = "[" + string.Join(',', r.Rules.Select(x => $"{{\"ctor\":{Name(x.Ctor)},\"nfields\":{x.Fields},\"rhs\":{Term(x.Rhs)}}}").ToArray()) + "]",
                ["type"] = $"{Term(r.Type)}",
            }, r.Lies));
        }

        if (f.Backwards) { ctors.Reverse(); recs.Reverse(); }
        if (f.TypesBackwards) types.Reverse();
    }

    private static bool Reflexive(Family f, Ctor c)
    {
        for (T t = c.Type; t is TBind { IsPi: true } b; t = b.Body)
            if (b.Type is TBind { IsPi: true } g && g.Mentions(x => x is TConst k && f.Types.Exists(o => o.Name == k.Name))) return true;
        return false;
    }
}
