// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using static Diesis.Tests.Rulebook.T;

namespace Diesis.Tests.Rulebook;

/// <summary>
/// What Lean compares as it is written, and what a file may write in more than one way: universe
/// levels, annotations, the numbers in names and the heights of definitions.
/// </summary>
internal static class WrittenRows
{
    private const string Kernel = "kernel/inductive.cpp", Replay = "Lean/Replay.lean", Parse = "LeanExport/Parse.lean";
    private static readonly Lv U = Lv.P("u"), V = Lv.P("v"), Twice = Lv.Max(U, U);
    private static readonly Place Recursors = new(Replay, "Invalid recursor {ctor}"), Quotients = new(Replay, "Invalid quotient constant") { From438 = true };
    private static readonly Place Decline = new("Diesis.Load/ExportReader.cs", "private void AddCompared(");

    /// <summary><c>inductive W.{u} : Sort (u+1) | a | b (w : W)</c>, with the universes written as asked.</summary>
    private static Family Wide(Lv? type = null, Lv? result = null, Lv? field = null, Action<List<Recursor>>? edit = null) => new()
    {
        LevelParams = ["u"], Edit = edit,
        Types = [new Member("W", Sort(type ?? Lv.S(U)), new Ctor("W.a", C("W", result ?? U)), new Ctor("W.b", Arrow(C("W", field ?? U), C("W", U))))],
    };

    /// <summary><c>inductive Bx.{u} (α : Sort at) : Sort to | mk (a : α)</c></summary>
    private static Family Box(Lv at, Lv to)
    {
        TLocal alpha = Local("α", Sort(at));
        return new()
        {
            LevelParams = ["u"], Params = 1, NumParams = "1",
            Types = [new Member("Bx", Pi(alpha, Sort(to)), new Ctor("Bx.mk", Pi(alpha, Arrow(alpha, C("Bx", U)[alpha]))))],
        };
    }

    /// <summary>
    /// A box with a parameter that is a function between universes, and a type nested in it at
    /// <paramref name="given"/>. Lean derives the recursor with <c>max</c> and <c>imax</c> of the box
    /// filled in and simplified in its own way, so <paramref name="filled"/> must be that.
    /// </summary>
    private static Action<Book> Filled(Lv at, Lv given, Lv filled, string[] levels) => b =>
    {
        // inductive H.{u} (α : Sort top) : Sort top | mk (a : α) (p : Sort at → Prop)
        Lv top = Lv.S(Lv.S(Lv.Max(Lv.One, at)));
        TLocal alpha = Local("α", Sort(top));
        b.Inductive(new Family
        {
            LevelParams = ["u"], Params = 1, NumParams = "1",
            Types = [new Member("H", Pi(alpha, Sort(top)), new Ctor("H.mk", Pi(alpha, Arrow(alpha, Arrow(Arrow(Sort(at), Prop), C("H", U)[alpha])))))],
        });
        Lv[] own = [.. levels.Select(Lv.P)];
        T x = C("X", own), box = C("H", given)[x];
        Lv sort = Lv.S(Lv.S(Lv.Max(Lv.One, filled)));
        b.Inductive(new Family
        {
            LevelParams = [.. levels],
            Types = [new Member("X", Sort(sort), new Ctor("X.mk", Arrow(box, x)))],
            Nested = [new Member("H", Sort(sort), new Ctor("H.mk", Arrow(x, Arrow(Arrow(Sort(filled), Prop), box))))
                { Applied = _ => box, CtorApplied = (c, _) => C(c, given)[x] }],
        });
    };

    private static T Leveled(T t, Lv from, Lv to) => t.Map(0, (s, _) => s is TSort { Level: { } l } && l == from ? Sort(to) : null);

    private static Family Notes(Func<T, T>? type = null, Func<T, T>? ctor = null, Func<T, T>? rec = null, Func<T, T>? rule = null)
    {
        TLocal alpha = Local("α", Type0);
        var f = new Family
        {
            Params = 1, NumParams = "1",
            Types = [new Member("Nt", Pi(alpha, Type0), new Ctor("Nt.mk", Pi(alpha, Arrow(alpha, C("Nt")[alpha]))))],
            Edit = rs =>
            {
                if (rec is not null) rs[0].Type = rec(rs[0].Type);
                if (rule is not null) rs[0].Rules[0].Rhs = rule(rs[0].Rules[0].Rhs);
            },
        };
        if (type is not null) f.Types[0].Type = type(f.Types[0].Type);
        if (ctor is not null) f.Types[0].Ctors[0].Type = ctor(f.Types[0].Ctors[0].Type);
        return f;
    }

    /// <summary>The term with an annotation around the first type that a binder gives a variable.</summary>
    private static T InDomain(T t) => t is TBind b ? new TBind(b.IsPi, b.Name, Meta(b.Type), b.Body) : t;

    private static T AtEnd(T t) => t is TBind b ? new TBind(b.IsPi, b.Name, b.Type, AtEnd(b.Body)) : Meta(t);

    /// <summary>The term with the binders named and marked anew, counted from the outermost.</summary>
    private static T Marked(T t, Func<string, int, string>? name, Func<int, string>? mark, int at = 0) => t switch
    {
        TBind b => new TBind(b.IsPi, name?.Invoke(b.Name, at) ?? b.Name, Marked(b.Type, name, mark, at + 5), Marked(b.Body, name, mark, at + 1)) { Info = mark?.Invoke(at) ?? "default" },
        TApp a => new TApp(Marked(a.F, name, mark, at), Marked(a.A, name, mark, at)),
        _ => t,
    };

    private static Family Rebound(Func<string, int, string>? name, Func<int, string>? mark) => Notes(
        t => t, t => Marked(t, name, mark, 3), t => Marked(t, name, mark), t => Marked(t, name, mark, 2));

    private static Family Mutual() => new()
    {
        Backwards = true,
        Types =
        [
            new Member("Ev", Type0, new Ctor("Ev.zero", C("Ev")), new Ctor("Ev.next", Arrow(C("Od"), C("Ev")))),
            new Member("Od", Type0, new Ctor("Od.next", Arrow(C("Ev"), C("Od")))),
        ],
    };

    public static IEnumerable<Row> All()
    {
        Place[] invalid = [new(Kernel, "invalid return type for")], occurrence = [new(Kernel, "invalid occurrence of datatype '")];
        Action<Book> wide = b => b.Inductive(Wide());

        // ---- universe levels -----------------------------------------------------
        yield return new("level-result", "a constructor returns the type at its universes as written: `W.{max u u}` is not `W.{u}`", occurrence, null,
            b => b.Inductive(Wide(result: Twice)), wide);
        yield return new("level-field", "a recursive field has the type at its universes as written", occurrence, null,
            b => b.Inductive(Wide(field: Twice)), wide);
        yield return new("level-field-imax", "a recursive field has the type at its universes as written, `imax 1 u` too", occurrence, null,
            b => b.Inductive(Wide(field: Lv.IMax(Lv.One, U))), wide);
        yield return new("level-rec-type", "the type of a recursor has its universes written as Lean writes them", [Recursors], null,
            b => b.Inductive(Wide(edit: r => r[0].Type = Leveled(r[0].Type, Lv.P("u_1"), Lv.Max(Lv.P("u_1"), Lv.P("u_1"))))), wide);
        yield return new("level-rec-zero", "the type of a recursor has its universes written as Lean writes them, `max 0 u` is not `u`", [Recursors], null,
            b => b.Inductive(Wide(edit: r => r[0].Type = Leveled(r[0].Type, Lv.P("u_1"), Lv.Max(Lv.Zero, Lv.P("u_1"))))), wide);
        yield return new("level-rule", "a rule has its universes written as Lean writes them", [Recursors], null,
            b => b.Inductive(Wide(edit: r => r[0].Rules[1].Rhs = Leveled(r[0].Rules[1].Rhs, Lv.P("u_1"), Lv.Max(Lv.P("u_1"), Lv.P("u_1"))))), wide);
        yield return new("level-quot", "a quotient constant has its universes written as Lean writes them", [Quotients], null,
            QuotientRows.Changed("ctor", t => Leveled(t, U, Twice)), QuotientRows.Good);
        yield return new("level-eq", "`Eq` has its universe written as Lean writes it", [new("kernel/quot.cpp", "'Eq' has an expected type")], null,
            b => { b.Inductive(QuotientRows.Equality(sort: Twice)); QuotientRows.Quotients(b); }, QuotientRows.Good);

        foreach ((string id, Lv level) in new[]
        {
            ("max-same", Twice), ("max-zero", Lv.Max(Lv.Zero, U)), ("max-zero-right", Lv.Max(U, Lv.Zero)), ("max-succ", Lv.Max(U, Lv.S(U))), ("max-numbers", Lv.Max(Lv.One, Lv.Two)),
            ("max-nested", Lv.Max(U, Lv.Max(U, Lv.One))), ("imax-zero", Lv.IMax(Lv.Zero, U)), ("imax-one", Lv.IMax(Lv.One, U)), ("imax-same", Lv.IMax(U, U)),
            ("imax-prop", Lv.IMax(U, Lv.Zero)), ("imax-succ", Lv.IMax(U, Lv.S(U))),
        })
        {
            yield return new("level-kept-" + id, "a type may write its universe as it likes, and its recursor repeats it", [], null, null,
                b => b.Inductive(Box(level, Lv.S(Lv.Max(level, U)))));
        }

        // Lean's rules when a universe is filled in: mk_max and mk_imax of kernel/level.cpp.
        foreach ((string id, Lv at, Lv given, Lv filled, string[] levels) in new (string, Lv, Lv, Lv, string[])[]
        {
            ("same-kept", Twice, U, Twice, ["u"]), ("same-renamed", Twice, V, V, ["v"]),
            ("numbers", Lv.Max(U, Lv.Two), Lv.One, Lv.Two, []), ("zero", Lv.Max(U, Lv.One), Lv.Zero, Lv.One, []),
            ("succ", Lv.Max(U, Lv.One), Lv.S(V), Lv.Max(Lv.S(V), Lv.One), ["v"]), ("offset", Lv.Max(U, Lv.S(U)), V, Lv.S(V), ["v"]),
            ("inner", Lv.Max(U, Lv.Max(U, Lv.One)), V, Lv.Max(V, Lv.One), ["v"]),
            ("imax-zero", Lv.IMax(Lv.Two, U), Lv.Zero, Lv.Zero, []), ("imax-succ", Lv.IMax(Lv.Two, U), Lv.S(V), Lv.Max(Lv.Two, Lv.S(V)), ["v"]),
            ("imax-param", Lv.IMax(Lv.Two, U), V, Lv.IMax(Lv.Two, V), ["v"]), ("imax-same", Lv.IMax(U, U), V, V, ["v"]),
            ("without", Lv.Max(Lv.One, Lv.One), V, Lv.Max(Lv.One, Lv.One), ["v"]),
        })
        {
            yield return new("level-filled-" + id, "a nested copy has its universes filled in as Lean does it", [], null, null, Filled(at, given, filled, levels));
        }

        yield return new("level-filled-otherwise", "a nested copy with an equal universe that Lean would write otherwise", [Recursors], null,
            Filled(Twice, V, Lv.Max(V, V), ["v"]), Filled(Twice, V, V, ["v"]));

        // ---- what a file may write as it likes ---------------------------------------
        yield return new("kept-binder-names", "the names of bound variables mean nothing", [], null, null, b => b.Inductive(Rebound(static (_, n) => $"x{n}", null)));
        yield return new("kept-binder-marks", "whether a variable is implicit means nothing", [], null, null, b => b.Inductive(Rebound(null, static n => (n % 4) switch { 0 => "implicit", 1 => "strictImplicit", 2 => "instImplicit", _ => "default" })));
        yield return new("kept-quot-marks", "nor in a quotient constant", [], null, null, b =>
        {
            b.Inductive(QuotientRows.Equality());
            QuotientRows.Quotients(b, new QuotientRows.Constants { Change = static (_, t) => Marked(t, static (_, n) => $"x{n}", static n => n % 2 == 0 ? "implicit" : "instImplicit") });
        });
        yield return new("kept-order", "constructors and recursors stand in any order in a record", [], null, null, b => b.Inductive(Mutual()));
        yield return new("kept-level-name", "a type may call its universe as it likes", [], null, null, b =>
        {
            b.Inductive(new Family { LevelParams = ["w"], Types = [new Member("W", Sort(Lv.S(Lv.P("w"))), new Ctor("W.a", C("W", Lv.P("w"))))] });
            b.Inductive(new Family { LevelParams = ["u_1", "u"], Types = [new Member("V", Sort(Lv.S(U)), new Ctor("V.a", C("V", Lv.P("u_1"), U)))] });
        });
        yield return new("kept-all", "the list `all` of a definition or theorem means nothing", [], null, null, b =>
        {
            TLocal p = Local("p", Prop), h = Local("h", p);
            b.All = [];
            b.Def("D", Prop, Pi(p, Arrow(p, p)));
            b.All = ["nobody", "D"];
            b.Thm("t", C("D"), Lam([p, h], h));
        });

        // ---- annotations -----------------------------------------------------------
        Action<Book> plain = b => b.Inductive(Notes());
        const string Undecided = "Exports have annotations only on request, and none was found in the families of `Init`; this kernel does not keep them, and leaves such a file undecided.";
        yield return new("note-type", "the type of an inductive type is not inside an annotation", [new(Kernel, "incorrect number of parameters")], Decline,
            b => b.Inductive(Notes(type: Meta)), plain) { Declines = true, Note = Undecided };
        yield return new("note-ctor", "the type of a constructor is not inside an annotation", invalid, Decline,
            b => b.Inductive(Notes(ctor: Meta)), plain) { Declines = true, Note = Undecided };
        yield return new("note-result", "what a constructor returns is not inside an annotation", invalid, Decline,
            b => b.Inductive(Notes(ctor: AtEnd)), plain) { Declines = true, Note = Undecided };
        yield return new("note-rec", "a recursor has no annotation that Lean's has not", [Recursors], Decline,
            b => b.Inductive(Notes(rec: Meta)), plain) { Declines = true, Note = Undecided };
        yield return new("note-rule", "a rule has no annotation that Lean's has not", [Recursors], Decline,
            b => b.Inductive(Notes(rule: Meta)), plain) { Declines = true, Note = Undecided };
        yield return new("note-quot", "a quotient constant has no annotation", [Quotients], Decline,
            QuotientRows.Changed("ctor", InDomain), QuotientRows.Good) { Declines = true, Note = Undecided };
        yield return new("note-param", "an annotation in the type of a parameter, which the recursor repeats", [], Decline,
            b => b.Inductive(Notes(type: InDomain)), plain) { Declines = true, Lenient = Accepts.Always, Note = Undecided, Differs = "Ours leaves the file undecided." };
        yield return new("note-elsewhere", "annotations in other declarations mean nothing, also before an inductive type", [], null, null,
            b =>
            {
                b.Def("Id", Meta(Sort(Lv.Two)), Meta(Meta(Type0)));
                b.Axiom("ax", Arrow(Meta(Prop), Prop));
                TLocal p = Local("p", Prop), h = Local("h", p);
                b.Thm("th", Pi(p, Arrow(p, Meta(p))), Lam([p, h], Meta(h)));
                b.Inductive(Notes());
                b.Inductive(QuotientRows.Equality());
                QuotientRows.Quotients(b);
            });

        // ---- numbers that a file may write without limit -----------------------------
        foreach ((string id, string number) in new[]
        {
            ("63-less", "9223372036854775807"), ("63", "9223372036854775808"), ("64-less", "18446744073709551615"), ("64", "18446744073709551616"), ("100-digits", new string('7', 100)),
        })
        {
            yield return new("name-number-" + id, "a number in a name is any natural number", [], null, null,
                b => { b.Axiom("a.#" + number, Prop); b.Axiom("h", C("a.#" + number)); b.Thm("t.#" + number + ".x", C("a.#" + number), C("h")); });
        }

        yield return new("name-number-twice", "two names with large numbers are the same exactly when the numbers are", [new("kernel/environment.cpp", "throw already_declared_exception")], null,
            b => { b.Axiom("a.#9223372036854775809", Prop); b.Axiom("a.#9223372036854775809", Type0); },
            b => { b.Axiom("a.#9223372036854775809", Prop); b.Axiom("a.#18446744073709551617", Type0); b.Axiom("a.#1", Prop); });
        foreach ((string id, string number) in new[] { ("one", "1"), ("31-less", "2147483647"), ("31", "2147483648"), ("32-less", "4294967295"), ("32", "4294967296"), ("64", "18446744073709551616"), ("100-digits", new string('9', 100)) })
        {
            yield return new("height-" + id, "the height of a definition is any natural number, taken modulo 2^32", [], null, null,
                b =>
                {
                    b.Hints = $$"""{"regular":{{number}}}""";
                    TLocal p = Local("p", Prop);
                    b.Def("D", Prop, Pi(p, Arrow(p, p)));
                    b.Hints = """{"regular":3}""";
                    b.Def("E", Prop, C("D"));
                    b.Thm("t", Pi(Local("d", C("D")), C("E")), Lam(Local("d", C("E")), Var(0)));
                });
        }
    }
}
