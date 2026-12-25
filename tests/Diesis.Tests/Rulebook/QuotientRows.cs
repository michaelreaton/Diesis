// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using static Diesis.Tests.Rulebook.T;

namespace Diesis.Tests.Rulebook;

/// <summary>
/// The conditions of <c>src/kernel/quot.cpp</c>, and what <c>Lean/Replay.lean</c> compares of the
/// four constants a file states.
/// </summary>
internal static class QuotientRows
{
    private const string Lean = "kernel/quot.cpp", Replay = "Lean/Replay.lean", LeanEnv = "kernel/environment.cpp";
    private const string Ours = "Diesis.Core/TypeChecker.Proj.cs";
    private static readonly string[] Late = ["4.37.0", "4.37.1", "4.38.0-rc1"];

    private static readonly Lv U = Lv.P("u"), V = Lv.P("v");

    private static readonly Place Checker = new("LeanChecker.lean", "Lean default kernel rejects the solution");
    private static Place At(string text, int nth = 1) => new(Ours, text, nth);

    /// <summary>The equality, or one that a row has changed.</summary>
    internal static Family Equality(string[]? levels = null, T? end = null, bool second = false, bool swapped = false, bool redex = false, Lv? sort = null)
    {
        Lv[] us = [.. System.Linq.Enumerable.Select(levels ?? ["u"], Lv.P)];
        TLocal alpha = Local("α", Sort(sort ?? (us.Length == 0 ? Lv.One : us[0]))), a = Local("a", alpha), b = Local("b", alpha);
        T eq = C("Eq", us);
        T conclusion = eq[alpha, a, a];
        if (redex) b = Local("b", Redex(alpha));
        var ctors = new List<Ctor> { new("Eq.refl", Pi([alpha, a], conclusion)) };
        if (second) ctors.Add(new Ctor("Eq.other", Pi([alpha, a], conclusion)));
        T written = Pi(swapped ? [alpha, a] : [alpha, a, b], swapped ? Arrow(alpha, end ?? Prop) : end ?? Prop);
        return new Family
        {
            LevelParams = [.. levels ?? ["u"]], Params = 2, NumParams = "2", Large = !second && end is null || end is not null, K = !second && end is null,
            Types = [new Member("Eq", written, [.. ctors])], Whnf = InductiveRows.Head,
        };
    }

    internal sealed class Constants
    {
        public string Universe = "u", Second = "v", QuotName = "Quot";
        public Func<string, T, T> Change = static (_, t) => t;
        public Func<string, string[]?> Levels = static _ => null;
        public HashSet<string> Leave = [];
        public string[] Order = ["type", "ctor", "lift", "ind"];
        public Dictionary<string, string> Kinds = [];
        public string Relation = "";
    }

    /// <summary>The four constants as Lean adds them; <paramref name="c"/> says what to write otherwise.</summary>
    internal static void Quotients(Book b, Constants? c = null)
    {
        c ??= new Constants();
        Lv u = Lv.P(c.Universe), v = Lv.P(c.Second);
        TLocal alpha = Local("α", Sort(u)), r = Local("r", Arrow(alpha, Arrow(alpha, Prop)));
        T quot = C("Quot", u)[alpha, r];
        TLocal a = Local("a", alpha), x = Local("b", alpha), beta = Local("β", Sort(v)), f = Local("f", Arrow(alpha, beta));
        TLocal motive = Local("β", Arrow(quot, Prop)), q = Local("q", quot);
        foreach (string kind in c.Order)
        {
            if (c.Leave.Contains(kind)) continue;
            (string name, string[] levels, T type) = kind switch
            {
                "type" => (c.QuotName, new[] { c.Universe }, Pi([alpha, r], Sort(b.HasFlags ? Lv.Max(Lv.One, u) : u))),
                "ctor" => ("Quot.mk", [c.Universe], Pi([alpha, r, a], quot)),
                "lift" => ("Quot.lift", [c.Universe, c.Second], Pi([alpha, r, beta, f],
                    Arrow(Pi([a, x], Arrow(r[a, x], C("Eq", v)[beta, f[a], f[x]])), Arrow(quot, beta)))),
                _ => ("Quot.ind", [c.Universe], Pi([alpha, r, motive], Arrow(Pi(a, motive[C("Quot.mk", u)[alpha, r, a]]), Pi(q, motive[q])))),
            };
            b.Quot(c.Kinds.GetValueOrDefault(kind, kind), name, c.Change(kind, type), c.Levels(kind) ?? levels);
        }
    }

    /// <summary>The four constants with the type of <paramref name="kind"/> changed.</summary>
    internal static Action<Book> Changed(string kind, Func<T, T> change)
        => With(c => c.Change = (k, t) => k == kind ? change(t) : t);

    private static Action<Book> With(Action<Constants> change) => b =>
    {
        var c = new Constants();
        change(c);
        b.Inductive(Equality());
        Quotients(b, c);
    };

    internal static readonly Action<Book> Good = b => { b.Inductive(Equality()); Quotients(b); };

    /// <summary>The same up to one step of beta: <c>(fun _ : Type => t) Prop</c>.</summary>
    internal static T Redex(T t) => Lam(Local("x", Type0), t)[Prop];

    public static IEnumerable<Row> All()
    {
        const string NoEquality = "the quotient constants need Eq to be the equality type, and it is not";
        Place equality = At("RequireEquality(names)");
        yield return new("quot-eq-missing", "there is an `Eq`", [new(LeanEnv, "throw unknown_constant_exception")], equality, b => Quotients(b), Good)
        { Note = "Lift needs it; Lean asks before it adds any of the four." };
        yield return new("quot-eq-inductive", "`Eq` is an inductive type", [new(Lean, "environment does not have 'Eq' type")], equality,
            b =>
            {
                TLocal alpha = Local("α", Sort(U)), x = Local("a", alpha), y = Local("b", alpha);
                b.Axiom("Eq", Pi([alpha, x, y], Prop), "u");
                b.Axiom("Eq.refl", Pi([alpha, x], C("Eq", U)[alpha, x, x]), "u");
                Quotients(b);
            }, Good) { Says = NoEquality[..40] };
        yield return new("quot-eq-levels", "`Eq` has one universe parameter", [new(Lean, "unexpected number of universe params at 'Eq' type")], equality,
            b => { b.Inductive(Equality(["u", "v"])); Quotients(b, new Constants { Leave = ["lift"] }); }, b => { b.Inductive(Equality()); Quotients(b, new Constants { Leave = ["lift"] }); })
        { Says = NoEquality[..40], Note = "Without `Quot.lift` in the file: with it the type of `Quot.lift` would be wrong as well." };
        yield return new("quot-eq-ctors", "`Eq` has one constructor", [new(Lean, "unexpected number of constructors for 'Eq' type")], equality,
            b => { b.Inductive(Equality(second: true)); Quotients(b); }, Good) { Says = NoEquality[..40] };
        yield return new("quot-eq-type", "`Eq` has its own type", [new(Lean, "'Eq' has an expected type")], equality,
            b => { b.Inductive(Equality(end: Type0)); Quotients(b, new Constants { Leave = ["lift"] }); }, b => { b.Inductive(Equality()); Quotients(b, new Constants { Leave = ["lift"] }); })
        { Says = NoEquality[..40], Note = "`Eq … : Type`, so `Quot.lift` could not be stated." };
        yield return new("quot-eq-type-written", "the type of `Eq` is written as Lean writes it", [new(Lean, "'Eq' has an expected type")], equality,
            b => { b.Inductive(Equality(redex: true)); Quotients(b); }, Good) { Says = NoEquality[..40] };
        yield return new("quot-eq-refl", "`Eq.refl` has its own type", [new(Lean, "unexpected type for 'Eq' type constructor")], equality,
            b => { b.Axiom("P", Prop); b.Inductive(EqualityWithField()); Quotients(b); }, b => { b.Axiom("P", Prop); Good(b); }) { Says = NoEquality[..40] };
        yield return new("quot-name", "none of the four names is taken", [new(LeanEnv, "throw already_declared_exception")], At("the name of a quotient constant belongs to another declaration"),
            b => { b.Inductive(Equality()); b.Axiom("Quot.mk", Prop); Quotients(b, new Constants { Leave = ["ctor", "ind"] }); }, b => { b.Inductive(Equality()); b.Axiom("Quot.make", Prop); Quotients(b); })
        { Says = "belongs to another", Note = "The file gives `Quot.mk` to an axiom and states only two of the four." };

        // ---- what a file states against what Lean adds --------------------------
        Place type = At("a quotient constant is declared at a type other than its own");
        foreach ((string kind, string name) in new[] { ("type", "Quot"), ("ctor", "Quot.mk"), ("lift", "Quot.lift"), ("ind", "Quot.ind") })
        {
            yield return new("quot-type-" + kind, $"`{name}` is stated with its own type", [new(Replay, "Invalid quotient constant") { From438 = true }, Checker], type,
                With(c => c.Change = (k, t) => k == kind ? Arrow(Prop, t) : t), Good);
            yield return new("quot-written-" + kind, $"the type of `{name}` is written as Lean writes it", [new(Replay, "Invalid quotient constant") { From438 = true }, Checker], type,
                With(c => c.Change = (k, t) => k == kind ? Redex(t) : t), Good);
            yield return new("quot-missing-" + kind, $"a file with quotients states `{name}`", [], null,
                With(c => c.Leave = kind switch { "type" => ["type"], "ctor" => ["ctor", "ind"], _ => [kind] }), Good)
            {
                Lenient = kind == "type" ? Accepts.From438 : Accepts.Always, Note = "Lean adds all four when it meets one of them.",
                Differs = kind == "type" ? "Ours wants `Quot` stated before the others; the program of 4.36 and 4.37 refuses such a file too." : "",
            };
        }

        yield return new("quot-levels", "the universe parameters have Lean's names", [new(Replay, "Invalid quotient constant") { From438 = true }, Checker], new("Diesis.Cli/CheckExport.cs", "this quotient constant has"),
            With(static c => c.Universe = "w"), Good);
        yield return new("quot-levels-count", "a quotient constant has its number of universe parameters", [new(Replay, "Invalid quotient constant") { From438 = true }, Checker], new("Diesis.Cli/CheckExport.cs", "this quotient constant has"),
            With(static c => c.Levels = static k => k == "type" ? ["u", "v"] : null), Good) { Says = "this quotient constant has" };
        yield return new("quot-kind", "a quotient constant states its own kind", [new(Replay, "Invalid quotient constant") { From438 = true }, Checker], At("a quotient constant does not carry its fixed name"),
            With(static c => (c.Kinds["ctor"], c.Kinds["ind"]) = ("ind", "ctor")), Good) { Says = "does not carry its fixed name" };
        yield return new("quot-other-name", "a quotient constant has one of the four names", [new(Replay, "is not a quotient constant") { From438 = true }, Checker], At("a quotient constant does not carry its fixed name"),
            b => { b.Inductive(Equality()); b.Quot("type", "Quote", Pi([Local("α", Sort(U)), Local("r", Prop)], Prop), "u"); }, Good) { Says = "does not carry its fixed name", Lenient = Accepts.Until437, Differs = "Ours refuses what 4.38 refuses." };
        yield return new("quot-order", "the four may stand in any order", [], At("RequireQuotConstant(names.Quot)"),
            With(static c => c.Order = ["type", "lift", "ctor", "ind"]), Good) { Lenient = Accepts.Always };
    }

    /// <summary><c>refl (a : α) (p : P) : Eq a a</c></summary>
    private static Family EqualityWithField()
    {
        TLocal alpha = Local("α", Sort(U)), a = Local("a", alpha), b = Local("b", alpha);
        return new Family
        {
            LevelParams = ["u"], Params = 2, NumParams = "2", Large = false, K = false,
            Types = [new Member("Eq", Pi([alpha, a, b], Prop), new Ctor("Eq.refl", Pi([alpha, a], Arrow(C("P"), C("Eq", U)[alpha, a, a]))))],
            // Up to 4.37 the elimination is calculated: a field that is a proof leaves it large.
            LargeUnflagged = true,
        };
    }
}
