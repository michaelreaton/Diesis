// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using static Diesis.Tests.Rulebook.T;

namespace Diesis.Tests.Rulebook;

/// <summary>The conditions of <c>src/kernel/environment.cpp</c> and <c>src/kernel/type_checker.cpp</c>.</summary>
internal static class KernelRows
{
    private const string Env = "kernel/environment.cpp", Checker = "kernel/type_checker.cpp";
    private static readonly string[] Flags = ["4.38.0-rc1"], NoFlags = ["4.36.0", "4.37.0", "4.37.1"];
    private static readonly Lv U = Lv.P("u"), V = Lv.P("v");
    private static readonly Place[] Mismatch = [new(Checker, "throw app_type_mismatch_exception"), new(Checker, "throw app_type_mismatch_exception", 2)];
    private static readonly Place[] Loose = [new("kernel/type_checker.cpp|kernel/environment.cpp", "type checker does not support loose bound variables")];

    private static Place[] In(string file, string text, int nth = 1) => [new(file, text, nth)];
    private static Place[] Projection(int nth, int nth438 = 0) => [new(Checker, "throw invalid_proj_exception", nth) { Nth438 = nth438 }];

    private static readonly TLocal P = Local("p", Prop), H = Local("h", P);
    private static readonly T Trivial = Pi(P, Arrow(P, P)), Proof = Lam([P, H], H);

    /// <summary><c>A B : Prop</c>, <c>a : A</c>, <c>f : A → B</c> and <c>T : Type</c>, <c>t : T</c>, all axioms.</summary>
    private static void Ground(Book b)
    {
        b.Axiom("A", Prop).Axiom("B", Prop).Axiom("a", C("A")).Axiom("f", Arrow(C("A"), C("B"))).Axiom("T", Type0).Axiom("t", C("T"));
    }

    private static Action<Book> On(Action<Book> then) => b => { Ground(b); then(b); };
    private static Action<Book> Theorem(T type, T proof, params string[] levels) => On(b => b.Thm("x", type, proof, levels));

    /// <summary>A term that is a proof of <c>A</c> as long as <paramref name="inside"/>, which reduction throws away, is well typed.</summary>
    private static T Beside(T inside, T type) => Lam(Local("d", type), C("a"))[inside];

    private static Row Pair(string id, string what, Place[] lean, T bad, T good, string says = "", string note = "")
        => new(id, what, lean, null, Theorem(C("A"), bad), Theorem(C("A"), good)) { Says = says, Note = note };

    /// <summary><c>structure Two where fst : T; snd : A</c> and variants of it.</summary>
    private static Family Structure(string name, T type, params T[] fields) => Structure(name, type, 0, fields);
    private static Family Structure(string name, T type, int indices, T[] fields)
    {
        T result = C(name);
        for (int i = 0; i < indices; i++) result = result[C("t")];
        for (int i = fields.Length - 1; i >= 0; i--) result = Arrow(fields[i], result);
        return new Family { Types = [new Member(name, type, new Ctor(name + ".mk", result))] };
    }

    private static Action<Book> Project(Family family, string structure, string index, T of, T type) => On(b =>
    {
        b.Inductive(family);
        b.Axiom("s", of);
        b.Def("x", type, Proj(structure, index, C("s")));
    });

    public static IEnumerable<Row> All()
    {
        const string noFile = "The export format has no record for it.";
        Action<Book> good = Theorem(Trivial, Proof);

        // ---- environment.cpp --------------------------------------------------------
        yield return new("env-unknown", "every constant that occurs is declared before", In(Env, "throw unknown_constant_exception"), null,
            Theorem(C("A"), Beside(C("nowhere"), Prop)), Theorem(C("A"), Beside(C("B"), Prop)));
        yield return new("env-later", "a constant is not used before it is declared, nor in itself", In(Env, "throw unknown_constant_exception"), null,
            Theorem(C("A"), C("x")), Theorem(C("A"), C("a")));
        yield return new("env-metavar", "no declaration has a metavariable", In(Env, "throw declaration_has_metavars_exception"), null, null, null) { Note = noFile };
        yield return new("env-fvar", "no declaration has a free variable", In(Env, "throw declaration_has_free_vars_exception"), null, null, null) { Note = noFile };
        foreach ((string kind, Func<Book, T, T, Book> write) in new (string, Func<Book, T, T, Book>)[]
        {
            ("axiom", static (b, t, _) => b.Axiom("x", t)), ("def", static (b, t, v) => b.Def("x", t, v)),
            ("thm", static (b, t, v) => b.Thm("x", t, v)), ("opaque", static (b, t, v) => b.Opaque("x", t, v)),
        })
        {
            Action<Book> plain = On(b => write(b, Trivial, Proof));
            T erased = new TBind(false, "e", Prop, Trivial)[Var(3)];
            yield return new("env-loose-type-" + kind, $"the type of {kind} has no loose variable, not even where reduction drops it", Loose, null, On(b => write(b, erased, Proof)), plain);
            yield return new("env-name-" + kind, $"the name of {kind} is free", In(Env, "throw already_declared_exception"), null, On(b => { b.Axiom("x", Trivial); write(b, Trivial, Proof); }), plain);
            yield return new("env-type-" + kind, $"the type of {kind} is a type", In(Checker, "throw type_expected_exception"), null, On(b => write(b, C("a"), C("a"))), plain);
            yield return new("env-type-typed-" + kind, $"the type of {kind} is well typed", Mismatch, null,
                On(b => write(b, new TBind(false, "e", Prop, Trivial)[C("a")], Proof)), On(b => write(b, new TBind(false, "e", Prop, Trivial)[C("A")], Proof)));
            Action<Book> Levels(params string[] names) => On(b =>
            {
                _ = kind switch { "axiom" => b.Axiom("x", Trivial, names), "def" => b.Def("x", Trivial, Proof, names), "thm" => b.Thm("x", Trivial, Proof, names), _ => b.Opaque("x", Trivial, Proof, names) };
            });
            yield return new("env-levels-" + kind, $"no universe parameter of {kind} is declared twice", In(Env, "duplicate universe level parameter"), null, Levels("u", "v", "u"), Levels("u", "v"));
            yield return new("env-undeclared-" + kind, $"every universe parameter in {kind} is declared", In(Checker, "invalid reference to undefined universe level parameter"), null,
                On(b => write(b, new TBind(false, "e", Sort(Lv.S(U)), Trivial)[Sort(U)], Proof)), plain);
            if (kind == "axiom") continue;
            int nth = kind switch { "def" => 2, "thm" => 3, _ => 4 };
            yield return new("env-value-" + kind, $"the value of {kind} has the stated type", In(Env, "throw definition_type_mismatch_exception", nth), null, On(b => write(b, C("B"), C("a"))), On(b => write(b, C("A"), C("a"))));
            yield return new("env-value-typed-" + kind, $"the value of {kind} is well typed also where it is not used", Mismatch, null,
                On(b => write(b, C("A"), Beside(C("f")[C("t")], C("B")))), On(b => write(b, C("A"), Beside(C("f")[C("a")], C("B")))));
            yield return new("env-loose-value-" + kind, $"the value of {kind} has no loose variable", Loose, null, On(b => write(b, C("A"), Beside(Var(0), C("B")))), On(b => write(b, C("A"), Beside(C("a"), C("A")))));
            yield return new("env-undeclared-value-" + kind, $"every universe parameter in the value of {kind} is declared", In(Checker, "invalid reference to undefined universe level parameter"), null,
                On(b => write(b, C("A"), Beside(Sort(U), Sort(Lv.S(U))))), On(b => write(b, C("A"), Beside(Prop, Type0))));
        }

        yield return new("env-thm-prop", "a theorem states a proposition", In(Env, "throw theorem_type_is_not_prop"), null, Theorem(C("T"), C("t")), Theorem(C("A"), C("a")));
        yield return new("env-thm-prop-level", "a theorem states a proposition for every value of its universes", In(Env, "throw theorem_type_is_not_prop"), null,
            On(b => { b.Axiom("S", Sort(U), "u").Axiom("s", C("S", U), "u"); b.Thm("x", C("S", U), C("s", U), "u"); }),
            On(b => { b.Axiom("S", Sort(U), "u").Axiom("s", C("S", U), "u"); b.Thm("x", C("S", Lv.IMax(U, Lv.Zero)), C("s", Lv.Zero), "u"); }));
        foreach ((string id, string text) in new[]
        {
            ("empty", "invalid empty mutual definition"), ("safe", "declaration is not tagged as unsafe/partial"), ("safety", "must have the same safety annotation"),
            ("levels", "declarations must have the same universe level parameters"), ("name", "invalid mutual definition, duplicate declaration name"),
        })
        {
            yield return new("env-mutual-" + id, "a block of unsafe or partial definitions", In(Env, text), null, null, null)
            { Note = "Only unsafe and partial definitions come in blocks. Lean's program passes over them and this kernel refuses a file that has one (rows file-unsafe-*)." };
        }

        yield return new("env-value-unsafe", "an unsafe definition has its stated type", In(Env, "throw definition_type_mismatch_exception", 1), null, null, null) { Note = "As env-mutual-empty." };
        yield return new("env-value-block", "the definitions of a block have their stated types", In(Env, "throw definition_type_mismatch_exception", 5), null, null, null) { Note = "As env-mutual-empty." };

        // ---- type_checker.cpp ---------------------------------------------------------
        yield return Pair("chk-pi-domain", "the domain of a function type is a type", In(Checker, "throw type_expected_exception"), Beside(Pi(Local("z", C("a")), Prop), Type0), Beside(Pi(Local("z", C("A")), Prop), Type0));
        yield return Pair("chk-pi-body", "the body of a function type is a type", In(Checker, "throw type_expected_exception"), Beside(Pi(Local("z", C("A")), C("a")), Prop), Beside(Pi(Local("z", C("A")), C("B")), Prop));
        yield return Pair("chk-lam-domain", "the domain of a function is a type", In(Checker, "throw type_expected_exception"),
            Beside(Lam(Local("z", C("a")), C("t")), Arrow(C("a"), C("T"))), Beside(Lam(Local("z", C("A")), C("t")), Arrow(C("A"), C("T"))));
        yield return Pair("chk-let-type", "the type of a let is a type", In(Checker, "throw type_expected_exception"), Let("z", C("a"), C("a"), C("a")), Let("z", C("A"), C("a"), C("a")));
        yield return Pair("chk-let-value", "the value of a let has its type", In(Checker, "throw def_type_mismatch_exception"), Let("z", C("B"), C("a"), C("a")), Let("z", C("A"), C("a"), C("a")));
        yield return Pair("chk-let-value-typed", "the value of a let is well typed also where it is not used", Mismatch, Let("z", C("B"), C("f")[C("t")], C("a")), Let("z", C("B"), C("f")[C("a")], C("a")));
        yield return Pair("chk-function", "only a function is applied", In(Checker, "throw function_expected_exception"), Beside(C("t")[C("a")], C("T")), Beside(C("f")[C("a")], C("B")));
        yield return Pair("chk-function-many", "only a function is applied, also after the first argument", In(Checker, "throw function_expected_exception"), Beside(C("f")[C("a"), C("a")], C("B")), Beside(C("f")[C("a")], C("B")));
        yield return Pair("chk-argument", "an argument has the type of the variable", Mismatch, Beside(C("f")[C("t")], C("B")), Beside(C("f")[C("a")], C("B")));
        yield return Pair("chk-levels-more", "a constant gets as many universes as it has parameters", In(Checker, "incorrect number of universe levels parameters"), C("a", Lv.Zero), C("a"));
        yield return new("chk-levels-less", "a constant gets as many universes as it has parameters", In(Checker, "incorrect number of universe levels parameters"), null,
            On(b => { b.Axiom("k", Pi(Local("z", Sort(U)), C("A")), "u"); b.Thm("x", C("A"), C("k")[C("B")]); }), On(b => { b.Axiom("k", Pi(Local("z", Sort(U)), C("A")), "u"); b.Thm("x", C("A"), C("k", Lv.Zero)[C("B")]); }));
        yield return new("chk-level-const", "a universe given to a constant has only declared parameters", In(Checker, "invalid reference to undefined universe level parameter"), null,
            On(b => { b.Axiom("k", C("A"), "u"); b.Thm("x", C("A"), C("k", V), "u"); }), On(b => { b.Axiom("k", C("A"), "u"); b.Thm("x", C("A"), C("k", U), "u"); }));
        foreach ((string id, Lv level) in new[] { ("max", Lv.Max(Lv.Zero, V)), ("imax", Lv.IMax(V, Lv.Zero)), ("succ", Lv.S(V)), ("same", Lv.Max(V, V)) })
        {
            yield return new("chk-level-inside-" + id, "a parameter inside a universe is declared, also where the universe does not depend on it", In(Checker, "invalid reference to undefined universe level parameter"), null,
                On(b => { b.Axiom("k", C("A"), "u"); b.Thm("x", C("A"), C("k", level), "u"); }), On(b => { b.Axiom("k", C("A"), "u"); b.Thm("x", C("A"), C("k", level), "v"); }));
        }

        yield return new("chk-free-variable", "a free variable is in the local context", [.. In(Checker, "unknown free variable"), .. In("kernel/local_ctx.cpp", "unknown free variable")], null, null, null) { Note = noFile };
        yield return new("chk-metavariable", "no metavariable is typed", In(Checker, "kernel type checker does not support meta variables"), null, null, null) { Note = noFile };
        yield return new("chk-unsafe", "a safe declaration uses no unsafe one", In(Checker, "invalid declaration, it uses unsafe declaration"), null, null, null) { Note = "Rows file-unsafe-*." };
        yield return new("chk-partial", "a safe declaration uses no partial one", In(Checker, "safe declaration must not contain partial declaration"), null, null, null) { Note = "Rows file-unsafe-*." };

        // ---- what Lean's program passes over -------------------------------------------
        const string over = "Lean's program passes over unsafe and partial declarations without checking them; this kernel refuses the file.";
        Place[] passes = In("Lean/Replay.lean", "We skip unsafe constants, and also partial constants.");
        Action<Book> sound = On(b => b.Def("d", C("A"), C("a"))), uses = On(b => { b.Def("d", C("A"), C("a")); b.Def("x", C("A"), C("d")); });
        foreach (string kind in new[] { "unsafe", "partial" })
        {
            yield return new($"file-{kind}", "no declaration is " + kind, passes, null, On(b => b.Def("d", C("A"), C("a"), kind, [])), sound) { Lenient = Accepts.Always, Differs = over };
            yield return new($"file-{kind}-wrong", $"a declaration that is {kind} has its type", passes, null, On(b => b.Def("d", C("A"), C("t"), kind, [])), sound) { Lenient = Accepts.Always, Differs = over };
            yield return new($"file-{kind}-used", $"a safe declaration uses no {kind} one", passes, null, On(b => { b.Def("d", C("A"), C("a"), kind, []); b.Def("x", C("A"), C("d")); }), uses);
        }

        yield return new("file-unsafe-axiom", "no axiom is unsafe", passes, null, On(b => b.Axiom("d", C("A"), true, [])), On(b => b.Axiom("d", C("A")))) { Lenient = Accepts.Always, Differs = over };
        yield return new("file-unsafe-axiom-used", "a safe declaration uses no unsafe axiom", passes, null,
            On(b => { b.Axiom("d", C("A"), true, []); b.Def("x", C("A"), C("d")); }), On(b => { b.Axiom("d", C("A")); b.Def("x", C("A"), C("d")); }));

        // ---- projections -------------------------------------------------------------------
        T type = C("T");
        Family Two() => Structure("Two", Type0, type, type);
        Action<Book> second = Project(Two(), "Two", "1", C("Two"), type);
        foreach (string big in new[] { "4294967296", "9223372036854775808", "18446744073709551616" })
            yield return new("proj-index-" + big, "the index of a projection is one of a field, and not taken modulo a power of two", Projection(1), null, Project(Two(), "Two", big, C("Two"), type), second);
        yield return new("proj-function", "a projection is of a structure, not of a function", Projection(2), null, Project(Two(), "Two", "1", Arrow(type, type), type), second);
        yield return new("proj-name", "a projection names the structure it is of", Projection(3), null,
            On(b => { b.Inductive(Two()); b.Inductive(Structure("Too", Type0, type, type)); b.Axiom("s", C("Two")); b.Def("x", type, Proj("Too", "1", C("s"))); }), second);
        yield return new("proj-inductive", "a projection is of an inductive type", Projection(4), null,
            On(b => { b.Axiom("Two", Type0).Axiom("s", C("Two")); b.Def("x", type, Proj("Two", "1", C("s"))); }), second);
        yield return new("proj-one", "a projection is of a type with one constructor", Projection(5), null,
            Project(new Family { Types = [new Member("Two", Type0, new Ctor("Two.mk", Arrow(type, Arrow(type, C("Two")))), new Ctor("Two.no", C("Two")))] }, "Two", "1", C("Two"), type), second);
        yield return new("proj-none", "a projection is of a type with a constructor", Projection(5), null,
            Project(new Family { Types = [new Member("Two", Type0)] }, "Two", "0", C("Two"), type), second);
        yield return new("proj-field", "a projection is of a field that is there", Projection(9), null, Project(Two(), "Two", "2", C("Two"), type), second);
        yield return new("proj-field-far", "a projection is of a field that is there, also far beyond the last", Projection(7, 8), null, Project(Two(), "Two", "5", C("Two"), type), second);
        yield return new("proj-indexed", "a type with an index has no projections from 4.38 on", In(Checker, "I_val.has_projections()"), null,
            Project(Structure("In", Arrow(type, Type0), 1, [type, type]), "In", "1", C("In")[C("t")], type), second) { Versions = Flags };
        yield return new("proj-indexed-before", "up to 4.37 a type with an index has projections", [], null, null,
            Project(Structure("In", Arrow(type, Type0), 1, [type, type]), "In", "1", C("In")[C("t")], type)) { Versions = NoFlags };
        // A type with an index has no definitional eta in any version, also where it has projections.
        T Of(bool indexed, T head) => indexed ? head[C("t")] : head;
        Action<Book> Eta(bool indexed, T[] fields, T right) => On(b =>
        {
            T one = Of(indexed, C("In"));
            b.Inductive(Structure("In", indexed ? Arrow(type, Type0) : Type0, indexed ? 1 : 0, fields));
            b.Axiom("s", one).Axiom("r", one).Axiom("Q", Arrow(one, Prop)).Axiom("q", C("Q")[C("s")]);
            b.Thm("x", C("Q")[right], C("q"));
        });
        Action<Book> EtaMajor(bool indexed) => On(b =>
        {
            TLocal i = Local("i", type);
            T one = Of(indexed, C("In")), motive = indexed ? Lam([i, Local("m", C("In")[i])], type) : Lam(Local("m", one), type);
            b.Inductive(Structure("In", indexed ? Arrow(type, Type0) : Type0, indexed ? 1 : 0, [type, type]));
            b.Axiom("s", one).Axiom("Q", Arrow(type, Prop)).Axiom("q", C("Q")[C("t")]);
            T rec = C("In.rec", Lv.One)[motive, Lam([Local("a", type), Local("b", type)], C("t"))];
            b.Thm("x", C("Q")[Of(indexed, rec)[C("s")]], C("q"));
        });
        T whole = C("In.mk")[Proj("In", "0", C("s")), Proj("In", "1", C("s"))];
        yield return new("eta-indexed", "a value of a type with an index is not equal to the constructor of its fields", In(Checker, "if (!is_non_rec_structure(env(), "), null,
            Eta(true, [type, type], whole), Eta(false, [type, type], whole)) { Versions = NoFlags };
        yield return new("eta-indexed-unit", "two values of a type with an index and without fields are not equal by that alone", [new(Checker, "if (!is_constant(I) || !is_non_rec_structure(env(), const_name(I)))") { In438 = "if (!has_eta(env(), I_name))" }], null,
            Eta(true, [], C("r")), Eta(false, [], C("r")));
        yield return new("eta-indexed-major", "a recursor over a type with an index waits for a constructor", [new("kernel/inductive.h", "if (!is_non_rec_structure(env, induct_name) || is_constructor_app(env, e))") { In438 = "if (!induct_val.has_eta() || is_constructor_app(env, e))" }], null,
            EtaMajor(true), EtaMajor(false));
        T built = C("In.mk")[C("t"), C("s")];
        yield return new("proj-indexed-reduces", "a projection of a constructor of a type with an index is the field", [], null, null, On(b =>
        {
            b.Inductive(Structure("In", Arrow(type, Type0), 1, [type, type]));
            b.Axiom("s", type).Axiom("Q", Arrow(type, Prop)).Axiom("q", C("Q")[C("s")]);
            b.Thm("x", C("Q")[Proj("In", "1", built)], C("q"));
        })) { Versions = NoFlags };
        // structure Ex : Prop | mk (w : T) (h : A), whose first field is data.
        Family Exists(bool uses)
        {
            TLocal w = Local("w", C("T"));
            return new() { Large = false, Impredicative = true, Types = [new Member("Ex", Prop, new Ctor("Ex.mk", uses ? Pi(w, Arrow(C("Q")[w], C("Ex"))) : Arrow(C("T"), Arrow(C("A"), C("Ex")))))] };
        }
        Action<Book> FromProp(bool uses, string index, T of) => On(b => { b.Axiom("Q", Arrow(C("T"), Prop)); b.Inductive(Exists(uses)); b.Axiom("s", C("Ex")); b.Def("x", of, Proj("Ex", index, C("s"))); });
        yield return new("proj-prop-data", "no data is taken out of a proposition", [.. In(Checker, "is_prop_type && !is_prop(r)"), .. Projection(10)], null, FromProp(false, "0", C("T")), FromProp(false, "1", C("A"))) { Versions = NoFlags };
        yield return new("proj-prop-dependent", "no field is taken out of a proposition that depends on data in it", [.. In(Checker, "is_prop_type && !is_prop(binding_domain(r))"), .. Projection(8)], null,
            FromProp(true, "1", C("Q")[Proj("Ex", "0", C("s"))]), FromProp(false, "1", C("A"))) { Versions = NoFlags };
        yield return new("proj-prop", "an impredicative proposition has no projections from 4.38 on", In(Checker, "I_val.has_projections()"), null, FromProp(false, "1", C("A")), second) { Versions = Flags };
        yield return new("proj-params", "the constructor has a binder for each parameter", Projection(6, 7), null, null, null) { Note = "add_inductive has already refused a constructor without its parameters (row nest-params-ctor)." };
        yield return new("proj-arguments", "the structure has as many arguments as parameters", [new(Checker, "throw invalid_proj_exception", 6) { From438 = true }], null, null, null)
            { Note = "A value's type is a type, so all parameters are given, and has_projections has already refused a type with an index (row proj-indexed)." };
    }
}
