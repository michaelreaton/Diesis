// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using static Diesis.Tests.Rulebook.T;

namespace Diesis.Tests.Rulebook;

/// <summary>The conditions of <c>src/kernel/inductive.cpp</c>.</summary>
internal static class InductiveRows
{
    private const string Lean = "kernel/inductive.cpp", LeanEnv = "kernel/environment.cpp";
    private const string Ours = "Diesis.Core/TypeChecker.Inductive.cs", Driver = "Diesis.Cli/CheckExport.cs";
    private static readonly string[] Flags = ["4.38.0-rc1"], NoFlags = ["4.36.0", "4.37.0", "4.37.1"];

    private static readonly Place[] LooseVariable = [new("kernel/type_checker.cpp|kernel/environment.cpp", "type checker does not support loose bound variables")];
    private static Place[] In(string text, int nth = 1) => [new(Lean, text, nth)];
    private static Place At(string text, int nth = 1) => new(Ours, text, nth);
    private static Place AtDriver(string text) => new(Driver, text);

    // ---- families that many rows start from --------------------------------

    private static readonly Lv U = Lv.P("u"), V = Lv.P("v");
    private static readonly TLocal Alpha = Local("α", Type0);

    /// <summary><c>inductive Two : Type | a | b</c></summary>
    private static Family Two(Action<List<Recursor>>? edit = null, string? aLies = null, string? lie = null)
    {
        var a = new Ctor("Two.a", C("Two"));
        if (aLies is not null) a.Lies[aLies] = lie!;
        return new() { Types = [new Member("Two", Type0, a, new Ctor("Two.b", C("Two")))], Edit = edit };
    }

    private static T Swap(T of, string other) => of.Map(0, (t, _) => t is TConst { Name: "p" } ? C(other) : null);

    /// <summary><c>inductive Over : Type | mk (k : Q p)</c> with <c>p q : P</c>, <c>P : Prop</c>, <c>Q : P → Type</c>.</summary>
    private static Action<Book> OverProof(Action<Recursor> edit) => b =>
    {
        b.Axiom("P", Prop).Axiom("p", C("P")).Axiom("q", C("P")).Axiom("T", Type0).Axiom("t", C("T")).Axiom("Q", Arrow(C("P"), Type0));
        b.Inductive(new() { Types = [new Member("Over", Type0, new Ctor("Over.mk", Arrow(C("Q")[C("p")], C("Over"))))], Edit = r => edit(r[0]) });
    };

    /// <summary><c>inductive N : Type | z | s (n : N)</c></summary>
    private static Family Numbers(Action<List<Recursor>>? edit = null) => new()
    {
        Types = [new Member("N", Type0, new Ctor("N.z", C("N")), new Ctor("N.s", Arrow(C("N"), C("N"))))], Edit = edit,
    };

    /// <summary><c>inductive L (α : Type0) : Type | nil | cons (a : α) (l : L α)</c></summary>
    private static Family Lists(string name = "L", Action<List<Recursor>>? edit = null) => new()
    {
        Params = 1, NumParams = "1", Edit = edit,
        Types = [new Member(name, Pi(Alpha, Type0), new Ctor(name + ".nil", Pi(Alpha, C(name)[Alpha])),
            new Ctor(name + ".cons", Pi(Alpha, Arrow(Alpha, Arrow(C(name)[Alpha], C(name)[Alpha])))))],
    };

    /// <summary><c>inductive Tree : Type | node (l : L Tree)</c>, nested in <see cref="Lists"/>.</summary>
    private static Family Trees(Action<List<Recursor>>? edit = null, string? argument = null)
    {
        T tree = C(argument ?? "Tree");
        return new()
        {
            Edit = edit,
            Types = [new Member("Tree", Type0, new Ctor("Tree.node", Arrow(C("L")[tree], C("Tree"))))],
            Nested = [new Member("L", Type0, new Ctor("L.nil", C("L")[tree]), new Ctor("L.cons", Arrow(tree, Arrow(C("L")[tree], C("L")[tree]))))
                { Applied = _ => C("L")[tree], CtorApplied = (c, _) => C(c)[tree] }],
        };
    }

    private static Family Single(string name, T type, int parameters, bool large, bool k, params Ctor[] ctors) => new()
    {
        Params = parameters, NumParams = parameters.ToString(System.Globalization.CultureInfo.InvariantCulture),
        Large = large, K = k, Types = [new Member(name, type, ctors)],
    };

    private static Action<Book> Lie(string member, string value) => b =>
    {
        Family f = Numbers();
        f.Types[0].Lies[member] = value;
        b.Inductive(f);
    };

    private static Action<Book> CtorLie(string member, string value) => b =>
    {
        b.Name("Other");
        Family f = Numbers();
        f.Types[0].Ctors[1].Lies[member] = value;
        b.Inductive(f);
    };

    private static Action<Book> RecLie(string member, string value)
        => b => { b.Name("Other"); b.Inductive(Numbers(r => r[0].Lies[member] = value)); };

    private static readonly Action<Book> GoodNumbers = b => b.Inductive(Numbers());

    // ---- flags of 4.38 -------------------------------------------------------

    private static Action<Book> Flagged(Func<Family> family, params (string Flag, string Value)[] flags) => b =>
    {
        Family f = family();
        foreach (Member m in f.Types)
            foreach ((string flag, string value) in flags) m.Lies[flag] = value;
        b.Inductive(f);
    };

    private static Family PropTwo(bool large) => Single("PT", Prop, 0, large, false, new Ctor("PT.a", C("PT")), new Ctor("PT.b", C("PT")));

    /// <summary><c>inductive Some : Prop | mk (n : Prop)</c>, whose field is data.</summary>
    private static Family Hidden(bool large, bool impredicative) => new()
    {
        Large = large, Impredicative = impredicative,
        Types = [new Member("Some", Prop, new Ctor("Some.mk", Arrow(Prop, C("Some"))))],
    };

    private static Family Pair(string first, string second, T firstType, T secondType, bool large = true, bool impredicative = false) => new()
    {
        Large = large, Impredicative = impredicative,
        Types =
        [
            new Member(first, firstType, new Ctor(first + ".mk", C(first)), new Ctor(first + ".up", Arrow(C(second), C(first)))),
            new Member(second, secondType, new Ctor(second + ".mk", Arrow(C(first), C(second)))),
        ],
    };

    /// <summary><c>inductive Same (α : Type0) (a : α) : α → Prop | refl : Same α a a</c></summary>
    private static Family Same(bool large = true, bool k = true, string? extra = null)
    {
        TLocal a = Local("a", Alpha), i = Local("i", Alpha);
        T conclusion = C("Same")[Alpha, a, a];
        return Single("Same", Pi([Alpha, a, i], Prop), 2, large, k,
            new Ctor("Same.refl", Pi([Alpha, a], extra is null ? conclusion : Arrow(C(extra), conclusion))));
    }

    public static IEnumerable<Row> All()
    {
        // ---- add_inductive: before anything is looked at --------------------
        yield return new("ind-meta", "types and constructor types have no metavariables",
            [new(LeanEnv, "throw declaration_has_metavars_exception")], null, null, null)
        { Note = "The export format has no record for a metavariable." };
        yield return new("ind-fvar", "types and constructor types have no free variables",
            [new(LeanEnv, "throw declaration_has_free_vars_exception")], At("RefuseFreeVariables(member.Type, null)"), null, null)
        { Note = "The export format has no record for a free variable. Our test exists for callers of the library." };
        yield return new("ind-loose-type", "the type of an inductive type has no loose variable",
            LooseVariable, At("Loose bound variable in an inductive type"),
            b => b.Inductive(Loose(inType: true)),
            b => b.Inductive(Loose(inType: true, closed: true)))
        { Says = "Loose bound variable" };
        yield return new("ind-loose-ctor", "the type of a constructor has no loose variable",
            LooseVariable, At("Loose bound variable in a constructor type"),
            b => b.Inductive(Loose(inType: false)), b => b.Inductive(Loose(inType: false, closed: true)))
        { Says = "Loose bound variable" };
        yield return new("ind-aux-const", "no constant below `_nested` occurs, as the names of nested copies are there",
            In("it uses the reserved prefix"), AtDriver("uses the reserved prefix _nested"),
            b => { b.Axiom("_nested.L_1", Type0); b.Inductive(Single("X", Type0, 0, true, false, new Ctor("X.mk", Arrow(C("_nested.L_1"), C("X"))))); },
            b => { b.Axiom("nested.L_1", Type0); b.Inductive(Single("X", Type0, 0, true, false, new Ctor("X.mk", Arrow(C("nested.L_1"), C("X"))))); })
        { Says = "MalformedRecord", Note = "This kernel gives a nested copy no name, so the prefix means nothing to it." };
        yield return new("ind-aux-proj", "no projection names a structure below `_nested`",
            In("it uses the reserved prefix"), AtDriver("uses the reserved prefix _nested"), AuxProjection("_nested.S"), AuxProjection("nested.S"))
        { Says = "MalformedRecord", Note = "As ind-aux-const." };

        // ---- check_uniform_ind_occs ------------------------------------------
        yield return new("ind-params-big", "the number of parameters is a small number of the runtime (below 2^63)",
            [.. In("invalid inductive datatype, number of parameters is too big"), .. In("invalid inductive datatype, number of parameters is too big", 2)],
            null,
            b => { Family f = Numbers(); f.NumParams = "9223372036854775808"; b.Inductive(f); }, GoodNumbers)
        { Says = "" };
        yield return new("ind-occ-few", "an occurrence of the type has all its parameters",
            In("it must be applied to the parameters and universe"), At("throw new InductiveException(InductiveErrorCode.NonUniformOccurrence", 1),
            b => b.Inductive(Occurrence(erased: C("X"))), b => b.Inductive(Occurrence(erased: null))) { Says = "" };
        yield return new("ind-occ-other", "an occurrence is at the family's own parameters, also where reduction erases it",
            In("it must be applied to the parameters and universe"), At("throw new InductiveException(InductiveErrorCode.NonUniformOccurrence", 1),
            b => b.Inductive(Occurrence(erased: C("X")[Prop])), b => b.Inductive(Occurrence(erased: null)));
        yield return new("ind-occ-level", "an occurrence is at the family's own universes",
            In("it must be applied to the parameters and universe"), At("throw new InductiveException(InductiveErrorCode.NonUniformOccurrence", 2),
            b => b.Inductive(AtLevel(Lv.Zero)), b => b.Inductive(AtLevel(U)));

        // ---- elim_nested_inductive_fn ------------------------------------------
        Row Named(string id, string what, string first, string second, string goodFirst, string goodSecond) => new("nest-ctor-name" + id, what,
            In("J_cnstr_name.replace_prefix(J_name, auxJ_name)"), AtDriver("a container's constructor without its type's name"),
            b => HiddenContainer(b, first: first, second: second), b => HiddenContainer(b, first: goodFirst, second: goodSecond))
        { Says = "a container's constructor without its type's name", Note = "Lean says that the constant has already been declared: its copy of the constructor keeps the name." };
        yield return Named("", "a constructor of a container has its type's name in front", "F.mk", "Other.mk", "F.mk", "G.mk");
        yield return Named("-group", "that holds for every type the container was declared with, and with the name of its own type", "G.first", "G.mk", "F.first", "G.mk");
        yield return Named("-part", "the type's name is a whole part of the name", "F.mk", "Gm.mk", "F.mk", "G.m.k");
        yield return Named("-private", "a private constructor has another name in front", "F.mk", "_private.Module.G.mk", "F.mk", "G._private.mk");
        yield return new("nest-ctor-name-unused", "a constructor may have any name where no type is nested in its type", [], null, null,
            b => b.Inductive(Single("X", Type0, 0, true, false, new Ctor("Other.mk", C("X"))))) { Note = "The rows nest-ctor-name ask it only of containers." };
        yield return new("nest-empty", "a family has a type", In("it must contain at least one inductive type"),
            AtDriver("an inductive record declares no type"),
            b => b.Line("""{"inductive":{"ctors":[],"recs":[],"types":[]}}"""), GoodNumbers)
        { Lenient = Accepts.Always, Note = "Lean's program for files makes a declaration for each type, so an empty record gives none and is passed over." };
        yield return new("nest-params-type", "the first type has its parameters written out",
            In("invalid inductive datatype declaration, incorrect number of parameters"), At("parameters but the type has"),
            b => HiddenParameter(b, hide: true), b => HiddenParameter(b, hide: false)) { Says = "leading binders" };
        yield return new("nest-params-ctor", "a constructor has the parameters written out",
            In("invalid inductive datatype declaration, incorrect number of parameters"), At("constructor has fewer than"),
            b => { Family f = Lists(); f.Types[0].Ctors[0].Type = C("nilType"); b.Def("nilType", Type0, Prop); b.Inductive(f); },
            b => { b.Def("nilType", Type0, Prop); b.Inductive(Lists()); }) { Says = "parameter binders" };
        yield return new("nest-loose", "the parameters of a nested occurrence have no local variable",
            In("nested inductive datatypes parameters cannot contain local variables"), At("throw new InductiveException(InductiveErrorCode.NotStrictlyPositive", 5),
            b => NestedLocal(b, local: true), b => NestedLocal(b, local: false)) { Says = "" };
        yield return new("nest-ill-formed", "the container has its parameters written out",
            In("invalid nested inductive datatype, ill-formed declaration"), At("a nested occurrence is in an inductive whose parameters are not written out"),
            b => HiddenContainer(b, hide: true), b => HiddenContainer(b, hide: false)) { Says = "a nested occurrence is in an inductive" };
        yield return new("nest-container-positive", "the container uses its parameter only positively",
            In("contains a non valid occurrence of the datatypes being declared"), At("throw new InductiveException(InductiveErrorCode.NotStrictlyPositive", 1),
            b => InFunctionBox(b, negative: true), b => InFunctionBox(b, negative: false));
        yield return new("nest-restore", "a nested copy can be turned back into what it stands for",
            [.. In("is not a constructor of an auxiliary type"), .. In("nested occurrence is not an inductive type application"),
             .. In("nested occurrence is not an inductive type application", 2), .. In("fewer binders than parameters"),
             .. In("auxiliary type is not applied to all parameters"), .. In("auxiliary constructor is not applied to all parameters")],
            null, null, null)
        { Note = "Lean says itself that `elim_nested_inductive_fn` establishes these. This kernel makes no copies to turn back." };
        yield return new("nest-rec-name", "the name of a nested recursor is free",
            [new(LeanEnv, "throw already_declared_exception")], At("is already declared\"", 1),
            b => { b.Axiom("Tree.rec_1", Prop); b.Inductive(Lists()); b.Inductive(Trees(r => r.RemoveAt(1))); },
            b => { b.Axiom("Tree.rec_7", Prop); b.Inductive(Lists()); b.Inductive(Trees()); }) { Says = "already declared" };

        Action<Book> With(string? axiom, params Member[] types) => b => { if (axiom is not null) b.Axiom(axiom, Prop); b.Inductive(new Family { Types = [.. types] }); };
        Member Plain(string name, params string[] ctors) => new(name, Type0, [.. System.Linq.Enumerable.Select(ctors, c => new Ctor(c, C(name)))]);
        Row Taken(string id, string what, Action<Book> bad, Action<Book> good) => new("name-taken-" + id, what, [new(LeanEnv, "throw already_declared_exception")], null, bad, good) { Says = "declared" };
        yield return Taken("type", "the name of an inductive type is free", With("X", Plain("X", "X.mk")), With("Y", Plain("X", "X.mk")));
        yield return Taken("ctor", "the name of a constructor is free", With("X.mk", Plain("X", "X.mk")), With("X.m", Plain("X", "X.mk")));
        yield return Taken("ctor-type", "a constructor has not the name of a type of its family", With(null, Plain("X", "Z"), Plain("Z", "Z.mk")), With(null, Plain("X", "Y"), Plain("Z", "Z.mk")));
        yield return Taken("ctor-other", "two types of a family have no constructor of one name", With(null, Plain("X", "X.mk"), Plain("Z", "X.mk")), With(null, Plain("X", "X.mk"), Plain("Z", "X.m")));
        yield return Taken("ctor-rec", "a constructor has not the name of its type's recursor", With(null, Plain("X", "X.rec")), With(null, Plain("X", "X.rec_1")));
        yield return Taken("ctor-rec-other", "a constructor has not the name of another type's recursor", With(null, Plain("X", "Z.rec"), Plain("Z", "Z.mk")), With(null, Plain("X", "Z.re"), Plain("Z", "Z.mk")));
        Action<Book> Tree(string ctor) => b => { Family f = Trees(); f.Types[0].Ctors[0].Name = ctor; b.Inductive(Lists()).Inductive(f); };
        yield return Taken("ctor-rec-nested", "a constructor has not the name of a nested recursor", Tree("Tree.rec_1"), Tree("Tree.rec_2"));

        // ---- check_inductive_types -----------------------------------------------
        yield return new("ind-levels-twice", "no universe parameter is declared twice",
            [new(LeanEnv, "duplicate universe level parameter")], At("CheckNoDuplicateLevelParams(decl.LevelParams)"),
            b => b.Inductive(new Family { LevelParams = ["u", "u"], Types = [new Member("X", Type0)] }),
            b => b.Inductive(new Family { LevelParams = ["u", "v"], Types = [new Member("X", Type0)] })) { Says = "" };
        yield return new("ind-level-undeclared", "every universe parameter that occurs is declared",
            [new("kernel/type_checker.cpp", "invalid reference to undefined universe level parameter")], At("CheckLevelParamsDeclared(decl.LevelParams, decl.Type)"),
            b => b.Inductive(new Family { LevelParams = ["v"], Types = [new Member("X", Sort(Lv.S(U)))] }),
            b => b.Inductive(new Family { LevelParams = ["u"], Types = [new Member("X", Sort(Lv.S(U)))] }));
        yield return new("ind-rec-name", "the name of the recursor is free",
            [new(LeanEnv, "throw already_declared_exception")], At("CheckSingleNamesAreNew(decl, recursorName)"),
            b => { b.Axiom("N.rec", Prop); b.Inductive(Numbers(static r => r.Clear())); },
            b => { b.Axiom("N.rek", Prop); b.Inductive(Numbers()); }) { Says = "already declared" };
        yield return new("ind-type-typed", "the type of an inductive type is well typed",
            [new("kernel/type_checker.cpp", "throw function_expected_exception")], At("EnsureSort(decl.Type)"),
            b => b.Inductive(Single("X", Arrow(Prop[Prop], Type0), 0, true, false)), b => b.Inductive(Single("X", Arrow(Prop, Type0), 0, true, false)));
        yield return new("ind-params-match", "all types of a family have the same parameters",
            In("parameters of all inductive datatypes must match"), At("the members of a family do not share one parameter telescope"),
            b => b.Inductive(WithParameters(Type0, Prop)), b => b.Inductive(WithParameters(Type0, Type0))) { Says = "do not share one parameter" };
        yield return new("ind-params-count", "every type of a family has as many binders as parameters",
            In("number of parameters mismatch in inductive datatype declaration"), At("the members of a family do not share one parameter telescope"),
            b => b.Inductive(WithParameters(Type0, null)), b => b.Inductive(WithParameters(Type0, Type0))) { Says = "do not share one parameter" };
        yield return new("ind-sort", "the type of an inductive type ends in a universe",
            [new("kernel/type_checker.cpp", "throw type_expected_exception")], At("InductiveErrorCode.NotASort"),
            b => { b.Axiom("A", Prop); b.Inductive(Single("X", C("A"), 0, true, false)); },
            b => { b.Def("A", Sort(Lv.Two), Type0); b.Inductive(Single("X", C("A"), 0, true, false)); });
        yield return new("ind-one-universe", "all types of a family are in one universe",
            [.. In("inductive types must live in the same universe")], At("must live in one universe"),
            b => b.Inductive(Pair("X", "Y", Type0, Sort(Lv.Two))), b => b.Inductive(Pair("X", "Y", Type0, Sort(Lv.Max(Lv.One, Lv.Zero)))))
        { Says = "BadElimination" };
        yield return new("ind-indices", "the stated number of indices is the true one", [], At("InductiveErrorCode.BadTelescope", 2),
            Lie("numIndices", "1"), GoodNumbers) { Lenient = Accepts.Until437, Note = Unread, Differs = "Ours compares it." };

        // ---- check_constructors ------------------------------------------------------
        yield return new("ctor-twice", "no constructor is listed twice", In("duplicate constructor name"),
            AtDriver("a constructor's index is not its position in its type's list"),
            b => { Family f = Two(); f.Types[0].Lies["ctors"] = $"[{b.Name("Two.a")},{b.Name("Two.a")}]"; b.Inductive(f); }, b => b.Inductive(Two()));
        yield return new("ctor-unknown", "a constructor mentions no other constructor of the family",
            [new(LeanEnv, "throw unknown_constant_exception")], At("As in Lean, no constructor exists until every constructor has been checked", 2),
            b => b.Inductive(MentionsConstructor("Dep.a")), b => { b.Axiom("known", Prop); b.Inductive(MentionsConstructor("known")); });
        yield return new("ctor-param-type", "the parameters of a constructor are the family's",
            In("does not match inductive datatypes parameters'"), At("of the constructor does not match the inductive's"),
            b => { b.Axiom("A", Type0); b.Inductive(OtherParameter(Prop)); }, b => { b.Axiom("A", Type0); b.Inductive(OtherParameter(Type0)); })
        { Says = "ParameterMismatch", Note = "`X α` with another α would be ill typed, so the broken constructor must return something else; Lean looks at the parameters first." };
        yield return new("ctor-universe", "a field is not above the universe of the type", In("is too big for the corresponding inductive datatype"),
            At("InductiveErrorCode.UniverseTooLarge", 2),
            b => b.Inductive(Single("Big", Type0, 0, true, false, new Ctor("Big.mk", Arrow(Type0, C("Big"))))),
            b => b.Inductive(Single("Big", Sort(Lv.Two), 0, true, false, new Ctor("Big.mk", Arrow(Type0, C("Big")))))) { Says = "UniverseTooLarge" };
        yield return new("ctor-universe-param", "a field is not above the type for any value of the universe parameters",
            In("is too big for the corresponding inductive datatype"), At("InductiveErrorCode.UniverseTooLarge", 2),
            b => b.Inductive(InUniverse(Lv.Max(Lv.One, V))), b => b.Inductive(InUniverse(Lv.Max(Lv.One, Lv.Max(U, V))))) { Says = "UniverseTooLarge" };
        yield return new("ctor-positive", "the type is not in the domain of a field that is a function",
            In("has a non positive occurrence of the datatypes being declared"), At("throw new InductiveException(InductiveErrorCode.NotStrictlyPositive", 1),
            b => b.Inductive(Single("Neg", Type0, 0, true, false, new Ctor("Neg.mk", Arrow(Arrow(C("Neg"), Prop), C("Neg"))))),
            b => b.Inductive(Single("Neg", Type0, 0, true, false, new Ctor("Neg.mk", Arrow(Arrow(Prop, C("Neg")), C("Neg")))))) { Says = "" };
        yield return new("ctor-occurrence", "a field mentions the type only as a recursive argument",
            In("contains a non valid occurrence of the datatypes being declared"), At("throw new InductiveException(InductiveErrorCode.NotStrictlyPositive", 2),
            b => { b.Axiom("F", Arrow(Type0, Type0)); b.Inductive(Single("Odd", Type0, 0, true, false, new Ctor("Odd.mk", Arrow(C("F")[C("Odd")], C("Odd"))))); },
            b => { b.Def("F", Arrow(Type0, Type0), Lam(Local("t", Type0), Var(0))); b.Inductive(Unfolded("Odd")); });
        yield return new("ctor-returns", "a constructor returns its own type", In("invalid return type for"),
            At("throw new InductiveException(InductiveErrorCode.BadConclusion", 2),
            b => { b.Axiom("A", Type0); b.Inductive(Single("Ret", Type0, 0, true, false, new Ctor("Ret.mk", C("A")))); },
            b => { b.Axiom("A", Type0); b.Inductive(Single("Ret", Type0, 0, true, false, new Ctor("Ret.mk", C("Ret")))); }) { Says = "must conclude" };
        yield return new("ctor-returns-member", "a constructor returns the type of the family it belongs to", In("invalid return type for"),
            At("throw new InductiveException(InductiveErrorCode.BadConclusion", 1),
            b => { Family f = Pair("X", "Y", Type0, Type0); f.Types[1].Ctors[0].Type = Arrow(C("X"), C("X")); b.Inductive(f); },
            b => b.Inductive(Pair("X", "Y", Type0, Type0))) { Says = "must conclude" };
        yield return new("ctor-returns-index", "an index of what a constructor returns does not mention the type", In("invalid return type for"),
            At("throw new InductiveException(InductiveErrorCode.BadConclusion", 4),
            b => b.Inductive(IndexedByItself(true)), b => b.Inductive(IndexedByItself(false))) { Says = "must conclude" };
        yield return new("ctor-returns-hidden", "a constructor returns its type as written, not behind a definition", In("invalid return type for"),
            At("throw new InductiveException(InductiveErrorCode.BadConclusion", 2),
            b => { b.Def("Id", Arrow(Type0, Type0), Lam(Local("t", Type0), Var(0))); b.Inductive(Single("Ret", Type0, 0, true, false, new Ctor("Ret.mk", C("Id")[C("Ret")]))); },
            b => { b.Def("Id", Arrow(Type0, Type0), Lam(Local("t", Type0), Var(0))); b.Inductive(Single("Ret", Type0, 0, true, false, new Ctor("Ret.mk", C("Ret")))); }) { Says = "must conclude" };

        // ---- the elimination a proposition is allowed, up to 4.37 by calculation -------
        foreach ((string id, string what, Func<bool, Action<Book>> made, bool truth) in Elimination())
            yield return new(id, what, [], AtDriver("it eliminates into every universe and the family only into Prop"), made(!truth), made(truth))
            { Versions = NoFlags, Note = "elim_only_at_universe_zero: Lean refuses no family here, it derives another recursor and compares." };

        // ---- 4.38: the same as flags -----------------------------------------------------
        yield return new("flag-imp-prop", "only a proposition is impredicative", In("marked as impredicative must always live in Prop"), At("invalid inductive feature flags"),
            Flagged(static () => Two(), ("isImpredicative", "true"), ("hasLargeElim", "false")), Flagged(static () => Hidden(false, true))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-imp-same", "the types of a family agree about isImpredicative", In("must all have the same impredicativity tag"), At("inconsistent mutual inductive flags"),
            b => { Family f = Pair("X", "Y", Prop, Prop, large: false, impredicative: true); f.Types[1].Lies["isImpredicative"] = "false"; b.Inductive(f); },
            b => b.Inductive(Pair("X", "Y", Prop, Prop, large: false, impredicative: true))) { Versions = Flags, Says = "inconsistent" };
        yield return new("flag-large-same", "the types of a family agree about hasLargeElim", In("must all have the same large elimination tag"), At("inconsistent mutual inductive flags"),
            b => { Family f = Pair("X", "Y", Type0, Type0); f.Types[1].Lies["hasLargeElim"] = "false"; b.Inductive(f); },
            b => b.Inductive(Pair("X", "Y", Type0, Type0))) { Versions = Flags, Says = "inconsistent" };
        yield return new("flag-imp-field", "a proposition with a field that is data is marked impredicative", In("is too big for the corresponding inductive datatype"), At("InductiveErrorCode.UniverseTooLarge", 2),
            b => b.Inductive(Hidden(false, false)), b => b.Inductive(Hidden(false, true))) { Versions = Flags, Says = "UniverseTooLarge" };
        yield return new("flag-large-imp", "an impredicative type has no large elimination", In("impredicative types only eliminate to Prop"), At("invalid inductive feature flags"),
            b => b.Inductive(Hidden(true, true)), b => b.Inductive(Hidden(false, true))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-large-mutual", "a family of several types that can be propositions has no large elimination",
            In("mutually recursive inductive predicates only eliminate to Prop"), At("invalid inductive feature flags"),
            b => b.Inductive(Pair("X", "Y", Prop, Prop, large: true)), b => b.Inductive(Pair("X", "Y", Prop, Prop, large: false))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-large-one", "a proposition with one constructor has large elimination only with eta or K",
            In("but is neither a K-like type or eta-expandable"), At("invalid inductive feature flags"),
            b => { b.Axiom("A", Prop); b.Inductive(Same(large: true, k: false, extra: "A")); }, b => { b.Axiom("A", Prop); b.Inductive(Same(large: false, k: false, extra: "A")); })
        { Versions = Flags, Says = "feature flags" };
        yield return new("flag-large-many", "a proposition with several constructors has no large elimination", In("It can live in Prop but has more than one constructor"), At("invalid inductive feature flags"),
            b => b.Inductive(PropTwo(true)), b => b.Inductive(PropTwo(false))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-k-same", "the types of a family agree about isK", In("not all types in the mutual blog have the same `is_k` flag value"), At("invalid inductive feature flags"),
            b => { Family f = Pair("X", "Y", Prop, Prop, large: false); f.Types[1].Lies["isK"] = "true"; b.Inductive(f); },
            b => b.Inductive(Pair("X", "Y", Prop, Prop, large: false))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-k-mutual", "a family of several types has no K", In("mutual types cannot be K-like"), At("invalid inductive feature flags"),
            Flagged(static () => Pair("X", "Y", Prop, Prop, large: false), ("isK", "true")), b => b.Inductive(Pair("X", "Y", Prop, Prop, large: false))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-k-prop", "K needs a proposition", In("It doesn't always live in Prop"), At("invalid inductive feature flags"),
            Flagged(static () => Single("One", Type0, 0, true, true, new Ctor("One.mk", C("One"))), ("isK", "true")),
            b => b.Inductive(Single("One", Type0, 0, true, false, new Ctor("One.mk", C("One"))))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-k-one", "K needs exactly one constructor", In("It does not have exactly 1 constructor"), At("invalid inductive feature flags"),
            Flagged(static () => PropTwo(false), ("isK", "true")), b => b.Inductive(PropTwo(false))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-k-fields", "K needs a constructor without fields", In("Its constructor has arguments"), At("invalid inductive feature flags"),
            b => { b.Axiom("A", Prop); b.Inductive(Same(large: false, k: true, extra: "A")); }, b => { b.Axiom("A", Prop); b.Inductive(Same()); }) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-eta-proj", "eta needs projections", In("type cannot have eta with no projections"), At("invalid inductive feature flags"),
            Flagged(Unit, ("hasProjections", "false")), b => b.Inductive(Unit())) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-proj-one", "projections need exactly one constructor", In("it doesn't have exactly one constructor"), At("invalid inductive feature flags"),
            Flagged(static () => Two(), ("hasProjections", "true")), b => b.Inductive(Two())) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-proj-index", "projections need a type without indices", In("types cannot have projections: it has indices"), At("invalid inductive feature flags"),
            Flagged(static () => Same(), ("hasProjections", "true")), b => b.Inductive(Same())) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-proj-imp", "an impredicative type has no projections", In("impredicative types cannot have projections"), At("invalid inductive feature flags"),
            Flagged(static () => Hidden(false, true), ("hasProjections", "true")), b => b.Inductive(Hidden(false, true))) { Versions = Flags, Says = "feature flags" };
        yield return new("flag-eta-rec", "a recursive type has no eta", In("recursive types cannot be eta-expandable"), At("invalid inductive feature flags"),
            Flagged(static () => Single("Str", Type0, 0, true, false, new Ctor("Str.mk", Arrow(C("Str"), C("Str")))), ("hasEta", "true")),
            b => b.Inductive(Single("Str", Type0, 0, true, false, new Ctor("Str.mk", Arrow(C("Str"), C("Str")))))) { Versions = Flags, Says = "feature flags" };

        // ---- check_recursors --------------------------------------------------------------
        yield return new("rec-preserves", "a derived rule keeps the type", In("is not type-preserving"), null, null, null)
        { Note = "Lean's test of itself: no family is known that breaks it. Ours compares the stated rules with the derived ones and types the recursor." };

        // ---- Lean/Replay.lean: what the file states against what the kernel derived --------
        const string Replay = "Lean/Replay.lean", Rec = "Invalid recursor {ctor}", Con = "Invalid constructor {ctor}";
        foreach ((string member, string value, string text) in new[]
        {
            ("cidx", "0", "a constructor's index is not its position in its type's list"),
            ("numParams", "1", "a constructor disagrees with its type about the number of parameters"),
            ("numFields", "2", "field(s) for"),
            ("induct", "0", "a constructor is listed by a type other than the one it names"),
            ("levelParams", "[1]", "a constructor disagrees with its type about universe parameters"),
            ("isUnsafe", "true", ""),
        })
            yield return new("say-ctor-" + member, $"a constructor states its true `{member}`", [new(Replay, Con)],
                text.Length == 0 ? null : AtDriver(text), CtorLie(member, value), GoodNumbers) { Lenient = member == "isUnsafe" ? Accepts.Until437 : Accepts.Never, Differs = member == "isUnsafe" ? Unsafe : "" };
        foreach ((string member, string value, string text) in new[]
        {
            ("numParams", "1", "its parameter count differs"), ("numIndices", "1", "its index count differs"),
            ("numMotives", "2", "its motive count differs"), ("numMinors", "1", "its minor premise count differs"),
            ("k", "true", "its K flag differs"), ("rules", "[]", "its rule count differs"),
            ("levelParams", "[]", "its universe parameters are not the derived ones"), ("all", "[]", "a recursor's member list is not the family it is declared in"),
            ("isUnsafe", "true", ""), ("type", "0", ""),
        })
            yield return new("say-rec-" + member, $"a recursor states its true `{member}`", [new(Replay, Rec)],
                text.Length == 0 ? null : AtDriver(text), RecLie(member, value), GoodNumbers) { Lenient = member == "isUnsafe" ? Accepts.Always : Accepts.Never, Differs = member == "isUnsafe" ? Unsafe : "" };
        yield return new("say-rule-ctor", "a rule names its own constructor", [new(Replay, Rec)], AtDriver("its rules name other constructors"),
            b => b.Inductive(Numbers(r => (r[0].Rules[0].Ctor, r[0].Rules[1].Ctor) = ("N.s", "N.z"))), GoodNumbers) { Says = "RecursorMismatch" };
        yield return new("say-rule-order", "the rules are in the order of the constructors", [new(Replay, Rec)], AtDriver("its rules name other constructors"),
            b => b.Inductive(Numbers(r => r[0].Rules.Reverse())), GoodNumbers) { Says = "RecursorMismatch" };
        yield return new("say-rule-fields", "a rule states the number of fields", [new(Replay, Rec)], AtDriver("a rule's field count differs"),
            b => b.Inductive(Numbers(r => r[0].Rules[1].Fields = 0)), GoodNumbers) { Says = "RecursorMismatch" };
        yield return new("say-rule-value", "a rule computes what the derived one computes", [new(Replay, Rec)], null,
            b => b.Inductive(Two(r => (r[0].Rules[0].Rhs, r[0].Rules[1].Rhs) = (r[0].Rules[1].Rhs, r[0].Rules[0].Rhs))), b => b.Inductive(Two()));
        // Lean compares what is written, binder names and annotations aside; equal after computing is not enough.
        yield return new("say-rec-type-written", "the type of a recursor is written as Lean writes it", [new(Replay, Rec)], null,
            b => b.Inductive(Numbers(static r => r[0].Type = QuotientRows.Redex(r[0].Type))), GoodNumbers);
        yield return new("say-rule-value-written", "a rule is written as Lean writes it", [new(Replay, Rec)], null,
            b => b.Inductive(Numbers(static r => r[0].Rules[1].Rhs = QuotientRows.Redex(r[0].Rules[1].Rhs))), GoodNumbers);
        // Two proofs of one proposition are equal, and a kernel that compares terms may not even look at one.
        // Here the rule or the recursor's type has another term where the constructor's type has the proof `p`.
        foreach ((string id, string other, string what) in new[] { ("another", "q", "another proof"), ("no", "t", "something that is no proof") })
        {
            yield return new($"say-rule-{id}-proof", $"a rule has the proofs of the constructor's type, not {what}", [new(Replay, Rec)], null,
                OverProof(r => r.Rules[0].Rhs = Swap(r.Rules[0].Rhs, other)), OverProof(static _ => { }));
            yield return new($"say-rec-type-{id}-proof", $"the type of a recursor has the proofs of the constructor's type, not {what}", [new(Replay, Rec)], null,
                OverProof(r => r.Type = Swap(r.Type, other)), OverProof(static _ => { }));
        }
        yield return new("say-rec-universe-name", "the motive's universe is named `u`", [new(Replay, Rec)], null,
            b => b.Inductive(Renamed("w", [])), GoodNumbers);
        yield return new("say-rec-universe-clash", "the motive's universe is named `u_1` where the type has a `u`", [new(Replay, Rec)], null,
            b => b.Inductive(Renamed("w", ["u"])), b => b.Inductive(Renamed(null, ["u"])));
        yield return new("say-rec-missing", "the recursor is in the file or nowhere", [], AtDriver("BuildFamilyPlan(ind, file.Names)"),
            b => b.Inductive(Numbers(static r => r.Clear())), GoodNumbers) { Lenient = Accepts.Always, Note = "Lean compares only the recursors a file states.", Differs = "Ours wants every recursor of the family stated, so that a file cannot hide one." };
        yield return new("say-rec-extra", "no recursor is stated that the family does not have", [new(Replay, "No such recursor {ctor}")], null,
            b => b.Inductive(Numbers(static r => r.Add(new Recursor("N.rec_1") { Type = Prop }))), GoodNumbers);
        yield return new("say-ctor-extra", "no constructor is stated that no type lists", [new(Replay, "No such constructor {ctor}")],
            AtDriver("the record declares a constructor that no type in it lists"),
            b => { Family f = Two(); f.Types[0].Lies["ctors"] = $"[{b.Name("Two.a")}]"; b.Inductive(f); }, b => b.Inductive(Two())) { Says = "no type in it lists" };
        foreach ((string member, string value) in new[] { ("isRec", "false"), ("isReflexive", "true"), ("numNested", "1") })
            yield return new("say-type-" + member, $"a type states its true `{member}`", member == "isReflexive" ? [] : [new(Replay, "Invalid inductive type {val.name}") { From438 = true }], member == "isReflexive" ? null : AtDriver(member == "isRec" ? "and the kernel derives the opposite" : "nested occurrence(s) and the family has"), Lie(member, value), GoodNumbers)
            { Lenient = Accepts.Until437, Note = Unread, Differs = member == "numNested" ? "Ours compares it." : "", Versions = member == "isReflexive" ? NoFlags : ["4.36.0", "4.37.0", "4.37.1", "4.38.0-rc1"] };
        Family Entwined(bool backwards) => new() { TypesBackwards = backwards, Types = [new Member("L", Type0, new Ctor("L.a", C("L")), new Ctor("L.b", Arrow(C("M"), C("L")))), new Member("M", Type0, new Ctor("M.c", Arrow(C("L"), C("M"))))] };
        yield return new("say-type-order", "the types of a family are listed in the order of its `all`", [], AtDriver("a type's member list is not the family it is declared in"),
            b => b.Inductive(Entwined(true)), b => b.Inductive(Entwined(false))) { Lenient = Accepts.Always, Note = "Lean's program looks the types up by name.", Differs = "Ours wants the order Lean writes." };
        yield return new("say-type-two-families", "a record holds one family", [], AtDriver("a type's member list is not the family it is declared in"),
            b => b.Together(Two(), Numbers()), b => b.Inductive(Two()).Inductive(Numbers())) { Lenient = Accepts.Always, Note = "Lean's program looks the types up by name.", Differs = "Ours wants a record for each family, as Lean writes it." };
        yield return new("say-type-all-stranger", "a type's list of its family has the type itself", [new(Replay, "is not listed in its own `all` field") { From438 = true }], AtDriver("a type's member list is not the family it is declared in"),
            b => { b.Inductive(Two()); Family f = Numbers(); f.Types[0].Lies["all"] = $"[{b.Name("Two")}]"; b.Inductive(f); }, b => b.Inductive(Two()).Inductive(Numbers()));
        yield return new("say-type-all-ghost", "every name in a type's list of its family is a type of the file", [new(Replay, "is not a stored inductive type") { From438 = true }], AtDriver("a type's member list is not the family it is declared in"),
            b => { b.Axiom("Ghost", Type0); Family f = Numbers(); f.Types[0].Lies["all"] = $"[{b.Name(f.Types[0].Name)},{b.Name("Ghost")}]"; b.Inductive(f); }, b => b.Axiom("Ghost", Type0).Inductive(Numbers()));
        yield return new("say-type-ctors-ghost", "every name in a type's list of constructors is a constructor of the file", [new(Replay, "is not a stored constructor") { From438 = true }], null,
            b => { Family f = Two(); f.Types[0].Lies["ctors"] = $"[{b.Name("Two.a")},{b.Name("Two.b")},{b.Name("Two.c")}]"; b.Inductive(f); }, b => b.Inductive(Two()));
        yield return new("say-type-all", "a type lists the family it is declared in", [], AtDriver("a type's member list is not the family it is declared in"),
            Lie("all", "[]"), GoodNumbers) { Note = "Lean's program builds the family from this list; an empty one gives a declaration without types." };
    }

    private const string Unsafe = "Ours refuses every file with an unsafe declaration; Lean's program passes over them.";
    private const string Unread = "Lean's program for files compares this member with what the kernel derived from 4.38 on, not before.";

    // ---- the families of single rows ---------------------------------------------------

    /// <summary>A type with two constructors whose recursor calls the motive's universe <paramref name="universe"/>.</summary>
    private static Family Renamed(string? universe, List<string> levels) => new()
    {
        LevelParams = levels, MotiveName = universe,
        Types = [new Member("Re", Type0, new Ctor("Re.a", C("Re", [.. System.Linq.Enumerable.Select(levels, Lv.P)])), new Ctor("Re.b", C("Re", [.. System.Linq.Enumerable.Select(levels, Lv.P)])))],
    };

    private static Family Unit() => Single("One", Type0, 0, true, false, new Ctor("One.mk", C("One")));

    private static Family Loose(bool inType, bool closed = false)
    {
        // def of the family: X (α : Type0) : Type | mk : (fun _ => Prop) #n → X α
        T erased = new TBind(false, "x", Type0, Prop)[closed ? Prop : Var(7)];
        return inType
            ? new Family { Types = [new Member("Y", new TBind(true, "x", Prop, new TBind(false, "x", Type0, Type0)[closed ? Prop : Var(7)]))], Whnf = Head }
            : Single("Y", Type0, 0, true, false, new Ctor("Y.mk", Arrow(erased, C("Y"))));
    }

    /// <summary>Beta at the head, which is all these families need.</summary>
    internal static T Head(T t)
    {
        while (t is TApp { F: TBind { IsPi: false } f } a) t = f.Body.Instantiate(a.A);
        return t;
    }

    /// <summary>
    /// <c>structure S where p : Prop</c>, <c>def Alias := S</c> and <c>X.mk : (s : Alias) → s.1 → X</c>,
    /// so that only the projection names the structure.
    /// </summary>
    private static Action<Book> AuxProjection(string structure) => b =>
    {
        b.Inductive(Single(structure, Sort(Lv.Two), 0, true, false, new Ctor(structure + ".mk", Arrow(Prop, C(structure)))));
        b.Def("Alias", Sort(Lv.Two), C(structure));
        TLocal s = Local("s", C("Alias"));
        b.Inductive(Single("X", Sort(Lv.Two), 0, true, false, new Ctor("X.mk", Pi(s, Arrow(Proj(structure, "0", s), C("X"))))));
    };

    /// <summary><c>X (α : Type0) | mk : (fun _ : Sort _ => Prop) erased → X α</c></summary>
    private static Family Occurrence(T? erased)
    {
        T field = erased is null ? Prop : new TBind(false, "x", Type0, Prop)[erased];
        return new()
        {
            Params = 1, NumParams = "1", Whnf = Head,
            Types = [new Member("X", Pi(Alpha, Type0), new Ctor("X.mk", Pi(Alpha, Arrow(field, C("X")[Alpha]))))],
        };
    }

    private static Family AtLevel(Lv level) => new()
    {
        LevelParams = ["u"],
        Types = [new Member("X", Sort(Lv.S(Lv.S(U))), new Ctor("X.mk", Arrow(C("X", level), C("X", U))))],
    };

    private static void HiddenParameter(Book b, bool hide)
    {
        T type = Pi(Local("α", Prop), Type0);
        b.Def("K", Sort(Lv.Two), type);
        TLocal p = Local("α", Prop);
        b.Inductive(new Family
        {
            Params = 1, NumParams = "1", Whnf = t => t is TConst { Name: "K" } ? type : t,
            Types = [new Member("X", hide ? C("K") : type, new Ctor("X.mk", Pi(p, C("X")[p])))],
        });
    }

    private static void NestedLocal(Book b, bool local)
    {
        TLocal n = Local("n", Prop), a = Local("α", Type0);
        // Box (α : Type0) (p : Prop) | mk (a : α)
        b.Inductive(new Family
        {
            Params = 2, NumParams = "2",
            Types = [new Member("Box", Pi([a, n], Type0), new Ctor("Box.mk", Pi([a, n], Arrow(a, C("Box")[a, n]))))],
        });
        b.Axiom("P", Prop);
        T at = C("P");
        T own = C("Box")[C("X"), at];
        b.Inductive(new Family
        {
            Types = [new Member("X", local ? Sort(Lv.Two) : Type0, new Ctor("X.mk", local
                ? Pi(n, Arrow(C("Box")[C("X"), n], C("X"))) : Arrow(own, C("X"))))],
            Nested = local ? [] : [new Member("Box", Type0, new Ctor("Box.mk", Arrow(C("X"), own)))
                { Applied = _ => own, CtorApplied = (c, _) => C(c)[C("X"), at] }],
        });
    }

    private static void HiddenContainer(Book b, bool hide = false, string first = "F.mk", string second = "G.mk")
    {
        T type = Pi(Alpha, Type0);
        b.Def("K", Sort(Lv.Two), type);
        T Of(string n, T x) => C(n)[x];
        b.Inductive(new Family
        {
            Params = 1, NumParams = "1", Whnf = t => t is TConst { Name: "K" } ? type : t,
            Types =
            [
                new Member("F", type, new Ctor(first, Pi(Alpha, Of("F", Alpha)))),
                new Member("G", hide ? C("K") : type, new Ctor(second, Pi(Alpha, Arrow(Alpha, Of("G", Alpha))))),
            ],
        });
        T x = C("X");
        Member Copy(string n, string name, T ctor) => new(n, Type0, new Ctor(name, ctor)) { Applied = _ => C(n)[x], CtorApplied = (c, _) => C(c)[x] };
        b.Inductive(new Family
        {
            Types = [new Member("X", Type0, new Ctor("X.mk", Arrow(Of("G", x), x)))],
            Nested = [Copy("F", first, Of("F", x)), Copy("G", second, Arrow(x, Of("G", x)))],
        });
    }

    private static void InFunctionBox(Book b, bool negative)
    {
        // Box (α : Type0) | mk (f : α → Prop), or (f : Prop → α)
        T field = negative ? Arrow(Alpha, Prop) : Arrow(C("P"), Alpha);
        b.Axiom("P", Prop);
        b.Inductive(new Family { Params = 1, NumParams = "1", Types = [new Member("Box", Pi(Alpha, Type0), new Ctor("Box.mk", Pi(Alpha, Arrow(field, C("Box")[Alpha]))))] });
        T x = C("X"), own = C("Box")[x];
        b.Inductive(new Family
        {
            Types = [new Member("X", Type0, new Ctor("X.mk", Arrow(own, x)))],
            Nested = [new Member("Box", Type0, new Ctor("Box.mk", Arrow(negative ? Arrow(x, Prop) : Arrow(C("P"), x), own)))
                { Applied = _ => own, CtorApplied = (c, _) => C(c)[x] }],
        });
    }

    private static Family WithParameters(T first, T? second)
    {
        TLocal p = Local("p", first), q = Local("q", second ?? Type0);
        T other = second is null ? C("Y") : C("Y")[q];
        return new()
        {
            Params = 1, NumParams = "1",
            Types =
            [
                new Member("X", Pi(p, Type0), new Ctor("X.mk", Pi(p, C("X")[p]))),
                new Member("Y", second is null ? Type0 : Pi(q, Type0)),
            ],
            Edit = second is null || !T.Same(first, second) ? static r => r.Clear() : null,
        };
    }

    private static Family MentionsConstructor(string name) => Single("Dep", Type0, 0, true, false,
        new Ctor("Dep.a", C("Dep")), new Ctor("Dep.b", Arrow(name == "known" ? C(name) : new TBind(false, "x", C("Dep"), Prop)[C(name)], C("Dep"))));

    private static Family OtherParameter(T domain)
    {
        TLocal p = Local("α", domain);
        return new()
        {
            Params = 1, NumParams = "1", Edit = T.Same(domain, Type0) ? null : static r => r.Clear(),
            Types = [new Member("X", Pi(Alpha, Type0), new Ctor("X.mk", Pi(p, T.Same(domain, Type0) ? C("X")[p] : C("A"))))],
        };
    }

    private static Family InUniverse(Lv result)
    {
        TLocal a = Local("α", Sort(U));
        return new()
        {
            LevelParams = ["u", "v"], Params = 1, NumParams = "1",
            Types = [new Member("Up", Pi(a, Sort(result)), new Ctor("Up.mk", Pi(a, Arrow(a, C("Up", U, V)[a]))))],
        };
    }

    private static Family Unfolded(string name) => new()
    {
        Whnf = t => t is TApp { F: TConst { Name: "F" } } a ? a.A : t,
        Types = [new Member(name, Type0, new Ctor(name + ".mk", Arrow(C("F")[C(name)], C(name))))],
    };

    /// <summary><c>inductive At : Type 1 → Type 1 | mk : At Type</c>, or <c>mk : At (At Type)</c>.</summary>
    private static Family IndexedByItself(bool itself) => new()
    {
        Edit = itself ? static r => r.Clear() : null,
        Types = [new Member("At", Arrow(Sort(Lv.Two), Sort(Lv.Two)), new Ctor("At.mk", C("At")[itself ? C("At")[Type0] : Type0]))],
    };

    private static IEnumerable<(string, string, Func<bool, Action<Book>>, bool)> Elimination()
    {
        yield return ("elim-empty", "a proposition without constructors eliminates into every universe", static large => b => b.Inductive(Single("No", Prop, 0, large, false)), true);
        yield return ("elim-many", "a proposition with several constructors eliminates only into Prop", static large => b => b.Inductive(PropTwo(large)), false);
        yield return ("elim-mutual", "a family of several propositions eliminates only into Prop", static large => b => b.Inductive(Pair("X", "Y", Prop, Prop, large)), false);
        yield return ("elim-field-data", "a proposition with a field that is data eliminates only into Prop", static large => b => b.Inductive(Hidden(large, true)), false);
        yield return ("elim-field-proof", "a proposition whose fields are proofs eliminates into every universe",
            static large => b => { b.Axiom("A", Prop); b.Inductive(Single("Ex", Prop, 0, large, false, new Ctor("Ex.mk", Arrow(C("A"), C("Ex"))))); }, true);
        yield return ("elim-field-index", "a field that is an index of the result does not count as data",
            static large => b => b.Inductive(Single("Im", Arrow(Type0, Prop), 0, large, false, new Ctor("Im.mk", Pi(Alpha, C("Im")[Alpha])))), true);
        yield return ("elim-maybe-prop", "a type that is a proposition for one value of its universes counts as one",
            static large => b => b.Inductive(new Family { LevelParams = ["v"], Large = large, Types = [new Member("Mb", Sort(V), new Ctor("Mb.a", C("Mb", V)), new Ctor("Mb.b", C("Mb", V)))] }), false);
        yield return ("elim-never-prop", "a type that is no proposition for any value eliminates into every universe",
            static large => b => b.Inductive(new Family { LevelParams = ["v"], Large = large, Types = [new Member("Mb", Sort(Lv.Max(Lv.One, V)), new Ctor("Mb.a", C("Mb", V)), new Ctor("Mb.b", C("Mb", V)))] }), true);
        yield return ("elim-k", "K holds for a proposition with one constructor without fields",
            static k => b => b.Inductive(Same(large: true, k: k)), true);
        yield return ("elim-k-field", "K does not hold with a field",
            static k => b => { b.Axiom("A", Prop); b.Inductive(Same(large: true, k: k, extra: "A")); }, false);
    }
}
