// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using static Diesis.Tests.Rulebook.T;

namespace Diesis.Tests.Rulebook;

/// <summary>
/// What a file's own definition has to say before this kernel computes with its built-in.
/// </summary>
/// <remarks>
/// Lean's kernel asks none of this: it computes <c>Nat.add 2 2</c> with its own addition whatever
/// the file calls <c>Nat.add</c>. So every row is a file Lean's program accepts and this one
/// refuses, on purpose. The library here is written by hand and is not Lean's: only the names
/// and the equations count, and in a small one a single equation can be broken.
/// </remarks>
internal static class BuiltinRows
{
    private const string Checker = "kernel/type_checker.cpp", Ours = "Diesis.Core/TypeChecker.Builtins.cs";
    private const string Trust = "Lean computes with its own and does not look at the definition.";

    private static readonly Lv U = Lv.P("u"), V = Lv.P("v");
    private static readonly T Nat = C("Nat"), Bool = C("Bool"), Z = C("Nat.zero"), No = C("Bool.false"), Yes = C("Bool.true");
    private static readonly T Binary = Arrow(Nat, Arrow(Nat, Nat)), Test = Arrow(Nat, Arrow(Nat, Bool)), Operation = Arrow(Bool, Arrow(Bool, Bool));

    private static T S(T n) => C("Nat.succ")[n];
    private static T Op(string name, params T[] args) => C("Nat." + name)[args];

    // ---- terms ------------------------------------------------------------------

    private static T Fun(T type, Func<T, T> body) { TLocal x = Local("x", type); return Lam(x, body(x)); }
    private static T Fun(T type, Func<T, T, T> body) { TLocal x = Local("x", type), y = Local("y", type); return Lam([x, y], body(x, y)); }
    private static T All(T type, Func<T, T> body) { TLocal x = Local("x", type); return Pi(x, body(x)); }
    private static T All(T type, Func<T, T, T> body) { TLocal x = Local("x", type), y = Local("y", type); return Pi([x, y], body(x, y)); }

    /// <summary>Recursion on a number into <paramref name="into"/>, a type in <c>Type</c> that may depend on it.</summary>
    private static T Rec(Func<T, T> into, T zero, Func<T, T, T> succ, T n, Lv? level = null)
    {
        TLocal k = Local("k", Nat), r = Local("r", into(k));
        return C("Nat.rec", level ?? Lv.One)[Fun(Nat, into), zero, Lam([k, r], succ(k, r)), n];
    }

    private static T Rec(T into, T zero, Func<T, T, T> succ, T n) => Rec(_ => into, zero, succ, n);
    private static T Choose(T type, Lv level, T b, T yes, T no) => C("Bool.rec", level)[Fun(Bool, _ => type), no, yes, b];
    private static T Cheat(T type, Lv? level = null) => C("cheat", level ?? Lv.Zero)[type];

    private static T Le(T a, T b) => C("LE.le", Lv.Zero)[Nat, C("instLENat"), a, b];
    private static T Same(T a, T b) => C("Eq", Lv.One)[Nat, a, b];
    private static T IsTrue(T b) => C("Eq", Lv.One)[Bool, b, Yes];
    private static T Not(T p) => C("Not")[p];
    private static T IfLe(T a, T b, T yes, T no) => C("ite", Lv.One)[Nat, Le(a, b), Op("decLe", a, b), yes, no];
    private static T WhenLe(T a, T b, Func<T, T> yes, T no) => C("dite", Lv.One)[Nat, Le(a, b), Op("decLe", a, b), Fun(Le(a, b), yes), Fun(Not(Le(a, b)), _ => no)];
    private static T IfEq(T a, T b, T yes, T no) => C("ite", Lv.One)[Nat, Same(a, b), Op("decEq", a, b), yes, no];
    private static T WhenEq(T a, T b, T yes, T no) => C("dite", Lv.One)[Nat, Same(a, b), Op("decEq", a, b), Fun(Same(a, b), _ => yes), Fun(Not(Same(a, b)), _ => no)];
    private static T If(T b, T yes, T no) => C("ite", Lv.One)[Nat, IsTrue(b), C("Bool.decEq")[b, Yes], yes, no];
    private static T Decide(T a, T b) => C("Decidable.decide")[Same(a, b), Op("decEq", a, b)];

    // ---- the library --------------------------------------------------------------

    private delegate void Writer(Book b);

    private static Family Numbers(params Ctor[] more) => new()
    {
        Types = [new Member("Nat", Type0, [new Ctor("Nat.zero", Nat), new Ctor("Nat.succ", Arrow(Nat, Nat)), .. more])],
    };

    private static Family Of(string name, T type, params Ctor[] ctors) => new() { Types = [new Member(name, type, ctors)] };
    private static Family Truth() => Of("Bool", Type0, new Ctor("Bool.false", Bool), new Ctor("Bool.true", Bool));

    private static Writer Def(string name, T type, T value, params string[] levels) => b => b.Def(name, type, value, levels);
    private static Writer Ind(Func<Family> family) => b => b.Inductive(family());

    private static readonly TLocal P = Local("p", Prop), Alpha = Local("α", Sort(U));

    private static Family Decisions(bool two = false)
    {
        var mk = new Ctor("Decidable.mk", Pi(P, Arrow(Bool, C("Decidable")[P])));
        return new() { Params = 1, NumParams = "1", Types = [new Member("Decidable", Pi(P, Type0), two ? [mk, new Ctor("Decidable.other", Pi(P, C("Decidable")[P]))] : [mk])] };
    }

    private static Family Lists() => new()
    {
        LevelParams = ["u"], Params = 1, NumParams = "1",
        Types = [ListMember()],
    };

    private static Member ListMember()
    {
        TLocal alpha = Local("α", Sort(Lv.S(U)));
        T list = C("List", U)[alpha];
        return new("List", Pi(alpha, Sort(Lv.S(U))), new Ctor("List.nil", Pi(alpha, list)), new Ctor("List.cons", Pi(alpha, Arrow(alpha, Arrow(list, list)))));
    }

    /// <summary>Requirements that nothing the kernel has admitted by then can break.</summary>
    private static IEnumerable<Row> Unbreakable()
    {
        foreach ((string id, string builtin, string says, string why) in new[]
        {
            ("decision-again", "Nat.div", "the decision being D[the boolean]", "The boolean put back where it was taken out gives the unfolded decision again, which is equal to the decision."),
            ("helper-proof", "Nat.div", "the helper taking a proof that the fuel suffices", "The helper's type was found equal to the one that takes it."),
            ("functional-packed", "Nat.gcd", "the functional taking the packed argument", "One step of the helper was found to call the functional on it, and the helper is well typed."),
            ("functional-call", "Nat.gcd", "the functional taking the recursive call", "One step of the helper was found to give it."),
            ("call-argument", "Nat.gcd", "the recursive call taking an argument", "The recursive call given to the functional was found to be a function of two arguments."),
            ("call-proof", "Nat.gcd", "the recursive call taking a proof of decrease", "The recursive call given to the functional was found to be a function of two arguments."),
        })
            yield return new("built-" + id, $"{builtin}: {says}", LeanPlace(builtin), new Place(Ours, says), null, null) { Says = says, Note = "No file breaks it: " + why };
    }

    /// <summary>
    /// The conditional with its result's type read off the decision: it is α once the decision is
    /// known to be made with the first constructor, and is not known where the decision is an axiom.
    /// </summary>
    private static Writer LateIte() => b =>
    {
        TLocal c = Local("c", Prop), d = Local("h", C("Decidable")[c]), t = Local("t", Alpha), e = Local("e", Alpha);
        T Into(T of) => C("Decidable.rec", Lv.S(U))[c, Fun(C("Decidable")[c], _ => Sort(U)), Fun(Bool, _ => Alpha), Arrow(Alpha, Alpha), of];
        b.Def("ite", Pi([Alpha, c, d], Arrow(Alpha, Arrow(Alpha, Into(d)))),
            Lam([Alpha, c, d, t, e], C("Decidable.rec", U)[c, Fun(C("Decidable")[c], Into), Fun(Bool, x => Choose(Alpha, U, x, t, e)), Lam(Local("x", Alpha), t), d]), "u");
    };

    /// <summary>A conditional that gives back something else than one of its branches.</summary>
    private static T IteTo(bool dependent, T value)
    {
        TLocal c = Local("c", Prop), d = Local("h", C("Decidable")[c]);
        return Lam([Alpha, c, d, Local("t", dependent ? Arrow(c, Alpha) : Alpha), Local("e", dependent ? Arrow(Not(c), Alpha) : Alpha)], value);
    }

    private static T IteType(bool dependent, T? result = null)
    {
        TLocal c = Local("c", Prop), d = Local("h", C("Decidable")[c]);
        T yes = dependent ? Arrow(c, Alpha) : Alpha, no = dependent ? Arrow(Not(c), Alpha) : Alpha;
        return Pi([Alpha, c, d], Arrow(yes, Arrow(no, result ?? Alpha)));
    }

    /// <summary>The conditional; <paramref name="swapped"/> takes the wrong branch, or one of them on both sides.</summary>
    private static T Conditional(bool dependent, string swapped = "", bool two = false)
    {
        TLocal c = Local("c", Prop), d = Local("h", C("Decidable")[c]);
        TLocal t = Local("t", dependent ? Arrow(c, Alpha) : Alpha), e = Local("e", dependent ? Arrow(Not(c), Alpha) : Alpha);
        T yes = dependent ? t[Cheat(c)] : t, no = dependent ? e[Cheat(Not(c))] : e;
        T body = Fun(Bool, b => Choose(Alpha, U, b, swapped == "yes" ? no : yes, swapped == "no" ? yes : no));
        return Lam([Alpha, c, d, t, e], C("Decidable.rec", U)[[c, Fun(C("Decidable")[c], _ => Alpha), body, .. two ? new T[] { yes } : [], d]]);
    }

    private static T GoType(Func<T, T, T>? hypothesis = null)
    {
        TLocal y = Local("y", Nat), h = Local("h", Le(S(Z), y)), fuel = Local("fuel", Nat), x = Local("x", Nat);
        return Pi([y, h, fuel, x], Arrow(hypothesis is null ? Le(S(x), fuel) : hypothesis(h, Le(S(x), fuel)), Nat));
    }

    /// <summary>The helper that counts down a fuel.</summary>
    private static T Go(Func<T, T> yes, Func<T, T> no, Func<T, T, T>? rest = null)
    {
        TLocal y = Local("y", Nat), h = Local("h", Le(S(Z), y)), fuel = Local("fuel", Nat);
        T Into(T f) => All(Nat, x => Arrow(Le(S(x), f), Nat));
        TLocal k = Local("k", Nat), ih = Local("ih", Into(k)), a = Local("x", Nat), enough = Local("h", Le(S(a), S(k)));
        T less = (rest ?? ((p, q) => Op("sub", p, q)))(a, y);
        T call = yes(ih[less, Cheat(Le(S(less), k))]);
        T step = Lam([k, ih, a, enough], WhenLe(y, a, _ => call, no(a)));
        TLocal a0 = Local("x", Nat), h0 = Local("h", Le(S(a0), Z));
        return Lam([y, h, fuel], C("Nat.rec", Lv.One)[Fun(Nat, Into), Lam([a0, h0], Z), step, fuel]);
    }

    private static T ZeroHelper()
    {
        TLocal y = Local("y", Nat), h = Local("h", Le(S(Z), y)), fuel = Local("fuel", Nat), x = Local("x", Nat);
        return Lam([y, h, fuel, x, Local("h", Le(S(x), fuel))], Z);
    }

    private static T CallGo(string go, T y, T h, T x) => C(go)[y, h, S(x), x, Cheat(Le(S(x), S(x)))];

    // ---- well-founded recursion on a pair ---------------------------------------------

    private static readonly T Pair = C("Pair");
    private static T Mk(T m, T k) => C("Pair.mk")[m, k];
    private static T Measure() => Fun(Pair, p => C("Pair.rec", Lv.One)[Fun(Pair, _ => Nat), Fun(Nat, (m, _) => m), p]);

    private static readonly TLocal A = Local("α", Sort(U)), Motive = Local("motive", Arrow(A, Sort(V))), Size = Local("f", Arrow(A, Nat));
    private static T Less(T a, T b) => Le(S(Size[a]), Size[b]);
    private static readonly TLocal Functional = Local("F", All(A, x => Arrow(All(A, y => Arrow(Less(y, x), Motive[y])), Motive[x])));
    private static readonly Lv ToMotive = Lv.IMax(U, Lv.IMax(Lv.Zero, V));

    private static T FixInto(T fuel) => All(A, x => Arrow(Le(S(Size[x]), fuel), Motive[x]));
    private static T FixGoType(T? last = null) { TLocal fuel = Local("fuel", Nat); return Pi([A, Motive, Size, Functional, fuel], last ?? FixInto(fuel)); }

    /// <summary>One step of the fixed point's helper; <paramref name="step"/> and <paramref name="body"/> change it.</summary>
    private static T FixGo(Func<T, T, T, T>? step = null, Func<T, T, T>? body = null, Func<T, T>? start = null)
    {
        TLocal fuel = Local("fuel", Nat), k = Local("k", Nat), ih = Local("ih", FixInto(k)), x = Local("x", A), h = Local("h", Le(S(Size[x]), S(k)));
        TLocal x0 = Local("x", A), h0 = Local("h", Le(S(Size[x0]), Z)), y = Local("y", A), hy = Local("h", Less(y, x));
        T call = Lam([y, hy], ih[y, Cheat(Le(S(Size[y]), k))]);
        T rec = C("Nat.rec", ToMotive)[Fun(Nat, FixInto), Lam([x0, h0], start is null ? Cheat(Motive[x0], V) : Fun(Nat, _ => Cheat(Motive[x0], V))[start(fuel)]), Lam([k, ih, x, h], step is null ? Functional[x, call] : step(k, x, call))];
        return Lam([A, Motive, Size, Functional, fuel], body is null ? rec[fuel] : body(rec, fuel));
    }

    private static T FixType() => Pi([A, Motive, Size, Functional], All(A, x => Motive[x]));
    private static T Fix(Func<T, T>? value = null, Func<T, T>? fuel = null, string go = "WellFounded.Nat.fix.go")
    {
        TLocal x = Local("x", A);
        T amount = (fuel ?? (n => C("WellFounded.Nat.eager")[S(n)]))(Size[x]);
        return Lam([A, Motive, Size, Functional, x], value is not null ? value(x)
            : C(go, U, V)[A, Motive, Size, Functional, amount, x, Cheat(Le(S(Size[x]), amount))]);
    }

    private static T CallType(T from) => All(Pair, y => Arrow(Le(S(Measure()[y]), Measure()[from]), Nat));

    private static T OnPair(Func<T, T, T> into) => Fun(Pair, p => C("Pair.rec", Lv.One)[Fun(Pair, q => Arrow(CallType(q), Nat)), Fun(Nat, into), p]);
    private static T Again(T ih, T from, T to) => ih[to, Cheat(Le(S(Measure()[to]), Measure()[from]))];

    private static T GcdStep(Func<T, T>? zero = null, Func<T, T, T>? next = null) => OnPair((m, k) => C("Nat.rec", Lv.One)[
        Fun(Nat, n => Arrow(CallType(Mk(n, k)), Nat)),
        Fun(CallType(Mk(Z, k)), _ => (zero ?? (n => n))(k)),
        Lam([.. Two(n => Arrow(CallType(Mk(n, k)), Nat), out T n1)], Fun(CallType(Mk(S(n1), k)), ih => Again(ih, Mk(S(n1), k), (next ?? ((p, q) => Mk(Op("mod", q, S(p)), S(p))))(n1, k)))),
        m]);

    private static TLocal[] Two(Func<T, T> second, out T first)
    {
        TLocal n = Local("n", Nat);
        first = n;
        return [n, Local("r", second(n))];
    }

    private static T Fixed(T functional) => C("WellFounded.Nat.fix", Lv.One, Lv.One)[Pair, Fun(Pair, _ => Nat), Measure(), functional];

    private static T BitwiseStep(T f, Func<T, T>? twice = null, T? one = null, T? firstZero = null, T? secondZero = null) => OnPair((n, m) =>
    {
        TLocal ih = Local("ih", CallType(Mk(n, m)));
        T two = S(S(Z)), r = Again(ih, Mk(n, m), Mk(Op("div", n, two), Op("div", m, two)));
        T both = (twice ?? (x => Op("add", x, x)))(r);
        T bits = If(f[Decide(Op("mod", n, two), S(Z)), Decide(Op("mod", m, two), S(Z))], Op("add", both, one ?? S(Z)), both);
        return Lam(ih, WhenEq(n, Z, If(f[No, Yes], firstZero ?? m, Z), IfEq(m, Z, If(f[Yes, No], secondZero ?? n, Z), bits)));
    });

    private static T Bitwise(Func<T, T>? step = null) => Fun(Operation, f => Fun(Nat, (n, m) => C("Nat.bitwise.unary")[f, Mk(n, m)]));

    // ---- everything in order -------------------------------------------------------------

    private static readonly (string Name, Writer Write)[] Library =
    [
        ("Nat", Ind(() => Numbers())),
        ("Bool", Ind(Truth)),
        ("Nat.pred", Def("Nat.pred", Arrow(Nat, Nat), Fun(Nat, x => Rec(Nat, Z, (n, _) => n, x)))),
        ("Nat.add", Def("Nat.add", Binary, Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => S(r), y)))),
        ("Nat.sub", Def("Nat.sub", Binary, Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => Op("pred", r), y)))),
        ("Nat.mul", Def("Nat.mul", Binary, Fun(Nat, (x, y) => Rec(Nat, Z, (_, r) => Op("add", r, x), y)))),
        ("Nat.pow", Def("Nat.pow", Binary, Fun(Nat, (x, y) => Rec(Nat, S(Z), (_, r) => Op("mul", r, x), y)))),
        ("Nat.shiftLeft", Def("Nat.shiftLeft", Binary, ShiftLeft(a => a, a => Op("mul", S(S(Z)), a)))),
        ("Nat.beq", Def("Nat.beq", Test, Compare(Yes, No, No))),
        ("Nat.ble", Def("Nat.ble", Test, Compare(Yes, Yes, No))),
        ("cheat", b => b.Axiom("cheat", Pi(Local("α", Sort(V)), new TVar(0)), "v")),
        ("Not", Def("Not", Arrow(Prop, Prop), Fun(Prop, p => Arrow(p, All(Prop, q => q))))),
        ("Decidable", Ind(() => Decisions())),
        ("LE.le", Def("LE.le", LeType(Prop), LeValue(), "u")),
        ("Eq", Ind(() => QuotientRows.Equality())),
        ("instLENat", Def("instLENat", Arrow(Nat, Arrow(Nat, Prop)), Fun(Nat, (x, y) => IsTrue(Op("ble", x, y))))),
        ("Nat.decLe", Def("Nat.decLe", All(Nat, (x, y) => C("Decidable")[Le(x, y)]), Fun(Nat, (x, y) => C("Decidable.mk")[Le(x, y), Op("ble", x, y)]))),
        ("Nat.decEq", Def("Nat.decEq", All(Nat, (x, y) => C("Decidable")[Same(x, y)]), Fun(Nat, (x, y) => C("Decidable.mk")[Same(x, y), Op("beq", x, y)]))),
        ("Bool.decEq", Def("Bool.decEq", DecEqType(), DecEq(static b => b))),
        ("ite", Def("ite", IteType(false), Conditional(false), "u")),
        ("dite", Def("dite", IteType(true), Conditional(true), "u")),
        ("Decidable.decide", Def("Decidable.decide", DecideType(Bool), DecideValue(static b => b))),
        ("Nat.div.go", Def("Nat.div.go", GoType(), Go(S, _ => Z))),
        ("Nat.div", Def("Nat.div", Binary, Div())),
        ("Nat.modCore.go", Def("Nat.modCore.go", GoType(), Go(r => r, x => x))),
        ("Nat.mod", Def("Nat.mod", Binary, Mod())),
        ("Nat.shiftRight", Def("Nat.shiftRight", Binary, Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => Op("div", r, S(S(Z))), y)))),
        ("Pair", Ind(() => Of("Pair", Type0, new Ctor("Pair.mk", Arrow(Nat, Arrow(Nat, Pair)))))),
        ("WellFounded.Nat.eager", Def("WellFounded.Nat.eager", Arrow(Nat, Nat), Eager(n => n))),
        ("WellFounded.Nat.fix.go", Def("WellFounded.Nat.fix.go", FixGoType(), FixGo(), "u", "v")),
        ("WellFounded.Nat.fix", Def("WellFounded.Nat.fix", FixType(), Fix(), "u", "v")),
        ("Nat.gcd.unary", Def("Nat.gcd.unary", Arrow(Pair, Nat), Fixed(GcdStep()))),
        ("Nat.gcd", Def("Nat.gcd", Binary, Fun(Nat, (m, k) => C("Nat.gcd.unary")[Mk(m, k)]))),
        ("Nat.bitwise.unary", Def("Nat.bitwise.unary", Arrow(Operation, Arrow(Pair, Nat)), Fun(Operation, f => Fixed(BitwiseStep(f))))),
        ("Nat.bitwise", Def("Nat.bitwise", Arrow(Operation, Binary), Bitwise())),
        ("Nat.land", Def("Nat.land", Binary, C("Nat.bitwise")[Table((a, b) => Pick(a, b, No))])),
        ("Nat.lor", Def("Nat.lor", Binary, C("Nat.bitwise")[Table((a, b) => Pick(a, Yes, b))])),
        ("Nat.xor", Def("Nat.xor", Binary, C("Nat.bitwise")[Table((a, b) => Pick(a, Pick(b, No, Yes), b))])),
        ("Char", b => b.Axiom("Char", Type0)),
        ("Char.ofNat", Def("Char.ofNat", Arrow(Nat, C("Char")), Fun(Nat, _ => Cheat(C("Char"), Lv.One)))),
        ("List", Ind(Lists)),
        ("String", b => b.Axiom("String", Type0)),
        ("String.ofList", Def("String.ofList", Arrow(C("List", Lv.Zero)[C("Char")], C("String")), Fun(C("List", Lv.Zero)[C("Char")], _ => Cheat(C("String"), Lv.One)))),
        ("optParam", Def("optParam", Note(true), NoteValue(true), "u")),
        ("autoParam", Def("autoParam", Note(true), NoteValue(true), "u")),
        ("outParam", Def("outParam", Note(false), NoteValue(false), "u")),
        ("semiOutParam", Def("semiOutParam", Note(false), NoteValue(false), "u")),
    ];

    private static T ShiftLeft(Func<T, T> zero, Func<T, T> twice)
        => Fun(Nat, (x, y) => Rec(Arrow(Nat, Nat), Fun(Nat, zero), (_, r) => Fun(Nat, a => r[twice(a)]), y)[x]);

    /// <summary><c>f 0 0</c>, <c>f 0 (succ x)</c>, <c>f (succ x) 0</c>, and <c>f (succ x) (succ y)</c> is <c>f x y</c> or what <paramref name="next"/> makes of it.</summary>
    private static T Compare(T zeroZero, T zeroSucc, T succZero, Func<T, T>? next = null)
        => Fun(Nat, x => Rec(Arrow(Nat, Bool), Fun(Nat, y => Rec(Bool, zeroZero, (_, _) => zeroSucc, y)),
            (_, r) => Fun(Nat, y => Rec(Bool, succZero, (m, _) => (next ?? (t => t))(r[m]), y)), x));

    private static T Pick(T b, T yes, T no) => Choose(Bool, Lv.One, b, yes, no);
    private static T Table(Func<T, T, T> of) => Fun(Bool, of);
    private static T LeType(T end) { TLocal alpha = Local("α", Sort(Lv.S(U))); return Pi([alpha, Local("i", Arrow(alpha, Arrow(alpha, Prop)))], Arrow(alpha, Arrow(alpha, end))); }
    private static T LeValue()
    {
        TLocal alpha = Local("α", Sort(Lv.S(U))), i = Local("i", Arrow(alpha, Arrow(alpha, Prop)));
        return Lam([alpha, i], Fun(alpha, (a, b) => i[a, b]));
    }

    private static T DecEqType() => All(Bool, (a, b) => C("Decidable")[C("Eq", Lv.One)[Bool, a, b]]);
    private static T DecEq(Func<T, T> of) => Fun(Bool, (a, b) => C("Decidable.mk")[C("Eq", Lv.One)[Bool, a, b], of(Pick(a, b, Pick(b, No, Yes)))]);
    private static T DecideType(T to) => Pi(P, Arrow(C("Decidable")[P], to));
    private static T DecideValue(Func<T, T> of) { TLocal d = Local("h", C("Decidable")[P]); return Lam([P, d], C("Decidable.rec", Lv.One)[P, Fun(C("Decidable")[P], _ => Bool), Fun(Bool, of), d]); }
    private static T Div(T? no = null) => Fun(Nat, (x, y) => WhenLe(S(Z), y, h => CallGo("Nat.div.go", y, h, x), no ?? Z));
    private static T Mod(T? zero = null, Func<T, T>? no = null)
        => Fun(Nat, (x, y) => Rec(Nat, zero ?? Z, (n, _) => IfLe(y, S(n), WhenLe(S(Z), y, h => CallGo("Nat.modCore.go", y, h, S(n)), (no ?? S)(n)), S(n)), x));
    private static T Eager(Func<T, T> of) => Fun(Nat, n => If(Op("beq", n, n), of(n), n));
    private static T Note(bool second) { TLocal alpha = Local("α", Sort(U)); return second ? Pi([alpha], Arrow(alpha, Sort(U))) : Pi(alpha, Sort(U)); }
    private static T NoteValue(bool second) { TLocal alpha = Local("α", Sort(U)); return second ? Lam([alpha, Local("d", alpha)], alpha) : Lam(alpha, alpha); }

    /// <summary>The library up to <paramref name="last"/>, with some entries written otherwise or left out.</summary>
    private static Action<Book> UpTo(string last, params (string Name, Writer? Write)[] instead) => b =>
    {
        foreach ((string name, Writer write) in Library)
        {
            int at = Array.FindIndex(instead, i => i.Name == name);
            if (at < 0) write(b); else instead[at].Write?.Invoke(b);
            if (name == last) return;
        }
    };

    private static readonly Dictionary<string, string> Places = new()
    {
        ["Nat"] = "is_nat_lit_ext(expr const & e)", ["Bool"] = "reduce_bin_nat_pred(nat_eq, e)", ["Nat.pred"] = "reduce_bin_nat_op(nat_sub, e", ["Nat.pow"] = "return reduce_pow(e)",
        ["Nat.beq"] = "reduce_bin_nat_pred(nat_eq, e)", ["Nat.ble"] = "reduce_bin_nat_pred(nat_le, e)", ["Nat.bitwise"] = "reduce_bin_nat_op(nat_land, e)",
        ["Nat.xor"] = "reduce_bin_nat_op(nat_lxor, e)", ["Nat.shiftLeft"] = "return reduce_shiftLeft(e)", ["Nat.shiftRight"] = "reduce_bin_nat_op(lean_nat_shiftr, e)",
    };

    private static Place[] LeanPlace(string builtin) => builtin.EndsWith("Param", StringComparison.Ordinal)
        ? [new("kernel/inductive.cpp", "consume_type_annotations(t)")]
        : builtin is "Char.ofNat" or "String.ofList" or "Char" or "String" ? [new("kernel/inductive.cpp", "expr string_lit_to_constructor(expr const & e) {") { In438 = "expr string_lit_bytes(expr const & e) {" }]
        : [new(Checker, Places.GetValueOrDefault(builtin, "reduce_bin_nat_op(nat_" + builtin[(builtin.IndexOf('.') + 1)..] + ", e"))];

    /// <summary>A row: <paramref name="says"/> is the requirement in our source and in our report.</summary>
    private static Row Asks(string id, string builtin, string says, params (string Name, Writer? Write)[] instead)
        => new("built-" + id, $"{builtin}: {says}", LeanPlace(builtin), new Place(Ours, says), UpTo(builtin, instead), UpTo(builtin))
        { Says = says, Trace = builtin, Lenient = Accepts.Always, Differs = Trust };

    private static Row Value(string id, string builtin, string says, T value) => Asks(id, builtin, says, (builtin, Def(builtin, TypeOf(builtin), value)));
    private static T TypeOf(string builtin) => builtin switch { "Nat.pred" => Arrow(Nat, Nat), "Nat.beq" or "Nat.ble" => Test, "Nat.bitwise" => Arrow(Operation, Binary), _ => Binary };

    /// <summary>A row for a helper that is written otherwise.</summary>
    private static Row Helper(string id, string builtin, string says, string helper, T type, T value, params string[] levels)
        => Asks(id, builtin, says, (helper, Def(helper, type, value, levels)));

    private static T Num(System.Numerics.BigInteger n) => T.Nat(n.ToString(System.Globalization.CultureInfo.InvariantCulture));
    private static System.Numerics.BigInteger Two(int k) => System.Numerics.BigInteger.One << k;

    /// <summary>The library up to <c>Nat.ble</c> with <c>Eq</c>, and a proof by computing that <c>ble of 0</c> is <paramref name="answer"/>.</summary>
    private static Action<Book> Computes(T of, T answer) => b =>
    {
        UpTo("Eq")(b);
        b.Thm("x", C("Eq", Lv.One)[Bool, Op("ble", of, Z), answer], C("Eq.refl", Lv.One)[Bool, answer]);
    };

    /// <summary>A number of 2^24 bits or so, squared <paramref name="times"/> times.</summary>
    private static T Squared(int times)
    {
        T n = Op("pow", Num(2), Num(Two(24)));
        for (int i = 0; i < times; i++) { T last = n; TLocal x = Local("x", Nat); n = Lam(x, Op("mul", x, x))[last]; }
        return n;
    }

    /// <summary>The largest numbers Lean's kernel computes, each from both sides.</summary>
    public static IEnumerable<Row> Limits()
    {
        const string large = "Not computed here either, which leaves the file undecided: the number is refused, not the statement.";
        Place[] count = [new(Checker, "because its second argument does not fit in a 32-bit unsigned integer")], size = [new(Checker, "the kernel refused a `Nat` numeral because its ")],
            power = [new(Checker, "the kernel refused to evaluate `Nat.pow` because ")];
        Row Limit(string id, string what, Place[] lean, Action<Book> bad, Action<Book> good) => new("limit-" + id, what, lean, null, bad, good) { Declines = true, Note = large };
        yield return Limit("pow-count", "the exponent has 32 bits, also where the base is 1", count, Computes(Op("pow", Num(1), Num(Two(32))), No), Computes(Op("pow", Num(1), Num(Two(32) - 1)), No));
        yield return Limit("shift-count", "the shift has 32 bits, unless zero is shifted", count, Computes(Op("shiftLeft", Num(1), Num(Two(32))), No), Computes(Op("shiftLeft", Z, Num(Two(32))), Yes));
        yield return Limit("shift-size", "a shifted number has at most 128 MiB", size, Computes(Op("shiftLeft", Num(1), Num(Two(30) - 64)), No), Computes(Op("shiftLeft", Num(1), Num(Two(30) - 65)), No));
        yield return Limit("pow-size", "the words of the base times the exponent make at most 128 MiB", power, Computes(Op("pow", Num(2), Num(Two(24) + 1)), No), Computes(Op("pow", Num(2), Num(Two(24))), No));
        yield return Limit("mul-size", "a product has at most 128 MiB", size, Computes(Squared(7), No), Computes(Squared(4), No));
    }

    // The library of the rows about string literals. It has one byte for a character.
    private static readonly T Character = C("Char"), Byte = C("UInt8"), Bytes = C("ByteArray"), Text = C("String");

    private static T List(T of) => C("List", Lv.Zero)[of];
    private static T Listed(T of, params T[] items) => items.Reverse().Aggregate(C("List.nil", Lv.Zero)[of], (rest, item) => C("List.cons", Lv.Zero)[of, item, rest]);
    private static T BytesOf(T list) => C("ByteArray.mk")[C("Array.mk", Lv.Zero)[Byte, list]];
    private static T TextOf(T list) => C("String.ofByteArray")[BytesOf(list), C("fine")[BytesOf(list)]];

    /// <summary><c>String.ofList ['a']</c>, written with characters.</summary>
    internal static T WrittenText => C("String.ofList")[Listed(Character, C("Char.ofNat")[Num(97)])];

    /// <summary>
    /// A theorem <c>x : left = right</c> by reflexivity below everything a string literal stands on. The
    /// file can give another <c>Char.ofNat</c>, <c>String.ofList</c> or <c>UInt8.ofNat</c>, and can
    /// declare the last of them after <c>String.ofList</c>.
    /// </summary>
    internal static Action<Book> LiteralFile(T type, T left, T right, T? ofNat = null, T? ofList = null, T? byteOfNat = null, bool bytesLast = false) => b =>
    {
        TextLibrary(b, ofNat, ofList, byteOfNat, bytesLast);
        // The proof names all three: Lean's replay declares only what a declaration names, and a literal needs them.
        T named = Lam([Local("s", Text), Local("n", Byte)], C("Eq.refl", Lv.One)[type, left])[WrittenText, C("UInt8.ofNat")[Num(97)]];
        b.Thm("x", C("Eq", Lv.One)[type, left, right], named);
    };

    private static void TextLibrary(Book b, T? ofNat = null, T? ofList = null, T? byteOfNat = null, bool bytesLast = false)
    {
        TLocal alpha = Local("α", Sort(Lv.S(U))), data = Local("b", Bytes);
        TLocal head = Local("c", Character), tail = Local("cs", List(Character)), rest = Local("r", List(Byte)), all = Local("l", List(Character));
        T value = C("Char.rec", Lv.One)[Fun(Character, _ => Byte), Fun(Nat, n => C("UInt8.mk")[n]), head];
        T encoded = C("List.rec", Lv.One, Lv.Zero)[Character, Fun(List(Character), _ => List(Byte)), Listed(Byte), Lam([head, tail, rest], C("List.cons", Lv.Zero)[Byte, value, rest]), all];
        void DefineByte() => b.Def("UInt8.ofNat", Arrow(Nat, Byte), byteOfNat ?? Fun(Nat, n => C("UInt8.mk")[n]));

        UpTo("Eq")(b);
        b.Inductive(Lists());
        b.Inductive(new() { LevelParams = ["u"], Params = 1, NumParams = "1", Types = [new Member("Array", Pi(alpha, Sort(Lv.S(U))), new Ctor("Array.mk", Pi(alpha, Arrow(C("List", U)[alpha], C("Array", U)[alpha]))))] });
        b.Inductive(Of("UInt8", Type0, new Ctor("UInt8.mk", Arrow(Nat, Byte))));
        if (!bytesLast) DefineByte();
        b.Inductive(Of("ByteArray", Type0, new Ctor("ByteArray.mk", Arrow(C("Array", Lv.Zero)[Byte], Bytes))));
        b.Inductive(Of("Char", Type0, new Ctor("Char.mk", Arrow(Nat, Character)))).Def("Char.ofNat", Arrow(Nat, Character), ofNat ?? Fun(Nat, n => C("Char.mk")[n]));
        b.Axiom("Fine", Arrow(Bytes, Prop)).Axiom("fine", Pi(data, C("Fine")[data]));
        b.Inductive(Of("String", Type0, new Ctor("String.ofByteArray", Pi(data, Arrow(C("Fine")[data], Text)))));
        b.Def("String.ofList", Arrow(List(Character), Text), ofList ?? Lam([all], TextOf(encoded)));
        if (bytesLast) DefineByte();
    }

    /// <summary>
    /// A family <c>W : ByteArray → Type</c> whose constructor <c>w</c> has the index <paramref name="declared"/>
    /// and whose recursor is stated with <paramref name="stated"/> in its place.
    /// </summary>
    private static Action<Book> Indexed(T declared, T stated) => b =>
    {
        TextLibrary(b);
        b.Inductive(new() { Types = [new Member("W", Arrow(Bytes, Type0), new Ctor("w", C("W")[declared]))], Edit = r => r[0].Type = r[0].Type.Map(0, (t, _) => T.Same(t, declared) ? stated : null) });
    };

    /// <summary>
    /// A family called <c>UInt8</c> with a constructor whose type is right only if two byte arrays without
    /// a byte are equal. Each is the literal or written out, and <c>List.nil UInt8</c> in it is nested.
    /// </summary>
    private static Action<Book> BytesInFamily(bool firstLiteral, bool secondLiteral) => b =>
    {
        T own = C("List.nil", Lv.Zero)[Byte], written = C("ByteArray.mk")[C("Array.mk", Lv.Zero)[Byte, own]], literal = T.Hex("");
        TLocal alpha = Local("α", Sort(Lv.S(U))), data = Local("b", Bytes), of = Local("p", C("P")[data]);
        b.Axiom("N", Type0);
        b.Inductive(new() { LevelParams = ["u"], Params = 1, NumParams = "1", Types = [new Member("List.nil", Pi(alpha, Sort(Lv.S(U))), new Ctor("List.nil.mk", Pi(alpha, C("List.nil", U)[alpha])))] });
        b.Inductive(new() { LevelParams = ["u"], Types = [new Member("Array", Sort(Lv.S(Lv.S(U))), new Ctor("Array.mk", Pi(alpha, Arrow(Sort(Lv.S(U)), C("Array", U)))))] });
        b.Inductive(Of("ByteArray", Sort(Lv.Two), new Ctor("ByteArray.mk", Arrow(C("Array", Lv.Zero), Bytes))));
        b.Axiom("P", Arrow(Bytes, Type0)).Axiom("p", Pi(data, C("P")[data]));
        b.Def("Q", Pi([data, of], Type0), Lam([data, of], C("N")));
        b.Inductive(new()
        {
            Types = [new Member("UInt8", Type0, new Ctor("UInt8.a", Arrow(C("Q")[firstLiteral ? literal : written, C("p")[secondLiteral ? literal : written]], Byte)))],
            Nested = [new Member("List.nil", Type0, new Ctor("List.nil.mk", own)) { Applied = _ => own, CtorApplied = (c, _) => C(c, Lv.Zero)[Byte] }],
        });
    };

    /// <summary>
    /// What a string literal is when it is computed with: from 4.38 its bytes, before that
    /// <c>String.ofList</c> of its characters.
    /// </summary>
    public static IEnumerable<Row> Texts()
    {
        const string only438 = "Up to 4.37 the literal is String.ofList of its characters, whatever these are.";
        Row About(string id, string what, Action<Book> bad, Action<Book> good)
            => new("text-" + id, what, [new("kernel/type_checker.cpp", "if (sname == *g_string && idx == 0) return some_expr(string_lit_bytes(c));") { From438 = true }], new Place("Diesis.Core/TypeChecker.Str.cs", "private bool ExpandsToItsBytes("), bad, good);
        T a = WrittenText, literal = T.Str("a"), first = Proj("String", "0", literal);
        yield return About("char", "a literal is the string of its characters only where Char.ofNat gives them", LiteralFile(Text, a, literal, ofNat: Fun(Nat, _ => C("Char.mk")[Num(98)])), LiteralFile(Text, a, literal)) with { Lenient = Accepts.Until437, Note = only438 };
        yield return About("list", "a literal is String.ofList of its characters only where that has its bytes", LiteralFile(Text, a, literal, ofList: Fun(List(Character), _ => TextOf(Listed(Byte)))), LiteralFile(Text, a, literal)) with { Lenient = Accepts.Until437, Note = only438 };
        yield return About("bytes", "the first field of a literal is its bytes", LiteralFile(Bytes, first, BytesOf(Listed(Byte, C("UInt8.ofNat")[Num(98)]))), LiteralFile(Bytes, first, BytesOf(Listed(Byte, C("UInt8.ofNat")[Num(97)]))));
        yield return About("bytes-list", "the first field of a literal is not what a forged String.ofList gives", LiteralFile(Bytes, first, BytesOf(Listed(Byte)), ofList: Fun(List(Character), _ => TextOf(Listed(Byte)))), LiteralFile(Bytes, first, BytesOf(Listed(Byte, C("UInt8.ofNat")[Num(97)])))) with { Lenient = Accepts.Until437, Note = only438 };
        // One digit pair for each byte; a let that computes the same is another term.
        T digits = T.Hex("61"), spelled = T.Let("b", Bytes, BytesOf(Listed(Byte, C("UInt8.ofNat")[Num(97)])), T.Var(0));
        yield return new("literal-bytes-stated", "a byte array literal is another term than the bytes it stands for, where terms are compared as written",
            [new("kernel/expr.cpp", "case literal_kind::ByteArray: return a.get_byte_array() == b.get_byte_array();") { From438 = true }],
            new("Diesis.Core/ExprArena.cs", "public ExprId ByteArrayLit("), Indexed(digits, spelled), Indexed(digits, digits)) { Versions = ["4.38.0-rc1"], Says = "RecursorMismatch" };
        yield return new("literal-bytes-declared", "bytes written out are another term than the literal, where terms are compared as written",
            [new("kernel/expr.cpp", "case literal_kind::ByteArray: return a.get_byte_array() == b.get_byte_array();") { From438 = true }],
            new("Diesis.Core/ExprArena.cs", "public ExprId ByteArrayLit("), Indexed(spelled, digits), Indexed(spelled, spelled)) { Versions = ["4.38.0-rc1"], Says = "RecursorMismatch" };
        Row Nested(string id, bool first) => new("literal-bytes-" + id, "a byte array literal in a family does not stand for a term with a nested occurrence of the family",
            [new(Checker, "throw app_type_mismatch_exception(env(), m_lctx, e, f_type, a_type);", 2)], new("Diesis.Core/TypeChecker.Inductive.cs", "a byte array literal stands for a term with a nested occurrence of the family"),
            BytesInFamily(first, !first), BytesInFamily(false, false)) { Versions = ["4.38.0-rc1"], Says = "NotStrictlyPositive" };
        yield return Nested("nested-first", true);
        yield return Nested("nested-second", false);
        yield return About("length", "literals of another length are other strings", LiteralFile(Text, literal, T.Str("ab")), LiteralFile(Text, literal, T.Str("a")));
    }

    public static IEnumerable<Row> All()
    {
        foreach (Row row in Shapes().Concat(Simple()).Concat(Conditions()).Concat(WellFounded()).Concat(Others()).Concat(Unbreakable())) yield return row;
    }

    private static IEnumerable<Row> Shapes()
    {
        Writer Other(Func<Family> f) => Ind(f);
        yield return Asks("nat-mutual", "Nat", "being declared alone, not in a mutual block", ("Nat", Other(() => new Family { Types = [Numbers().Types[0], new Member("Other", Type0, new Ctor("Other.mk", C("Other")))] })));
        yield return Asks("nat-type", "Nat", "having type Type", ("Nat", Other(() => new Family { Types = [new Member("Nat", Sort(Lv.Two), new Ctor("Nat.zero", Nat), new Ctor("Nat.succ", Arrow(Nat, Nat)))] })));
        yield return Asks("nat-level", "Nat", "having no universe parameters, parameters or indices", ("Nat", Other(() =>
            new Family { LevelParams = ["u"], Types = [new Member("Nat", Type0, new Ctor("Nat.zero", C("Nat", U)), new Ctor("Nat.succ", Arrow(C("Nat", U), C("Nat", U))))] })));
        yield return Asks("nat-param", "Nat", "having no universe parameters, parameters or indices", ("Nat", Other(() =>
        {
            TLocal a = Local("a", Prop);
            T n = Nat[a];
            return new Family { Params = 1, NumParams = "1", Types = [new Member("Nat", Pi(a, Type0), new Ctor("Nat.zero", Pi(a, n)), new Ctor("Nat.succ", Pi(a, Arrow(n, n))))] };
        })));
        yield return Asks("nat-index", "Nat", "having no universe parameters, parameters or indices", ("Nat", Other(() =>
        {
            TLocal a = Local("a", Prop);
            return new Family { Types = [new Member("Nat", Arrow(Prop, Type0), new Ctor("Nat.zero", Pi(a, Nat[a])), new Ctor("Nat.succ", Pi(a, Arrow(Nat[a], Nat[a]))))] };
        })));
        yield return Asks("nat-three", "Nat", "having two constructors", ("Nat", Other(() => Numbers(new Ctor("Nat.more", Nat)))));
        yield return Asks("nat-one", "Nat", "having two constructors", ("Nat", Other(() => Of("Nat", Type0, new Ctor("Nat.zero", Nat)))));
        yield return Asks("nat-zero-type", "Nat", "Nat.zero : Nat", ("Nat", Other(() => Of("Nat", Type0, new Ctor("Nat.zero", Arrow(Nat, Nat)), new Ctor("Nat.succ", Arrow(Nat, Nat))))));
        yield return Asks("nat-succ-type", "Nat", "Nat.succ : Nat → Nat", ("Nat", Other(() => Of("Nat", Type0, new Ctor("Nat.zero", Nat), new Ctor("Nat.succ", Binary)))));
        yield return Asks("nat-order", "Nat", "Nat.zero : Nat", ("Nat", Other(() => Of("Nat", Type0, new Ctor("Nat.succ", Arrow(Nat, Nat)), new Ctor("Nat.zero", Nat)))));
        yield return Asks("nat-other-name", "Nat", "Nat.succ : Nat → Nat", ("Nat", Other(() => Of("Nat", Type0, new Ctor("Nat.zero", Nat), new Ctor("Nat.next", Arrow(Nat, Nat))))));
        yield return Asks("nat-constructor-elsewhere", "Nat", "naming the type itself", ("Nat", Other(() => Of("Other", Type0, new Ctor("Nat.zero", C("Other")))))) with { Trace = "Other" };
        yield return Asks("nat-definition", "Nat", "the name belongs to an inductive type or its constructors", ("Nat", Def("Nat", Sort(Lv.Two), Type0)));
        yield return Asks("bool-false-type", "Bool", "Bool.false : Bool", ("Bool", Other(() => Of("Bool", Type0, new Ctor("Bool.true", Bool), new Ctor("Bool.false", Bool)))));
        yield return Asks("bool-true-type", "Bool", "Bool.true : Bool", ("Bool", Other(() => Of("Bool", Type0, new Ctor("Bool.false", Bool), new Ctor("Bool.true", Arrow(Bool, Bool))))));
        yield return Asks("two-built-ins", "Bool", "one inductive declaration uses the names of two built-ins", ("Nat", null),
            ("Bool", Other(() => new Family { Types = [Numbers().Types[0], Truth().Types[0]] }))) with { Trace = "Nat" };
        yield return Asks("operation-inductive", "Nat.pred", "it is part of an inductive declaration, and the built-in is a definition", ("Nat.pred", Other(() => Of("Nat.pred", Type0, new Ctor("Nat.pred.mk", C("Nat.pred"))))));
        yield return Asks("operation-axiom", "Nat.pred", ", and the built-in is a definition", ("Nat.pred", b => b.Axiom("Nat.pred", Arrow(Nat, Nat)))) with { Says = "it is a Axiom, and the built-in is a definition" };
        yield return Asks("operation-opaque", "Nat.pred", ", and the built-in is a definition", ("Nat.pred", b => b.Opaque("Nat.pred", Arrow(Nat, Nat), Fun(Nat, x => Rec(Nat, Z, (n, _) => n, x))))) with { Says = "it is a Opaque, and the built-in is a definition" };
        yield return Asks("operation-theorem", "Nat.pred", ", and the built-in is a definition", ("Nat.pred", b => b.Thm("Nat.pred", All(Prop, p => Arrow(p, p)), Fun(Prop, p => Fun(p, h => h))))) with { Says = "it is a Theorem, and the built-in is a definition" };
        yield return Asks("operation-level", "Nat.pred", "having no universe parameters", ("Nat.pred", Def("Nat.pred", Arrow(Nat, Nat), Fun(Nat, x => Rec(Nat, Z, (n, _) => n, x)), "u")));
    }

    private static IEnumerable<Row> Simple()
    {
        yield return Asks("pred-type", "Nat.pred", "Nat.pred : Nat → Nat", ("Nat.pred", Def("Nat.pred", Nat, Z)));
        yield return Value("pred-zero", "Nat.pred", "pred 0 ≡ 0", Fun(Nat, x => Rec(Nat, S(Z), (n, _) => n, x)));
        yield return Value("pred-succ", "Nat.pred", "pred (succ x) ≡ x", Fun(Nat, x => Rec(Nat, Z, (n, _) => S(n), x)));
        yield return Asks("add-type", "Nat.add", "having type Nat → Nat → Nat", ("Nat.add", Def("Nat.add", Nat, Z)));
        yield return Value("add-zero", "Nat.add", "add x 0 ≡ x", Fun(Nat, (x, y) => Rec(Nat, Z, (_, r) => S(r), y)));
        yield return Value("add-succ", "Nat.add", "add x (succ y) ≡ succ (add x y)", Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => S(S(r)), y)));
        yield return Value("add-on-the-first", "Nat.add", "add x 0 ≡ x", Fun(Nat, (x, y) => Rec(Nat, y, (_, r) => S(r), x)));
        yield return Value("sub-zero", "Nat.sub", "sub x 0 ≡ x", Fun(Nat, (x, y) => Rec(Nat, Z, (_, r) => Op("pred", r), y)));
        yield return Value("sub-succ", "Nat.sub", "sub x (succ y) ≡ pred (sub x y)", Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => r, y)));
        yield return Value("mul-zero", "Nat.mul", "mul x 0 ≡ 0", Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => Op("add", r, x), y)));
        yield return Value("mul-succ", "Nat.mul", "mul x (succ y) ≡ add (mul x y) x", Fun(Nat, (x, y) => Rec(Nat, Z, (_, r) => Op("add", r, S(x)), y)));
        yield return Value("pow-zero", "Nat.pow", "pow x 0 ≡ 1", Fun(Nat, (x, y) => Rec(Nat, Z, (_, r) => Op("mul", r, x), y)));
        yield return Value("pow-succ", "Nat.pow", "pow x (succ y) ≡ mul (pow x y) x", Fun(Nat, (x, y) => Rec(Nat, S(Z), (_, r) => Op("add", r, x), y)));
        yield return Value("shiftLeft-zero", "Nat.shiftLeft", "shiftLeft x 0 ≡ x", ShiftLeft(S, a => Op("mul", S(S(Z)), a)));
        yield return Value("shiftLeft-succ", "Nat.shiftLeft", "shiftLeft x (succ y) ≡ shiftLeft (mul 2 x) y", ShiftLeft(a => a, a => Op("mul", S(S(S(Z))), a)));
        yield return Value("shiftRight-zero", "Nat.shiftRight", "shiftRight x 0 ≡ x", Fun(Nat, (x, y) => Rec(Nat, Z, (_, r) => Op("div", r, S(S(Z))), y)));
        yield return Value("shiftRight-succ", "Nat.shiftRight", "shiftRight x (succ y) ≡ div (shiftRight x y) 2", Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => Op("div", r, S(Z)), y)));
        yield return Asks("beq-type", "Nat.beq", "having type Nat → Nat → Bool", ("Nat.beq", Def("Nat.beq", Bool, Yes)));
        yield return Value("beq-zero", "Nat.beq", "f 0 0 ≡ true", Compare(No, No, No));
        yield return Value("beq-zero-succ", "Nat.beq", "f 0 (succ x)", Compare(Yes, Yes, No));
        yield return Value("ble-zero-succ", "Nat.ble", "f 0 (succ x)", Compare(Yes, No, No));
        yield return Value("beq-succ-zero", "Nat.beq", "f (succ x) 0 ≡ false", Compare(Yes, No, Yes));
        yield return Value("beq-succ", "Nat.beq", "f (succ x) (succ y) ≡ f x y", Compare(Yes, No, No, t => Pick(t, No, Yes)));

        // What an operation is stated with has to be there first, and be the built-in.
        T pred(T r) => Rec(Nat, Z, (n, _) => n, r);
        foreach ((string id, string builtin, string missing, T value) in new (string, string, string, T)[]
        {
            ("sub-pred", "Nat.sub", "Nat.pred", Fun(Nat, (x, y) => Rec(Nat, x, (_, r) => pred(r), y))),
            ("mul-add", "Nat.mul", "Nat.add", Fun(Nat, (x, y) => Rec(Nat, Z, (_, r) => Rec(Nat, r, (_, q) => S(q), x), y))),
            ("pow-mul", "Nat.pow", "Nat.mul", Fun(Nat, (x, y) => Rec(Nat, S(Z), (_, r) => Rec(Nat, Z, (_, q) => Op("add", q, r), x), y))),
            ("shiftLeft-mul", "Nat.shiftLeft", "Nat.mul", ShiftLeft(a => a, a => Op("add", a, a))),
            ("shiftRight-div", "Nat.shiftRight", "Nat.div", Fun(Nat, (x, y) => x)),
            ("beq-bool", "Nat.beq", "Bool", Z),
        })
            yield return new("built-" + id, $"{builtin}: {missing} is admitted as the built-in before it", LeanPlace(builtin), new Place(Ours, "which has not been admitted as the built-in"),
                UpTo(builtin, builtin == "Nat.beq"
                    ? [("Bool", null), (builtin, Def(builtin, Binary, Fun(Nat, (x, y) => x)))]
                    : missing == "Nat.mul" ? [(missing, null), ("Nat.pow", id == "pow-mul" ? Def("Nat.pow", Binary, value) : null), (builtin, Def(builtin, Binary, value))]
                    : [(missing, null), (builtin, Def(builtin, Binary, value))]), UpTo(builtin))
                { Says = $"it is stated in terms of {missing}, which has not been admitted as the built-in", Trace = builtin, Lenient = Accepts.Always, Differs = Trust };
    }

    private static IEnumerable<Row> Conditions()
    {
        yield return Asks("div-type", "Nat.div", "Nat.div : Nat → Nat → Nat", ("Nat.div", Def("Nat.div", Nat, Z)));
        yield return Asks("mod-type", "Nat.mod", "Nat.mod : Nat → Nat → Nat", ("Nat.mod", Def("Nat.mod", Nat, Z)));
        yield return Value("mod-zero", "Nat.mod", "mod 0 x ≡ 0", Mod(zero: S(Z)));
        yield return Asks("div-le", "Nat.div", "≤ on Nat : Nat → Nat → Prop", ("LE.le", Def("LE.le", Le3(), Le3Value(), "u")), ("Nat.div.go", null), ("Nat.decLe", null), ("Nat.div", Def("Nat.div", Binary, Fun(Nat, (x, _) => x))));
        yield return Asks("div-helper-type", "Nat.div", "the helper : ∀ y, 1 ≤ y → ∀ fuel x, x < fuel → Nat", ("Nat.div.go", Def("Nat.div.go", Nat, Z)), ("Nat.div", Def("Nat.div", Binary, Fun(Nat, (x, _) => x))));
        yield return Asks("div-fuel-bound", "Nat.div", "the fuel bound not depending on 1 ≤ y",
            ("Nat.div.go", Def("Nat.div.go", GoType(Bound), Go(S, _ => Z))));
        yield return Helper("div-decision", "Nat.div", "the decision unfolding", "Nat.decLe", All(Nat, (x, y) => C("Decidable")[Le(x, y)]), Z)
            with { Breaks = UpTo("Nat.div", ("Nat.decLe", b => b.Axiom("Nat.decLe", All(Nat, (x, y) => C("Decidable")[Le(x, y)])))) };
        yield return Helper("div-true", "Nat.div", "dite on the decision of a true relation ≡ its first branch", "dite", IteType(true), Conditional(true, "yes"), "u");
        yield return Helper("div-false", "Nat.div", "dite on the decision of a false relation ≡ its second branch", "dite", IteType(true), Conditional(true, "no"), "u");
        yield return Helper("mod-true", "Nat.mod", "ite on the decision of a true relation ≡ its first branch", "ite", IteType(false), Conditional(false, "yes"), "u");
        yield return Helper("mod-false", "Nat.mod", "ite on the decision of a false relation ≡ its second branch", "ite", IteType(false), Conditional(false, "no"), "u");
        T first = Fun(Nat, (x, _) => x), zeroHelper = ZeroHelper();
        yield return Asks("div-dite-type", "Nat.div", "dite on the decision : Nat", ("dite", Def("dite", IteType(true, Prop), IteTo(true, All(Prop, q => q)), "u")),
            ("Nat.div.go", Def("Nat.div.go", GoType(), zeroHelper)), ("Nat.div", Def("Nat.div", Binary, first)));
        yield return Asks("mod-ite-type", "Nat.mod", "ite on the decision : α", ("ite", Def("ite", IteType(false, Prop), IteTo(false, All(Prop, q => q)), "u")),
            ("Nat.modCore.go", Def("Nat.modCore.go", GoType(), zeroHelper)), ("Nat.mod", Def("Nat.mod", Binary, Fun(Nat, (x, y) => Rec(Nat, Z, (n, _) => S(n), x)))));
        yield return Asks("bitwise-decide-type", "Nat.bitwise", "decide on the decision : Bool", ("Decidable.decide", Def("Decidable.decide", DecideType(Prop), Fun(Prop, p => Fun(C("Decidable")[p], _ => p)))),
            ("Nat.bitwise.unary", null), ("Nat.bitwise", Def("Nat.bitwise", Arrow(Operation, Binary), Fun(Operation, _ => first))));
        yield return Asks("gcd-if-type", "Nat.gcd", "if b = true then · else · : Nat → Nat → Nat", ("Bool.decEq", b => b.Axiom("Bool.decEq", DecEqType())),
            ("ite", LateIte()),
            ("Decidable", Ind(() => Decisions(two: true))), ("Decidable.decide", null), ("dite", Def("dite", IteType(true), Conditional(true, two: true), "u")), ("WellFounded.Nat.eager", null), ("WellFounded.Nat.fix.go", null), ("WellFounded.Nat.fix", null), ("Nat.gcd.unary", null), ("Nat.gcd", Def("Nat.gcd", Binary, first)));
        yield return Asks("gcd-equation-type", "Nat.gcd", "(fun b => b = true) : Bool → Prop", ("Eq", b => b.Axiom("Eq", Pi(Alpha, Arrow(Alpha, Arrow(Alpha, Type0))), "u")),
            ("instLENat", Def("instLENat", Arrow(Nat, Arrow(Nat, Prop)), Fun(Nat, (_, _) => All(Prop, q => q)))), ("Nat.decEq", null),
            ("Bool.decEq", b => b.Axiom("Bool.decEq", All(Bool, (_, _) => C("Decidable")[All(Prop, q => q)]))), ("WellFounded.Nat.eager", null),
            ("WellFounded.Nat.fix.go", null), ("WellFounded.Nat.fix", null), ("Nat.gcd.unary", null), ("Nat.gcd", Def("Nat.gcd", Binary, first)));
        yield return Value("div-top", "Nat.div", "div x y ≡ if h : 1 ≤ y then go y h (succ x) x _ else 0", Div(no: S(Z)));
        yield return Value("mod-top", "Nat.mod", "mod (succ x) y ≡ if y ≤ succ x then (if h : 1 ≤ y then go y h (succ (succ x)) (succ x) _ else succ x) else succ x", Mod(no: n => n));
        yield return Helper("div-step", "Nat.div", "go y hy (succ fuel) x h ≡ if y ≤ x then succ (go y hy fuel (x - y) _) else 0", "Nat.div.go", GoType(), Go(r => r, _ => Z));
        yield return Helper("div-step-rest", "Nat.div", "go y hy (succ fuel) x h ≡ if y ≤ x then succ (go y hy fuel (x - y) _) else 0", "Nat.div.go", GoType(), Go(S, _ => Z, rest: (x, _) => Op("pred", x)));
        yield return Helper("div-step-end", "Nat.div", "go y hy (succ fuel) x h ≡ if y ≤ x then succ (go y hy fuel (x - y) _) else 0", "Nat.div.go", GoType(), Go(S, x => x));
        yield return Helper("mod-step", "Nat.mod", "go y hy (succ fuel) x h ≡ if y ≤ x then go y hy fuel (x - y) _ else x", "Nat.modCore.go", GoType(), Go(S, x => x));
        yield return Helper("mod-step-end", "Nat.mod", "go y hy (succ fuel) x h ≡ if y ≤ x then go y hy fuel (x - y) _ else x", "Nat.modCore.go", GoType(), Go(r => r, _ => Z));
        yield return Helper("bitwise-decide-true", "Nat.bitwise", "decide on the decision of a true relation ≡ true", "Decidable.decide", DecideType(Bool), DecideValue(_ => No));
        yield return Helper("bitwise-decide-false", "Nat.bitwise", "decide on the decision of a false relation ≡ false", "Decidable.decide", DecideType(Bool), DecideValue(_ => Yes));
        yield return Helper("gcd-if-true", "Nat.gcd", "if true = true then a else b ≡ a", "Bool.decEq", DecEqType(), DecEq(_ => No));
        yield return Helper("gcd-if-false", "Nat.gcd", "if false = true then a else b ≡ b", "Bool.decEq", DecEqType(), DecEq(_ => Yes));
    }

    private static T Le3() { TLocal alpha = Local("α", Sort(Lv.S(U))); return Pi([alpha, Local("i", Arrow(alpha, Arrow(alpha, Prop)))], Arrow(alpha, Arrow(alpha, Type0))); }
    private static T Le3Value() { TLocal alpha = Local("α", Sort(Lv.S(U))); return Lam([alpha, Local("i", Arrow(alpha, Arrow(alpha, Prop)))], Fun(alpha, (_, _) => Prop)); }

    /// <summary>The bound written so that it mentions <c>1 ≤ y</c> without depending on it.</summary>
    private static T Bound(T h, T bound) => Lam(Local("h", ((TLocal)h).Type), bound)[h];

    private static IEnumerable<Row> WellFounded()
    {
        const string fix = "WellFounded.Nat.fix", go = "WellFounded.Nat.fix.go";
        T Gcd(Func<T, T, T> of) => Fun(Nat, of);
        Row Unary(string id, string says, T unary) => Helper(id, "Nat.gcd", says, "Nat.gcd.unary", Arrow(Pair, Nat), unary);
        yield return Asks("gcd-type", "Nat.gcd", "Nat.gcd : Nat → Nat → Nat", ("Nat.gcd", Def("Nat.gcd", Nat, Z)));
        yield return Value("gcd-unfold", "Nat.gcd", "unfolding to a fixed point", Gcd((m, _) => m));
        yield return Value("gcd-not-fix", "Nat.gcd", "being WellFounded.Nat.fix applied to five arguments", Gcd((m, k) => Op("add", m, k)));
        yield return Unary("gcd-measure", "the measure being the first argument", Z) with
        {
            Breaks = UpTo("Nat.gcd", ("Nat.gcd", Def("Nat.gcd", Binary, Gcd((m, k) => C("Nat.gcd.unary")[Mk(k, m)])))),
        };
        yield return Helper("fix-unfold", "Nat.gcd", "WellFounded.Nat.fix unfolding", fix, FixType(), Z) with { Breaks = UpTo("Nat.gcd", (fix, b => b.Axiom(fix, FixType(), "u", "v"))) };
        yield return Helper("fix-helper", "Nat.gcd", "the fixed point being its helper applied to seven arguments", fix, FixType(), Fix(value: x => Cheat(Motive[x], V)), "u", "v");
        yield return Helper("fix-arguments", "Nat.gcd", "the helper receiving the fixed point's own arguments", fix, FixType(),
            Fix(value: x => C(go, U, V)[A, Motive, Size, Fun(A, y => Lam(Local("r", All(A, z => Arrow(Less(z, y), Motive[z]))), Cheat(Motive[y], V))), C("WellFounded.Nat.eager")[S(Size[x])], x, Cheat(Le(S(Size[x]), C("WellFounded.Nat.eager")[S(Size[x])]))]), "u", "v");
        yield return Helper("fix-fuel", "Nat.gcd", "the fuel being an application", fix, FixType(), Fix(fuel: _ => Z), "u", "v");
        yield return Helper("fix-fuel-short", "Nat.gcd", "the fuel being one more than the measure", fix, FixType(), Fix(fuel: n => C("WellFounded.Nat.eager")[n]), "u", "v");
        yield return Helper("fix-eager", "Nat.gcd", "eager x ≡ if Nat.beq x x = true then x else x", "WellFounded.Nat.eager", Arrow(Nat, Nat), Eager(_ => Z));
        yield return Helper("fix-go-unfold", "Nat.gcd", "the helper unfolding", go, FixGoType(), Z) with { Breaks = UpTo("Nat.gcd", (go, b => b.Axiom(go, FixGoType(), "u", "v"))) };
        yield return Helper("fix-go-five", "Nat.gcd", "the helper taking five arguments", go, FixGoType(), EtaGo(), "u", "v");
        yield return Helper("fix-go-fuel", "Nat.gcd", "the helper recursing on its fuel", go, FixGoType(), FixGo(body: (rec, fuel) => Fun(FixInto(fuel), r => r)[rec[fuel]]), "u", "v");
        yield return Helper("fix-go-other-fuel", "Nat.gcd", "the recursion not mentioning the fuel otherwise", go, FixGoType(), FixGo(start: fuel => fuel), "u", "v");
        yield return Helper("fix-go-step", "Nat.gcd", "one step of the helper calling the functional", go, FixGoType(), FixGo(step: (_, x, _) => Cheat(Motive[x], V)), "u", "v");
        yield return Helper("fix-go-call", "Nat.gcd", "the recursive call being the helper at the fuel left", go, FixGoType(),
            FixGo(step: (k, x, _) => Functional[x, Fun(A, y => Lam(Local("h", Less(y, x)), Cheat(Motive[y], V)))]), "u", "v");
        yield return Asks("fix-measure", "Nat.gcd", "the measure being a Nat", (go, null), ("Nat.gcd.unary", null),
            (fix, b => b.Axiom(fix, Pi([A, Motive], Arrow(Arrow(A, Bool), Arrow(Nat, All(A, x => Motive[x])))), "u", "v")),
            ("Nat.gcd", b => b.Def("Nat.gcd.unary", Arrow(Pair, Nat), C(fix, Lv.One, Lv.One)[Pair, Fun(Pair, _ => Nat), Fun(Pair, _ => Yes), Z])
                .Def("Nat.gcd", Binary, Gcd((m, k) => C("Nat.gcd.unary")[Mk(m, k)]))));
        TLocal size = Local("fuel", Nat), at = Local("x", A);
        yield return Asks("fix-proof", "Nat.gcd", "the helper's last argument being a proof",
            (go, Def(go, Pi([A, Motive, Size, Functional, size, at], Arrow(Nat, Motive[at])), Lam([A, Motive, Size, Functional, size, at, Local("n", Nat)], Cheat(Motive[at], V)), "u", "v")),
            (fix, Def(fix, FixType(), Fix(value: x => C(go, U, V)[A, Motive, Size, Functional, C("WellFounded.Nat.eager")[S(Size[x])], x, Z]), "u", "v")));
        yield return Asks("gcd-functional", "Nat.gcd", "the functional not depending on the arguments",
            ("Nat.gcd.unary", Def("Nat.gcd.unary", Binary, Gcd((m, k) => Fixed(Fun(Nat, _ => GcdStep())[m])[Mk(m, k)]))),
            ("Nat.gcd", Def("Nat.gcd", Binary, Gcd((m, k) => C("Nat.gcd.unary")[m, k]))));
        yield return Unary("gcd-zero", "gcd 0 n ≡ n", Fixed(GcdStep(zero: S)));
        yield return Unary("gcd-succ", "gcd (succ m) n ≡ gcd (n % succ m) (succ m)", Fixed(GcdStep(next: (m, k) => Mk(Op("mod", k, S(m)), k))));
        yield return Unary("gcd-succ-other", "gcd (succ m) n ≡ gcd (n % succ m) (succ m)", Fixed(GcdStep(next: (m, k) => Mk(Op("sub", k, S(m)), S(m)))));

        const string equation = "bitwise f n m ≡ if n = 0 then … else if m = 0 then … else (one bit) + 2 * bitwise f (n / 2) (m / 2)";
        Row Bits(string id, Func<T, T> step) => Helper(id, "Nat.bitwise", equation, "Nat.bitwise.unary", Arrow(Operation, Arrow(Pair, Nat)), Fun(Operation, f => Fixed(step(f))));
        yield return Asks("bitwise-type", "Nat.bitwise", "Nat.bitwise : (Bool → Bool → Bool) → Nat → Nat → Nat", ("Nat.bitwise", Def("Nat.bitwise", Nat, Z)));
        yield return Bits("bitwise-twice", f => BitwiseStep(f, twice: r => r));
        yield return Bits("bitwise-bit", f => BitwiseStep(f, one: S(S(Z))));
        yield return Bits("bitwise-first-zero", f => BitwiseStep(f, firstZero: Z));
        yield return Bits("bitwise-second-zero", f => BitwiseStep(f, secondZero: Z));

        foreach ((string name, T table, string says, string id) in new (string, T, string, string)[]
        {
            ("Nat.land", Table((a, b) => Pick(a, b, b)), "the operation's false x ≡ false", "land-false"),
            ("Nat.land", Table((_, _) => No), "the operation's true x ≡ x", "land-true"),
            ("Nat.lor", Table((_, _) => Yes), "the operation's false x ≡ x", "lor-false"),
            ("Nat.lor", Table((_, b) => b), "the operation's true x ≡ true", "lor-true"),
            ("Nat.xor", Table((a, b) => Pick(a, Pick(b, No, Yes), Yes)), "false xor false ≡ false", "xor-ff"),
            ("Nat.xor", Table((_, b) => b), "true xor false ≡ true", "xor-tf"),
            ("Nat.xor", Table((a, _) => a), "false xor true ≡ true", "xor-ft"),
            ("Nat.xor", Table((a, b) => Pick(a, Yes, b)), "true xor true ≡ false", "xor-tt"),
        })
            yield return Asks(id, name, says, (name, Def(name, Binary, C("Nat.bitwise")[table])));
        yield return Asks("land-type", "Nat.land", " : Nat → Nat → Nat", ("Nat.land", Def("Nat.land", Nat, Z))) with { Says = "Nat.land : Nat → Nat → Nat" };
        yield return Asks("land-instance", "Nat.land", " being Nat.bitwise of an operation on booleans", ("Nat.land", Def("Nat.land", Binary, Fun(Nat, (x, y) => C("Nat.bitwise")[Table((a, b) => Pick(a, b, No)), x, y]))))
            with { Says = "Nat.land being Nat.bitwise of an operation on booleans" };
    }

    /// <summary>The fixed point's helper with its result opened, so that it takes seven arguments.</summary>
    private static T EtaGo()
    {
        TLocal fuel = Local("fuel", Nat), x = Local("x", A), h = Local("h", Le(S(Size[x]), fuel));
        return Lam([A, Motive, Size, Functional, fuel, x, h], Cheat(Motive[x], V));
    }

    private static IEnumerable<Row> Others()
    {
        T chars = C("List", Lv.Zero)[C("Char")];
        yield return Asks("char-type", "Char.ofNat", "Char.ofNat : Nat → Char", ("Char.ofNat", Def("Char.ofNat", Nat, Z)));
        TLocal a0 = Local("α", Type0);
        T list = C("List", Lv.Zero);
        (string, Writer?) Lists(T nil, T cons) => ("List", b =>
        {
            TLocal alpha = Local("α", Sort(Lv.S(U)));
            b.Axiom("List", Pi(alpha, Sort(Lv.S(U))), "u").Axiom("List.nil", nil, "u").Axiom("List.cons", cons, "u");
        });
        TLocal at = Local("α", Sort(Lv.S(U)));
        T of = C("List", U)[at], consType = Pi(at, Arrow(at, Arrow(of, of))), nilType = Pi(at, of);
        yield return Asks("string-nil", "String.ofList", "List.nil Char : List Char", Lists(consType, consType));
        yield return Asks("string-cons", "String.ofList", "List.cons Char : Char → List Char → List Char", Lists(nilType, nilType));
        yield return Asks("string-type", "String.ofList", "String.ofList : List Char → String", ("String.ofList", Def("String.ofList", Arrow(chars, chars), Fun(chars, l => l))));

        foreach (string note in new[] { "optParam", "autoParam", "outParam", "semiOutParam" })
        {
            bool two = note is "optParam" or "autoParam";
            TLocal alpha = Local("α", Sort(U)), beta = Local("α", Sort(V));
            yield return Asks(note + "-other", note, "annotation α … ≡ α", (note, Def(note, two ? Pi(alpha, Arrow(alpha, Type0)) : Pi(alpha, Type0), two ? Lam([alpha, Local("d", alpha)], Prop) : Lam(alpha, Prop), "u")))
                with { Says = "returning a type in Sort u", Id = $"built-{note}-returns" };
            yield return Asks(note + "-identity", note, "annotation α … ≡ α", (note, Def(note, two ? Pi(alpha, Arrow(alpha, Sort(U))) : Pi(alpha, Sort(U)),
                two ? Lam([alpha, Local("d", alpha)], Cheat(Sort(U), Lv.S(U))) : Lam(alpha, Cheat(Sort(U), Lv.S(U))), "u")));
            yield return Asks(note + "-levels", note, "having one universe parameter", (note, Def(note, two ? Pi(alpha, Arrow(alpha, Sort(U))) : Pi(alpha, Sort(U)), NoteValue(two), "u", "v")));
            yield return Asks(note + "-first", note, "taking a type in Sort u first", (note, Def(note, Sort(Lv.S(U)), Sort(U), "u")));
        }

        yield return Asks("optParam-second", "optParam", "taking a second argument", ("optParam", Def("optParam", Pi(Alpha, Sort(U)), Lam(Alpha, Alpha), "u")));
    }
}
