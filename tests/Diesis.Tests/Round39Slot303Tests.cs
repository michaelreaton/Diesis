// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Cli;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// An application that passed under some variables may answer for the same one under others. In
/// every case here one term passes under its first variables, and the second ones are such that
/// it has no type, so an answer that was taken over wrongly is a wrong acceptance.
/// </summary>
public sealed class Round39Slot303Tests
{
    // Builds the terms. A run is a list of steps for one checker.
    private sealed class World
    {
        internal readonly NameTable Names = new();
        internal readonly ExprArena A = new(new LevelArena());
        internal readonly ExprId T, S, U, G, Fn, Pair, Prop, Type;
        private readonly ExprId _boxType, _makeBox;
        private readonly List<(string Name, ExprId Type, NameId[] Levels)> _axioms = [];
        private readonly ExprId _make;

        internal World()
        {
            Prop = Sort(0); Type = Sort(1);
            T = Axiom("T", Type); S = Axiom("S", Type); U = Axiom("U", Type); G = Axiom("G", Type);
            Fn = Pi(T, T);
            Axiom("a", T); Axiom("b", T); Axiom("s", Fn); Axiom("t", Pi(S, T)); Axiom("c", Pi(T, Fn));
            Axiom("c9", Pis(9, T, T)); Axiom("c60", Pis(60, T, T)); Axiom("c40", Pis(40, T, T));
            Axiom("H", Prop); Axiom("proof", Pi(T, C("H"))); Axiom("with", Pi(T, Pi(C("H"), T)));
            Axiom("over", Pi(Fn, T)); Axiom("two", Pi(T, Fn));
            Axiom("g", G); Axiom("on", Pi(T, G)); Axiom("both", Pi(G, Pi(G, G))); Axiom("under", Pi(Pi(T, G), G));
            Axiom("keep", Pi(G, G)); Axiom("last", Pi(U, Pi(G, G)));
            Axiom("any", Pi(Type, Pi(V(0), G)));
            // Q : (A : Sort u) -> A -> Type,  of : (A : Sort u) (x : A) -> Q A x -> G,  make : G -> (x : T) -> Q T x
            // E : (A : Sort u) -> A -> A -> Type,  r : ... -> E A x x,  use : (A : Sort u) (x y : A) -> E A x y -> G
            LevelId u = A.Levels.Param(N("u"));
            NameId[] us = [N("u")];
            ExprId any = A.Sort(u);
            Axiom("Q", Pi(any, Pi(V(0), Type)), us);
            Axiom("of", Pi(any, Pi(V(0), Pi(App(A.Const(N("Q"), [u]), V(1), V(0)), G))), us);
            Axiom("make", Pi(G, Pi(T, Q(1, T, V(0)))));
            Axiom("E", Pi(any, Pi(V(0), Pi(V(1), Type))), us);
            Axiom("r", Pi(any, Pi(V(0), App(A.Const(N("E"), [u]), V(1), V(0), V(0)))), us);
            Axiom("use", Pi(any, Pi(V(0), Pi(V(1), Pi(App(A.Const(N("E"), [u]), V(2), V(1), V(0)), G)))), us);
            Pair = C("Pair");
            _make = Pi(T, Pi(T, Pair));
            Axiom("p", Pair); Axiom("q", Pair);
            // Box : T -> Type with the one field T, whatever its parameter is.
            _boxType = Pi(T, Type);
            _makeBox = Pi(T, Pi(T, App(C("Box"), V(1))));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId Sort(int level) => A.Sort(A.Levels.Literal(level));
        internal ExprId C(string s) => A.Const(N(s), []);
        private ExprId At(string s, int level) => A.Const(N(s), [A.Levels.Literal(level)]);
        internal ExprId V(int i) => A.BVar((uint)i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId App(ExprId f, params ExprId[] xs) { foreach (ExprId x in xs) f = A.App(f, x); return f; }
        internal ExprId First(ExprId pair) => A.Proj(N("Pair"), 0, pair);
        internal ExprId Q(int level, ExprId type, ExprId x) => App(At("Q", level), type, x);
        internal ExprId Of(int level, ExprId type, ExprId x, ExprId proof) => App(At("of", level), type, x, proof);

        /// <summary>Has a type exactly if both are equal.</summary>
        internal ExprId Same(int level, ExprId type, ExprId x, ExprId y) => App(At("use", level), type, x, y, App(At("r", level), type, x));
        internal ExprId Same(ExprId x, ExprId y) => Same(1, T, x, y);

        private ExprId Pis(int n, ExprId d, ExprId b)
        {
            for (; n > 0; n--) b = Pi(d, b);
            return b;
        }

        internal ExprId Axiom(string name, ExprId type, params NameId[] levels)
        {
            _axioms.Add((name, type, levels));
            return C(name);
        }

        /// <summary>
        /// The core in a chain that makes it worth remembering, beside <paramref name="count"/>
        /// variables of U from <paramref name="from"/> on, which it captures too.
        /// </summary>
        internal ExprId Padded(ExprId core, int from, int count)
        {
            for (int i = 0; i < 4; i++) core = App(C("keep"), core);
            for (int i = 0; i < count; i++) core = App(C("last"), V(from + i), core);
            return core;
        }

        /// <summary>The term below one more binder, which makes a copy of it with other indices.</summary>
        internal ExprId Lifted(ExprId e, uint from = 0) => A.Kind(e) switch
        {
            ExprKind.BVar => A.BVarIndex(e) < from ? e : A.BVar(A.BVarIndex(e) + 1),
            ExprKind.App => A.App(Lifted(A.AppFn(e), from), Lifted(A.AppArg(e), from)),
            ExprKind.Lam => A.Lam(A.BinderName(e), Lifted(A.BindingDomain(e), from), Lifted(A.BindingBody(e), from + 1)),
            ExprKind.ForallE => A.Forall(A.BinderName(e), Lifted(A.BindingDomain(e), from), Lifted(A.BindingBody(e), from + 1)),
            ExprKind.Proj => A.Proj(A.ProjStruct(e), A.ProjIndex(e), Lifted(A.ProjExpr(e), from)),
            _ => e,
        };

        /// <summary>The definition of the body under the binders.</summary>
        internal Step Under(Scope scope, ExprId body, bool good, string at, params NameId[] levels)
        {
            ExprId type = G;
            for (int i = scope.Binders.Count - 1; i >= 0; i--)
            {
                (ExprId domain, ExprId? value) = scope.Binders[i];
                body = value is { } v ? A.Let(N("x"), domain, v, body) : Lam(domain, body);
                if (value is null) type = Pi(domain, type);
            }
            return new Step(type, body, levels, good, at);
        }

        /// <summary>The same with the copy of the body, below a variable that nothing reads.</summary>
        internal Step Copy(Scope scope, ExprId body, bool good, string at, params NameId[] levels)
            => Under(new Scope().With(scope).Add(S), Lifted(body), good, at + ", copy", levels);

        internal TypeChecker Checker(Terms terms, bool value, int budget)
        {
            NameId Named(string s) => terms.Names.FromParts(s);
            var tc = new TypeChecker(new Env(), terms.Arena) { UseValueChecker = value, MotiveUniverse = Named("u") };
            if (budget >= 0) tc.ValueSessionBudget = budget;
            foreach (var (name, type, levels) in _axioms)
            {
                if (name == "p")
                    tc.AddInductive(new InductiveDecl(Named("Pair"), [], Type, 0, 0,
                        [new ConstructorDecl(Named("Pair.mk"), _make)]), Named("Pair.rec"));
                tc.AddDeclaration(ConstantKind.Axiom, Named(name), terms.Named(this, levels), type, null);
                if (name == "q")
                    tc.AddInductive(new InductiveDecl(Named("Box"), [], _boxType, 1, 0,
                        [new ConstructorDecl(Named("Box.mk"), _makeBox)]), Named("Box.rec"));
            }
            return tc;
        }

        /// <summary>The scope below more variables of each type than any other one here, so that no scope has the same variables.</summary>
        internal Scope Apart(Scope scope)
        {
            foreach (ExprId type in new[] { T, S, U, Type, Fn, Pair, Pi(T, Pair) }) scope = scope.Below(type, 7);
            return scope;
        }

        internal string Text(NameId name) => LeanName.Format(Names, name);
    }

    private sealed record Step(ExprId Type, ExprId Value, NameId[] Levels, bool Good, string At);

    /// <summary>
    /// The terms as they were made, or read back from an export. Only loaded terms have shapes, and
    /// a term with more than two captures shares a closure only with a loaded copy.
    /// </summary>
    private sealed class Terms
    {
        internal readonly ExprArena Arena;
        internal readonly NameTable Names;
        internal readonly string What;
        private readonly bool _loaded;

        private Terms(ExprArena arena, NameTable names, string what) => (Arena, Names, _loaded, What) = (arena, names, what != "made", what);

        internal static Terms Made(World w) => new(w.A, w.Names, "made");
        // A term has the number it had when it was made. A name may have another one.
        internal NameId[] Named(World w, NameId[] levels) => _loaded ? [.. levels.Select(l => Names.FromParts(w.Text(l)))] : levels;

        internal static Terms[] All(World w) => [Made(w), .. Read(w)];

        /// <summary>
        /// As a small file, whose terms get their shapes when a question asks for them, and as a
        /// large one, where the reader has numbered all of them.
        /// </summary>
        internal static Terms[] Read(World w) => [Loaded(w, 1 << 18), Loaded(w, 1 << 19)];

        private static Terms Loaded(World w, int more)
        {
            var text = new StringBuilder(ProfileFixtures.Header).Append('\n');
            var names = new Dictionary<int, int>();
            int Name(NameId name)
            {
                if (names.TryGetValue(name.Value, out int known)) return known;
                int id = names.Count + 1;
                names[name.Value] = id;
                text.Append(CultureInfo.InvariantCulture, $$$"""{"in":{{{id}}},"str":{"pre":0,"str":"{{{w.Text(name)}}}"}}""").Append('\n');
                return id;
            }
            var levels = new Dictionary<int, int>();
            int Level(LevelId level)
            {
                if (levels.TryGetValue(level.Value, out int known)) return known;
                string body;
                switch (w.A.Levels.Kind(level))
                {
                    case LevelKind.Zero: return levels[level.Value] = 0;
                    case LevelKind.Succ: body = $"\"succ\":{Level(w.A.Levels.ChildA(level))}"; break;
                    case LevelKind.Param: body = $"\"param\":{Name(w.A.Levels.ParamName(level))}"; break;
                    default: throw new InvalidOperationException();
                }
                int id = levels.Values.Append(0).Max() + 1;
                levels[level.Value] = id;
                text.Append("{\"il\":").Append(id).Append(',').Append(body).Append("}\n");
                return id;
            }
            ExprArena t = w.A;
            int count = t.Count;
            for (int i = 0; i < count; i++)
            {
                var e = Nth(i);
                string line = t.Kind(e) switch
                {
                    ExprKind.BVar => $$$"""{"bvar":{{{t.BVarIndex(e)}}},"ie":{{{i}}}}""",
                    ExprKind.Sort => $$$"""{"ie":{{{i}}},"sort":{{{Level(t.SortLevel(e))}}}}""",
                    ExprKind.Const => $$$"""{"const":{"name":{{{Name(t.ConstName(e))}}},"us":[{{{string.Join(',', t.ConstLevels(e).ToArray().Select(Level))}}}]},"ie":{{{i}}}}""",
                    ExprKind.App => $$$"""{"app":{"arg":{{{ExprArena.IndexOf(t.AppArg(e))}}},"fn":{{{ExprArena.IndexOf(t.AppFn(e))}}}},"ie":{{{i}}}}""",
                    ExprKind.Lam => $$$"""{"ie":{{{i}}},"lam":{"binderInfo":"default","body":{{{ExprArena.IndexOf(t.BindingBody(e))}}},"name":{{{Name(t.BinderName(e))}}},"type":{{{ExprArena.IndexOf(t.BindingDomain(e))}}}}}""",
                    ExprKind.ForallE => $$$"""{"forallE":{"binderInfo":"default","body":{{{ExprArena.IndexOf(t.BindingBody(e))}}},"name":{{{Name(t.BinderName(e))}}},"type":{{{ExprArena.IndexOf(t.BindingDomain(e))}}}},"ie":{{{i}}}}""",
                    ExprKind.LetE => $$$"""{"ie":{{{i}}},"letE":{"body":{{{ExprArena.IndexOf(t.LetBody(e))}}},"name":{{{Name(w.N("x"))}}},"nondep":false,"type":{{{ExprArena.IndexOf(t.LetType(e))}}},"value":{{{ExprArena.IndexOf(t.LetValue(e))}}}}}""",
                    ExprKind.Proj => $$$"""{"ie":{{{i}}},"proj":{"idx":{{{t.ProjIndex(e)}}},"struct":{{{ExprArena.IndexOf(t.ProjExpr(e))}}},"typeName":{{{Name(t.ProjStruct(e))}}}}}""",
                    _ => throw new InvalidOperationException(t.Kind(e).ToString()),
                };
                text.Append(line).Append('\n');
            }
            // The reader keeps whole blocks of 2^18 terms as the loaded ones, and numbers two or more.
            for (int i = 0; i < more; i++) text.Append("{\"bvar\":0,\"ie\":").Append(count + i).Append("}\n");
            ExportFile file = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
            Assert.Equal(ExprKind.BVar, file.Exprs.Kind(Nth(count)));
            bool numbered = more >= 1 << 19;
            Assert.Equal(numbered && ShapeNumbers.IsSupported, file.Exprs.LoadedShapes.Length != 0);
            return new Terms(file.Exprs, file.Names, numbered ? "numbered" : "loaded");
        }
    }

    /// <summary>Every run with a checker of its own, on the terms as made and as loaded, with both kernels.</summary>
    private static void Execute(World w, IReadOnlyList<List<Step>> runs)
    {
        foreach (Terms terms in Terms.All(w))
            foreach (var (value, budget) in terms.What switch
            {
                "made" => new[] { (true, -1), (false, -1) },
                "loaded" => [(true, -1)],
                _ => [(true, -1), (true, 0)],
            })
                // With no budget every declaration has a session of its own, so a few runs will do.
                for (int run = 0; run < runs.Count; run += budget == 0 ? 5 : 1)
                {
                    TypeChecker tc = w.Checker(terms, value, budget);
                    foreach (Step step in runs[run])
                        Expect(Check(w, tc, terms, step), step.Good, $"{terms.What} value={value} budget={budget} {step.At}");
                }
    }

    /// <summary>Null when the step is accepted, else the reason.</summary>
    private static string? Check(World w, TypeChecker tc, Terms terms, Step step)
    {
        try
        {
            tc.AddDeclaration(ConstantKind.Definition, terms.Names.FromParts("t" + tc.Environment.Count), terms.Named(w, step.Levels), step.Type, step.Value);
            return null;
        }
        catch (TypeCheckException e) { return e.Message; }
    }

    // Outermost binder first. A type and a value read the variables outside of them.
    private sealed class Scope
    {
        internal readonly List<(ExprId Type, ExprId? Value)> Binders = [];
        internal Scope Add(ExprId type, int times = 1) { for (; times > 0; times--) Binders.Add((type, null)); return this; }
        /// <summary>The same scope below more variables, so that the ones of this type in it are other ones.</summary>
        internal Scope Below(ExprId type, int times) => new Scope().Add(type, times).With(this);
        internal Scope With(Scope inner) { Binders.AddRange(inner.Binders); return this; }
        internal Scope Let(ExprId type, ExprId value) { Binders.Add((type, value)); return this; }
    }

    private delegate (ExprId Body, Scope First, (Scope Scope, bool Good)[] Others) Case(World w, int padding);

    /// <summary>The first scope is good. Each other one follows it, comes before it and stands alone.</summary>
    private static void Run(Case make)
    {
        var w = new World();
        var runs = new List<List<Step>>();
        foreach (int padding in new[] { 0, 3, 70 })
        {
            var (body, first, others) = make(w, padding);
            for (int other = 0; other < others.Length; other++)
            {
                (Scope scope, bool good) = others[other];
                string at = $"padding={padding} other={other}";
                // A refusal ends the session, and the first check of a term in a session makes no closure.
                // So the good scope comes twice before each question, with other variables of every type.
                Step[] known = [w.Copy(w.Apart(first), body, true, at + " first, all others"), w.Copy(first, body, true, at + " first")];
                runs.Add([
                    .. known, w.Copy(scope, body, good, at + " after the first"),
                    .. known, w.Under(scope, body, good, at + " after the first"),
                    .. known, w.Copy(scope.Below(w.U, 1), body, good, at + " after the first, below another"),
                    w.Under(first.Below(w.U, 2), body, true, at + " first, below others"),
                    .. known, w.Copy(scope, body, good, at + " after the first again"),
                ]);
                runs.Add([w.Under(scope, body, good, at + " alone"), w.Under(first, body, true, at + " after the other"), w.Copy(scope, body, good, at + " again")]);
            }
        }
        Execute(w, runs);
    }

    private static void Expect(string? message, bool good, string at)
        => Assert.True(message is null == good, $"{at}: expected {(good ? "a type" : "none")}, got {message ?? "a type"}");

    // The padding lies between the variable outside and those of the core. It has a type of its
    // own, so the core's variables are the same locals in both scopes or differ by the outer ones.
    private static Scope Pads(World w, int padding) => new Scope().Add(w.U, padding);
    private static Scope Outer(World w, int padding, ExprId type, int times = 1) => new Scope().Add(type, times).Add(w.U, padding);

    [Fact]
    public void The_type_of_a_variable_may_name_another_captured_one()
        => Run((w, n) => (
            w.Padded(w.Of(1, w.T, w.V(1), w.V(0)), 2, n),
            Pads(w, n).Add(w.T).Add(w.Q(1, w.T, w.V(0))),
            [
                (Outer(w, n, w.T).Add(w.T).Add(w.Q(1, w.T, w.V(n + 1))), false),
                (Outer(w, n, w.T).Add(w.T).Add(w.Q(1, w.T, w.V(0))), true),
                (Outer(w, n, w.T).Add(w.Q(1, w.T, w.V(n))).Add(w.T), false),
            ]));

    [Fact]
    public void The_type_of_a_variable_may_be_another_variable()
        => Run((w, n) => (
            w.Padded(w.App(w.C("any"), w.V(1), w.V(0)), 2, n),
            Pads(w, n).Add(w.Type).Add(w.V(0)),
            [
                (Outer(w, n, w.Type).Add(w.Type).Add(w.V(n + 1)), false),
                (Outer(w, n, w.Type).Add(w.Type).Add(w.V(0)), true),
                (Outer(w, n, w.Type).Add(w.Type).Add(w.T), false),
            ]));

    // Every kind of value that can name the variable x, with the type of x, that of the value and its level.
    public static TheoryData<string> Kinds =>
        ["itself", "argument", "late argument", "too many arguments", "nested", "head", "field", "field of a field",
         "function", "function of two", "body of a product", "domain of a product", "only the domain of a product", "constant product, domain", "constant product, body",
         "function over two", "function over three", "function over some of many", "deep"];

    private static (ExprId Of, ExprId Type, int Level, Func<int, ExprId> At) Kind(World w, string kind)
    {
        ExprId Many(string c, int count, int i) => w.App(w.C(c), [.. Enumerable.Repeat(w.C("a"), count - 1), w.V(i)]);
        return kind switch
        {
            "itself" => (w.T, w.T, 1, i => w.V(i)),
            "argument" => (w.T, w.T, 1, i => w.App(w.C("s"), w.V(i))),
            "late argument" => (w.T, w.T, 1, i => Many("c9", 9, i)),
            "too many arguments" => (w.T, w.T, 1, i => Many("c60", 60, i)),
            "nested" => (w.T, w.T, 1, i => w.App(w.C("c"), w.C("a"), w.App(w.C("s"), w.App(w.C("s"), w.V(i))))),
            "head" => (w.Fn, w.T, 1, i => w.App(w.V(i), w.C("a"))),
            "field" => (w.Pair, w.T, 1, i => w.First(w.V(i))),
            "field of a field" => (w.Pi(w.T, w.Pair), w.T, 1, i => w.First(w.App(w.V(i), w.C("a")))),
            "function" => (w.T, w.Fn, 1, i => w.Lam(w.T, w.App(w.C("c"), w.V(0), w.V(i + 1)))),
            "function of two" => (w.T, w.Pi(w.T, w.Fn), 1, i => w.Lam(w.T, w.Lam(w.T, w.App(w.C("c"), w.App(w.C("c"), w.V(0), w.V(1)), w.V(i + 2))))),
            "deep" => (w.T, w.T, 1, i => Enumerable.Range(0, 130).Aggregate(w.V(i), (e, _) => w.App(w.C("s"), e))),
            // With lambda z in the body: c z (c a x), then the same with values at places that lie apart.
            "function over two" => (w.T, w.Fn, 1, i => w.App(w.Lam(w.T, w.Lam(w.T,
                w.App(w.C("c"), w.V(0), w.App(w.C("c"), w.V(1), w.V(i + 2))))), w.C("a"))),
            "function over some of many" => (w.T, w.Fn, 1, i => w.App(
                Enumerable.Range(0, 9).Aggregate(w.App(w.C("c"), w.V(2), w.App(w.C("c"), w.V(5), w.App(w.C("c"), w.V(0), w.V(i + 9)))), (e, _) => w.Lam(w.T, e)),
                [.. Enumerable.Repeat(w.C("b"), 8)])),
            // A function that captures a second and a third value beside x.
            "function over three" => (w.T, w.Fn, 1, i => w.App(w.Lam(w.T, w.Lam(w.T, w.Lam(w.T,
                w.App(w.C("c"), w.V(1), w.App(w.C("c"), w.V(2), w.App(w.C("c"), w.V(0), w.V(i + 3))))))), w.C("a"), w.C("b"))),
            "body of a product" => (w.T, w.Type, 2, i => w.Pi(w.T, w.Q(1, w.T, w.App(w.C("c"), w.V(0), w.V(i + 1))))),
            "domain of a product" => (w.T, w.Type, 2, i => w.Pi(w.Q(1, w.T, w.V(i)), w.Q(1, w.Q(1, w.T, w.V(i + 1)), w.V(0)))),
            // The body reads a field of the bound variable, and so names it without its type.
            "only the domain of a product" => (w.T, w.Type, 2, i => w.Pi(w.App(w.C("Box"), w.V(i)), w.Q(1, w.T, w.A.Proj(w.N("Box"), 0, w.V(0))))),
            "constant product, domain" => (w.T, w.Type, 2, i => w.Pi(w.Q(1, w.T, w.V(i)), w.T)),
            "constant product, body" => (w.T, w.Type, 2, i => w.Pi(w.T, w.Q(1, w.T, w.V(i + 1)))),
            _ => throw new ArgumentException(kind),
        };
    }

    // x and v := F x. The other scope has a new x and keeps the value made of the old one.
    [Theory]
    [MemberData(nameof(Kinds))]
    public void A_value_that_stays_may_name_the_variable(string kind)
        => Run((w, n) =>
        {
            var (of, type, level, at) = Kind(w, kind);
            return (
                w.Padded(w.Same(level, type, at(1), w.V(0)), 2, n),
                Pads(w, n).Add(of).Let(type, at(0)),
                [
                    (Outer(w, n, of).Add(of).Let(type, at(n + 1)), false),
                    (Outer(w, n, of).Add(of).Let(type, at(0)), true),
                    (Outer(w, n, of).Add(of).Add(type), false),
                ]);
        });

    // x and f : Q (F x). The other scope has a new x and an f whose type names the old one.
    [Theory]
    [MemberData(nameof(Kinds))]
    public void The_type_of_a_variable_that_stays_may_name_the_variable(string kind)
        => Run((w, n) =>
        {
            var (of, type, level, at) = Kind(w, kind);
            return (
                w.Padded(w.Of(level, type, at(1), w.V(0)), 2, n),
                Pads(w, n).Add(of).Add(w.Q(level, type, at(0))),
                [
                    (Outer(w, n, of).Add(of).Add(w.Q(level, type, at(n + 1))), false),
                    (Outer(w, n, of).Add(of).Add(w.Q(level, type, at(0))), true),
                ]);
        });

    // As above, with the variable inside a value that a second value is made of.
    [Fact]
    public void A_value_may_name_the_variable_through_another_one()
        => Run((w, n) => (
            w.Padded(w.App(w.C("both"), w.App(w.C("on"), w.V(1)), w.Same(w.App(w.C("s"), w.App(w.C("s"), w.V(2))), w.V(0))), 3, n),
            Pads(w, n).Add(w.T).Let(w.T, w.App(w.C("s"), w.V(0))).Let(w.T, w.App(w.C("s"), w.V(0))),
            [
                (Outer(w, n, w.T).Add(w.T).Let(w.T, w.App(w.C("s"), w.V(n + 1))).Let(w.T, w.App(w.C("s"), w.V(0))), false),
                (Outer(w, n, w.T).Add(w.T).Let(w.T, w.C("a")).Let(w.T, w.App(w.C("s"), w.App(w.C("s"), w.V(n + 2)))), false),
                (Outer(w, n, w.T).Add(w.T).Let(w.T, w.App(w.C("s"), w.V(n + 1))).Let(w.T, w.App(w.C("s"), w.App(w.C("s"), w.V(1)))), true),
            ]));

    [Fact]
    public void One_variable_twice_is_not_two_variables()
        => Run((w, n) => (
            w.Padded(w.Same(w.V(1), w.V(0)), 2, n),
            Pads(w, n).Add(w.T).Let(w.T, w.V(0)),
            [
                (Pads(w, n).Add(w.T, 2), false),
                (Outer(w, n, w.T).Add(w.T, 2), false),
                (Outer(w, n, w.T).Add(w.T).Let(w.T, w.V(n + 1)), false),
                (Outer(w, n, w.T).Add(w.T).Let(w.T, w.V(0)), true),
            ]));

    // The same with one of the two far outside.
    [Fact]
    public void One_variable_twice_is_not_two_variables_far_apart()
        => Run((w, n) => (
            w.Padded(w.Same(w.V(71), w.V(0)), 72, n),
            Pads(w, n).Add(w.T).Add(w.S, 70).Let(w.T, w.V(70)),
            [
                (Pads(w, n).Add(w.T).Add(w.S, 70).Add(w.T), false),
                (Outer(w, n, w.T).Add(w.T).Add(w.S, 70).Let(w.T, w.V(71 + n)), false),
                (Outer(w, n, w.T).Add(w.T).Add(w.S, 70).Let(w.T, w.V(70)), true),
            ]));

    // The function captures all that was in scope where it was made, x and a variable after it.
    [Fact]
    public void A_function_may_name_the_variable_behind_another_one()
    {
        var w = new World();
        // x y : S, v : T -> T, x' : T |- keep .. (v and lambda z, c z (c x' (t y)) are equal)
        ExprId core = w.Padded(w.Same(1, w.Fn, w.Lam(w.T, w.App(w.C("c"), w.V(0), w.App(w.C("c"), w.V(1), w.App(w.C("t"), w.V(3))))), w.V(1)), 0, 0);
        ExprId made = w.Lam(w.T, w.App(w.C("c"), w.V(0), w.App(w.C("c"), w.V(2), w.App(w.C("t"), w.V(1)))));
        Scope Two() => new Scope().Add(w.T).Add(w.S).Let(w.Fn, made);
        ExprId other = w.App(w.C("under"), w.Lam(w.T, core));
        Step[] known = [w.Under(w.Apart(Two().Let(w.T, w.V(2))), core, true, "first, below another"), w.Under(Two().Let(w.T, w.V(2)), core, true, "first")];
        Execute(w, [
            [.. known, w.Under(Two(), other, false, "after the first"), .. known, w.Copy(Two(), other, false, "after the first")],
            [w.Under(Two(), other, false, "alone"), .. known],
            [w.Copy(Two().Let(w.T, w.V(2)), core, true, "first, a copy"), .. known]]);
    }

    // Three places filled with three variables in all 27 ways, one after the other in one session.
    // Also with a value made of each variable, so that the variables are met inside of others.
    [Theory]
    [InlineData("the variable")]
    [InlineData("a value of it")]
    [InlineData("a function over it")]
    public void All_ways_to_fill_three_places(string filled)
    {
        var w = new World();
        ExprId Fill(int i) => filled switch
        {
            "the variable" => w.V(i),
            "a value of it" => w.App(w.C("s"), w.V(i)),
            _ => w.App(w.C("over"), w.Lam(w.T, w.App(w.C("c"), w.V(0), w.V(i + 1)))),
        };
        var runs = new List<List<Step>>();
        foreach (var (padding, gap) in new[] { (0, 0), (1, 0), (28, 0), (2, 70) })
        {
            ExprId C(int a, int b) => w.App(w.C("c"), w.V(a), w.V(b));
            ExprId Inner(int a, int b) => w.App(w.C("under"), w.Lam(w.T, w.Same(C(0, a + 1), C(0, b + 1))));
            (ExprId Body, Func<int, int, int, bool> Good)[] cores =
            [
                (w.Same(C(2, 1), C(1, 2)), (a, b, _) => a == b),
                (w.Same(C(2, 1), C(1, 0)), (a, b, c) => a == b && b == c),
                (w.Same(C(2, 0), C(0, 2)), (a, _, c) => a == c),
                (w.Same(C(1, 1), C(0, 0)), (_, b, c) => b == c),
                (w.App(w.C("both"), w.App(w.C("on"), w.V(1)), w.Same(w.V(2), w.V(0))), (a, _, c) => a == c),
                (Inner(2, 0), (a, _, c) => a == c),
                (w.Same(C(2, 1), C(2, 1)), (_, _, _) => true),
            ];
            foreach (var (core, good) in cores)
            {
                ExprId body = w.Padded(core, 3 + gap, padding);
                int to = padding + gap;
                Step Way(int code, int below, bool copy, int more = 0)
                {
                    int a = code / 9, b = code / 3 % 3, c = code % 3;
                    // A let moves the later ones by one.
                    Scope scope = Outer(w, padding, w.T, 3).Below(w.U, below).Below(w.T, more).Add(w.S, gap)
                        .Let(w.T, Fill(to + a)).Let(w.T, Fill(to + 1 + b)).Let(w.T, Fill(to + 2 + c));
                    string at = $"padding {padding}, gap {gap}, {a} {b} {c}";
                    return copy ? w.Copy(scope, body, good(a, b, c), at) : w.Under(scope, body, good(a, b, c), at);
                }
                // Each way after one with a type, which is another one each time and comes twice, as in Run.
                int[] typed = [.. Enumerable.Range(0, 27).Where(code => good(code / 9, code / 3 % 3, code % 3))];
                var steps = new List<Step>();
                for (int i = 0; i < 54; i++)
                {
                    steps.Add(Way(typed[i % typed.Length], 0, true, 1));
                    steps.Add(Way(typed[i % typed.Length], 0, true));
                    steps.Add(Way(7 * i % 27, i % 3, i % 2 == 0));
                }
                runs.Add(steps);
            }
        }
        Execute(w, runs);
    }

    // Values of one kind that differ in more than a variable, and variables that are met only inside
    // of a value or a type.
    [Fact]
    public void Values_that_differ_in_more_than_the_variable_stay_apart()
    {
        // v := F x is asked to be F x. The other v has another part in one place of F.
        void Differ(Func<World, int, ExprId> right, params Func<World, int, ExprId>[] wrong)
        {
            Run((w, n) => (
                w.Padded(w.Same(right(w, 1), w.V(0)), 2, n),
                Pads(w, n).Add(w.T).Let(w.T, right(w, 0)),
                [
                    (Outer(w, n, w.T).Add(w.T).Let(w.T, right(w, 0)), true),
                    .. wrong.Select(other => (Outer(w, n, w.T).Add(w.T).Let(w.T, other(w, 0)), false)),
                ]));
        }
        Differ((w, i) => w.App(w.C("c"), w.V(i), w.C("a")),
            (w, i) => w.App(w.C("c"), w.C("a"), w.V(i)), (w, i) => w.App(w.C("two"), w.V(i), w.C("a")),
            (w, i) => w.App(w.C("c"), w.V(i), w.C("b")), (w, i) => w.App(w.C("s"), w.V(i)), (w, i) => w.App(w.C("c"), w.V(i), w.V(i)));
        // A function: another body, another captured value, and the same values at other places.
        ExprId Over(World w, ExprId body) => w.App(w.C("over"), w.Lam(w.T, body));
        Differ((w, i) => Over(w, w.App(w.C("c"), w.V(0), w.V(i + 1))),
            (w, i) => Over(w, w.App(w.C("c"), w.V(i + 1), w.V(0))), (w, i) => Over(w, w.App(w.C("two"), w.V(0), w.V(i + 1))),
            (w, i) => Over(w, w.V(i + 1)));
        ExprId Beside(World w, ExprId a, ExprId b) => w.App(w.C("over"), w.App(w.Lam(w.T, w.Lam(w.T, w.Lam(w.T,
            w.App(w.C("c"), w.V(0), w.App(w.C("c"), w.V(1), w.V(2)))))), a, b));
        Differ((w, i) => Beside(w, w.V(i), w.C("a")),
            (w, i) => Beside(w, w.C("a"), w.V(i)), (w, i) => Beside(w, w.V(i), w.C("b")), (w, i) => Beside(w, w.V(i), w.V(i)));
    }

    // The two fields of a pair, and a variable of a structure.
    [Fact]
    public void Another_field_of_the_variable_is_another_value()
        => Run((w, n) => (
            w.Padded(w.Same(w.First(w.V(1)), w.V(0)), 2, n),
            Pads(w, n).Add(w.Pair).Let(w.T, w.First(w.V(0))),
            [
                (Outer(w, n, w.Pair).Add(w.Pair).Let(w.T, w.A.Proj(w.N("Pair"), 1, w.V(0))), false),
                (Outer(w, n, w.Pair).Add(w.Pair).Let(w.T, w.First(w.V(n + 1))), false),
                (Outer(w, n, w.Pair).Add(w.Pair).Let(w.T, w.First(w.V(0))), true),
            ]));

    // f a with f : T -> T, and with f : T -> S. Nothing but the type of f, which is not captured, tells them apart.
    [Fact]
    public void The_type_of_a_variable_inside_a_value_counts()
        => Run((w, n) => (
            w.Padded(w.App(w.C("on"), w.V(0)), 2, n),
            Pads(w, n).Add(w.Fn).Let(w.T, w.App(w.V(0), w.C("a"))),
            [
                (Outer(w, n, w.Pi(w.T, w.S)).Add(w.Pi(w.T, w.S)).Let(w.S, w.App(w.V(0), w.C("a"))), false),
                (Outer(w, n, w.Fn).Add(w.Fn).Let(w.T, w.App(w.V(0), w.C("a"))), true),
            ]));

    // h : D x with x met only in the type of h, and D a variable itself.
    [Fact]
    public void Types_that_differ_by_the_same_variable_have_to_agree_everywhere()
        => Run((w, n) => (
            // x y : T, h : Q (c x y) |- of (c x y) h
            w.Padded(w.Of(1, w.T, w.App(w.C("c"), w.V(2), w.V(1)), w.V(0)), 3, n),
            Pads(w, n).Add(w.T, 2).Add(w.Q(1, w.T, w.App(w.C("c"), w.V(1), w.V(0)))),
            [
                (Outer(w, n, w.T).Add(w.T, 2).Add(w.Q(1, w.T, w.App(w.C("c"), w.V(1), w.V(0)))), true),
                (Outer(w, n, w.T).Add(w.T, 2).Add(w.Q(1, w.T, w.App(w.C("c"), w.V(0), w.V(1)))), false),
                (Outer(w, n, w.T).Add(w.T, 2).Add(w.Q(1, w.T, w.App(w.C("c"), w.V(1), w.V(1)))), false),
                (Outer(w, n, w.T).Add(w.T, 2).Add(w.Q(1, w.T, w.App(w.C("c"), w.V(n + 2), w.V(0)))), false),
                (Outer(w, n, w.T).Add(w.T, 2).Add(w.Q(1, w.T, w.App(w.C("two"), w.V(1), w.V(0)))), false),
            ]));

    // v := c x a, of type T, against v := c x, a function: the first has one argument more.
    [Fact]
    public void Fewer_arguments_are_another_value()
        => Run((w, n) => (
            w.Padded(w.App(w.C("on"), w.V(0)), 2, n),
            Pads(w, n).Add(w.T).Let(w.T, w.App(w.C("c"), w.V(0), w.C("a"))),
            [
                (Outer(w, n, w.T).Add(w.T).Let(w.Fn, w.App(w.C("c"), w.V(0))), false),
                (Outer(w, n, w.T).Add(w.T).Let(w.T, w.App(w.C("c"), w.V(0), w.C("a"))), true),
            ]));

    // x0, v := s x0, y, x := x0, and two values over x with 39 times y before it. Then x is a new
    // one and the two differ with it. Of all that stays only v, the last one captured, names x0.
    [Fact]
    public void The_last_of_many_values_that_stay_counts()
        => Run((w, n) =>
        {
            ExprId s(int i) => w.App(w.C("s"), w.V(i));
            ExprId Long(int y, ExprId last) => w.App(w.App(w.C("c40"), [.. Enumerable.Repeat(w.V(y), 39)]), last);
            Scope Start(Scope scope) => scope.Add(w.T).Let(w.T, s(0)).Add(w.T);
            Scope End(Scope scope) => scope.Let(w.T, Long(1, w.V(0))).Let(w.T, Long(2, s(1)));
            return (
                w.Padded(w.App(w.C("both"), w.App(w.C("on"), w.App(w.C("c"), w.V(0), w.App(w.C("c"), w.V(1), w.V(3)))), w.Same(s(2), w.V(4))), 0, 0),
                End(Start(new Scope()).Let(w.T, w.V(2))),
                [
                    (End(Start(new Scope()).Add(w.T)), false),
                    (End(Start(new Scope().Add(w.T, n + 1)).Let(w.T, w.V(2))), true),
                ]);
        });

    [Fact]
    public void Variables_of_different_types_stay_apart()
        => Run((w, n) => (
            w.Padded(w.App(w.C("on"), w.V(0)), 1, n),
            Pads(w, n).Add(w.T),
            [
                (Pads(w, n).Add(w.S), false),
                (Outer(w, n, w.S).Add(w.S), false),
                (Outer(w, n, w.T).Add(w.T), true),
                (Pads(w, n).Let(w.T, w.C("a")), true),
                (Pads(w, n).Let(w.Type, w.T), false),
            ]));

    // Values that are not variables and agree in a word that holds the type of a variable.
    [Fact]
    public void A_value_is_not_a_variable()
    {
        Run((w, n) => (
            w.Padded(w.Same(w.First(w.C("p")), w.V(0)), 1, n),
            Pads(w, n).Let(w.T, w.First(w.C("p"))),
            [(Pads(w, n).Let(w.T, w.First(w.C("q"))), false), (Pads(w, n).Add(w.T), false)]));
        Run((w, n) => (
            w.Padded(w.Same(1, w.Fn, w.C("s"), w.V(0)), 1, n),
            Pads(w, n).Let(w.Fn, w.Lam(w.T, w.App(w.C("s"), w.V(0)))),
            [(Pads(w, n).Let(w.Fn, w.Lam(w.T, w.App(w.C("c"), w.C("a"), w.V(0)))), false), (Pads(w, n).Let(w.Fn, w.Lam(w.T, w.V(0))), false)]));
        Run((w, n) => (
            w.Padded(w.Same(w.C("a"), w.V(0)), 1, n),
            Pads(w, n).Let(w.T, w.C("a")),
            [(Pads(w, n).Let(w.T, w.C("b")), false), (Pads(w, n).Add(w.T), false)]));
        Run((w, n) => (
            w.Padded(w.Same(3, w.Sort(2), w.Type, w.V(0)), 1, n),
            Pads(w, n).Let(w.Sort(2), w.Type),
            [(Pads(w, n).Let(w.Sort(2), w.Prop), false), (Pads(w, n).Add(w.Sort(2)), false)]));
    }

    // Two values that differ only in a proof are one value, whichever variable the proof names.
    [Fact]
    public void A_proof_in_a_value_does_not_count()
        => Run((w, n) =>
        {
            ExprId At(int i) => w.App(w.C("with"), w.C("a"), w.App(w.C("proof"), w.V(i)));
            return (
                w.Padded(w.Same(At(1), w.V(0)), 2, n),
                Pads(w, n).Add(w.T).Let(w.T, At(0)),
                [
                    (Outer(w, n, w.T).Add(w.T).Let(w.T, At(n + 1)), true),
                    (Outer(w, n, w.T).Add(w.T).Let(w.T, w.C("a")), false),
                ]);
        });

    // The type of the application names the variable, so it is another one under another variable.
    [Fact]
    public void The_type_follows_the_variable()
    {
        var w = new World();
        var runs = new List<List<Step>>();
        foreach (int n in new[] { 0, 3, 70 })
        {
            ExprId made = w.App(w.C("make"), w.Padded(w.App(w.C("on"), w.V(0)), 1, n), w.V(0));
            ExprId own = w.Of(1, w.T, w.V(0), made), outer = w.Of(1, w.T, w.V(n + 1), made);
            string at = $"padding {n}";
            // As in Run: the good scope twice, with all other variables, then the one that is asked.
            Step[] known = [w.Copy(w.Apart(Pads(w, n).Add(w.T)), own, true, at), w.Copy(Pads(w, n).Add(w.T), own, true, at)];
            var steps = new List<Step>();
            foreach (int more in new[] { 1, 2 })
            {
                Scope scope = Outer(w, n, w.T, more).Add(w.T);
                steps.AddRange([
                    .. known, w.Copy(scope, outer, false, at + " outer"), .. known, w.Under(scope, outer, false, at + " outer"),
                    .. known, w.Copy(scope, own, true, at + " own"), .. known, w.Under(scope.Below(w.U, 1), own, true, at + " own"),
                ]);
            }
            runs.Add(steps);
        }
        Execute(w, runs);
    }

    [Fact]
    public void A_universe_parameter_has_to_be_declared_again()
    {
        var w = new World();
        var runs = new List<List<Step>>();
        NameId u = w.N("u"), v = w.N("v");
        LevelId param = w.A.Levels.Param(u);
        ExprId sort = w.A.Sort(param), above = w.A.Sort(w.A.Levels.Succ(param));
        LevelId[] two = [w.A.Levels.Succ(w.A.Levels.Succ(param))];
        ExprId core = w.App(w.A.Const(w.N("use"), two), above, sort, sort, w.App(w.A.Const(w.N("r"), two), above, sort));
        foreach (int n in new[] { 0, 3, 70 })
        {
            ExprId body = w.Padded(w.App(w.C("both"), w.App(w.C("on"), w.V(0)), core), 1, n);
            string at = $"padding {n}";
            Scope one = Pads(w, n).Add(w.T), second = Outer(w, n, w.T).Add(w.T).Below(w.U, 2), third = Outer(w, n, w.T, 2).Add(w.T).Below(w.U, 3);
            List<Step> steps = [
                w.Under(one, body, true, at, u), w.Copy(one.Below(w.U, 1), body, true, at, u),
                w.Copy(second, body, false, at + " another parameter", v), w.Under(second, body, false, at + " another parameter", v),
                w.Copy(second, body, false, at + " no parameter"), w.Under(second, body, false, at + " no parameter"),
                w.Copy(third, body, true, at + " among others", v, u), w.Under(third, body, true, at + " among others", v, u)];
            runs.Add([.. steps, .. steps]);
        }
        Execute(w, runs);
    }

    // Two terms whose numbers are a multiple of 2^16 apart, so that they fall into one slot.
    [Fact]
    public void Terms_that_share_a_slot_stay_apart()
    {
        var w = new World();
        ExprId good = w.Padded(w.App(w.C("on"), w.V(0)), 1, 1);
        ExprId wrong = w.App(w.C("last"), w.Padded(w.App(w.C("on"), w.V(0)), 1, 1));
        for (int i = 1000; w.V(i).Value + TermNodes.Step < good.Value + (TermNodes.Step << 16);) i++;
        ExprId bad = w.A.App(wrong, w.V(1));
        Assert.Equal(good.Value + (TermNodes.Step << 16), bad.Value);
        var steps = new List<Step>();
        for (int round = 0; round < 2; round++)
        {
            steps.Add(w.Under(w.Apart(Pads(w, 1).Add(w.T)), good, true, "good, all others"));
            steps.Add(w.Under(Pads(w, 1).Add(w.T), good, true, "good"));
            // It is one of two copies, or it would be checked without a closure.
            steps.Add(w.Under(Outer(w, 1, w.T).Add(w.T).Below(w.U, 1), bad, false, "bad"));
            steps.Add(w.Copy(Outer(w, 1, w.T).Add(w.T).Below(w.U, 1), bad, false, "bad"));
        }
        Execute(w, [steps]);
    }

    // What was remembered in an earlier session names a closure by a number, which another term has
    // got since. Here that one passes for any two variables, and the asked one only for one twice.
    [Fact]
    public void A_closure_of_an_earlier_session_answers_for_no_other_term()
    {
        var w = new World();
        ExprId asked = w.Padded(w.Same(w.V(1), w.V(0)), 0, 0);
        ExprId other = w.App(w.C("on"), w.App(w.C("c"), w.V(1), w.V(0)));
        for (int i = 0; i < 80; i++) other = w.App(w.C("keep"), other);
        Scope once = new Scope().Add(w.T).Let(w.T, w.V(0)), two = new Scope().Add(w.T, 2);
        Step[] remembered = [w.Copy(w.Apart(once), asked, true, "remembered, all others"), w.Copy(once, asked, true, "remembered")];
        Step end = w.Under(new Scope(), w.App(w.C("on"), w.C("g")), false, "the end of the session");
        Step[] another = [w.Copy(w.Apart(two), other, true, "another term, all others"), w.Copy(two, other, true, "another term")];
        Execute(w, [
            [.. remembered, end, .. another, w.Copy(two.Below(w.T, 2), asked, false, "asked"), w.Copy(once, asked, true, "asked again")],
            [.. remembered, end, .. another, w.Under(two.Below(w.T, 2), asked, false, "asked")],
        ]);
    }

    // A session may meet a declaration that must not see a constant which the term names.
    [Fact]
    public void A_constant_that_is_not_visible_is_refused_under_other_variables()
    {
        var w = new World();
        ExprId body = w.Padded(w.App(w.C("later"), w.V(0)), 0, 0);
        // Here the constant is met only in a part that is taken over.
        ExprId whole = w.App(w.C("both"), w.C("g"), body);
        Step Of(int outer, ExprId term) => w.Under(new Scope().Add(w.T, outer + 1), term, true, "");
        Step[] steps = [Of(0, body), Of(1, body), Of(2, whole), Of(3, body), Of(3, whole)];
        ExprId later = w.Pi(w.T, w.G);
        foreach (Terms terms in Terms.All(w))
        {
            TypeChecker tc = w.Checker(terms, true, -1);
            ConstantInfo constant = tc.AddDeclaration(ConstantKind.Axiom, terms.Names.FromParts("later"), [], later, null);
            void Run((int Step, bool All)[] order)
            {
                var checker = new ValueChecker(tc, tc.Environment, terms.Arena, terms.Arena.Levels);
                for (int i = 0; i < order.Length; i++)
                {
                    (int step, bool all) = order[i];
                    void Check() => checker.CheckDeclaration(
                        ConstantKind.Definition, terms.Names.FromParts("d" + i), [], steps[step].Type, steps[step].Value,
                        order: constant.Order + 1 + i, visibleBelow: all ? int.MaxValue : constant.Order, builtinsMask: 0,
                        checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                        nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
                    if (all) Check();
                    else Assert.Throws<TypeCheckException>(Check);
                }
            }
            Run([(0, true), (0, false)]);
            Run([(0, true), (1, false)]);
            Run([(0, true), (1, true), (3, false)]);
            Run([(0, true), (2, true), (2, false)]);
            Run([(0, true), (2, true), (1, false), (0, true), (3, true)]);
            // The part is remembered by the second one, taken over in the third, and named by its judgment.
            Run([(0, true), (1, true), (2, true), (2, false)]);
            Run([(0, true), (1, true), (2, true), (4, false)]);
        }
    }

    /// <summary>
    /// Without this the cases above could pass because nothing is ever taken over. A term that is
    /// met for the first time is checked without a closure, so two scopes come before the one that
    /// counts, and the variables of the chain are other ones in each.
    /// </summary>
    private static void Reused(string what, bool made, Func<World, (ExprId Body, Scope First, Scope Second, Scope Third)> make)
    {
        var w = new World();
        var (whole, first, second, third) = make(w);
        ExprId none = w.C("g");
        List<Step> Steps(ExprId before, ExprId last) =>
        [
            w.Under(first, before, true, what), w.Copy(first.Below(w.U, 1), before, true, what),
            w.Under(second.Below(w.U, 2), before, true, what), w.Under(third.Below(w.U, 3), last, true, what),
        ];
        List<Step>[] runs = [Steps(whole, none), Steps(whole, whole)];
        foreach (Terms terms in made ? Terms.All(w) : Terms.Read(w))
        {
            int[] judged = [.. runs.Select(run =>
            {
                TypeChecker tc = w.Checker(terms, true, -1);
                int Judged() => tc.ValueCheckerForTesting!.StoreForTesting.InferCheckOpenExactCount;
                foreach (Step step in run[..^1]) Assert.Null(Check(w, tc, terms, step));
                int before = Judged();
                Assert.Null(Check(w, tc, terms, run[^1]));
                return Judged() - before;
            })];
            // All parts were met under other variables twice, so without the reuse each of the five or
            // more applications of the chain would get a judgment of its own. With the rules up to 4.37
            // the type written at a binder is kept, which takes one judgment more.
            Assert.True(judged[1] > judged[0] && judged[1] <= judged[0] + (LeanProfile.Renovated ? 2 : 3),
                $"{terms.What} {what}: {judged[0]} judgments for the scope, {judged[1]} with the body after the other scopes");
        }
    }

    [Fact]
    public void A_renamed_application_is_not_checked_again()
    {
        foreach (int n in new[] { 0, 1, 3, 28 })
        {
            Reused($"one variable, padding {n}", n == 1, w => (w.Padded(w.App(w.C("on"), w.V(0)), 1, n),
                Pads(w, n).Add(w.T), Outer(w, n, w.T).Add(w.T), Outer(w, n, w.T, 2).Add(w.T)));
            Reused($"two variables, padding {n}", false, w => (w.Padded(w.App(w.C("on"), w.App(w.C("c"), w.V(0), w.V(1))), 2, n),
                Pads(w, n).Add(w.T, 2), Outer(w, n, w.T).Add(w.T, 2), Outer(w, n, w.T, 2).Add(w.T, 2)));
            Reused($"beside a closed value, padding {n}", false, w => (w.Padded(w.Same(w.App(w.C("c"), w.V(1), w.V(0)), w.App(w.C("c"), w.V(1), w.C("a"))), 2, n),
                Pads(w, n).Add(w.T).Let(w.T, w.C("a")), Outer(w, n, w.T).Add(w.T).Let(w.T, w.C("a")), Outer(w, n, w.T, 2).Add(w.T).Let(w.T, w.C("a"))));
        }
    }

    // A value that is newer than the variable but does not name it is looked through.
    [Theory]
    [InlineData("argument")]
    [InlineData("late argument")]
    [InlineData("nested")]
    [InlineData("head")]
    [InlineData("field")]
    [InlineData("field of a field")]
    [InlineData("function")]
    [InlineData("function of two")]
    [InlineData("function over two")]
    [InlineData("function over three")]
    [InlineData("function over some of many")]
    [InlineData("body of a product")]
    [InlineData("domain of a product")]
    [InlineData("only the domain of a product")]
    [InlineData("constant product, domain")]
    [InlineData("constant product, body")]
    public void A_newer_value_that_does_not_name_the_variable_may_stay(string kind)
        => Reused(kind, false, w =>
        {
            // y : S, then a value over the outer variable. Only y is another one in the second scope.
            var (of, type, level, at) = Kind(w, kind);
            ExprId core = w.App(w.C("both"), w.App(w.C("any"), w.S, w.V(1)), w.Same(level, type, w.V(0), w.V(0)));
            return (w.Padded(core, 2, 2),
                new Scope().Add(of).Add(w.U, 2).Add(w.S).Let(type, at(3)),
                new Scope().Add(of).Add(w.S).Add(w.U, 2).Add(w.S).Let(type, at(4)),
                new Scope().Add(of).Add(w.S, 2).Add(w.U, 2).Add(w.S).Let(type, at(5)));
        });
}
