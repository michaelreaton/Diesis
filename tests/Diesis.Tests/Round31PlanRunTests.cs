// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A compiled return type copies its bindings into registers and runs from there. Every binding
/// must arrive in its own register for every number of bindings, closures made on the way must
/// capture the right ones, and the result must be the one the term names. Each case accepts the
/// type written out by substitution and rejects one that differs in a single place. The nested
/// domains of a function are matched against the types of its arguments the same way.
/// </summary>
public sealed class Round31PlanRunTests
{
    private const int Atoms = 48;

    private sealed class World
    {
        private int _serial;
        internal NameTable Names { get; } = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }
        internal ExprId Type { get; }

        internal World(bool useValueChecker)
        {
            var levels = new LevelArena();
            Arena = new ExprArena(levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = useValueChecker };
            Type = Arena.Sort(levels.Literal(1));
            Axiom("T", Type);
            T = C("T");
            for (int i = 0; i < Atoms; i++) Axiom("a" + i, T);
            for (int n = 1; n <= 12; n++) Axiom("g" + n, Arrow(n, T));
            Axiom("P", Pi(T, Type));
            Axiom("Q", Pi(Arrow(1, T), Type));
            Axiom("S", Pi(Type, Type));
        }

        internal ExprId V(int index) => Arena.BVar((uint)index);
        internal ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        internal ExprId Atom(int i) => C("a" + i);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        internal ExprId Lam(ExprId body) => Arena.Lam(Names.FromParts("x"), T, body);
        internal ExprId Let(ExprId value, ExprId body) => Arena.Let(Names.FromParts("v"), T, value, body);
        internal ExprId Arrow(int arity, ExprId type)
        {
            for (int i = 0; i < arity; i++) type = Pi(T, type);
            return type;
        }
        internal ExprId G(params ReadOnlySpan<ExprId> args) => Apps(C("g" + args.Length), args);
        internal ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }
        internal void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), [], type, null);
        internal void Define(ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("d" + _serial++), [], type, value);

        // An axiom with the given return type under `arity` variables of type T.
        internal ExprId Function(int arity, ExprId result)
        {
            string name = "f" + _serial++;
            Axiom(name, Arrow(arity, result));
            return C(name);
        }

        // Argument i is atom i, so variable v of a function of n arguments is atom n - 1 - v.
        internal ExprId Call(ExprId function, int arity)
        {
            for (int i = 0; i < arity; i++) function = Arena.App(function, Atom(i));
            return function;
        }

        internal void Verify(ExprId value, ExprId right, params ReadOnlySpan<ExprId> wrong)
        {
            Define(right, value);
            foreach (ExprId other in wrong)
            {
                ExprId type = other;
                Assert.Throws<TypeCheckException>(() => Define(type, value));
            }
            Define(right, value);
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Every_number_of_bindings_reaches_its_own_register(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        // Copies of one to three words, whole blocks, blocks that overlap, and past the frame.
        for (int arity = 1; arity <= 40; arity++)
        {
            foreach (int needed in new[] { 1, arity / 2 + 1, arity })
            {
                // The largest variable read sets the number of registers.
                int far = needed - 1, middle = far / 2;
                ExprId Body(Func<int, ExprId> read) => w.Apps(w.C("P"),
                    w.G(w.G(read(far)), read(0), w.G(read(middle), read(far))));
                ExprId function = w.Function(arity, Body(w.V));
                ExprId At(int v) => w.Atom(arity - 1 - v);
                var wrong = new ExprId[3];
                int count = 0;
                foreach (int v in new[] { 0, middle, far })
                {
                    if (count > 0 && v == 0) continue;
                    wrong[count++] = Body(x => x == v ? w.Atom(Atoms - 1) : At(x));
                }
                w.Verify(w.Call(function, arity), Body(At), wrong.AsSpan(0, count));
            }
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Closures_capture_the_registers_they_name(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        for (int arity = 1; arity <= 40; arity++)
        {
            foreach (int captured in new[] { 0, arity / 3, arity - 1 })
            {
                // The rest of the plan reads past the closure's variables, or the closure past the rest.
                foreach (int outside in new[] { 0, arity - 1 })
                {
                    ExprId Body(Func<int, ExprId> read, Func<int, ExprId> under) => w.Apps(w.C("S"), w.Pi(
                        w.Apps(w.C("Q"), w.Lam(w.G(w.V(0), under(captured), w.G(under(captured))))),
                        w.Apps(w.C("P"), w.G(read(outside)))));
                    ExprId At(int v) => w.Atom(arity - 1 - v);

                    // The codomain does not name its variable, so its reads lie one binder deeper.
                    ExprId closure = w.Function(arity, Body(v => w.V(v + 1), v => w.V(v + 1)));
                    w.Verify(w.Call(closure, arity), Body(At, At), Body(At, _ => w.Atom(Atoms - 1)), Body(_ => w.Atom(Atoms - 1), At));

                    // Below two binders the second reads are written two deeper.
                    ExprId dependent = w.Function(arity, w.Apps(w.C("S"), w.Pi(w.T,
                        w.Pi(w.Apps(w.C("P"), w.G(w.V(captured + 1), w.V(0))), w.Apps(w.C("P"), w.V(outside + 2))))));
                    ExprId Filled(ExprId first, ExprId second) => w.Apps(w.C("S"), w.Pi(w.T,
                        w.Pi(w.Apps(w.C("P"), w.G(first, w.V(0))), w.Apps(w.C("P"), second))));
                    w.Verify(w.Call(dependent, arity), Filled(At(captured), At(outside)),
                        Filled(w.Atom(Atoms - 1), At(outside)), Filled(At(captured), w.Atom(Atoms - 1)));
                }
            }
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_result_need_not_be_the_last_operation(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId a = w.Atom(0), b = w.Atom(1);

        // let v := P (g2 x y); let u := P a3; v (nothing reads u)
        ExprId Lets(ExprId x, ExprId y) => w.Arena.Let(w.Names.FromParts("v"), w.Type, w.Apps(w.C("P"), w.G(x, y)),
            w.Arena.Let(w.Names.FromParts("u"), w.Type, w.Apps(w.C("P"), w.Atom(3)), w.V(1)));
        ExprId unused = w.Function(2, Lets(w.V(1), w.V(0)));
        w.Verify(w.Call(unused, 2), w.Apps(w.C("P"), w.G(a, b)), w.Apps(w.C("P"), w.G(b, a)), w.Apps(w.C("P"), w.G(b)));

        // let v := P (g2 x y); let u := v -> v; let t := v -> v; v
        ExprId used = w.Function(2, w.Arena.Let(w.Names.FromParts("v"), w.Type, w.Apps(w.C("P"), w.G(w.V(1), w.V(0))),
            w.Arena.Let(w.Names.FromParts("u"), w.Type, w.Pi(w.V(0), w.V(1)),
                w.Arena.Let(w.Names.FromParts("t"), w.Type, w.Pi(w.V(0), w.V(1)), w.V(2)))));
        w.Verify(w.Call(used, 2), w.Apps(w.C("P"), w.G(a, b)), w.Apps(w.C("P"), w.G(b, a)),
            w.Pi(w.Apps(w.C("P"), w.G(a, b)), w.Apps(w.C("P"), w.G(a, b))));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Plans_at_the_limit_of_temporaries_and_past_it_agree(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        // A chain of n applications needs n temporaries and the predicate one more. Nesting two
        // short chains keeps the depth low while the count passes 64.
        foreach (int half in new[] { 14, 30, 31, 32, 33 })
        {
            ExprId Chains(ExprId x, ExprId y)
            {
                ExprId left = x, right = y;
                for (int i = 0; i < half / 2; i++)
                {
                    left = w.G(left, w.G(w.Atom(2 + i), x));
                    right = w.G(right, w.G(w.Atom(2 + i), y));
                }
                return w.Apps(w.C("P"), w.G(left, right));
            }
            ExprId function = w.Function(2, Chains(w.V(1), w.V(0)));
            w.Verify(w.Call(function, 2), Chains(w.Atom(0), w.Atom(1)), Chains(w.Atom(1), w.Atom(0)), Chains(w.Atom(0), w.Atom(0)));
        }
    }

    // The domain of a function is compared with the type of its argument without building it. Each
    // shape must accept the type at the call's own values and reject one that differs anywhere.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Nested_domains_accept_only_the_type_at_every_position(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId P(ExprId x) => w.Apps(w.C("P"), x);
        // The last argument counts the binders the variables are written under.
        var shapes = new Func<Func<int, ExprId>, Func<int, ExprId>, ExprId>[]
        {
            (r, _) => P(w.G(r(0), w.G(r(1)))),
            (r, _) => P(w.G(w.G(w.G(r(0), w.Atom(7)), r(1)), w.G(r(1)), w.G(r(0), r(0), w.G(r(1))))),
            (r, s) => w.Pi(P(w.G(r(0))), P(w.G(s(1), s(0)))),
            (r, s) => w.Apps(w.C("S"), w.Pi(P(r(0)), P(w.G(w.G(s(1)))))),
            (r, s) => w.Pi(P(r(1)), w.Apps(w.C("S"), w.Pi(P(w.G(s(0))), P(w.Atom(7))))),
            (r, _) => P(w.G(r(0), w.G(r(1), w.G(r(0), w.G(r(1), w.G(r(0), w.G(r(1), w.G(r(0), r(1))))))))),
        };
        ExprId other = w.Atom(Atoms - 1);
        foreach (var shape in shapes)
        {
            // f : (x y : T) -> D x y -> P (g2 x y)
            string name = "h" + Array.IndexOf(shapes, shape);
            w.Axiom(name, w.Arrow(2, w.Pi(shape(i => w.V(1 - i), i => w.V(2 - i)), P(w.G(w.V(2), w.V(1))))));
            ExprId At(int i) => w.Atom(i);
            ExprId right = P(w.G(w.Atom(0), w.Atom(1)));
            // Reads are numbered as written. Read k is the one that differs.
            ExprId Domain(int k, out int reads)
            {
                int seen = 0;
                ExprId Read(int i) => seen++ == k ? other : At(i);
                ExprId type = shape(Read, Read);
                reads = seen;
                return type;
            }
            ExprId good = Domain(-1, out int count);
            ExprId Give(string argument, ExprId type)
            {
                w.Axiom(argument, type);
                return w.Apps(w.C(name), w.Atom(0), w.Atom(1), w.C(argument));
            }
            ExprId accepted = Give(name + "good", good);
            w.Define(right, accepted);
            for (int k = 0; k < count; k++)
            {
                ExprId rejected = Give(name + "bad" + k, Domain(k, out _));
                Assert.Throws<TypeCheckException>(() => w.Define(right, rejected));
            }
            w.Define(right, accepted);
            Assert.Throws<TypeCheckException>(() => w.Define(right, w.Apps(w.C(name), w.Atom(1), w.Atom(0), w.C(name + "good"))));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Domains_headed_by_a_variable_follow_its_value(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId P(ExprId x) => w.Apps(w.C("P"), x);
        // f : (k : T -> T -> T) -> (x : T) -> P (g1 (k x (g1 x))) -> P x
        w.Axiom("f", w.Pi(w.Arrow(2, w.T), w.Pi(w.T, w.Pi(
            P(w.G(w.Apps(w.V(1), w.V(0), w.G(w.V(0))))), P(w.V(1))))));
        ExprId x = w.Atom(0), a = w.Atom(1), b = w.Atom(2), right = P(x);
        int serial = 0;
        void Check(ExprId k, ExprId instance, bool accepted)
        {
            string e = "e" + serial++;
            w.Axiom(e, P(w.G(instance)));
            ExprId call = w.Apps(w.C("f"), k, x, w.C(e));
            if (accepted) w.Define(right, call);
            else Assert.Throws<TypeCheckException>(() => w.Define(right, call));
        }

        // A constant, constants already applied to one and to two arguments, and functions.
        Check(w.C("g2"), w.G(x, w.G(x)), true);
        Check(w.C("g2"), w.G(x, w.G(a)), false);
        Check(w.C("g2"), w.G(a, w.G(x)), false);
        Check(w.C("g2"), w.G(a, x, w.G(x)), false);
        Check(w.Apps(w.C("g3"), a), w.G(a, x, w.G(x)), true);
        Check(w.Apps(w.C("g3"), a), w.G(b, x, w.G(x)), false);
        Check(w.Apps(w.C("g3"), a), w.G(a, b, w.G(x)), false);
        Check(w.Apps(w.C("g3"), a), w.G(x, w.G(x)), false);
        Check(w.Apps(w.C("g4"), a, b), w.G(a, b, x, w.G(x)), true);
        Check(w.Apps(w.C("g4"), a, b), w.G(a, a, x, w.G(x)), false);
        Check(w.Apps(w.C("g4"), a, b), w.G(a, b, x, w.G(b)), false);
        Check(w.Lam(w.Lam(w.V(0))), w.G(x), true);
        Check(w.Lam(w.Lam(w.V(0))), x, false);
        Check(w.Lam(w.Lam(w.V(1))), x, true);
        Check(w.Lam(w.Lam(w.G(w.V(0), w.V(1)))), w.G(w.G(x), x), true);
        Check(w.Lam(w.Lam(w.G(w.V(0), w.V(1)))), w.G(x, w.G(x)), false);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Universe_levels_in_nested_domains_are_compared(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        LevelArena levels = w.Arena.Levels;
        NameId u = w.Names.FromParts("u"), v = w.Names.FromParts("v");
        LevelId pu = levels.Param(u), pv = levels.Param(v);
        LevelId zero = levels.Literal(0), one = levels.Literal(1), two = levels.Literal(2);
        ExprId K(ExprId sort, LevelId l) => w.Arena.App(w.Arena.Const(w.Names.FromParts("K"), [l]), sort);
        ExprId N(LevelId l, LevelId r) => w.Arena.Const(w.Names.FromParts("N"), [l, r]);
        // K.{u} : Sort (u+1) -> T and N.{u, v} : T. A sort's own level is one lower than its type's.
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.Names.FromParts("K"), [u], w.Pi(w.Arena.Sort(levels.Succ(pu)), w.T), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.Names.FromParts("N"), [u, v], w.T, null);
        ExprId P(ExprId x) => w.Apps(w.C("P"), x);
        ExprId Sort(LevelId l) => w.Arena.Sort(l);
        // Sorts as a parameter, its successor, a maximum and a constant, below an application and an arrow.
        ExprId Domain(LevelId a, LevelId b, LevelId list) => P(w.G(
            K(Sort(a), a), K(Sort(levels.Succ(a)), levels.Succ(a)),
            K(Sort(levels.Max(a, b)), levels.Max(a, b)), K(Sort(one), one),
            K(w.Pi(Sort(a), w.T), a), w.G(N(list, b))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.Names.FromParts("f"), [u, v],
            w.Pi(w.T, w.Pi(Domain(pu, pv, pu), P(w.V(1)))), null);
        ExprId right = P(w.Atom(0));
        int serial = 0;
        void Check(LevelId a, LevelId b, ExprId type, bool accepted)
        {
            NameId e = w.Names.FromParts("e" + serial++);
            w.Tc.AddDeclaration(ConstantKind.Axiom, e, [u, v], type, null);
            ExprId call = w.Apps(w.Arena.Const(w.Names.FromParts("f"), [a, b]), w.Atom(0), w.Arena.Const(e, [pu, pv]));
            void Add() => w.Tc.AddDeclaration(ConstantKind.Definition, w.Names.FromParts("c" + serial++), [u, v], right, call);
            if (accepted) Add();
            else Assert.Throws<TypeCheckException>(Add);
        }

        LevelId[] choices = [zero, one, two, pu, pv, levels.Succ(pv), levels.Max(pu, pv)];
        foreach (LevelId a in choices)
            foreach (LevelId b in new[] { zero, pv })
            {
                Check(a, b, Domain(a, b, a), true);
                Check(a, b, Domain(a, b, levels.Succ(a)), false);
                Check(a, b, Domain(levels.Succ(a), b, a), false);
                Check(a, b, Domain(a, levels.Succ(levels.Succ(levels.Succ(b))), a), false);
            }
        // Equal levels written differently still agree, which only conversion decides.
        Check(levels.Max(pv, pu), zero, Domain(levels.Max(pu, pv), zero, levels.Max(pu, pv)), true);
    }

    [Fact]
    public void A_running_plan_survives_a_move_of_the_operation_table()
    {
        const int depth = 14, leaves = 1 << depth, copies = 12;
        var w = new World(useValueChecker: true);
        ExprId Code(int i)
        {
            ExprId code = w.Atom(2);
            for (int bit = 0; bit < depth; bit++) code = w.G(w.Atom(i >> bit & 1), code);
            return code;
        }
        ExprId Tree(int from, int count) => count == 1
            ? w.G(w.V(0), Code(from))
            : w.G(Tree(from, count / 2), Tree(from + count / 2, count - count / 2));
        ExprId tree = w.Lam(Tree(0, leaves));

        // f : (h : T -> T) -> (x0 ... x11 : T) -> P (g12 (h x0) ... (h x11)). The body of h is
        // evaluated so often within one run that all parts of it that fit into a plan get one.
        ExprId Applied(ExprId h, Func<int, ExprId> read)
        {
            var args = new ExprId[copies];
            for (int i = 0; i < copies; i++) args[i] = w.Arena.App(h, read(i));
            return w.Apps(w.C("P"), w.G(args));
        }
        w.Axiom("f", w.Pi(w.Arrow(1, w.T), w.Arrow(copies, Applied(w.V(copies), i => w.V(copies - 1 - i)))));
        ExprId value = w.Call(w.Arena.App(w.C("f"), tree), copies);
        ExprId right = Applied(tree, w.Atom);
        ExprId wrong = Applied(tree, i => w.Atom(i == copies - 1 ? 0 : i));

        FieldInfo table = typeof(ValueChecker).GetField("_teleOps", BindingFlags.Instance | BindingFlags.NonPublic)!;
        w.Define(w.Pi(w.T, w.T), w.Lam(w.V(0)));
        object before = table.GetValue(w.Tc.ValueCheckerForTesting!)!;
        w.Define(right, value);
        Assert.NotSame(before, table.GetValue(w.Tc.ValueCheckerForTesting!)!);
        Assert.Throws<TypeCheckException>(() => w.Define(wrong, value));
        w.Define(right, value);
    }
}
