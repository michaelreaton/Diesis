// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Text;
using Diesis.Ref;

namespace Diesis.Tests;

// The term generator behind RandomizedDifferentialTests: a seeded generator of terms that are
// well typed by construction over a small fixed environment, and of single mutations of them.
//
// Terms are generated as a small syntax tree of their own (Tm) and only then built in an arena.
// A binder carries a number and a variable names its binder's number, so the generator never
// lifts or substitutes anything itself: the same tree is valid under any further binders, and
// every de Bruijn index, every lifting and every substitution in a test is the work of the two
// checkers being compared and of nobody else. The tree also prints as readable text, belongs to
// no arena, and so can be rebuilt in a second, fresh checker.

/// <summary>A deterministic generator of pseudo-random numbers (SplitMix64) owned by the tests.</summary>
internal sealed class DiffRng(ulong seed)
{
    private ulong _state = seed;

    /// <summary>A seed for one case, from the run's seed, the family of the case and its index.</summary>
    public static ulong Mix(ulong seed, ulong family, ulong index)
        => Finish(Finish(seed + (0x9E3779B97F4A7C15UL * (family + 1))) ^ (0xD1B54A32D192ED03UL * (index + 1)));

    private static ulong Finish(ulong z)
    {
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBUL;
        return z ^ (z >> 31);
    }

    public ulong NextBits()
    {
        _state += 0x9E3779B97F4A7C15UL;
        return Finish(_state);
    }

    /// <summary>A number in <c>[0, bound)</c>.</summary>
    public int Next(int bound) => (int)(NextBits() % (ulong)bound);

    public bool Chance(int percent) => Next(100) < percent;

    public T Pick<T>(IReadOnlyList<T> items) => items[Next(items.Count)];
}

/// <summary>A universe level, as the generator writes it.</summary>
internal abstract record Lv
{
    public sealed record Zero : Lv;

    public sealed record Succ(Lv Of) : Lv;

    public sealed record Max(Lv Left, Lv Right) : Lv;

    public sealed record IMax(Lv Left, Lv Right) : Lv;

    public sealed record Param(string Name) : Lv;

    public static readonly Lv L0 = new Zero();
    public static readonly Lv L1 = new Succ(L0);
    public static readonly Lv L2 = new Succ(L1);

    public static Lv S(Lv of) => new Succ(of);

    public static Lv P(string name) => new Param(name);

    public static Lv M(Lv left, Lv right) => new Max(left, right);

    /// <summary>The level's value, when it mentions no parameter.</summary>
    public bool TryEval(out int value)
    {
        switch (this)
        {
            case Zero:
                value = 0;
                return true;
            case Succ s when s.Of.TryEval(out int of):
                value = of + 1;
                return true;
            case Max m when m.Left.TryEval(out int l) && m.Right.TryEval(out int r):
                value = Math.Max(l, r);
                return true;
            case IMax m when m.Left.TryEval(out int l) && m.Right.TryEval(out int r):
                value = r == 0 ? 0 : Math.Max(l, r);
                return true;
            default:
                value = 0;
                return false;
        }
    }

    /// <summary>Whether the level is at least one whatever its parameters are, as far as its shape shows.</summary>
    public bool AtLeastOne => this switch
    {
        Succ => true,
        Max m => m.Left.AtLeastOne || m.Right.AtLeastOne,
        IMax m => m.Right.AtLeastOne,
        _ => false,
    };

    /// <summary>The level with its parameters replaced.</summary>
    public Lv Subst(IReadOnlyDictionary<string, Lv> map) => this switch
    {
        Succ s => new Succ(s.Of.Subst(map)),
        Max m => new Max(m.Left.Subst(map), m.Right.Subst(map)),
        IMax m => new IMax(m.Left.Subst(map), m.Right.Subst(map)),
        Param p => map.TryGetValue(p.Name, out Lv? to) ? to : this,
        _ => this,
    };

    public string Render() => this switch
    {
        Zero => "0",
        Succ when TryEval(out int n) => n.ToString(System.Globalization.CultureInfo.InvariantCulture),
        Succ s => $"({s.Of.Render()}+1)",
        Max m => $"(max {m.Left.Render()} {m.Right.Render()})",
        IMax m => $"(imax {m.Left.Render()} {m.Right.Render()})",
        Param p => p.Name,
        _ => throw new InvalidOperationException("Unknown level."),
    };
}

/// <summary>A term, as the generator writes it. Variables name the number of their binder.</summary>
internal abstract record Tm
{
    public sealed record Var(int Id) : Tm;

    /// <summary>A bound variable with no binder: index <c>Beyond</c> past the outermost one in scope.</summary>
    public sealed record Loose(int Beyond) : Tm;

    public sealed record Const(string Name, Lv[] Levels) : Tm;

    public sealed record App(Tm Fn, Tm Arg) : Tm;

    public sealed record Lam(int Id, Tm Dom, Tm Body) : Tm;

    public sealed record Pi(int Id, Tm Dom, Tm Body) : Tm;

    public sealed record Let(int Id, Tm Type, Tm Value, Tm Body) : Tm;

    public sealed record Proj(string Struct, int Index, Tm Of) : Tm;

    public sealed record Lit(ulong Value) : Tm;

    public sealed record Sort(Lv Level) : Tm;

    public static Tm C(string name, params Lv[] levels) => new Const(name, levels);

    public static Tm N(int value) => new Lit((ulong)value);

    public static Tm Ap(Tm fn, params Tm[] args)
    {
        foreach (Tm arg in args) fn = new App(fn, arg);
        return fn;
    }

    /// <summary>The children of a node, in the one order every traversal here uses.</summary>
    public Tm[] Children() => this switch
    {
        App a => [a.Fn, a.Arg],
        Lam l => [l.Dom, l.Body],
        Pi p => [p.Dom, p.Body],
        Let l => [l.Type, l.Value, l.Body],
        Proj p => [p.Of],
        _ => [],
    };

    /// <summary>The same node over other children, given in the order of <see cref="Children"/>.</summary>
    public Tm WithChildren(Tm[] children) => this switch
    {
        App => new App(children[0], children[1]),
        Lam l => new Lam(l.Id, children[0], children[1]),
        Pi p => new Pi(p.Id, children[0], children[1]),
        Let l => new Let(l.Id, children[0], children[1], children[2]),
        Proj p => new Proj(p.Struct, p.Index, children[0]),
        _ => this,
    };

    /// <summary>The number of the binder a node introduces over its last child, or -1.</summary>
    public int BinderId => this switch
    {
        Lam l => l.Id,
        Pi p => p.Id,
        Let l => l.Id,
        _ => -1,
    };

    public int Size()
    {
        int size = 1;
        foreach (Tm child in Children()) size += child.Size();
        return size;
    }

    public string Render()
    {
        var text = new StringBuilder();
        Write(text, this, atom: false);
        return text.ToString();
    }

    private static void Write(StringBuilder text, Tm term, bool atom)
    {
        switch (term)
        {
            case Var v:
                text.Append('x').Append(v.Id);
                break;
            case Loose l:
                text.Append("#loose").Append(l.Beyond);
                break;
            case Const c:
                text.Append(c.Name);
                if (c.Levels.Length > 0)
                {
                    text.Append(".{");
                    for (int i = 0; i < c.Levels.Length; i++)
                        text.Append(i > 0 ? ", " : "").Append(c.Levels[i].Render());
                    text.Append('}');
                }

                break;
            case App:
            {
                var args = new List<Tm>();
                Tm head = term;
                while (head is App a)
                {
                    args.Add(a.Arg);
                    head = a.Fn;
                }

                if (atom) text.Append('(');
                Write(text, head, atom: true);
                for (int i = args.Count - 1; i >= 0; i--)
                {
                    text.Append(' ');
                    Write(text, args[i], atom: true);
                }

                if (atom) text.Append(')');
                break;
            }
            case Lam l:
                text.Append("(fun (x").Append(l.Id).Append(" : ");
                Write(text, l.Dom, atom: false);
                text.Append(") => ");
                Write(text, l.Body, atom: false);
                text.Append(')');
                break;
            case Pi p:
                text.Append("((x").Append(p.Id).Append(" : ");
                Write(text, p.Dom, atom: false);
                text.Append(") -> ");
                Write(text, p.Body, atom: false);
                text.Append(')');
                break;
            case Let l:
                text.Append("(let x").Append(l.Id).Append(" : ");
                Write(text, l.Type, atom: false);
                text.Append(" := ");
                Write(text, l.Value, atom: false);
                text.Append("; ");
                Write(text, l.Body, atom: false);
                text.Append(')');
                break;
            case Proj p:
                Write(text, p.Of, atom: true);
                text.Append(".[").Append(p.Struct).Append('.').Append(p.Index).Append(']');
                break;
            case Lit l:
                text.Append(l.Value);
                break;
            case Sort s:
                text.Append(atom ? "(Sort " : "Sort ").Append(s.Level.Render()).Append(atom ? ")" : "");
                break;
            default:
                throw new InvalidOperationException("Unknown term.");
        }
    }
}

/// <summary>Binders that number themselves, for writing terms as functions of their variable.</summary>
internal sealed class TmBinders(int first)
{
    private int _next = first;

    public int Fresh() => _next++;

    public Tm Lam(Tm dom, Func<Tm, Tm> body)
    {
        int id = _next++;
        return new Tm.Lam(id, dom, body(new Tm.Var(id)));
    }

    public Tm Pi(Tm dom, Func<Tm, Tm> body)
    {
        int id = _next++;
        return new Tm.Pi(id, dom, body(new Tm.Var(id)));
    }

    public Tm Arrow(Tm from, Tm to) => Pi(from, _ => to);
}

/// <summary>
/// One arena, one environment, the production checker and the reference checker over them, with
/// the fixed environment the generator's terms are written in already declared.
/// </summary>
/// <remarks>
/// Every declaration goes in through the production checker's own entry points, so the
/// environment is one it accepted. What is in it, and why:
/// <list type="bullet">
/// <item><c>Nat</c> and <c>Bool</c> as the built-ins, with <c>pred add sub mul beq ble</c>, so that
/// the production checker computes on numerals where the reference checker unfolds recursors;</item>
/// <item><c>Pair.{u,v}</c> (a structure with parameters, for projections and structure eta),
/// <c>One</c> (unit-like), <c>Lst.{u}</c> (a recursive field), <c>Box.{u}</c> (a structure whose
/// field has a type that names the universe parameter), <c>Vec</c> (an index and a recursive
/// field), <c>Sig</c> (a field whose type depends on an earlier field), <c>Eq.{u}</c> (K),
/// <c>True</c> and <c>And</c> (proofs), <c>Even</c> with <c>Odd</c> (a mutual family) and
/// <c>Tree</c> with <c>node : Lst Tree → Tree</c> (a nested one), and the four quotient
/// constants;</item>
/// <item>axioms for opaque values of several types, including a structure, a unit-like type, two
/// proofs of one proposition and an equation between two different constants;</item>
/// <item>universe-polymorphic definitions whose bodies call each other at levels written with the
/// caller's own parameter names (<c>pid2.{u}</c> calls <c>pid.{max u 1}</c>, <c>prev.{u,v}</c>
/// calls <c>ptw.{v,u}</c>, <c>pswap</c> declares its parameters as <c>v, u</c>), and a chain of
/// definitions of different heights (<c>two d1 d2 d3 double</c>).</item>
/// </list>
/// Recursors eliminate into a universe parameter named <c>u</c>, <c>v</c> or <c>w</c>, the names
/// the definitions and the generated declarations use for their own parameters.
/// </remarks>
internal sealed class DiffWorld
{
    private readonly Dictionary<string, NameId> _names = new(StringComparer.Ordinal);
    private readonly List<int> _scope = [];
    private readonly TmBinders _b = new(1 << 28);

    public NameTable Names { get; } = new();
    public LevelArena Levels { get; } = new();
    public ExprArena Arena { get; }
    public Env Env { get; } = new();
    public TypeChecker Tc { get; }
    public RefChecker Ref { get; }

    public DiffWorld(int runTerms = 0, bool useValueChecker = true)
    {
        Arena = new ExprArena(Levels);
        Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
        DeclareBase();
        Tc.RunTerms = runTerms;
        if (useValueChecker && runTerms == 0) Tc.ValueSessionBudget = 0;
        Ref = new RefChecker(Env, Arena, Tc);
    }

    public NameId Name(string dotted)
    {
        if (!_names.TryGetValue(dotted, out NameId id))
        {
            id = Names.FromParts(dotted.Split('.'));
            _names[dotted] = id;
        }

        return id;
    }

    public NameId[] NamesOf(string[] dotted)
    {
        var ids = new NameId[dotted.Length];
        for (int i = 0; i < dotted.Length; i++) ids[i] = Name(dotted[i]);
        return ids;
    }

    public LevelId Level(Lv level) => level switch
    {
        Lv.Zero => LevelArena.Zero,
        Lv.Succ s => Levels.Succ(Level(s.Of)),
        Lv.Max m => Levels.Max(Level(m.Left), Level(m.Right)),
        Lv.IMax m => Levels.IMax(Level(m.Left), Level(m.Right)),
        Lv.Param p => Levels.Param(Name(p.Name)),
        _ => throw new InvalidOperationException("Unknown level."),
    };

    /// <summary>Builds a closed tree in this world's arena.</summary>
    public ExprId Compile(Tm term)
    {
        if (_scope.Count != 0) throw new InvalidOperationException("A term is already being built.");
        return Build(term);
    }

    /// <summary>
    /// Builds a tree whose variables may name <paramref name="outer"/>, binders that are not
    /// part of it: they become loose bound variables, the last of them index zero.
    /// </summary>
    public ExprId CompileUnder(Tm term, ReadOnlySpan<int> outer)
    {
        if (_scope.Count != 0) throw new InvalidOperationException("A term is already being built.");
        _scope.AddRange(outer);
        try { return Build(term); }
        finally { _scope.Clear(); }
    }

    private ExprId Build(Tm term)
    {
        switch (term)
        {
            case Tm.Var v:
            {
                int at = _scope.LastIndexOf(v.Id);
                if (at < 0)
                    throw new InvalidOperationException($"The generator used x{v.Id} outside its binder.");
                return Arena.BVar((uint)(_scope.Count - 1 - at));
            }
            case Tm.Loose l:
                return Arena.BVar((uint)(_scope.Count + l.Beyond));
            case Tm.Const c:
            {
                var levels = new LevelId[c.Levels.Length];
                for (int i = 0; i < levels.Length; i++) levels[i] = Level(c.Levels[i]);
                return Arena.Const(Name(c.Name), levels);
            }
            case Tm.App a:
                return Arena.App(Build(a.Fn), Build(a.Arg));
            case Tm.Lam l:
            {
                ExprId dom = Build(l.Dom);
                return Arena.Lam(Name("x"), dom, Under(l.Id, l.Body));
            }
            case Tm.Pi p:
            {
                ExprId dom = Build(p.Dom);
                return Arena.Forall(Name("x"), dom, Under(p.Id, p.Body));
            }
            case Tm.Let l:
            {
                ExprId type = Build(l.Type);
                ExprId value = Build(l.Value);
                return Arena.Let(Name("x"), type, value, Under(l.Id, l.Body));
            }
            case Tm.Proj p:
                return Arena.Proj(Name(p.Struct), (uint)p.Index, Build(p.Of));
            case Tm.Lit l:
                return Arena.NatLit(l.Value);
            case Tm.Sort s:
                return Arena.Sort(Level(s.Level));
            default:
                throw new InvalidOperationException("Unknown term.");
        }
    }

    private ExprId Under(int binder, Tm body)
    {
        _scope.Add(binder);
        try { return Build(body); }
        finally { _scope.RemoveAt(_scope.Count - 1); }
    }

    // ---- the fixed environment -------------------------------------------

    private void Axiom(string name, Tm type)
        => Tc.AddDeclaration(ConstantKind.Axiom, Name(name), [], Compile(type), null);

    private void Axiom(string name, string[] levelParams, Tm type)
        => Tc.AddDeclaration(ConstantKind.Axiom, Name(name), NamesOf(levelParams), Compile(type), null);

    private void Define(string name, string[] levelParams, Tm type, Tm value)
        => Tc.AddDeclaration(ConstantKind.Definition, Name(name), NamesOf(levelParams), Compile(type), Compile(value));

    private void Inductive(
        string name, string[] levelParams, Tm type, uint numParams, uint numIndices, params (string Name, Tm Type)[] ctors)
    {
        var declared = new ConstructorDecl[ctors.Length];
        for (int i = 0; i < ctors.Length; i++)
            declared[i] = new ConstructorDecl(Name(ctors[i].Name), Compile(ctors[i].Type));
        Tc.AddInductive(
            new InductiveDecl(Name(name), NamesOf(levelParams), Compile(type), numParams, numIndices, declared),
            Name(name + ".rec"));
    }

    private void Family(string[] names, Tm type, (string Name, Tm Type)[][] ctors)
    {
        var members = new InductiveDecl[names.Length];
        var recursors = new NameId[names.Length];
        for (int i = 0; i < names.Length; i++)
        {
            var declared = new ConstructorDecl[ctors[i].Length];
            for (int j = 0; j < declared.Length; j++)
                declared[j] = new ConstructorDecl(Name(ctors[i][j].Name), Compile(ctors[i][j].Type));
            members[i] = new InductiveDecl(Name(names[i]), [], Compile(type), 0, 0, declared);
            recursors[i] = Name(names[i] + ".rec");
        }

        Tc.AddInductiveFamily(members, recursors, k => Name($"{names[0]}.rec_{k}"));
    }

    private void DeclareBase()
    {
        TmBinders b = _b;
        Lv u = Lv.P("u"), v = Lv.P("v");
        Lv one = Lv.L1;
        Tm prop = new Tm.Sort(Lv.L0), type = new Tm.Sort(one);
        Tm sortU = new Tm.Sort(u), sortV = new Tm.Sort(v);
        string[] none = [], justU = ["u"], uv = ["u", "v"];

        Tc.MotiveUniverse = Name("u");
        TestBuiltins.Reserve(Names, Arena, Tc)
            .AddNat().AddBool().AddPred().AddAdd().AddSub().AddMul().AddBeq().AddBle();
        Tm nat = Tm.C("Nat");

        Axiom("A", type);
        Tm a = Tm.C("A");
        Axiom("a0", a);
        Axiom("a1", a);
        Axiom("fA", b.Arrow(a, a));
        Axiom("gA", b.Arrow(a, b.Arrow(a, a)));
        Axiom("P", b.Arrow(a, prop));
        Axiom("pa1", Tm.Ap(Tm.C("P"), Tm.C("a0")));
        Axiom("pa2", Tm.Ap(Tm.C("P"), Tm.C("a0")));

        Inductive("One", none, type, 0, 0, ("One.unit", Tm.C("One")));
        Inductive("One2", none, type, 0, 0, ("One2.unit", Tm.C("One2")));
        Inductive("True", none, prop, 0, 0, ("True.intro", Tm.C("True")));
        Inductive("And", none, b.Arrow(prop, b.Arrow(prop, prop)), 2, 0,
            ("And.intro", b.Pi(prop, p => b.Pi(prop, q =>
                b.Arrow(p, b.Arrow(q, Tm.Ap(Tm.C("And"), p, q)))))));

        Tc.MotiveUniverse = Name("w");
        Tm PairOf(Lv l1, Lv l2, Tm x, Tm y) => Tm.Ap(Tm.C("Pair", l1, l2), x, y);
        Inductive("Pair", uv,
            b.Arrow(sortU, b.Arrow(sortV, new Tm.Sort(Lv.M(one, Lv.M(u, v))))), 2, 0,
            ("Pair.mk", b.Pi(sortU, al => b.Pi(sortV, be =>
                b.Arrow(al, b.Arrow(be, PairOf(u, v, al, be)))))));

        Tc.MotiveUniverse = Name("v");
        Tm LstOf(Tm x) => Tm.Ap(Tm.C("Lst", u), x);
        Inductive("Lst", justU, b.Arrow(sortU, new Tm.Sort(Lv.M(one, u))), 1, 0,
            ("Lst.nil", b.Pi(sortU, LstOf)),
            ("Lst.cons", b.Pi(sortU, al => b.Arrow(al, b.Arrow(LstOf(al), LstOf(al))))));
        Inductive("Box", justU, b.Arrow(sortU, new Tm.Sort(Lv.M(one, u))), 1, 0,
            ("Box.mk", b.Pi(sortU, al => b.Arrow(LstOf(al), Tm.Ap(Tm.C("Box", u), al)))));
        Inductive("Eq", justU, b.Pi(sortU, al => b.Arrow(al, b.Arrow(al, prop))), 2, 1,
            ("Eq.refl", b.Pi(sortU, al => b.Pi(al, x => Tm.Ap(Tm.C("Eq", u), al, x, x)))));

        Tc.MotiveUniverse = Name("u");
        Tm VecOf(Tm x, Tm n) => Tm.Ap(Tm.C("Vec"), x, n);
        Inductive("Vec", none, b.Arrow(type, b.Arrow(nat, type)), 1, 1,
            ("Vec.nil", b.Pi(type, al => VecOf(al, Tm.C("Nat.zero")))),
            ("Vec.cons", b.Pi(type, al => b.Pi(nat, n =>
                b.Arrow(al, b.Arrow(VecOf(al, n), VecOf(al, Tm.Ap(Tm.C("Nat.succ"), n))))))));
        Inductive("Sig", none, type, 0, 0,
            ("Sig.mk", b.Pi(nat, n => b.Arrow(VecOf(a, n), Tm.C("Sig")))));

        // A mutual family and a nested one. Their recursors take a motive for every member and
        // hand a recursive field to the recursor of the member the field belongs to.
        Tm even = Tm.C("Even"), odd = Tm.C("Odd"), tree = Tm.C("Tree");
        Family(["Even", "Odd"], type,
        [
            [("Even.zero", even), ("Even.succ", b.Arrow(odd, even))],
            [("Odd.succ", b.Arrow(even, odd))],
        ]);
        Family(["Tree"], type, [[("Tree.node", b.Arrow(Tm.Ap(Tm.C("Lst", one), tree), tree))]]);

        var quot = new QuotNames(
            Name("Quot"), Name("Quot.mk"), Name("Quot.lift"), Name("Quot.ind"), Name("Eq"), Name("Eq.refl"));
        Tm Rel(Tm al) => b.Arrow(al, b.Arrow(al, prop));
        Tm QuotOf(Tm al, Tm r) => Tm.Ap(Tm.C("Quot", u), al, r);
        Tc.AddQuot(quot, QuotConstant.Type, quot.Quot, NamesOf(justU),
            Compile(b.Pi(sortU, al => b.Arrow(Rel(al), LeanProfile.Renovated ? new Tm.Sort(Lv.M(one, u)) : sortU))));
        Tc.AddQuot(quot, QuotConstant.Mk, quot.Mk, NamesOf(justU),
            Compile(b.Pi(sortU, al => b.Pi(Rel(al), r => b.Arrow(al, QuotOf(al, r))))));
        Tc.AddQuot(quot, QuotConstant.Lift, quot.Lift, NamesOf(uv),
            Compile(b.Pi(sortU, al => b.Pi(Rel(al), r => b.Pi(sortV, be => b.Pi(b.Arrow(al, be), f =>
                b.Arrow(
                    b.Pi(al, x => b.Pi(al, y => b.Arrow(
                        Tm.Ap(r, x, y), Tm.Ap(Tm.C("Eq", v), be, Tm.Ap(f, x), Tm.Ap(f, y))))),
                    b.Arrow(QuotOf(al, r), be))))))));
        Tc.AddQuot(quot, QuotConstant.Ind, quot.Ind, NamesOf(justU),
            Compile(b.Pi(sortU, al => b.Pi(Rel(al), r => b.Pi(b.Arrow(QuotOf(al, r), prop), be =>
                b.Arrow(
                    b.Pi(al, x => Tm.Ap(be, Tm.Ap(Tm.C("Quot.mk", u), al, r, x))),
                    b.Pi(QuotOf(al, r), q => Tm.Ap(be, q))))))));

        // Universe-polymorphic definitions. Their bodies name each other at levels written with
        // the parameter names of the caller.
        Lv maxU1 = Lv.M(u, one);
        Define("pid", justU,
            b.Pi(sortU, al => b.Arrow(al, al)),
            b.Lam(sortU, al => b.Lam(al, x => x)));
        Define("pid2", justU,
            b.Pi(new Tm.Sort(maxU1), al => b.Arrow(al, al)),
            b.Lam(new Tm.Sort(maxU1), al => b.Lam(al, x => Tm.Ap(Tm.C("pid", maxU1), al, x))));
        Define("pconst", uv,
            b.Pi(sortU, al => b.Pi(sortV, be => b.Arrow(al, b.Arrow(be, al)))),
            b.Lam(sortU, al => b.Lam(sortV, be => b.Lam(al, x => b.Lam(be, _ => x)))));
        Define("pswap", ["v", "u"],
            b.Pi(sortV, al => b.Pi(sortU, be => b.Arrow(al, b.Arrow(be, be)))),
            b.Lam(sortV, al => b.Lam(sortU, be => b.Lam(al, _ => b.Lam(be, y => y)))));
        Define("papp", uv,
            b.Pi(sortU, al => b.Pi(sortV, be => b.Arrow(b.Arrow(al, be), b.Arrow(al, be)))),
            b.Lam(sortU, al => b.Lam(sortV, be => b.Lam(b.Arrow(al, be), f => b.Lam(al, x => Tm.Ap(f, x))))));
        Define("ptw", uv,
            b.Pi(sortU, al => b.Pi(sortV, be => b.Arrow(al, b.Arrow(be, PairOf(u, v, al, be))))),
            b.Lam(sortU, al => b.Lam(sortV, be => b.Lam(al, x => b.Lam(be, y =>
                Tm.Ap(Tm.C("Pair.mk", u, v), al, be, x, y))))));
        Define("prev", uv,
            b.Pi(sortU, al => b.Pi(sortV, be => b.Arrow(al, b.Arrow(be, PairOf(v, u, be, al))))),
            b.Lam(sortU, al => b.Lam(sortV, be => b.Lam(al, x => b.Lam(be, y =>
                Tm.Ap(Tm.C("ptw", v, u), be, al, y, x))))));
        Define("pfst", uv,
            b.Pi(sortU, al => b.Pi(sortV, be => b.Arrow(PairOf(u, v, al, be), al))),
            b.Lam(sortU, al => b.Lam(sortV, be => b.Lam(PairOf(u, v, al, be), p => new Tm.Proj("Pair", 0, p)))));
        Define("psnd", uv,
            b.Pi(sortU, al => b.Pi(sortV, be => b.Arrow(PairOf(u, v, al, be), be))),
            b.Lam(sortU, al => b.Lam(sortV, be => b.Lam(PairOf(u, v, al, be), p =>
                Tm.Ap(Tm.C("Pair.rec", v, u, v), al, be,
                    b.Lam(PairOf(u, v, al, be), _ => be),
                    b.Lam(al, _ => b.Lam(be, y => y)),
                    p)))));
        Define("Endo", justU,
            b.Arrow(sortU, new Tm.Sort(new Lv.IMax(u, u))),
            b.Lam(sortU, al => b.Arrow(al, al)));

        Define("NatAlias", none, type, nat);
        Define("two", none, nat, Tm.N(2));
        Define("d1", none, nat, Tm.C("two"));
        Define("d2", none, nat, Tm.C("d1"));
        Define("d3", none, nat, Tm.C("d2"));
        Define("double", none, b.Arrow(nat, nat), b.Lam(nat, n => Tm.Ap(Tm.C("Nat.add"), n, n)));
        Define("p0", none, PairOf(one, one, nat, a), Tm.Ap(Tm.C("Pair.mk", one, one), nat, a, Tm.N(3), Tm.C("a0")));
        Axiom("pr", PairOf(one, one, nat, a));
        Axiom("un", Tm.C("One"));
        Axiom("un2", Tm.C("One2"));
        Axiom("UTag", justU, type);
        Axiom("UFn", justU, b.Arrow(nat, type));
        Define("UDef", justU, b.Arrow(nat, type), b.Lam(nat, n => Tm.Ap(Tm.C("UFn", u), n)));
        Tc.MotiveUniverse = Name("v");
        Inductive("UBox", justU, type, 0, 0, ("UBox.mk", b.Arrow(Tm.C("UTag", u), Tm.C("UBox", u))));
        Axiom("hEq", Tm.Ap(Tm.C("Eq", one), a, Tm.C("a0"), Tm.C("a1")));
        Tc.AddDeclaration(ConstantKind.Theorem, Name("twoIsTwo"), [],
            Compile(Tm.Ap(Tm.C("Eq", one), nat, Tm.C("d3"), Tm.N(2))),
            Compile(Tm.Ap(Tm.C("Eq.refl", one), nat, Tm.N(2))));
    }
}

internal enum TyKind
{
    Nat, Bool, A, One, Sig, Pair, List, Arrow, Vec, TVar, Eq, True, PA, And, Sort,
}

/// <summary>
/// A type the generator knows how to inhabit. Two with one <see cref="Key"/> are the same type;
/// the term that denotes a type is written afresh each time it is needed, often as a redex.
/// </summary>
internal sealed class Ty
{
    private Ty(TyKind kind, string key, Lv level)
    {
        Kind = kind;
        Key = key;
        Level = level;
    }

    public TyKind Kind { get; }
    public string Key { get; }

    /// <summary>The universe the type lives in.</summary>
    public Lv Level { get; }

    public Ty? X { get; private init; }
    public Ty? Y { get; private init; }

    /// <summary>The sides of an equation, or the argument of <c>P</c>.</summary>
    public Tm? Left { get; private init; }
    public Tm? Right { get; private init; }

    /// <summary>The length of a vector, or the binder a type variable names.</summary>
    public int N { get; private init; }

    /// <summary>For <c>Sort l</c>, the level <c>l</c>.</summary>
    public Lv? Of { get; private init; }

    public bool IsProp => Kind is TyKind.Eq or TyKind.True or TyKind.PA or TyKind.And;

    /// <summary>Whether the type mentions a term, which only its own scope can state.</summary>
    public bool HasTerms
        => Kind is TyKind.Eq or TyKind.PA || (X?.HasTerms ?? false) || (Y?.HasTerms ?? false);

    /// <summary>Whether the type names a type variable, which only that variable's scope can state.</summary>
    public bool NamesVariable
        => Kind is TyKind.TVar || (X?.NamesVariable ?? false) || (Y?.NamesVariable ?? false);

    public static readonly Ty Nat = new(TyKind.Nat, "Nat", Lv.L1);
    public static readonly Ty Bool = new(TyKind.Bool, "Bool", Lv.L1);
    public static readonly Ty A = new(TyKind.A, "A", Lv.L1);
    public static readonly Ty One = new(TyKind.One, "One", Lv.L1);
    public static readonly Ty Sig = new(TyKind.Sig, "Sig", Lv.L1);
    public static readonly Ty True = new(TyKind.True, "True", Lv.L0);
    public static readonly Ty PA = new(TyKind.PA, "P a0", Lv.L0) { Left = Tm.C("a0") };

    public static Ty Pair(Ty x, Ty y)
        => new(TyKind.Pair, $"Pair({x.Key},{y.Key})", Lv.M(Lv.L1, Lv.M(x.Level, y.Level))) { X = x, Y = y };

    public static Ty List(Ty x) => new(TyKind.List, $"Lst({x.Key})", Lv.M(Lv.L1, x.Level)) { X = x };

    public static Ty Arrow(Ty x, Ty y)
        => new(TyKind.Arrow, $"({x.Key}->{y.Key})", new Lv.IMax(x.Level, y.Level)) { X = x, Y = y };

    public static Ty Vec(Ty x, int n) => new(TyKind.Vec, $"Vec({x.Key},{n})", Lv.L1) { X = x, N = n };

    public static Ty TVar(int binder, Lv level) => new(TyKind.TVar, $"t{binder}", level) { N = binder };

    public static Ty Eq(Ty x, Tm left, Tm right, int serial)
        => new(TyKind.Eq, $"Eq#{serial}", Lv.L0) { X = x, Left = left, Right = right };

    public static Ty And(Ty x, Ty y) => new(TyKind.And, $"And({x.Key},{y.Key})", Lv.L0) { X = x, Y = y };

    public static Ty Sort(Lv of) => new(TyKind.Sort, $"Sort({of.Render()})", Lv.S(of)) { Of = of };

    /// <summary>
    /// The type with its type variables and universe parameters replaced. Types that mention
    /// terms are left alone.
    /// </summary>
    public Ty Subst(IReadOnlyDictionary<int, Ty> types, IReadOnlyDictionary<string, Lv> levels) => Kind switch
    {
        TyKind.TVar => types.TryGetValue(N, out Ty? to) ? to : TVar(N, Level.Subst(levels)),
        TyKind.Pair => Pair(X!.Subst(types, levels), Y!.Subst(types, levels)),
        TyKind.List => List(X!.Subst(types, levels)),
        TyKind.Arrow => Arrow(X!.Subst(types, levels), Y!.Subst(types, levels)),
        TyKind.Vec => Vec(X!.Subst(types, levels), N),
        TyKind.Sort => Sort(Of!.Subst(levels)),
        _ => this,
    };
}

/// <summary>One binder of a generated declaration's telescope.</summary>
/// <param name="Pattern">
/// For a type variable, the shape of its universe over <paramref name="LevelParam"/>: 1 for
/// <c>Sort p</c>, 2 for <c>Sort (p+1)</c>, 3 for <c>Sort (max p 1)</c>, 4 for <c>Sort 1</c>. Zero for
/// an ordinary variable.
/// </param>
internal sealed record TeleEntry(int Id, Ty Type, string? LevelParam, int Pattern);

/// <summary>A generated declaration that later ones may name.</summary>
internal sealed record PoolDecl(string Name, string[] LevelParams, TeleEntry[] Tele, Ty Result);

/// <summary>A generated declaration: what is handed to the checkers.</summary>
internal sealed record PlannedDecl(
    string Name, string[] LevelParams, ConstantKind Kind, ReducibilityKind Reducibility,
    Tm Type, Tm Value, string? Mutation);

/// <summary>
/// The generator: terms of a given type in a context of typed variables, well typed by
/// construction.
/// </summary>
internal sealed class DiffGen
{
    private readonly record struct Local(int Id, Ty Type);

    private static readonly Ty[] SideTypes = [Ty.Nat, Ty.Bool, Ty.A, Ty.One];
    private static readonly Ty[] VecElements = [Ty.A, Ty.Nat, Ty.Bool];

    private readonly DiffRng _rng;
    private readonly List<Local> _ctx = [];
    private readonly List<PoolDecl> _pool = [];
    private string[] _levelParams;
    private int _next;

    public DiffGen(DiffRng rng, string[] levelParams, IEnumerable<PoolDecl>? pool = null)
    {
        _rng = rng;
        _levelParams = levelParams;
        if (pool is not null) _pool.AddRange(pool);
    }

    public IReadOnlyList<PoolDecl> Pool => _pool;

    // ---- binders ---------------------------------------------------------

    private Tm Bind(Ty? local, Func<int, Tm> make)
    {
        int id = _next++;
        if (local is null) return make(id);
        _ctx.Add(new Local(id, local));
        try { return make(id); }
        finally { _ctx.RemoveAt(_ctx.Count - 1); }
    }

    /// <summary>A lambda. With <paramref name="local"/> given, its variable is in scope while the body is made.</summary>
    private Tm Lam(Tm dom, Ty? local, Func<Tm, Tm> body)
        => Bind(local, id => new Tm.Lam(id, dom, body(new Tm.Var(id))));

    private Tm Let(Tm type, Tm value, Ty? local, Func<Tm, Tm> body)
        => Bind(local, id => new Tm.Let(id, type, value, body(new Tm.Var(id))));

    private Tm Arrow(Tm from, Tm to) => Bind(null, id => new Tm.Pi(id, from, to));

    private Tm T(Ty type) => TypeExpr(type, 2);

    // ---- known values ----------------------------------------------------

    /// <summary>A closed term of type <c>Nat</c> whose value is <paramref name="n"/>.</summary>
    public Tm NatExpr(int n, int fuel)
    {
        if (fuel > 0)
        {
            switch (_rng.Next(10))
            {
                case 0 when n > 0:
                    return Tm.Ap(Tm.C("Nat.succ"), NatExpr(n - 1, fuel - 1));
                case 1:
                {
                    int left = _rng.Next(n + 1);
                    return Tm.Ap(Tm.C("Nat.add"), NatExpr(left, fuel - 1), NatExpr(n - left, fuel - 1));
                }
                case 2:
                {
                    int extra = _rng.Next(3);
                    return Tm.Ap(Tm.C("Nat.sub"), NatExpr(n + extra, fuel - 1), NatExpr(extra, fuel - 1));
                }
                case 3:
                    return Tm.Ap(Tm.C("Nat.pred"), NatExpr(n + 1, fuel - 1));
                case 4 when n % 2 == 0:
                    return Tm.Ap(Tm.C("double"), NatExpr(n / 2, fuel - 1));
                case 5 when n is 4 or 6:
                    return Tm.Ap(Tm.C("Nat.mul"), Tm.N(2), Tm.N(n / 2));
                case 6:
                {
                    // Nat.rec (fun _ => Nat) left (fun _ ih => succ ih) (n - left)
                    int left = _rng.Next(n + 1);
                    return Tm.Ap(Tm.C("Nat.rec", Lv.L1),
                        Lam(Tm.C("Nat"), null, _ => Tm.C("Nat")),
                        NatExpr(left, fuel - 1),
                        Lam(Tm.C("Nat"), null, _ => Lam(Tm.C("Nat"), null, ih => Tm.Ap(Tm.C("Nat.succ"), ih))),
                        NatExpr(n - left, fuel - 1));
                }
                case 7 when n == 3:
                    return new Tm.Proj("Pair", 0, Tm.C("p0"));
                default:
                    break;
            }
        }

        if (n == 0 && _rng.Chance(40)) return Tm.C("Nat.zero");
        if (n == 2 && _rng.Chance(60)) return Tm.C(_rng.Pick(["two", "d1", "d2", "d3"]));
        return Tm.N(n);
    }

    /// <summary>A closed term of type <c>Bool</c> whose value is <paramref name="value"/>.</summary>
    public Tm BoolExpr(bool value, int fuel)
    {
        if (fuel > 0)
        {
            switch (_rng.Next(6))
            {
                case 0:
                {
                    int left = _rng.Next(4);
                    int right = value ? left : left + 1 + _rng.Next(2);
                    return Tm.Ap(Tm.C("Nat.beq"), NatExpr(left, fuel - 1), NatExpr(right, fuel - 1));
                }
                case 1:
                {
                    int left = _rng.Next(4);
                    int right = value ? left + _rng.Next(3) : _rng.Next(left + 1) - 1;
                    if (right < 0) break;
                    return Tm.Ap(Tm.C("Nat.ble"), NatExpr(left, fuel - 1), NatExpr(right, fuel - 1));
                }
                case 2:
                {
                    // Bool.rec takes the case for false first.
                    bool scrutinee = _rng.Chance(50);
                    Tm onFalse = BoolExpr(scrutinee ? !value : value, fuel - 1);
                    Tm onTrue = BoolExpr(scrutinee ? value : !value, fuel - 1);
                    return Tm.Ap(Tm.C("Bool.rec", Lv.L1),
                        Lam(Tm.C("Bool"), null, _ => Tm.C("Bool")), onFalse, onTrue, BoolExpr(scrutinee, fuel - 1));
                }
                default:
                    break;
            }
        }

        return Tm.C(value ? "Bool.true" : "Bool.false");
    }

    // ---- types -----------------------------------------------------------

    private bool Inhabited(Ty type)
    {
        switch (type.Kind)
        {
            case TyKind.TVar:
                return TryVar(type, out _);
            case TyKind.Pair:
            case TyKind.And:
                return Inhabited(type.X!) && Inhabited(type.Y!);
            case TyKind.Arrow:
                _ctx.Add(new Local(-1, type.X!));
                try { return Inhabited(type.Y!); }
                finally { _ctx.RemoveAt(_ctx.Count - 1); }
            case TyKind.Vec:
                return type.N == 0 || Inhabited(type.X!);
            default:
                return true;
        }
    }

    /// <summary>A random type. With <paramref name="inhabited"/>, one the generator can inhabit here.</summary>
    public Ty RandTy(int depth, bool inhabited)
    {
        int r = _rng.Next(100);
        if (depth > 0)
        {
            if (r < 10) return Ty.Pair(RandTy(depth - 1, inhabited), RandTy(depth - 1, inhabited));
            if (r < 16) return Ty.List(RandTy(depth - 1, false));
            if (r < 27) return Ty.Arrow(RandTy(depth - 1, false), RandTy(depth - 1, inhabited));
            if (r < 29) return Ty.And(RandProp(), RandProp());
        }
        else if (r < 29)
        {
            r = 29 + _rng.Next(40);
        }

        if (r < 50) return Ty.Nat;
        if (r < 58) return Ty.Bool;
        if (r < 68) return Ty.A;
        if (r < 72) return Ty.One;
        if (r < 75) return Ty.Sig;
        if (r < 83) return RandProp();
        if (r < 88) return Ty.Vec(_rng.Pick(VecElements), _rng.Next(3));
        if (r < 96)
        {
            var variables = new List<Ty>();
            foreach (Local local in _ctx)
            {
                if (local.Type.Kind != TyKind.Sort) continue;
                Ty variable = Ty.TVar(local.Id, local.Type.Of!);
                if (!inhabited || TryVar(variable, out _)) variables.Add(variable);
            }

            return variables.Count > 0 ? _rng.Pick(variables) : Ty.Nat;
        }

        if (r < 98) return Ty.Sort(Lv.L1);
        if (r < 99 || _levelParams.Length == 0) return Ty.Sort(Lv.L0);
        Lv p = Lv.P(_rng.Pick(_levelParams));
        return Ty.Sort(Lv.S(_rng.Chance(50) ? p : Lv.S(p)));
    }

    private Ty RandProp() => _rng.Next(4) switch
    {
        0 => Ty.True,
        1 => Ty.PA,
        _ => MakeEq(),
    };

    /// <summary>An equation whose two sides are definitionally equal by construction.</summary>
    private Ty MakeEq()
    {
        switch (_rng.Next(3))
        {
            case 0:
            {
                int n = _rng.Next(4);
                Tm left = NatExpr(n, 1);
                return Ty.Eq(Ty.Nat, left, _rng.Chance(40) ? left : NatExpr(n, 2), _next++);
            }
            case 1:
            {
                Tm left = Leaf(Ty.A);
                return Ty.Eq(Ty.A, left, _rng.Chance(50) ? left : Expand(left, Ty.A), _next++);
            }
            default:
            {
                bool value = _rng.Chance(50);
                return Ty.Eq(Ty.Bool, BoolExpr(value, 1), BoolExpr(value, 1), _next++);
            }
        }
    }

    /// <summary>
    /// A term denoting <paramref name="type"/>: its plain form, or with <paramref name="fuel"/>
    /// left sometimes a redex that reduces to it, so that types meet by definitional equality
    /// and not by identity.
    /// </summary>
    public Tm TypeExpr(Ty type, int fuel)
    {
        Tm core = type.Kind switch
        {
            TyKind.Nat => Tm.C("Nat"),
            TyKind.Bool => Tm.C("Bool"),
            TyKind.A => Tm.C("A"),
            TyKind.One => Tm.C("One"),
            TyKind.Sig => Tm.C("Sig"),
            TyKind.True => Tm.C("True"),
            TyKind.PA => Tm.Ap(Tm.C("P"), type.Left!),
            TyKind.Pair => Tm.Ap(Tm.C("Pair", type.X!.Level, type.Y!.Level),
                TypeExpr(type.X, fuel - 1), TypeExpr(type.Y, fuel - 1)),
            TyKind.List => Tm.Ap(Tm.C("Lst", type.X!.Level), TypeExpr(type.X, fuel - 1)),
            TyKind.Arrow => Arrow(TypeExpr(type.X!, fuel - 1), TypeExpr(type.Y!, fuel - 1)),
            TyKind.Vec => Tm.Ap(Tm.C("Vec"), TypeExpr(type.X!, fuel - 1), NatExpr(type.N, fuel > 0 ? 1 : 0)),
            TyKind.TVar => new Tm.Var(type.N),
            TyKind.Eq => Tm.Ap(Tm.C("Eq", type.X!.Level), TypeExpr(type.X, fuel - 1), type.Left!, type.Right!),
            TyKind.And => Tm.Ap(Tm.C("And"), TypeExpr(type.X!, fuel - 1), TypeExpr(type.Y!, fuel - 1)),
            TyKind.Sort => new Tm.Sort(type.Of!),
            _ => throw new InvalidOperationException("Unknown type."),
        };

        return fuel > 0 && _rng.Chance(18) ? WrapType(core, type) : core;
    }

    private Tm WrapType(Tm core, Ty type)
    {
        Lv s = type.Level;
        Tm sort = new Tm.Sort(s);
        switch (_rng.Next(7))
        {
            case 0:
                return Tm.Ap(Tm.C("pid", Lv.S(s)), sort, core);
            case 1:
                return Tm.Ap(Lam(sort, null, x => x), core);
            case 2:
                return Let(sort, core, null, x => x);
            case 3:
                return new Tm.Proj("Pair", 0,
                    Tm.Ap(Tm.C("Pair.mk", Lv.S(s), Lv.L1), sort, Tm.C("Nat"), core, Tm.N(0)));
            case 4 when type.Kind == TyKind.Nat:
                return Tm.C("NatAlias");
            case 5 when type.Kind == TyKind.Arrow && type.X!.Key == type.Y!.Key:
                return Tm.Ap(Tm.C("Endo", type.X.Level), TypeExpr(type.X, 0));
            case 6:
                return Tm.Ap(Tm.C("pconst", Lv.S(s), Lv.L1), sort, Tm.C("Nat"), core, Tm.N(0));
            default:
                return core;
        }
    }

    // ---- terms -----------------------------------------------------------

    private bool TryVar(Ty goal, out Tm variable)
    {
        int found = 0;
        variable = null!;
        foreach (Local local in _ctx)
        {
            if (local.Id < 0 || local.Type.Key != goal.Key) continue;
            found++;
            if (_rng.Next(found) == 0) variable = new Tm.Var(local.Id);
        }

        return found > 0;
    }

    private Tm VecOf(Ty element, int n, Func<Tm> item)
        => n == 0
            ? Tm.Ap(Tm.C("Vec.nil"), T(element))
            : Tm.Ap(Tm.C("Vec.cons"), T(element), NatExpr(n - 1, 1), item(), VecOf(element, n - 1, item));

    /// <summary>A smallest term of the type: a variable, a constant or a constructor.</summary>
    private Tm Leaf(Ty goal)
    {
        if (_rng.Chance(55) && TryVar(goal, out Tm variable)) return variable;

        if (_rng.Chance(25))
        {
            // A function in scope that returns the type, applied.
            for (int i = 0; i < _ctx.Count; i++)
            {
                Local local = _ctx[i];
                if (local.Id >= 0 && local.Type.Kind == TyKind.Arrow && local.Type.Y!.Key == goal.Key
                    && Inhabited(local.Type.X!) && _rng.Chance(60))
                    return Tm.Ap(new Tm.Var(local.Id), Leaf(local.Type.X!));
            }
        }

        switch (goal.Kind)
        {
            case TyKind.Nat:
                return _rng.Next(6) switch
                {
                    0 => Tm.C("Nat.zero"),
                    1 => Tm.C("two"),
                    2 => Tm.C("d3"),
                    _ => Tm.N(_rng.Next(4)),
                };
            case TyKind.Bool:
                return Tm.C(_rng.Chance(50) ? "Bool.true" : "Bool.false");
            case TyKind.A:
                return Tm.C(_rng.Chance(50) ? "a0" : "a1");
            case TyKind.One:
                return Tm.C(_rng.Chance(50) ? "One.unit" : "un");
            case TyKind.Sig:
                return Tm.Ap(Tm.C("Sig.mk"), Tm.C("Nat.zero"), Tm.Ap(Tm.C("Vec.nil"), Tm.C("A")));
            case TyKind.Pair:
                if (goal.X!.Kind == TyKind.Nat && goal.Y!.Kind == TyKind.A && _rng.Chance(50))
                    return Tm.C(_rng.Chance(50) ? "pr" : "p0");
                return Tm.Ap(Tm.C("Pair.mk", goal.X.Level, goal.Y!.Level),
                    T(goal.X), T(goal.Y), Leaf(goal.X), Leaf(goal.Y));
            case TyKind.List:
                return Tm.Ap(Tm.C("Lst.nil", goal.X!.Level), T(goal.X));
            case TyKind.Arrow:
                return Lam(T(goal.X!), goal.X, _ => Leaf(goal.Y!));
            case TyKind.Vec:
                return VecOf(goal.X!, goal.N, () => Leaf(goal.X!));
            case TyKind.Eq:
                return Tm.Ap(Tm.C("Eq.refl", goal.X!.Level), T(goal.X),
                    _rng.Chance(50) ? goal.Left! : goal.Right!);
            case TyKind.True:
                return Tm.C("True.intro");
            case TyKind.PA:
                return Tm.C(_rng.Chance(50) ? "pa1" : "pa2");
            case TyKind.And:
                return Tm.Ap(Tm.C("And.intro"), T(goal.X!), T(goal.Y!), Leaf(goal.X!), Leaf(goal.Y!));
            case TyKind.Sort:
                return TypeLeaf(goal.Of!);
            case TyKind.TVar:
                return TryVar(goal, out Tm only)
                    ? only
                    : throw new InvalidOperationException("The generator was asked to inhabit a bare type variable.");
            default:
                throw new InvalidOperationException("Unknown type.");
        }
    }

    /// <summary>A type living in <c>Sort of</c>, as a term.</summary>
    private Tm TypeLeaf(Lv of)
    {
        if (of.TryEval(out int level) && level == 0)
            return TypeExpr(_rng.Next(3) switch { 0 => Ty.True, 1 => Ty.PA, _ => MakeEq() }, 1);
        if (of.TryEval(out level) && level == 1)
        {
            return _rng.Next(8) switch
            {
                0 => new Tm.Sort(Lv.L0),
                1 => TypeExpr(Ty.Vec(Ty.A, 1), 1),
                2 => TypeExpr(Ty.Pair(Ty.Nat, Ty.A), 1),
                3 => TypeExpr(Ty.Arrow(Ty.Nat, Ty.Nat), 1),
                4 => TypeExpr(Ty.Sig, 1),
                _ => TypeExpr(_rng.Pick(SideTypes), 1),
            };
        }

        return of is Lv.Succ s
            ? new Tm.Sort(s.Of)
            : throw new InvalidOperationException("The generator has no type in that universe.");
    }

    /// <summary>A term of the type, of a size that goes with <paramref name="fuel"/>.</summary>
    public Tm Gen(Ty goal, int fuel)
    {
        if (fuel <= 0) return Leaf(goal);
        for (int attempt = 0; attempt < 4; attempt++)
        {
            Tm? made = _rng.Chance(40) ? Specific(goal, fuel - 1) : General(goal, fuel - 1);
            if (made is not null) return made;
        }

        return Leaf(goal);
    }

    /// <summary>A major premise of type <c>Nat</c>: small, and often not yet a numeral.</summary>
    private Tm Major()
    {
        if (_rng.Chance(25) && TryVar(Ty.Nat, out Tm variable)) return variable;
        Tm value = NatExpr(_rng.Next(4), 1);
        return _rng.Chance(30) ? Expand(value, Ty.Nat) : value;
    }

    /// <summary>The rules that make a term of any type.</summary>
    private Tm? General(Ty goal, int f)
    {
        Lv l = goal.Level;
        switch (_rng.Next(25))
        {
            case 0:
            {
                // Beta.
                Ty s = RandTy(1, true);
                Tm arg = Gen(s, f / 2);
                return Tm.Ap(Lam(T(s), s, _ => Gen(goal, f)), arg);
            }
            case 1:
            {
                // Beta with two arguments, either of which the body may discard.
                Ty s1 = RandTy(1, true), s2 = RandTy(1, true);
                Tm a1 = Gen(s1, f / 2), a2 = Gen(s2, f / 2);
                return Tm.Ap(Lam(T(s1), s1, _ => Lam(T(s2), s2, _ => Gen(goal, f))), a1, a2);
            }
            case 2:
            {
                // Zeta.
                Ty s = RandTy(1, true);
                return Let(T(s), Gen(s, f / 2), s, _ => Gen(goal, f));
            }
            case 3:
                // Zeta whose value is of the type wanted, so the body can use it many times.
                return Let(T(goal), Gen(goal, f), goal, _ => Gen(goal, f / 2));
            case 4:
            {
                Ty s = RandTy(1, true);
                return new Tm.Proj("Pair", 0, Gen(Ty.Pair(goal, s), f));
            }
            case 5:
            {
                Ty s = RandTy(1, true);
                return new Tm.Proj("Pair", 1, Gen(Ty.Pair(s, goal), f));
            }
            case 6:
            {
                // Pair.rec, or the definitions that are a projection and a recursor.
                Ty s = RandTy(1, true);
                bool first = _rng.Chance(50);
                Ty pair = first ? Ty.Pair(goal, s) : Ty.Pair(s, goal);
                Tm p = Gen(pair, f);
                Lv lx = pair.X!.Level, ly = pair.Y!.Level;
                if (_rng.Chance(40))
                    return Tm.Ap(Tm.C(first ? "pfst" : "psnd", lx, ly), T(pair.X), T(pair.Y!), p);
                return Tm.Ap(Tm.C("Pair.rec", l, lx, ly), T(pair.X), T(pair.Y!),
                    Lam(T(pair), null, _ => T(goal)),
                    Lam(T(pair.X), pair.X, _ => Lam(T(pair.Y), pair.Y, _ => Gen(goal, f / 2))),
                    p);
            }
            case 7:
                return Tm.Ap(Tm.C("pid", l), T(goal), Gen(goal, f));
            case 8:
            {
                // pid2.{p} takes a type in Sort (max p 1).
                if (!l.AtLeastOne) return null;
                Lv p = l.TryEval(out int value) && value == 1 && _rng.Chance(50) ? Lv.L0 : l;
                return Tm.Ap(Tm.C("pid2", p), T(goal), Gen(goal, f));
            }
            case 9:
            {
                Ty s = RandTy(1, true);
                return Tm.Ap(Tm.C("pconst", l, s.Level), T(goal), T(s), Gen(goal, f), Gen(s, f / 2));
            }
            case 10:
            {
                // pswap declares its universe parameters as v, u.
                Ty s = RandTy(1, true);
                return Tm.Ap(Tm.C("pswap", s.Level, l), T(s), T(goal), Gen(s, f / 2), Gen(goal, f));
            }
            case 11:
            {
                Ty s = RandTy(1, true);
                Tm fn = Gen(Ty.Arrow(s, goal), f);
                Tm arg = Gen(s, f / 2);
                return _rng.Chance(30)
                    ? Tm.Ap(Tm.C("papp", s.Level, l), T(s), T(goal), fn, arg)
                    : Tm.Ap(fn, arg);
            }
            case 12:
            {
                Tm onZero = Gen(goal, f);
                Tm onSucc = Lam(Tm.C("Nat"), Ty.Nat, _ => Lam(T(goal), goal, _ => Gen(goal, f / 2)));
                return Tm.Ap(Tm.C("Nat.rec", l), Lam(Tm.C("Nat"), null, _ => T(goal)), onZero, onSucc, Major());
            }
            case 13:
                return Tm.Ap(Tm.C("Bool.rec", l), Lam(Tm.C("Bool"), null, _ => T(goal)),
                    Gen(goal, f), Gen(goal, f / 2), Gen(Ty.Bool, f / 2));
            case 14:
            {
                Ty x = RandTy(1, false);
                Ty list = Ty.List(x);
                Tm onCons = Lam(T(x), x, _ => Lam(T(list), list, _ => Lam(T(goal), goal, _ => Gen(goal, f / 2))));
                return Tm.Ap(Tm.C("Lst.rec", l, x.Level), T(x), Lam(T(list), null, _ => T(goal)),
                    Gen(goal, f), onCons, Gen(list, f));
            }
            case 15:
                return Tm.Ap(Tm.C("One.rec", l), Lam(Tm.C("One"), null, _ => T(goal)),
                    Gen(goal, f), Gen(Ty.One, f / 2));
            case 16:
            {
                // Vec.rec, with the index written apart from the vector's own length.
                Ty x = _rng.Pick(VecElements);
                int n = _rng.Next(3);
                Tm onCons = Lam(Tm.C("Nat"), Ty.Nat, len =>
                    Lam(T(x), x, _ =>
                        Lam(Tm.Ap(Tm.C("Vec"), T(x), len), null, _ =>
                            Lam(T(goal), goal, _ => Gen(goal, f / 2)))));
                Tm motive = Lam(Tm.C("Nat"), null, len => Lam(Tm.Ap(Tm.C("Vec"), T(x), len), null, _ => T(goal)));
                return Tm.Ap(Tm.C("Vec.rec", l), T(x), motive, Gen(goal, f), onCons,
                    NatExpr(n, 1), Gen(Ty.Vec(x, n), f / 2));
            }
            case 17:
            {
                Tm onMk = Lam(Tm.C("Nat"), Ty.Nat, len =>
                    Lam(Tm.Ap(Tm.C("Vec"), Tm.C("A"), len), null, _ => Gen(goal, f)));
                return Tm.Ap(Tm.C("Sig.rec", l), Lam(Tm.C("Sig"), null, _ => T(goal)), onMk, Gen(Ty.Sig, f / 2));
            }
            case 18:
                return EqRec(goal, f);
            case 19:
                return goal.IsProp && _rng.Chance(50) ? QuotInd(goal, f) : QuotLift(goal, f);
            case 20:
            case 21:
                return UsePool(goal, f);
            case 22:
            {
                // A lambda over a type and a value of it, applied to the type wanted.
                Ty sort = Ty.Sort(l);
                Tm value = Gen(goal, f);
                return Tm.Ap(
                    Lam(new Tm.Sort(l), sort, alpha =>
                    {
                        Ty variable = Ty.TVar(((Tm.Var)alpha).Id, l);
                        return Lam(alpha, variable, _ => Gen(variable, f / 2));
                    }),
                    T(goal), value);
            }
            case 23:
            {
                // A mutual family. Both recursors take both motives and all three minor
                // premises; the field of a successor goes to the other member's recursor.
                int depth = _rng.Next(4);
                Tm major = Tm.C("Even.zero");
                for (int i = 0; i < depth; i++)
                    major = Tm.Ap(Tm.C(i % 2 == 0 ? "Odd.succ" : "Even.succ"), major);
                string member = depth % 2 == 0 ? "Even" : "Odd";

                Tm Motive(string of) => Lam(Tm.C(of), null, _ => T(goal));
                Tm OnSucc(string field)
                    => Lam(Tm.C(field), null, _ => Lam(T(goal), goal, _ => Gen(goal, f / 2)));
                return Tm.Ap(Tm.C(member + ".rec", l), Motive("Even"), Motive("Odd"),
                    Gen(goal, f), OnSucc("Odd"), OnSucc("Even"), Hidden(major, Tm.C(member)));
            }
            case 24:
            {
                // A nested family: Tree.rec eliminates a tree and Tree.rec_1 a list of trees.
                // Both take a motive for each and a minor premise for node, nil and cons.
                Tm tree = Tm.C("Tree");
                Tm list = Tm.Ap(Tm.C("Lst", Lv.L1), tree);
                bool ofList = _rng.Chance(30);
                Tm major = ofList ? Trees(2) : Tm.Ap(Tm.C("Tree.node"), Trees(2));

                Tm onNode = Lam(list, null, _ => Lam(T(goal), goal, _ => Gen(goal, f / 2)));
                Tm onCons = Lam(tree, null, _ => Lam(list, null, _ =>
                    Lam(T(goal), goal, _ => Lam(T(goal), goal, _ => Gen(goal, f / 2)))));
                return Tm.Ap(Tm.C(ofList ? "Tree.rec_1" : "Tree.rec", l),
                    Lam(tree, null, _ => T(goal)), Lam(list, null, _ => T(goal)),
                    onNode, Gen(goal, f), onCons, Hidden(major, ofList ? list : tree));
            }
            default:
                return null;
        }
    }

    /// <summary>A list of trees, each a node over a shorter list of shallower trees.</summary>
    private Tm Trees(int depth)
    {
        Tm tree = Tm.C("Tree");
        Tm list = Tm.Ap(Tm.C("Lst.nil", Lv.L1), tree);
        int length = depth == 0 ? 0 : _rng.Next(3);
        for (int i = 0; i < length; i++)
            list = Tm.Ap(Tm.C("Lst.cons", Lv.L1), tree, Tm.Ap(Tm.C("Tree.node"), Trees(depth - 1)), list);
        return list;
    }

    /// <summary>
    /// A value as it is, or where it takes a step to reach: behind the identity, a beta redex
    /// or a <c>let</c>. For types in <c>Sort 1</c> that are not function types.
    /// </summary>
    private Tm Hidden(Tm value, Tm type) => _rng.Next(4) switch
    {
        0 => Tm.Ap(Tm.C("pid", Lv.L1), type, value),
        1 => Tm.Ap(Lam(type, null, x => x), value),
        2 => Let(type, value, null, x => x),
        _ => value,
    };

    /// <summary>
    /// <c>Eq.rec</c> into a constant motive: on <c>Eq.refl</c>, on a proof that is not yet a
    /// constructor (the K rule), or on an equation between different constants, where it is stuck.
    /// </summary>
    private Tm EqRec(Ty goal, int f)
    {
        Ty x;
        Tm left, right, proof;
        var hypotheses = new List<Local>();
        foreach (Local local in _ctx)
            if (local.Id >= 0 && local.Type.Kind == TyKind.Eq) hypotheses.Add(local);

        int choice = _rng.Next(10);
        if (choice < 3 && hypotheses.Count > 0)
        {
            Local h = _rng.Pick(hypotheses);
            (x, left, right, proof) = (h.Type.X!, h.Type.Left!, h.Type.Right!, new Tm.Var(h.Id));
        }
        else if (choice < 5)
        {
            (x, left, right, proof) = (Ty.A, Tm.C("a0"), Tm.C("a1"), Tm.C("hEq"));
        }
        else
        {
            Ty eq = MakeEq();
            (x, left, right) = (eq.X!, eq.Left!, eq.Right!);
            proof = Gen(eq, f / 2);
        }

        Tm motive = Lam(T(x), null, b =>
            Lam(Tm.Ap(Tm.C("Eq", x.Level), T(x), left, b), null, _ => T(goal)));
        return Tm.Ap(Tm.C("Eq.rec", goal.Level, x.Level), T(x), left, motive, Gen(goal, f), right, proof);
    }

    /// <summary><c>Quot.lift f h (Quot.mk r a)</c>, which reduces to <c>f a</c>.</summary>
    private Tm QuotLift(Ty goal, int f)
    {
        Ty x = RandTy(1, true);
        Lv lx = x.Level, l = goal.Level;
        Tm a = Gen(x, f / 2);
        Tm fn, r, h;
        if (_rng.Chance(50))
        {
            // A constant function respects any relation.
            Tm value = Gen(goal, f);
            fn = Lam(T(x), null, _ => value);
            r = Lam(T(x), null, _ => Lam(T(x), null, _ => Tm.C("True")));
            h = Lam(T(x), null, _ => Lam(T(x), null, _ => Lam(Tm.C("True"), null, _ =>
                Tm.Ap(Tm.C("Eq.refl", l), T(goal), value))));
        }
        else
        {
            // Any function respects the relation "have equal images".
            fn = Gen(Ty.Arrow(x, goal), f);
            Tm Images(Tm p, Tm q) => Tm.Ap(Tm.C("Eq", l), T(goal), Tm.Ap(fn, p), Tm.Ap(fn, q));
            r = Lam(T(x), null, p => Lam(T(x), null, q => Images(p, q)));
            h = Lam(T(x), null, p => Lam(T(x), null, q => Lam(Images(p, q), null, same => same)));
        }

        return Tm.Ap(Tm.C("Quot.lift", lx, l), T(x), r, T(goal), fn, h, Tm.Ap(Tm.C("Quot.mk", lx), T(x), r, a));
    }

    /// <summary><c>Quot.ind h (Quot.mk r a)</c>, a proof of the proposition wanted.</summary>
    private Tm QuotInd(Ty goal, int f)
    {
        Ty x = RandTy(1, true);
        Lv lx = x.Level;
        Tm r = Lam(T(x), null, _ => Lam(T(x), null, _ => Tm.C("True")));
        Tm quot = Tm.Ap(Tm.C("Quot", lx), T(x), r);
        Tm proof = Gen(goal, f);
        return Tm.Ap(Tm.C("Quot.ind", lx), T(x), r,
            Lam(quot, null, _ => T(goal)),
            Lam(T(x), null, _ => proof),
            Tm.Ap(Tm.C("Quot.mk", lx), T(x), r, Gen(x, f / 2)));
    }

    /// <summary>The rules that belong to one type.</summary>
    private Tm? Specific(Ty goal, int f)
    {
        switch (goal.Kind)
        {
            case TyKind.Nat:
                switch (_rng.Next(9))
                {
                    case 0: return NatExpr(_rng.Next(5), 2);
                    case 1: return Tm.Ap(Tm.C("Nat.succ"), Gen(Ty.Nat, f));
                    case 2: return Tm.Ap(Tm.C("Nat.add"), Gen(Ty.Nat, f), Gen(Ty.Nat, f / 2));
                    case 3: return Tm.Ap(Tm.C("Nat.sub"), Gen(Ty.Nat, f), Gen(Ty.Nat, f / 2));
                    case 4: return Tm.Ap(Tm.C("Nat.mul"), Tm.N(_rng.Next(4)), Tm.N(_rng.Next(4)));
                    case 5: return Tm.Ap(Tm.C("Nat.pred"), Gen(Ty.Nat, f));
                    case 6: return Tm.Ap(Tm.C("double"), Gen(Ty.Nat, f));
                    case 7: return new Tm.Proj("Sig", 0, Gen(Ty.Sig, f));
                    default: return Tm.Ap(Tm.C("Nat.add"), Gen(Ty.Nat, f), Tm.N(_rng.Next(3)));
                }

            case TyKind.Bool:
                return _rng.Next(3) switch
                {
                    0 => BoolExpr(_rng.Chance(50), 2),
                    1 => Tm.Ap(Tm.C("Nat.beq"), Gen(Ty.Nat, f), Gen(Ty.Nat, f / 2)),
                    _ => Tm.Ap(Tm.C("Nat.ble"), Gen(Ty.Nat, f), Gen(Ty.Nat, f / 2)),
                };

            case TyKind.A:
                return _rng.Chance(50)
                    ? Tm.Ap(Tm.C("fA"), Gen(Ty.A, f))
                    : Tm.Ap(Tm.C("gA"), Gen(Ty.A, f), Gen(Ty.A, f / 2));

            case TyKind.Pair:
            {
                Ty x = goal.X!, y = goal.Y!;
                switch (_rng.Next(4))
                {
                    case 0:
                        return Tm.Ap(Tm.C("Pair.mk", x.Level, y.Level), T(x), T(y), Gen(x, f), Gen(y, f / 2));
                    case 1:
                        return Tm.Ap(Tm.C("ptw", x.Level, y.Level), T(x), T(y), Gen(x, f), Gen(y, f / 2));
                    case 2:
                        // prev.{u,v} a b x y : Pair.{v,u} b a
                        return Tm.Ap(Tm.C("prev", y.Level, x.Level), T(y), T(x), Gen(y, f / 2), Gen(x, f));
                    default:
                    {
                        // Structure eta, spelled out.
                        Tm p = Gen(goal, f);
                        return Tm.Ap(Tm.C("Pair.mk", x.Level, y.Level), T(x), T(y),
                            new Tm.Proj("Pair", 0, p), new Tm.Proj("Pair", 1, p));
                    }
                }
            }

            case TyKind.List:
                // Out of a Box, whose field is of type Lst.{u} α with u the Box's own parameter.
                if (_rng.Chance(25))
                    return new Tm.Proj("Box", 0, Tm.Ap(Tm.C("Box.mk", goal.X!.Level), T(goal.X), Gen(goal, f)));
                return Inhabited(goal.X!)
                    ? Tm.Ap(Tm.C("Lst.cons", goal.X!.Level), T(goal.X), Gen(goal.X, f / 2), Gen(goal, f))
                    : null;

            case TyKind.Arrow:
            {
                Ty x = goal.X!, y = goal.Y!;
                switch (_rng.Next(9))
                {
                    case 0:
                    {
                        // Eta, spelled out.
                        Tm fn = Gen(goal, f);
                        return Lam(T(x), null, v => Tm.Ap(fn, v));
                    }
                    case 1 when x.Key == y.Key:
                        return Tm.Ap(Tm.C("pid", x.Level), T(x));
                    case 2 when Inhabited(y):
                        return Tm.Ap(Tm.C("pconst", y.Level, x.Level), T(y), T(x), Gen(y, f));
                    case 3:
                        return Tm.Ap(Tm.C("papp", x.Level, y.Level), T(x), T(y), Gen(goal, f));
                    case 4 when x.Kind == TyKind.Nat && y.Kind == TyKind.Nat:
                        return _rng.Next(4) switch
                        {
                            0 => Tm.C("Nat.succ"),
                            1 => Tm.C("double"),
                            2 => Tm.C("Nat.pred"),
                            _ => Tm.Ap(Tm.C("Nat.add"), Gen(Ty.Nat, f)),
                        };
                    case 5 when x.Kind == TyKind.A && y.Kind == TyKind.A:
                        return _rng.Chance(50) ? Tm.C("fA") : Tm.Ap(Tm.C("gA"), Gen(Ty.A, f));
                    case 6 when x.Kind == TyKind.Pair && x.X!.Key == y.Key:
                        return Tm.Ap(Tm.C("pfst", x.X.Level, x.Y!.Level), T(x.X), T(x.Y));
                    case 7 when x.Kind == TyKind.Pair && x.Y!.Key == y.Key:
                        return Tm.Ap(Tm.C("psnd", x.X!.Level, x.Y.Level), T(x.X), T(x.Y));
                    default:
                        return Lam(T(x), x, _ => Gen(y, f));
                }
            }

            case TyKind.Vec:
            {
                Ty x = goal.X!;
                int n = goal.N;
                switch (_rng.Next(3))
                {
                    case 0 when x.Kind == TyKind.A:
                        // The second field of a Sig, whose type names the first.
                        return new Tm.Proj("Sig", 1,
                            Tm.Ap(Tm.C("Sig.mk"), NatExpr(n, 1), Gen(goal, f)));
                    case 1:
                    {
                        // A cast along an equation between two spellings of the length.
                        Tm from = NatExpr(n, 1), to = NatExpr(n, 1);
                        Tm motive = Lam(Tm.C("Nat"), null, m =>
                            Lam(Tm.Ap(Tm.C("Eq", Lv.L1), Tm.C("Nat"), from, m), null, _ =>
                                Tm.Ap(Tm.C("Vec"), T(x), m)));
                        return Tm.Ap(Tm.C("Eq.rec", Lv.L1, Lv.L1), Tm.C("Nat"), from, motive, Gen(goal, f), to,
                            Tm.Ap(Tm.C("Eq.refl", Lv.L1), Tm.C("Nat"), _rng.Chance(50) ? from : to));
                    }
                    default:
                        return VecOf(x, n, () => Gen(x, f / 2));
                }
            }

            case TyKind.Sig:
            {
                int n = _rng.Next(3);
                return Tm.Ap(Tm.C("Sig.mk"), NatExpr(n, 1), Gen(Ty.Vec(Ty.A, n), f));
            }

            case TyKind.And:
                return Tm.Ap(Tm.C("And.intro"), T(goal.X!), T(goal.Y!), Gen(goal.X!, f), Gen(goal.Y!, f / 2));

            case TyKind.Sort:
                return TypeLeaf(goal.Of!);

            default:
                return null;
        }
    }

    /// <summary>A term definitionally equal to <paramref name="term"/>, of the same type, by construction.</summary>
    public Tm Expand(Tm term, Ty type)
    {
        Lv l = type.Level;
        Ty side = _rng.Pick(SideTypes);
        switch (_rng.Next(13))
        {
            case 0:
                return Tm.Ap(Lam(T(type), null, x => x), term);
            case 1:
                return Let(T(type), term, null, x => x);
            case 2:
                return Tm.Ap(Tm.C("pid", l), T(type), term);
            case 3:
                return new Tm.Proj("Pair", 0,
                    Tm.Ap(Tm.C("Pair.mk", l, side.Level), T(type), T(side), term, Leaf(side)));
            case 4:
                return new Tm.Proj("Pair", 1,
                    Tm.Ap(Tm.C("Pair.mk", side.Level, l), T(side), T(type), Leaf(side), term));
            case 5:
                return Tm.Ap(Tm.C("pconst", l, side.Level), T(type), T(side), term, Leaf(side));
            case 6:
                return Tm.Ap(Lam(T(side), null, _ => term), Leaf(side));
            case 7:
                return Tm.Ap(Tm.C("Nat.rec", l), Lam(Tm.C("Nat"), null, _ => T(type)), term,
                    Lam(Tm.C("Nat"), null, _ => Lam(T(type), null, ih => ih)), NatExpr(_rng.Next(3), 1));
            case 8:
                return Tm.Ap(Tm.C("Bool.rec", l), Lam(Tm.C("Bool"), null, _ => T(type)), term, term,
                    BoolExpr(_rng.Chance(50), 1));
            case 9:
                return Tm.Ap(Tm.C("Eq.rec", l, Lv.L1), Tm.C("A"), Tm.C("a0"),
                    Lam(Tm.C("A"), null, b =>
                        Lam(Tm.Ap(Tm.C("Eq", Lv.L1), Tm.C("A"), Tm.C("a0"), b), null, _ => T(type))),
                    term, Tm.C("a0"), Tm.Ap(Tm.C("Eq.refl", Lv.L1), Tm.C("A"), Tm.C("a0")));
            case 10 when type.Kind == TyKind.Arrow:
                return Lam(T(type.X!), null, x => Tm.Ap(term, x));
            case 10 when type.Kind == TyKind.Pair:
                return Tm.Ap(Tm.C("Pair.mk", type.X!.Level, type.Y!.Level), T(type.X), T(type.Y!),
                    new Tm.Proj("Pair", 0, term), new Tm.Proj("Pair", 1, term));
            case 10 when type.Kind == TyKind.Nat:
                return Tm.Ap(Tm.C(_rng.Chance(50) ? "Nat.add" : "Nat.sub"), term, NatExpr(0, 1));
            case 10 when type.Kind == TyKind.List:
                return new Tm.Proj("Box", 0, Tm.Ap(Tm.C("Box.mk", type.X!.Level), T(type.X), term));
            case 11:
                return Tm.Ap(Tm.C("pswap", side.Level, l), T(side), T(type), Leaf(side), term);
            default:
                return l.AtLeastOne
                    ? Tm.Ap(Tm.C("pid2", l), T(type), term)
                    : Tm.Ap(Lam(T(type), null, x => x), term);
        }
    }

    // ---- generated declarations ------------------------------------------

    private static bool Fits(int pattern, Lv level, out Lv argument)
    {
        argument = level;
        switch (pattern)
        {
            case 1:
                return true;
            case 2:
                if (level is Lv.Succ s)
                {
                    argument = s.Of;
                    return true;
                }

                return false;
            case 3:
                return level.AtLeastOne;
            default:
                return level.TryEval(out int value) && value == 1;
        }
    }

    /// <summary>A call of an earlier generated declaration, used towards a term of the type wanted.</summary>
    private Tm? UsePool(Ty goal, int f)
    {
        if (_pool.Count == 0) return null;
        PoolDecl decl = _rng.Pick(_pool);

        var types = new Dictionary<int, Ty>();
        var levels = new Dictionary<string, Lv>(StringComparer.Ordinal);
        foreach (TeleEntry entry in decl.Tele)
        {
            if (entry.Pattern == 0) continue;

            Ty? chosen = null;
            Lv argument = Lv.L0;
            if (decl.Result.Kind == TyKind.TVar && decl.Result.N == entry.Id
                && Fits(entry.Pattern, goal.Level, out argument))
                chosen = goal;
            for (int attempt = 0; chosen is null && attempt < 3; attempt++)
            {
                Ty candidate = RandTy(1, true);
                if (Fits(entry.Pattern, candidate.Level, out argument)) chosen = candidate;
            }

            if (chosen is null)
            {
                chosen = Ty.Nat;
                Fits(entry.Pattern, Lv.L1, out argument);
            }

            types[entry.Id] = chosen;
            if (entry.LevelParam is not null) levels[entry.LevelParam] = argument;
        }

        var given = new Lv[decl.LevelParams.Length];
        for (int i = 0; i < given.Length; i++)
        {
            if (!levels.TryGetValue(decl.LevelParams[i], out Lv? level))
            {
                level = _rng.Next(3) switch
                {
                    0 => Lv.L0,
                    1 => Lv.L1,
                    _ => _levelParams.Length > 0 ? Lv.P(_rng.Pick(_levelParams)) : Lv.L2,
                };
                levels[decl.LevelParams[i]] = level;
            }

            given[i] = level;
        }

        Tm call = Tm.C(decl.Name, given);
        foreach (TeleEntry entry in decl.Tele)
        {
            call = entry.Pattern != 0
                ? Tm.Ap(call, T(types[entry.Id]))
                : Tm.Ap(call, Gen(entry.Type.Subst(types, levels), f / 2));
        }

        Ty result = decl.Result.Subst(types, levels);
        if (result.Key == goal.Key) return call;

        return _rng.Next(3) switch
        {
            0 => Let(T(result), call, result, _ => Gen(goal, f)),
            1 => Tm.Ap(Lam(T(result), result, _ => Gen(goal, f)), call),
            _ => Tm.Ap(Tm.C("pconst", goal.Level, result.Level), T(goal), T(result), Gen(goal, f), call),
        };
    }

    /// <summary>The types of a telescope's variables, each written afresh.</summary>
    private Tm[] Domains(List<TeleEntry> tele, int fuel)
    {
        var domains = new Tm[tele.Count];
        for (int i = 0; i < domains.Length; i++) domains[i] = TypeExpr(tele[i].Type, fuel);
        return domains;
    }

    private static Tm CloseLam(List<TeleEntry> tele, Tm body, Tm[] domains)
    {
        for (int i = tele.Count - 1; i >= 0; i--)
            body = new Tm.Lam(tele[i].Id, domains[i], body);
        return body;
    }

    private static Tm ClosePi(List<TeleEntry> tele, Tm body, Tm[] domains)
    {
        for (int i = tele.Count - 1; i >= 0; i--)
            body = new Tm.Pi(tele[i].Id, domains[i], body);
        return body;
    }

    private void Push(List<TeleEntry> tele, Ty type, string? levelParam, int pattern)
    {
        int id = _next++;
        tele.Add(new TeleEntry(id, type, levelParam, pattern));
        _ctx.Add(new Local(id, type));
    }

    /// <summary>
    /// Opens a telescope: for some of the universe parameters a type variable in a universe
    /// written with that parameter, followed by a variable of that type, and then ordinary
    /// variables. Its variables stay in scope until <see cref="CloseTelescope"/>.
    /// </summary>
    private List<TeleEntry> OpenTelescope(bool typeVariables, int ordinary, bool inhabited)
    {
        var tele = new List<TeleEntry>();
        if (typeVariables)
        {
            foreach (string p in _levelParams)
            {
                if (!_rng.Chance(65)) continue;
                int pattern = 1 + _rng.Next(3);
                Lv level = pattern switch
                {
                    1 => Lv.P(p),
                    2 => Lv.S(Lv.P(p)),
                    _ => _rng.Chance(50) ? Lv.M(Lv.P(p), Lv.L1) : Lv.M(Lv.L1, Lv.P(p)),
                };
                Push(tele, Ty.Sort(level), p, pattern);
                Push(tele, Ty.TVar(tele[^1].Id, level), null, 0);
            }

            if (_rng.Chance(15))
            {
                Push(tele, Ty.Sort(Lv.L1), null, 4);
                Push(tele, Ty.TVar(tele[^1].Id, Lv.L1), null, 0);
            }
        }

        for (int i = 0; i < ordinary; i++) Push(tele, RandTy(1, inhabited), null, 0);
        return tele;
    }

    private void CloseTelescope(List<TeleEntry> tele) => _ctx.RemoveRange(_ctx.Count - tele.Count, tele.Count);

    /// <summary>A closed term of a random type, with the type it was made at when that can be stated closed.</summary>
    public (Tm Term, Tm? Type) Closed(int fuel)
    {
        Ty goal = RandTy(2, true);
        return (Gen(goal, fuel), TypeExpr(goal, 0));
    }

    /// <summary>
    /// A lambda over a telescope, with its type. The telescope may bind types in universes that
    /// mention a universe parameter.
    /// </summary>
    public (Tm Term, Tm Type) ClosedLambda(int fuel)
    {
        List<TeleEntry> tele = OpenTelescope(_rng.Chance(50), _rng.Next(3), inhabited: false);
        Ty goal = RandTy(2, true);
        Tm body = Gen(goal, fuel);
        CloseTelescope(tele);
        return (CloseLam(tele, body, Domains(tele, 2)), ClosePi(tele, TypeExpr(goal, 0), Domains(tele, 0)));
    }

    /// <summary>
    /// A telescope and a body under it, apart: built by itself, the body has the telescope's
    /// variables as loose bound variables.
    /// </summary>
    public (int[] Binders, Tm[] Domains, Tm Body) OpenTerm(int fuel)
    {
        List<TeleEntry> tele = OpenTelescope(_rng.Chance(40), 1 + _rng.Next(3), inhabited: false);
        Ty goal = RandTy(2, true);
        Tm body = Gen(goal, fuel);
        CloseTelescope(tele);

        var binders = new int[tele.Count];
        for (int i = 0; i < binders.Length; i++) binders[i] = tele[i].Id;
        return (binders, Domains(tele, 2), body);
    }

    /// <summary>A lambda over ordinary variables applied to as many arguments, or to one fewer or one more.</summary>
    public (Tm Term, Tm? Type) AppliedLambda(int fuel)
    {
        List<TeleEntry> tele = OpenTelescope(false, 1 + _rng.Next(3), inhabited: true);
        bool over = _rng.Chance(25);
        Ty goal = over ? Ty.Arrow(RandTy(1, true), RandTy(1, true)) : RandTy(2, true);
        Tm body = Gen(goal, fuel);
        CloseTelescope(tele);

        // Each argument is made where the binders before it are not in scope, so an argument's
        // type must not name them; a telescope of ordinary variables has no such type unless it
        // states an equation about an earlier variable, or an earlier variable is a type.
        bool dependent = goal.HasTerms || goal.NamesVariable;
        foreach (TeleEntry entry in tele) dependent |= entry.Type.HasTerms || entry.Type.NamesVariable;
        Tm term = CloseLam(tele, body, Domains(tele, 2));
        if (dependent) return (term, null);

        int given = !over && tele.Count > 1 && _rng.Chance(20) ? tele.Count - 1 : tele.Count;
        for (int i = 0; i < given; i++) term = Tm.Ap(term, Gen(tele[i].Type, fuel / 2));
        if (given < tele.Count) return (term, null);
        if (!over) return (term, TypeExpr(goal, 0));
        return (Tm.Ap(term, Gen(goal.X!, fuel / 2)), TypeExpr(goal.Y!, 0));
    }

    /// <summary>Two terms that are definitionally equal by construction: a term and an expansion of it.</summary>
    public (Tm Left, Tm Right) EqualPair(int fuel)
    {
        List<TeleEntry> tele = OpenTelescope(_rng.Chance(40), _rng.Next(3), inhabited: false);
        Ty goal = RandTy(2, true);
        Tm body = Gen(goal, fuel);
        Tm expanded = Expand(body, goal);
        if (_rng.Chance(30)) expanded = Expand(expanded, goal);
        CloseTelescope(tele);
        return (CloseLam(tele, body, Domains(tele, 2)), CloseLam(tele, expanded, Domains(tele, 2)));
    }

    /// <summary>Two terms of one type made independently of each other.</summary>
    public (Tm Left, Tm Right) SameTypePair(int fuel)
    {
        List<TeleEntry> tele = OpenTelescope(_rng.Chance(30), _rng.Next(3), inhabited: false);
        Ty goal = RandTy(2, true);
        Tm left = Gen(goal, fuel);
        Tm right = Gen(goal, fuel);
        CloseTelescope(tele);
        return (CloseLam(tele, left, Domains(tele, 2)), CloseLam(tele, right, Domains(tele, 2)));
    }

    /// <summary>
    /// A <c>let</c> of function type applied to an argument, <c>(let x := v; f) a</c>, and the same
    /// term with the <c>let</c> written as a beta redex, <c>(fun x => f) v a</c>, both inside one
    /// surrounding term, with the type of the whole.
    /// </summary>
    public (Tm LetForm, Tm BetaForm, Tm Type) LetHeadPair(int fuel)
    {
        Ty bound = RandTy(1, true), from = RandTy(1, true), to = RandTy(1, true);
        Tm value = Gen(bound, fuel / 2);
        Tm arg = Gen(from, fuel / 2);
        Tm dom = T(bound);

        int id = _next++;
        _ctx.Add(new Local(id, bound));
        Tm fn = Gen(Ty.Arrow(from, to), fuel);
        _ctx.RemoveAt(_ctx.Count - 1);

        Tm letForm = Tm.Ap(new Tm.Let(id, dom, value, fn), arg);
        Tm betaForm = Tm.Ap(new Tm.Lam(id, dom, fn), value, arg);

        // What stands around the two, made once and put around both.
        Lv l = to.Level;
        Ty side = _rng.Pick(SideTypes);
        Ty whole = to;
        Func<Tm, Tm> around;
        switch (_rng.Next(8))
        {
            case 0:
            {
                Tm type = T(to);
                around = t => Tm.Ap(Tm.C("pid", l), type, t);
                break;
            }
            case 1:
            {
                Tm type = T(to), sideType = T(side), other = Leaf(side);
                around = t => new Tm.Proj("Pair", 0, Tm.Ap(Tm.C("Pair.mk", l, side.Level), type, sideType, t, other));
                break;
            }
            case 2 when to.Kind == TyKind.Nat:
            {
                // As the major premise of a recursor.
                Tm motive = Lam(Tm.C("Nat"), null, _ => Tm.C("Nat"));
                Tm onSucc = Lam(Tm.C("Nat"), null, _ => Lam(Tm.C("Nat"), null, ih => Tm.Ap(Tm.C("Nat.succ"), ih)));
                Tm onZero = NatExpr(_rng.Next(3), 1);
                around = t => Tm.Ap(Tm.C("Nat.rec", Lv.L1), motive, onZero, onSucc, t);
                break;
            }
            case 3 when to.Kind == TyKind.Bool:
            {
                Tm motive = Lam(Tm.C("Bool"), null, _ => Tm.C("Nat"));
                around = t => Tm.Ap(Tm.C("Bool.rec", Lv.L1), motive, Tm.N(0), Tm.N(1), t);
                whole = Ty.Nat;
                break;
            }
            case 4 when to.Kind == TyKind.Pair:
                around = t => new Tm.Proj("Pair", 0, t);
                whole = to.X!;
                break;
            case 5:
            {
                // Under a binder.
                Tm sideType = T(side);
                int binder = _next++;
                around = t => new Tm.Lam(binder, sideType, t);
                whole = Ty.Arrow(side, to);
                break;
            }
            case 6:
            {
                Tm type = T(to);
                int binder = _next++;
                around = t => Tm.Ap(new Tm.Lam(binder, type, new Tm.Var(binder)), t);
                break;
            }
            default:
                around = t => t;
                break;
        }

        return (around(letForm), around(betaForm), TypeExpr(whole, 0));
    }

    /// <summary>
    /// Two terms of one type whose equality no reduction shows: eta for functions, eta for
    /// structures, the unit rule, proof irrelevance and K, each about variables, of which nothing
    /// is known but their type. Or two terms that only resemble such a pair, a second variable
    /// standing where the first should. <c>Equal</c> is what the generator knows of the answer,
    /// and null where it knows nothing (a rule may still apply to the second variable: two
    /// functions into a unit type, two structures of proofs). One kind of pair is of two types:
    /// two variables that prove different propositions, which no rule makes equal.
    /// </summary>
    public (Tm Left, Tm Right, bool? Equal) RulePair()
    {
        bool applies = _rng.Chance(65);
        switch (_rng.Next(11))
        {
            case 9:
            {
                // Inhabitants of two different types where at least one is a unit-like structure.
                if (_rng.Chance(40))
                {
                    return _rng.Next(3) switch
                    {
                        0 => (Tm.C("un"), Tm.C("un2"), false),
                        1 => (Tm.C("One.unit"), Tm.C("One2.unit"), false),
                        _ => (Tm.C("un"), Tm.N(0), false),
                    };
                }
                (Tm first, Tm second) = _rng.Next(4) switch
                {
                    0 => (Tm.C("One"), Tm.C("One2")),
                    1 => (Tm.C("One2"), Tm.C("One")),
                    2 => (Tm.C("One"), Tm.C("Nat")),
                    _ => (Tm.C("One"), Tm.C("A")),
                };
                return (
                    Lam(first, null, x => Lam(second, null, _ => x)),
                    Lam(first, null, _ => Lam(second, null, y => y)),
                    false);
            }
            case 10:
            {
                // Universe-polymorphic constants at equal or differing universe arguments:
                // stuck constant, applied stuck head, regular definition, and projection.
                Lv[] pool = _levelParams.Length >= 2
                    ? [Lv.L0, Lv.L1, Lv.P(_levelParams[0]), Lv.P(_levelParams[1]), Lv.S(Lv.P(_levelParams[0])), Lv.M(Lv.P(_levelParams[0]), Lv.L1)]
                    : [Lv.L0, Lv.L1, Lv.L2];
                Lv l1 = _rng.Pick(pool);
                Lv l2 = applies ? l1 : _rng.Pick(pool);
                if (!applies && l1 == l2) l2 = Lv.S(l1);
                bool? expected = l1 == l2 ? true : null;
                Tm arg = NatExpr(_rng.Next(3), 1);
                return _rng.Next(4) switch
                {
                    0 => (Tm.C("UTag", l1), Tm.C("UTag", l2), expected),
                    1 => (Tm.Ap(Tm.C("UFn", l1), arg), Tm.Ap(Tm.C("UFn", l2), arg), expected),
                    2 => (Tm.Ap(Tm.C("UDef", l1), arg), Tm.Ap(Tm.C("UDef", l2), arg), expected),
                    _ => (
                        Lam(Tm.C("UBox", l1), null, x => new Tm.Proj("UBox", 0, x)),
                        Lam(Tm.C("UBox", l2), null, y => new Tm.Proj("UBox", 0, y)),
                        expected),
                };
            }
            case 8:
            {
                // Proofs of two propositions that are not the same one. Proof irrelevance is
                // about one proposition; the two lambdas are not even of one type.
                Tm truth = Tm.C("True");
                Tm pa0 = Tm.Ap(Tm.C("P"), Tm.C("a0")), pa1 = Tm.Ap(Tm.C("P"), Tm.C("a1"));
                (Tm first, Tm second) = _rng.Next(3) switch
                {
                    0 => (truth, pa0),
                    1 => (pa0, pa1),
                    _ => (Tm.Ap(Tm.C("And"), truth, pa0), Tm.Ap(Tm.C("And"), pa0, truth)),
                };
                return (
                    Lam(first, null, h => Lam(second, null, _ => h)),
                    Lam(first, null, _ => Lam(second, null, k => k)),
                    false);
            }
            case 0:
            {
                // f against fun x => f x.
                Ty x = RandTy(1, true), y = RandTy(1, true);
                Tm Fn() => Arrow(T(x), T(y));
                return (
                    Lam(Fn(), null, f => Lam(Fn(), null, _ => f)),
                    Lam(Fn(), null, f => Lam(Fn(), null, g => Lam(T(x), null, v => Tm.Ap(applies ? f : g, v)))),
                    applies ? true : null);
            }
            case 1:
            {
                // p against Pair.mk p.1 p.2, either field of which may be taken from q instead.
                Ty x = RandTy(1, true), y = RandTy(1, true);
                Tm PairType() => Tm.Ap(Tm.C("Pair", x.Level, y.Level), T(x), T(y));
                int fromSecond = applies ? 0 : 1 + _rng.Next(3);
                return (
                    Lam(PairType(), null, p => Lam(PairType(), null, _ => p)),
                    Lam(PairType(), null, p => Lam(PairType(), null, q =>
                        Tm.Ap(Tm.C("Pair.mk", x.Level, y.Level), T(x), T(y),
                            new Tm.Proj("Pair", 0, (fromSecond & 1) != 0 ? q : p),
                            new Tm.Proj("Pair", 1, (fromSecond & 2) != 0 ? q : p)))),
                    applies ? true : null);
            }
            case 2:
            {
                // s against Sig.mk s.1 s.2, where the second field's type depends on the first;
                // or against the other variable taken apart and put together, which it is not.
                Tm sig = Tm.C("Sig");
                return (
                    Lam(sig, null, s => Lam(sig, null, _ => s)),
                    Lam(sig, null, s => Lam(sig, null, t =>
                        Tm.Ap(Tm.C("Sig.mk"), new Tm.Proj("Sig", 0, applies ? s : t), new Tm.Proj("Sig", 1, applies ? s : t)))),
                    applies);
            }
            case 3:
            {
                // Two variables of a type with one value and no fields; or of a type with data.
                Tm type = applies ? Tm.C("One") : _rng.Next(4) switch
                {
                    0 => Tm.C("Bool"),
                    1 => Tm.C("A"),
                    2 => Tm.C("Sig"),
                    _ => Tm.C("Nat"),
                };
                return (Lam(type, null, x => Lam(type, null, _ => x)), Lam(type, null, _ => Lam(type, null, y => y)), applies);
            }
            case 4:
            {
                // Two proofs of one proposition.
                Ty prop = RandProp();
                return (
                    Lam(T(prop), null, h => Lam(T(prop), null, _ => h)),
                    Lam(T(prop), null, _ => Lam(T(prop), null, k => k)),
                    true);
            }
            case 5:
            {
                // Two variables of a type where a rule would apply to the parts but none applies
                // to the whole: the generator does not say what the answer is.
                Tm one = Tm.C("One"), truth = Tm.C("True");
                Tm type = _rng.Next(4) switch
                {
                    0 => Tm.Ap(Tm.C("Pair", Lv.L1, Lv.L1), one, one),
                    1 => Tm.Ap(Tm.C("Pair", Lv.L0, Lv.L0), truth, Tm.Ap(Tm.C("P"), Tm.C("a0"))),
                    2 => Arrow(Tm.C("Nat"), one),
                    _ => Arrow(Tm.C("A"), truth),
                };
                return (Lam(type, null, x => Lam(type, null, _ => x)), Lam(type, null, _ => Lam(type, null, y => y)), null);
            }
            case 6:
            {
                // K: Eq.rec on a variable that proves a0 = a0 is its minor premise; on one that
                // proves a0 = a1 it is stuck.
                Ty goal = RandTy(1, true);
                Tm minor = Leaf(goal);
                Tm other = Tm.C(applies ? "a0" : "a1");
                Tm equation = Tm.Ap(Tm.C("Eq", Lv.L1), Tm.C("A"), Tm.C("a0"), other);
                Tm motive = Lam(Tm.C("A"), null, b =>
                    Lam(Tm.Ap(Tm.C("Eq", Lv.L1), Tm.C("A"), Tm.C("a0"), b), null, _ => T(goal)));
                return (
                    Lam(equation, null, h =>
                        Tm.Ap(Tm.C("Eq.rec", goal.Level, Lv.L1), Tm.C("A"), Tm.C("a0"), motive, minor, other, h)),
                    Lam(equation, null, _ => minor),
                    applies ? true : null);
            }
            default:
            {
                // A recursor of a structure applied to a variable is its minor premise applied
                // to the variable's projections.
                Ty x = RandTy(1, true), y = RandTy(1, true), goal = RandTy(1, true);
                Tm PairType() => Tm.Ap(Tm.C("Pair", x.Level, y.Level), T(x), T(y));
                Tm minor = Lam(T(x), x, _ => Lam(T(y), y, _ => Gen(goal, 2)));
                return (
                    Lam(PairType(), null, p =>
                        Tm.Ap(Tm.C("Pair.rec", goal.Level, x.Level, y.Level), T(x), T(y),
                            Lam(PairType(), null, _ => T(goal)), minor, p)),
                    Lam(PairType(), null, p => Tm.Ap(minor, new Tm.Proj("Pair", 0, p), new Tm.Proj("Pair", 1, p))),
                    true);
            }
        }
    }

    /// <summary>Two closed numerals in disguise, and whether they have the same value.</summary>
    public (Tm Left, Tm Right, bool Equal) NatValuePair()
    {
        int left = _rng.Next(7);
        int right = _rng.Chance(50) ? left : _rng.Next(7);
        return (NatExpr(left, 3), NatExpr(right, 3), left == right);
    }

    /// <summary>
    /// One of the universe-polymorphic definitions at levels that mention universe parameters,
    /// applied to none, some, all or more than all of its arguments.
    /// </summary>
    public Tm PolymorphicUse()
    {
        // The definitions are used at types Sort l, which live in Sort (l+1). A value of Sort l
        // is a type in that universe: a smaller universe when l is a successor, and an
        // ordinary type when l is one. No other level has a closed type the generator can name.
        Lv RandomLevel() => _rng.Next(6) switch
        {
            0 => Lv.L1,
            1 => Lv.S(Lv.P("u")),
            2 => Lv.S(Lv.S(Lv.P("v"))),
            3 => Lv.S(Lv.M(Lv.P("u"), Lv.P("v"))),
            4 => Lv.S(Lv.M(Lv.P("v"), Lv.L1)),
            _ => Lv.L2,
        };

        Lv l1 = RandomLevel(), l2 = RandomLevel();
        Tm Value(Lv l) => l.TryEval(out int n) && n == 1 && _rng.Chance(70)
            ? TypeExpr(_rng.Pick(SideTypes), 1)
            : new Tm.Sort(((Lv.Succ)l).Of);
        Tm t1 = new Tm.Sort(l1), t2 = new Tm.Sort(l2);
        Tm v1 = Value(l1), v2 = Value(l2);
        Lv s1 = Lv.S(l1), s2 = Lv.S(l2);

        Tm[] spine = _rng.Next(8) switch
        {
            0 => [Tm.C("pid", s1), t1, v1],
            1 => [Tm.C("pid2", s1), t1, v1],
            2 => [Tm.C("pconst", s1, s2), t1, t2, v1, v2],
            3 => [Tm.C("pswap", s1, s2), t1, t2, v1, v2],
            4 => [Tm.C("ptw", s1, s2), t1, t2, v1, v2],
            5 => [Tm.C("prev", s1, s2), t1, t2, v1, v2],
            6 => [Tm.C("pfst", s1, s2), t1, t2, Tm.Ap(Tm.C("ptw", s1, s2), t1, t2, v1, v2)],
            _ => [Tm.C("psnd", s1, s2), t1, t2, Tm.Ap(Tm.C("prev", s2, s1), t2, t1, v2, v1)],
        };

        int given = _rng.Next(spine.Length + 1);
        if (given == 0) given = _rng.Chance(50) ? 1 : spine.Length;
        Tm term = spine[0];
        for (int i = 1; i < given; i++) term = Tm.Ap(term, spine[i]);
        return term;
    }

    /// <summary>
    /// A declaration: a telescope closed over a body, at a type written apart from the value. One
    /// in <paramref name="mutatePercent"/> hundred has a single mutation in its type or its value.
    /// </summary>
    public PlannedDecl PlanDecl(string name, int fuel, int mutatePercent)
    {
        string[] all = ["u", "v", "w"];
        var chosen = new List<string>();
        foreach (string p in all)
            if (_rng.Chance(45)) chosen.Insert(_rng.Next(chosen.Count + 1), p);
        _levelParams = [.. chosen];

        List<TeleEntry> tele = OpenTelescope(true, _rng.Next(3), inhabited: false);
        Ty goal = RandTy(2, true);
        Tm body = Gen(goal, fuel);
        CloseTelescope(tele);

        Tm[] valueDomains = Domains(tele, 2), typeDomains = Domains(tele, 2);
        Tm value = CloseLam(tele, body, valueDomains);
        Tm type = ClosePi(tele, T(goal), typeDomains);
        ConstantKind kind = goal.IsProp && _rng.Chance(70) ? ConstantKind.Theorem
            : _rng.Chance(8) ? ConstantKind.Opaque
            : ConstantKind.Definition;
        ReducibilityKind reducibility = kind == ConstantKind.Opaque ? ReducibilityKind.Opaque
            : _rng.Chance(25) ? ReducibilityKind.Abbrev
            : ReducibilityKind.Regular;

        string? mutation = null;
        if (_rng.Chance(mutatePercent))
        {
            // The ordinary variables of the telescope are its last ones.
            int ordinary = 0;
            while (ordinary < tele.Count && tele[tele.Count - 1 - ordinary].Pattern == 0
                   && tele[tele.Count - 1 - ordinary].Type.Kind != TyKind.TVar)
                ordinary++;

            if (kind == ConstantKind.Definition && !goal.IsProp && _rng.Chance(12))
            {
                // Nothing is wrong with the type or the value: the declaration is called a
                // theorem, and what it states is not a proposition.
                kind = ConstantKind.Theorem;
                mutation = "declared a theorem, whatever its type is";
            }
            else if (_rng.Chance(14))
            {
                // Universe-polymorphic equality mismatch through a declaration: stuck constant,
                // applied head, lazy-unfold same-definition, or projection.
                Lv l1 = _levelParams.Length > 0 ? Lv.P(_levelParams[0]) : Lv.L0;
                Lv l2 = _levelParams.Length > 1 && _rng.Chance(50) ? Lv.P(_levelParams[1]) : Lv.S(l1);
                Tm type0 = new Tm.Sort(Lv.L1);
                int which = _rng.Next(4);
                if (which == 3)
                {
                    int bId = _next++;
                    type = new Tm.Pi(bId, Tm.C("UBox", l1), Tm.C("UTag", l2));
                    value = new Tm.Lam(bId, Tm.C("UBox", l1), new Tm.Proj("UBox", 0, new Tm.Var(bId)));
                    kind = ConstantKind.Definition;
                    reducibility = ReducibilityKind.Regular;
                    mutation = $"projection of UBox.{{{l1.Render()}}} checked against UTag.{{{l2.Render()}}}";
                }
                else
                {
                    (Tm lhs, Tm rhs) = which switch
                    {
                        0 => (Tm.C("UTag", l1), Tm.C("UTag", l2)),
                        1 => (Tm.Ap(Tm.C("UFn", l1), Tm.N(0)), Tm.Ap(Tm.C("UFn", l2), Tm.N(0))),
                        _ => (Tm.Ap(Tm.C("UDef", l1), Tm.N(0)), Tm.Ap(Tm.C("UDef", l2), Tm.N(0))),
                    };
                    type = Tm.Ap(Tm.C("Eq", Lv.L2), type0, lhs, rhs);
                    value = Tm.Ap(Tm.C("Eq.refl", Lv.L2), type0, lhs);
                    kind = ConstantKind.Theorem;
                    reducibility = ReducibilityKind.Opaque;
                    mutation = $"universe argument mismatch {lhs.Render()} vs {rhs.Render()}";
                }
            }
            else if (ordinary > 0 && _rng.Chance(30))
            {
                // The type one binder of the value is given differs from the type the same
                // binder has in the declared type. The body often does not use the variable,
                // and then nothing but comparing the two shows it.
                int at = tele.Count - 1 - _rng.Next(ordinary);
                Ty other = SideTypes[_rng.Next(SideTypes.Length)];
                if (other.Key == tele[at].Type.Key) other = Ty.Sig;
                if (_rng.Chance(50))
                {
                    valueDomains[at] = T(other);
                    value = CloseLam(tele, body, valueDomains);
                    mutation = $"in the value, the type of x{tele[at].Id} is {other.Key}";
                }
                else
                {
                    typeDomains[at] = T(other);
                    type = ClosePi(tele, T(goal), typeDomains);
                    mutation = $"in the type, the type of x{tele[at].Id} is {other.Key}";
                }
            }
            else if (_rng.Chance(25))
            {
                type = DiffMutator.Mutate(type, _rng, _levelParams, null, out string note);
                mutation = "in the type, " + note;
            }
            else
            {
                value = DiffMutator.Mutate(value, _rng, _levelParams, null, out string note);
                mutation = "in the value, " + note;
            }
        }
        else
        {
            // A later use gives the type variables of the patterns their types; an ordinary
            // variable that is itself a type has no such treatment.
            bool usable = !goal.HasTerms;
            foreach (TeleEntry entry in tele)
                usable &= !entry.Type.HasTerms && !(entry.Pattern == 0 && entry.Type.Kind == TyKind.Sort);
            if (usable) _pool.Add(new PoolDecl(name, _levelParams, [.. tele], goal));
        }

        return new PlannedDecl(name, _levelParams, kind, reducibility, type, value, mutation);
    }
}

/// <summary>The kinds of single mutation.</summary>
internal enum DiffMutation
{
    WrongArgument, LevelChange, LevelCount, BinderDomain, LetType, LetValue, LooseVariable,
    ProjIndex, ProjStruct, SwapArguments, UnknownConstant, LeafSwap, DropArgument, ExtraArgument,
    BinderKind, OtherVariable, OtherConstant,
}

/// <summary>Single mutations of a term: one node replaced, everything else as it was.</summary>
internal static class DiffMutator
{
    /// <summary>Pairs of constants of one type: one for the other is a near miss.</summary>
    private static readonly string[][] Alike =
    [
        ["a0", "a1"], ["Bool.true", "Bool.false"], ["pa1", "pa2"], ["One.unit", "un"], ["two", "d3"],
        ["d1", "d2"], ["pr", "p0"], ["Nat.add", "Nat.sub"], ["Nat.add", "Nat.mul"], ["Nat.beq", "Nat.ble"],
        ["Nat.succ", "Nat.pred"], ["Nat.succ", "double"],
    ];

    /// <summary>Pairs of constants of different types.</summary>
    private static readonly string[][] Unlike =
    [
        ["pfst", "psnd"], ["ptw", "prev"], ["pconst", "pswap"], ["pid", "pid2"], ["fA", "gA"], ["Nat", "A"],
        ["Bool", "One"], ["True", "P"], ["Lst.nil", "Lst.cons"], ["Vec.nil", "Vec.cons"], ["a0", "un"],
        ["Nat.zero", "Bool.false"], ["Eq.refl", "True.intro"], ["Pair.mk", "ptw"],
    ];

    private static readonly string[] Structures = ["Pair", "Sig", "One", "Nat", "Lst", "And", "Box"];

    private static Tm Junk(DiffRng rng) => rng.Next(10) switch
    {
        0 => Tm.N(rng.Next(3)),
        1 => Tm.C("a0"),
        2 => Tm.C("Bool.true"),
        3 => Tm.C("One.unit"),
        4 => new Tm.Sort(Lv.L0),
        5 => Tm.C("Nat"),
        6 => Tm.C("True.intro"),
        7 => Tm.C("fA"),
        8 => Tm.C("pr"),
        _ => new Tm.Sort(Lv.L1),
    };

    /// <summary>
    /// A type to put where another stood: mostly another type altogether, sometimes one that is
    /// the usual type of a binder written differently (a definition of it, or a redex), which
    /// only definitional equality shows to be the same.
    /// </summary>
    private static Tm JunkType(DiffRng rng) => rng.Next(11) switch
    {
        0 => Tm.C("Nat"),
        1 => Tm.C("Bool"),
        2 => Tm.C("A"),
        3 => Tm.C("One"),
        4 => new Tm.Sort(Lv.L0),
        5 => Tm.C("True"),
        6 => Tm.C("NatAlias"),
        7 => Tm.Ap(Tm.C("pid", Lv.L2), new Tm.Sort(Lv.L1), Tm.C("Nat")),
        8 => Tm.Ap(Tm.C("pid", Lv.L2), new Tm.Sort(Lv.L1), Tm.C("A")),
        9 => Tm.Ap(Tm.C("pid2", Lv.L2), new Tm.Sort(Lv.L1), Tm.C("Bool")),
        _ => new Tm.Sort(Lv.L1),
    };

    private static Lv OtherLevel(Lv level, DiffRng rng, string[] levelParams) => rng.Next(5) switch
    {
        0 => Lv.S(level),
        1 => level is Lv.Succ s ? s.Of : Lv.L0,
        2 when levelParams.Length > 0 => Lv.P(rng.Pick(levelParams)),
        3 => level.TryEval(out int n) && n == 0 ? Lv.L1 : Lv.L0,
        _ => Lv.M(level, Lv.L2),
    };

    private sealed record Site(Tm Node, int[] Scope);

    private static void Collect(Tm node, List<int> scope, List<Site> sites)
    {
        sites.Add(new Site(node, [.. scope]));
        Tm[] children = node.Children();
        for (int i = 0; i < children.Length; i++)
        {
            bool bound = node.BinderId >= 0 && i == children.Length - 1;
            if (bound) scope.Add(node.BinderId);
            Collect(children[i], scope, sites);
            if (bound) scope.RemoveAt(scope.Count - 1);
        }
    }

    private static Tm Rebuild(Tm node, ref int counter, int target, Tm replacement)
    {
        if (counter++ == target) return replacement;
        Tm[] children = node.Children();
        if (children.Length == 0) return node;
        var rebuilt = new Tm[children.Length];
        bool changed = false;
        for (int i = 0; i < children.Length; i++)
        {
            // Past the target nothing else changes, but the count must still pass every node
            // before it in this order.
            rebuilt[i] = counter > target ? children[i] : Rebuild(children[i], ref counter, target, replacement);
            changed |= !ReferenceEquals(rebuilt[i], children[i]);
        }

        return changed ? node.WithChildren(rebuilt) : node;
    }

    /// <summary>What a mutation of one kind makes of a node, or null where it does not apply.</summary>
    private static Tm? Apply(DiffMutation kind, Site site, DiffRng rng, string[] levelParams)
    {
        Tm node = site.Node;
        switch (kind)
        {
            case DiffMutation.WrongArgument:
                return node is Tm.App wrong ? new Tm.App(wrong.Fn, Junk(rng)) : null;

            case DiffMutation.LevelChange:
            {
                if (node is not Tm.Const { Levels.Length: > 0 } c) return null;
                var levels = (Lv[])c.Levels.Clone();
                int at = rng.Next(levels.Length);
                if (levels.Length > 1 && rng.Chance(40))
                {
                    int other = (at + 1) % levels.Length;
                    if (levels[at] == levels[other]) return null;
                    (levels[at], levels[other]) = (levels[other], levels[at]);
                }
                else
                {
                    levels[at] = OtherLevel(levels[at], rng, levelParams);
                }

                return new Tm.Const(c.Name, levels);
            }

            case DiffMutation.LevelCount:
            {
                if (node is not Tm.Const c) return null;
                if (c.Levels.Length > 0 && rng.Chance(50)) return new Tm.Const(c.Name, c.Levels[..^1]);
                return new Tm.Const(c.Name, [.. c.Levels, rng.Chance(50) ? Lv.L1 : Lv.L0]);
            }

            case DiffMutation.BinderDomain:
                return node switch
                {
                    Tm.Lam l => new Tm.Lam(l.Id, JunkType(rng), l.Body),
                    Tm.Pi p => new Tm.Pi(p.Id, JunkType(rng), p.Body),
                    _ => null,
                };

            case DiffMutation.LetType:
                return node is Tm.Let lt ? new Tm.Let(lt.Id, JunkType(rng), lt.Value, lt.Body) : null;

            case DiffMutation.LetValue:
                return node is Tm.Let lv ? new Tm.Let(lv.Id, lv.Type, Junk(rng), lv.Body) : null;

            case DiffMutation.LooseVariable:
                return node is Tm.Var or Tm.Const or Tm.Lit ? new Tm.Loose(rng.Next(3)) : null;

            case DiffMutation.ProjIndex:
                return node is Tm.Proj pi ? new Tm.Proj(pi.Struct, pi.Index + 1 + rng.Next(2), pi.Of) : null;

            case DiffMutation.ProjStruct:
            {
                if (node is not Tm.Proj ps) return null;
                string other = rng.Pick(Structures);
                return other == ps.Struct ? null : new Tm.Proj(other, ps.Index, ps.Of);
            }

            case DiffMutation.SwapArguments:
                return node is Tm.App { Fn: Tm.App inner } outer && !ReferenceEquals(inner.Arg, outer.Arg)
                    ? new Tm.App(new Tm.App(inner.Fn, outer.Arg), inner.Arg)
                    : null;

            case DiffMutation.UnknownConstant:
                return node is Tm.Const ? Tm.C("nowhere") : null;

            case DiffMutation.LeafSwap:
                switch (node)
                {
                    case Tm.Lit lit:
                        return new Tm.Lit(lit.Value == 0 || rng.Chance(60) ? lit.Value + 1 : lit.Value - 1);
                    case Tm.Const { Name: "Nat.zero" }:
                        return Tm.N(1);
                    case Tm.Const c:
                    {
                        // Of the pairs the constant is in, one drawn at random.
                        string? other = null;
                        int found = 0;
                        foreach (string[] twins in Alike)
                        {
                            int at = Array.IndexOf(twins, c.Name);
                            if (at >= 0 && rng.Next(++found) == 0) other = twins[1 - at];
                        }

                        return other is null ? null : new Tm.Const(other, c.Levels);
                    }
                    default:
                        return null;
                }

            case DiffMutation.DropArgument:
                return node is Tm.App drop ? drop.Fn : null;

            case DiffMutation.ExtraArgument:
                return node is Tm.Loose ? null : new Tm.App(node, Junk(rng));

            case DiffMutation.BinderKind:
                return node switch
                {
                    Tm.Lam l => new Tm.Pi(l.Id, l.Dom, l.Body),
                    Tm.Pi p => new Tm.Lam(p.Id, p.Dom, p.Body),
                    _ => null,
                };

            case DiffMutation.OtherVariable:
            {
                if (node is not Tm.Var v || site.Scope.Length < 2) return null;
                int other = site.Scope[rng.Next(site.Scope.Length)];
                return other == v.Id ? null : new Tm.Var(other);
            }

            case DiffMutation.OtherConstant:
            {
                if (node is not Tm.Const c) return null;
                foreach (string[] twins in Unlike)
                {
                    int at = Array.IndexOf(twins, c.Name);
                    if (at >= 0) return new Tm.Const(twins[1 - at], c.Levels);
                }

                string[] any = rng.Pick(Unlike);
                return new Tm.Const(any[rng.Next(2)], c.Levels);
            }

            default:
                return null;
        }
    }

    private static void Shuffle<T>(T[] items, DiffRng rng)
    {
        for (int i = items.Length - 1; i > 0; i--)
        {
            int j = rng.Next(i + 1);
            (items[i], items[j]) = (items[j], items[i]);
        }
    }

    /// <summary>
    /// The term with one node replaced. With <paramref name="only"/> the mutation is of that kind
    /// where the term has a place for it; otherwise, and failing that, of the first kind in a
    /// random order that has one.
    /// </summary>
    public static Tm Mutate(Tm root, DiffRng rng, string[] levelParams, DiffMutation? only, out string description)
    {
        var sites = new List<Site>();
        Collect(root, [], sites);

        DiffMutation[] kinds = Enum.GetValues<DiffMutation>();
        Shuffle(kinds, rng);
        if (only is { } wanted)
        {
            int at = Array.IndexOf(kinds, wanted);
            (kinds[0], kinds[at]) = (kinds[at], kinds[0]);
        }

        var order = new int[sites.Count];
        foreach (DiffMutation kind in kinds)
        {
            for (int i = 0; i < order.Length; i++) order[i] = i;
            Shuffle(order, rng);
            foreach (int at in order)
            {
                Tm? replacement = Apply(kind, sites[at], rng, levelParams);
                if (replacement is null) continue;

                int counter = 0;
                description = $"{kind} at node {at}: {sites[at].Node.Render()} => {replacement.Render()}";
                return Rebuild(root, ref counter, at, replacement);
            }
        }

        // Not reached: an argument can be added to the root of any term.
        throw new InvalidOperationException("No mutation applies to the term.");
    }
}
