// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The domain of a binder is compiled at its second use, in place. When a function is applied
/// inside its own argument, the inner use compiles the domain while the outer one still holds
/// the binder as it was before. Both must accept the same arguments, and a wrong one must be
/// rejected at every depth, whichever form of the domain is in force there.
/// </summary>
public sealed class Round36NestedBinderTests
{
    private const int Depth = 6;

    private sealed class World
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly ExprArena _arena;
        private readonly TypeChecker _tc;

        public World(string kind)
        {
            _arena = new ExprArena(_levels);
            _tc = new TypeChecker(new Env(), _arena) { UseValueChecker = true };
            _tc.MotiveUniverse = _names.FromParts("motive_u");
            ExprId type = _arena.Sort(_levels.Literal(1));
            Axiom("A", type);
            Axiom("P", Pi(C("A"), type));
            Axiom("g", Pi(C("A"), Pi(C("A"), C("A"))));
            Axiom("both", Pi(C("A"), Pi(C("A"), C("A"))));
            Declare(ConstantKind.Definition, "Q", Pi(C("A"), type), Lam(C("A"), App(C("P"), V(0))));
            // step : (a : A) -> Domain a -> Result a,   seed : (a : A) -> Result a
            Axiom("step", Pi(C("A"), Pi(Domain(kind, 0), Result(kind, 1))));
            Axiom("seed", Pi(C("A"), Result(kind, 0)));
        }

        public ExprId V(uint index) => _arena.BVar(index);
        public ExprId C(string name) => _arena.Const(_names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => _arena.Forall(_names.FromParts("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => _arena.Lam(_names.FromParts("x"), domain, body);

        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = _arena.App(f, a);
            return f;
        }

        public void Axiom(string name, ExprId type) => Declare(ConstantKind.Axiom, name, type, null);

        private void Declare(ConstantKind kind, string name, ExprId type, ExprId? value)
            => _tc.AddDeclaration(kind, _names.FromParts(name), [], type, value);

        private ExprId Domain(string kind, uint a)
            => kind == "abbreviation" ? App(C("Q"), V(a)) : Result(kind, a);

        // The type that `step` returns and `seed` has, over the variable `a`.
        private ExprId Result(string kind, uint a)
        {
            switch (kind)
            {
                case "application" or "abbreviation": return App(C("P"), V(a));
                case "pattern": return App(C("P"), App(C("g"), V(a), App(C("g"), V(a), V(a))));
                case "arrow": return Pi(C("A"), App(C("P"), V(a + 1)));
                case "dependent": return Pi(C("A"), App(C("P"), App(C("g"), V(0), V(a + 1))));
                case "wide":
                    ExprId wide = V(a);
                    for (int i = 0; i < 40; i++) wide = App(C("g"), wide, V(a));
                    return App(C("P"), wide);
                default: throw new ArgumentOutOfRangeException(nameof(kind));
            }
        }

        // Under (a b : A): step a (step a (... (seed a))), with b in place of a at depth `wrong`.
        public ExprId Nest(int depth, int wrong)
        {
            ExprId At(int d) => d == wrong ? V(0) : V(1);
            ExprId term = App(C("seed"), At(depth));
            for (int d = depth - 1; d >= 0; d--) term = App(C("step"), At(d), term);
            return term;
        }

        public void Check(string name, string kind, ExprId body)
            => Declare(ConstantKind.Definition, name, Pi(C("A"), Pi(C("A"), Result(kind, 1))),
                Lam(C("A"), Lam(C("A"), body)));

        // The same for a body of type A.
        public void CheckNumber(string name, ExprId body)
            => Declare(ConstantKind.Definition, name, Pi(C("A"), Pi(C("A"), C("A"))),
                Lam(C("A"), Lam(C("A"), body)));
    }

    public static TheoryData<string> Kinds => ["application", "abbreviation", "pattern", "arrow", "dependent", "wide"];

    [Theory]
    [MemberData(nameof(Kinds))]
    public void A_function_inside_its_own_argument_is_accepted(string kind)
    {
        for (int depth = 0; depth <= Depth; depth++)
        {
            var w = new World(kind);
            w.Check("case", kind, w.Nest(depth, wrong: -1));
            // The binder is compiled by now.
            w.Check("again", kind, w.Nest(depth + 1, wrong: -1));
        }
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void A_wrong_argument_is_rejected_at_every_depth(string kind)
    {
        for (int depth = 0; depth <= Depth; depth++)
            for (int wrong = 0; wrong <= depth; wrong++)
            {
                var fresh = new World(kind);
                Assert.Throws<TypeCheckException>(() => fresh.Check("case", kind, fresh.Nest(depth, wrong)));

                var used = new World(kind);
                used.Check("before", kind, used.Nest(Depth, wrong: -1));
                Assert.Throws<TypeCheckException>(() => used.Check("case", kind, used.Nest(depth, wrong)));
                // A rejected one leaves nothing behind that changes the next answer.
                used.Check("after", kind, used.Nest(depth, wrong: -1));
            }
    }

    // Enough new functions inside one argument to move the table of binders as well.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_table_may_move_while_an_argument_is_checked(bool wrong)
    {
        const int functions = 1024, arity = 24;
        const string kind = "pattern";
        var w = new World(kind);
        ExprId type = w.C("A");
        for (int i = 0; i < arity; i++) type = w.Pi(w.C("A"), type);
        var parts = new ExprId[functions];
        for (int f = 0; f < functions; f++)
        {
            w.Axiom("f" + f, type);
            parts[f] = w.C("f" + f);
            for (int i = 0; i < arity; i++) parts[f] = w.App(parts[f], w.V(1));
        }
        for (int n = functions; n > 1; n /= 2)
            for (int i = 0; i < n / 2; i++) parts[i] = w.App(w.C("both"), parts[2 * i], parts[2 * i + 1]);
        ExprId big = parts[0];

        // keep : (x : A) -> Result x -> A
        w.Axiom("keep", w.Pi(w.C("A"), w.Pi(
            w.App(w.C("P"), w.App(w.C("g"), w.V(0), w.App(w.C("g"), w.V(0), w.V(0)))), w.C("A"))));
        ExprId inner = w.App(w.C("step"), wrong ? w.V(1) : big, w.App(w.C("seed"), big));
        ExprId body = w.App(w.C("keep"), big, w.App(w.C("step"), big, inner));
        void Define() => w.CheckNumber("case", body);
        if (wrong) Assert.Throws<TypeCheckException>(Define);
        else Define();
    }
}
