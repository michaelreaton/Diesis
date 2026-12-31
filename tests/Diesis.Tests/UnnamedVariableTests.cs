// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A variable that neither the body nor the expected type names is not made. One that either of
/// them names is, and it stays apart from every other variable that is open with it.
/// </summary>
public sealed class UnnamedVariableTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        // D, Odd : Type with a : D and o : Odd. P : D -> Prop. U : Type has the one value u.
        // R : D -> U -> Prop with r : (z : D) -> R z u.
        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("m"), UseValueChecker = true };
            Axiom("D", Type0);
            Axiom("Odd", Type0);
            Axiom("a", C("D"));
            Axiom("o", C("Odd"));
            Axiom("P", Pi(C("D"), Prop));
            Tc.AddInductive(new InductiveDecl(N("U"), [], Type0, 0, 0, [new ConstructorDecl(N("u"), C("U"))]), N("U.rec"));
            Axiom("R", Pi(C("D"), Pi(C("U"), Prop)));
            Axiom("r", Pi(C("D"), App(C("R"), V(0), C("u"))));
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string name) => Names.FromParts(name);
        public ExprId C(string name) => Arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId Pi(ExprId from, ExprId to) => Arena.Forall(N("x"), from, to);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        public int VariablesOf(string type)
        {
            ValueStore store = Tc.ValueCheckerForTesting!.StoreForTesting;
            uint wanted = store.MkConstMono(N(type));
            int found = 0;
            for (uint i = 0; i < store.NextValue; i += ValNodes.Step)
                if (store.Nodes[i].Kind == ValKind.NeuLocal && store.Nodes[i].B == wanted) found++;
            return found;
        }
    }

    [Theory]
    [InlineData("function")]
    [InlineData("type")]
    [InlineData("written")]
    [InlineData("second")]
    [InlineData("register")]
    [InlineData("pattern")]
    [InlineData("several")]
    public void Only_a_variable_that_something_names_is_made(string way)
    {
        foreach (bool named in new[] { false, true })
        {
            var f = new Fixture();
            ExprId d = f.C("D"), odd = f.C("Odd"), a = f.C("a");
            f.Axiom("F", f.Pi(f.Type0, f.Type0));
            f.Axiom("fa", f.App(f.C("F"), d));
            // of : (T : Type) -> T -> D, so that a body can name a variable of any type.
            f.Axiom("of", f.Pi(f.Type0, f.Pi(f.V(0), d)));
            f.Axiom("On", f.Pi(f.Type0, f.Pi(f.V(0), f.Type0)));
            ExprId body = named ? f.App(f.C("of"), odd, f.V(0)) : a;
            switch (way)
            {
                case "function":
                    // A function at the head of a call has no expected type.
                    f.Def("t", d, f.App(f.Lam(odd, body), f.C("o")));
                    break;
                case "type":
                    f.Def("t", f.Type0, f.Pi(odd, named ? f.App(f.C("On"), odd, f.V(0)) : d));
                    break;
                case "written":
                    f.Def("t", d, f.Arena.Let(f.N("g"), f.Pi(odd, d), f.Lam(odd, body), a));
                    break;
                case "second":
                    // The type names the first variable, and is read as it is written from there on.
                    f.Axiom("s", f.Pi(d, f.Pi(d, f.App(f.C("P"), f.V(1)))));
                    f.Def("t", d, f.Arena.Let(f.N("g"),
                        f.Pi(d, f.Pi(odd, f.App(f.C("P"), f.V(1)))),
                        f.Lam(d, f.Lam(odd, f.App(f.C("s"), f.V(1), body))), a));
                    break;
                case "register":
                    f.Axiom("take", f.Pi(f.Type0, f.Pi(f.Type0, f.Pi(f.Pi(f.V(1), f.V(1)), d))));
                    f.Def("t", d, f.App(f.C("take"), odd, d, f.Lam(odd, body)));
                    break;
                case "pattern":
                    // Such a domain is compiled when the types of a few arguments were compared with it.
                    f.Axiom("make", f.Pi(d, f.App(f.C("F"), d)));
                    f.Axiom("take", f.Pi(f.Type0, f.Pi(f.Type0, f.Pi(f.Pi(f.V(1), f.App(f.C("F"), f.V(1))), d))));
                    for (int i = 0; i < 6; i++)
                    {
                        f.Axiom("make" + i, f.Pi(d, f.App(f.C("F"), d)));
                        f.Def("warm" + i, d, f.App(f.C("take"), d, d, f.C("make" + i)));
                    }
                    f.Def("t", d, f.App(f.C("take"), odd, d, f.Lam(odd, f.App(f.C("make"), body))));
                    break;
                default:
                    // several
                    f.Axiom("both", f.Pi(f.Type0, f.Pi(f.Pi(d, f.Pi(f.V(1), d)), d)));
                    f.Def("t", d, f.App(f.C("both"), odd, f.Lam(d, f.Lam(odd, body))));
                    break;
            }
            Assert.Equal(named ? 1 : 0, f.VariablesOf("Odd"));
        }
    }

    // R z x is R z u because U has one value, and to see that takes the type of the variable x.
    [Theory]
    [InlineData("first", true)]
    [InlineData("second", true)]
    [InlineData("argument", true)]
    [InlineData("first", false)]
    [InlineData("second", false)]
    [InlineData("argument", false)]
    public void A_variable_that_only_the_type_names_is_there_for_the_type(string way, bool right)
    {
        var f = new Fixture();
        ExprId d = f.C("D"), a = f.C("a"), unit = f.C("U");
        f.Axiom("b", d);
        // The wrong one says R b x where the body proves R a u.
        ExprId at = right ? a : f.C("b");
        ExprId type, value;
        if (way == "first")
        {
            type = f.Pi(unit, f.App(f.C("R"), at, f.V(0)));
            value = f.Lam(unit, f.App(f.C("r"), a));
        }
        else
        {
            type = f.Pi(d, f.Pi(unit, f.App(f.C("R"), right ? f.V(1) : at, f.V(0))));
            value = f.Lam(d, f.Lam(unit, f.App(f.C("r"), f.V(1))));
        }
        ExprId term;
        if (way == "argument")
        {
            f.Axiom("take", f.Pi(type, d));
            term = f.App(f.C("take"), value);
        }
        else term = f.Arena.Let(f.N("g"), type, value, a);
        if (right) f.Def("t", d, term);
        else Assert.Throws<TypeCheckException>(() => f.Def("t", d, term));
    }

    // Under x : D a part with an unnamed variable is judged, and then y : D is opened. If the count
    // of open variables came back wrong, y would be x and P x would pass for P y.
    [Theory]
    [InlineData("function")]
    [InlineData("type")]
    [InlineData("argument")]
    [InlineData("written")]
    public void Variables_that_are_opened_after_an_unnamed_one_stay_apart(string way)
    {
        foreach (bool right in new[] { true, false })
        {
            var f = new Fixture();
            ExprId d = f.C("D"), odd = f.C("Odd"), a = f.C("a");
            f.Axiom("take", f.Pi(f.Pi(odd, d), d));
            (ExprId partType, ExprId part) = way switch
            {
                "function" => (d, f.App(f.Lam(odd, f.V(1)), f.C("o"))),
                "type" => (f.Type0, f.Pi(odd, d)),
                "argument" => (d, f.App(f.C("take"), f.Lam(odd, f.V(1)))),
                _ => (f.Pi(odd, d), f.Lam(odd, f.V(1))),
            };
            // (x y : D) -> P x -> P x, or P y at the end
            ExprId type = f.Pi(d, f.Pi(d, f.Pi(f.App(f.C("P"), f.V(1)), f.App(f.C("P"), f.V(right ? 2u : 1u)))));
            ExprId rest = f.Lam(d, f.Lam(f.App(f.C("P"), f.V(2)), f.V(0)));
            ExprId value = f.Lam(d, f.Arena.Let(f.N("g"), partType, part, rest));
            if (right) f.Def("t", type, value);
            else Assert.Throws<TypeCheckException>(() => f.Def("t", type, value));
        }
    }

    // The same for a call whose function is written out: its argument is judged right after the
    // function, with nothing in between that would put the count back.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_argument_after_a_function_with_an_unnamed_variable_has_a_variable_of_its_own(bool right)
    {
        var f = new Fixture();
        ExprId d = f.C("D"), odd = f.C("Odd");
        // take : (x : D) -> ((y : D) -> P x -> P x) -> D, or P y at the end
        f.Axiom("take", f.Pi(d, f.Pi(f.Pi(d, f.Pi(f.App(f.C("P"), f.V(1)), f.App(f.C("P"), f.V(right ? 2u : 1u)))), d)));
        ExprId function = f.Lam(odd, f.App(f.C("take"), f.V(1)));
        ExprId argument = f.Lam(d, f.Lam(f.App(f.C("P"), f.V(1)), f.V(0)));
        ExprId value = f.Lam(d, f.App(function, f.C("o"), argument));
        if (right) f.Def("t", f.Pi(d, d), value);
        else Assert.Throws<TypeCheckException>(() => f.Def("t", f.Pi(d, d), value));
    }

    [Fact]
    public void Two_named_variables_of_one_type_stay_apart_with_an_unnamed_one_between_them()
    {
        var f = new Fixture();
        ExprId d = f.C("D"), a = f.C("a");
        // take : ((x _ y : D) -> P x -> P x) -> D, or P y at the end
        foreach (bool right in new[] { true, false })
        {
            string name = right ? "good" : "bad";
            f.Axiom(name, f.Pi(f.Pi(d, f.Pi(d, f.Pi(d, f.Pi(f.App(f.C("P"), f.V(2)), f.App(f.C("P"), f.V(right ? 3u : 1u)))))), d));
            ExprId term = f.App(f.C(name), f.Lam(d, f.Lam(d, f.Lam(d, f.Lam(f.App(f.C("P"), f.V(2)), f.V(0))))));
            if (right) f.Def("t", d, term);
            else Assert.Throws<TypeCheckException>(() => f.Def("t2", d, term));
        }
    }
}
