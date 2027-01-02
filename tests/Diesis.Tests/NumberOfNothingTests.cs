// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A term, a level and a name are numbers, and everybody can make one up. A number that names nothing today can name
/// something tomorrow, and in another arena it is something else. So none may get into a constant or into a term.
/// </summary>
public sealed class NumberOfNothingTests
{
    private sealed class World
    {
        internal readonly NameTable Names = new();
        internal readonly LevelArena L = new();
        internal readonly ExprArena A;
        internal readonly Env E = new();
        internal readonly TypeChecker Tc;
        internal World()
        {
            A = new ExprArena(L);
            Tc = new TypeChecker(E, A) { MotiveUniverse = N("motive") };
        }
        internal NameId N(string s) => Names.Str(NameId.Anonymous, s);

        // ∀ (p : Prop), p   and   ∀ (p : Prop), p → p   with its proof
        internal ExprId Everything => A.Forall(N("p"), A.Sort(LevelArena.Zero), A.BVar(0));
        internal ExprId Harmless => A.Forall(N("p"), A.Sort(LevelArena.Zero), A.Forall(N("h"), A.BVar(0), A.BVar(1)));
        internal ExprId Proof => A.Lam(N("p"), A.Sort(LevelArena.Zero), A.Lam(N("h"), A.BVar(0), A.BVar(0)));
    }

    /// <summary>
    /// The theorem <c>foo</c> has the number of its statement in the first arena. In the second one that number is
    /// <c>∀ p, p</c>, of which <c>foo</c> would be a proof.
    /// </summary>
    [Fact]
    public void A_second_checker_cannot_read_the_constants_with_other_terms()
    {
        var w = new World();
        ExprId harmless = w.Harmless, proof = w.Proof;
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("foo"), [], harmless, proof);

        var other = new ExprArena(new LevelArena());
        ExprId prop = other.Sort(LevelArena.Zero), variable = other.BVar(0);
        while (ExprArena.IndexOf(harmless) > other.Count) other.BVar((uint)other.Count + 7);
        Assert.Equal(harmless, other.Forall(w.N("p"), prop, variable));

        Assert.Throws<InvalidOperationException>(() => new TypeChecker(w.E, other));
        // With the same terms a second one is welcome.
        new TypeChecker(w.E, w.A).AddDeclaration(ConstantKind.Theorem, w.N("again"), [], harmless, w.A.Const(w.N("foo"), []));
    }

    [Fact]
    public void A_fork_checks_the_terms_of_its_own_checker()
    {
        World w = new(), other = new();
        ExprId everything = w.Everything;
        w.Tc.Register(ConstantKind.Theorem, w.N("foo"), [], everything, w.Proof);
        w.E.Freeze();
        w.A.Freeze();
        other.A.Freeze();
        Assert.Throws<ArgumentException>(() => w.Tc.Fork(other.A.Fork(other.L.Fork())));
        w.Tc.Fork(w.A.Fork(w.L.Fork()));
    }

    /// <summary>
    /// A term takes three numbers and is known by the first. Read from the third on, the last term here is a
    /// constant, of the name that the next term writes there.
    /// </summary>
    private static ExprId MadeUp(World w, string which)
    {
        ExprId last = w.A.BVar((uint)ExprKind.Const);
        Assert.Equal(w.A.Count - 1, ExprArena.IndexOf(last));
        return which switch
        {
            "inside of a term" => new ExprId(last.Value + 2),
            "the next term" => ExprArena.TermAt(w.A.Count),
            _ => new ExprId(uint.MaxValue),
        };
    }

    public static TheoryData<string, string> MadeUpTerms()
    {
        var all = new TheoryData<string, string>();
        foreach (string place in (string[])["type", "value", "inductive type", "constructor", "second inductive type", "second constructor", "stated recursor", "stated rule", "quotient"])
            foreach (string which in (string[])["inside of a term", "the next term", "the last number"]) all.Add(place, which);
        return all;
    }

    [Theory]
    [MemberData(nameof(MadeUpTerms))]
    public void A_declaration_is_made_of_terms(string place, string which)
    {
        var w = new World();
        NameId foo = w.N("foo"), t = NameId.Anonymous, other = w.N("Other"), u = w.N("u");
        ExprId prop = w.A.Sort(LevelArena.Zero), harmless = w.Harmless, proof = w.Proof, self = w.A.Const(t, []), others = w.A.Const(other, []);
        w.A.FVar(0);
        ExprId no = MadeUp(w, which);
        InductiveDecl Family(NameId name, ExprId type, ExprId constructor) => new(name, [], type, 0, 0, [new ConstructorDecl(w.N(name == t ? "a" : "b"), constructor)]);
        Assert.Throws<ArgumentOutOfRangeException>(() =>
        {
            switch (place)
            {
                case "type": w.Tc.AddDeclaration(ConstantKind.Axiom, foo, [], no, null); break;
                case "value": w.Tc.AddDeclaration(ConstantKind.Theorem, foo, [], harmless, no); break;
                case "inductive type": w.Tc.AddInductive(Family(t, no, self), w.N("rec")); break;
                case "constructor": w.Tc.AddInductive(Family(t, prop, no), w.N("rec")); break;
                case "second inductive type": w.Tc.AddInductiveFamily([Family(t, prop, self), Family(other, no, others)], [w.N("rec"), w.N("rec2")]); break;
                case "second constructor": w.Tc.AddInductiveFamily([Family(t, prop, self), Family(other, prop, no)], [w.N("rec"), w.N("rec2")]); break;
                case "stated recursor": w.Tc.AddInductiveFamily([Family(t, prop, self)], [w.N("rec")], stated: new StatedRecursor(no, [harmless])); break;
                case "stated rule": w.Tc.AddInductiveFamily([Family(t, prop, self)], [w.N("rec")], stated: new StatedRecursor(harmless, [no])); break;
                default: w.Tc.AddQuot(new QuotNames(foo, w.N("mk"), w.N("lift"), w.N("ind"), w.N("Eq")), QuotConstant.Type, foo, [u], no); break;
            }
        });
        Assert.Equal(0, w.E.Count);
    }

    private delegate ReadOnlySpan<LevelId> LevelsOf(ExprId term);

    private const BindingFlags Every = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly;

    /// <summary>Each method of the terms and of the levels is called with each of its terms or levels made up, one at a time.</summary>
    [Fact]
    public void Nothing_is_made_of_a_number_that_names_nothing()
    {
        var found = new List<string>();
        int asked = 0;
        foreach (MethodInfo method in new[] { typeof(ExprArena), typeof(LevelArena) }.SelectMany(static t => t.GetMethods(Every)).Where(static m => !m.IsPrivate))
        {
            ParameterInfo[] parameters = method.GetParameters();
            for (int at = 0; at < parameters.Length; at++)
            {
                Type kind = parameters[at].ParameterType;
                if (kind != typeof(ExprId) && kind != typeof(LevelId)) continue;
                // What is called like this is only a place to look first, and the term is made of the others. It comes from
                // a stated recursor, which is asked for its terms: see the test above.
                if (parameters[at].Name == "like") continue;
                // A method that takes a span cannot be called like this, and has a test below.
                if (parameters.Any(static p => p.ParameterType.IsByRefLike)) continue;
                for (int which = 0; which < 4; which++)
                {
                    var w = new World();
                    ExprId good = w.A.App(w.A.BVar(1), w.A.Sort(w.L.Param(w.N("u"))));
                    LevelId level = w.L.Succ(w.L.Param(w.N("u")));
                    w.A.BVar(0);
                    object bad = kind == typeof(ExprId)
                        ? which switch { 0 => new ExprId(good.Value + 1), 1 => new ExprId(good.Value + 2), 2 => ExprArena.TermAt(w.A.Count), _ => new ExprId(uint.MaxValue) }
                        : which switch { 0 => new LevelId(w.L.Count), 1 => new LevelId(w.L.Count + 1), 2 => new LevelId(-1), _ => new LevelId(int.MinValue) };
                    object?[] given = [.. parameters.Select((p, i) => i == at ? bad
                        : p.ParameterType == typeof(ExprId) ? good
                        : p.ParameterType == typeof(LevelId) ? level
                        : p.ParameterType == typeof(NameId) ? w.N("name")
                        : p.ParameterType == typeof(NameTable) ? w.Names
                        : p.ParameterType == typeof(ExprKind) ? ExprKind.ForallE
                        // What a method hands out, and a step to count that nobody wants to hear of.
                        : p.IsOut || p.ParameterType == typeof(Action) ? null
                        : Activator.CreateInstance(p.ParameterType))];
                    int terms = w.A.Count, levels = w.L.Count;
                    asked++;
                    if (method.ReturnType.IsByRefLike)
                    {
                        // Reflection cannot hand back a span. The one method that gives one reads the levels of a constant.
                        LevelsOf read = method.CreateDelegate<LevelsOf>(w.A);
                        Assert.NotNull(Record.Exception(() => { _ = read((ExprId)bad); }));
                    }
                    else
                    {
                        try { method.Invoke(method.IsStatic ? null : method.DeclaringType == typeof(ExprArena) ? w.A : w.L, given); }
                        catch (TargetInvocationException) { }
                    }
                    if ((terms, levels) != (w.A.Count, w.L.Count)) found.Add($"{method.DeclaringType!.Name}.{method.Name}, {parameters[at].Name}, {which}");
                }
            }
        }
        Assert.Empty(found);
        Assert.True(asked > 120, $"only {asked}");
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(int.MinValue)]
    public void A_constant_has_levels(int number)
    {
        var w = new World();
        LevelId no = new(number < 0 ? number : w.L.Count + number);
        int terms = w.A.Count, levels = w.L.Count;
        Assert.ThrowsAny<ArgumentException>(() => w.A.Const(w.N("foo"), [LevelArena.Zero, no]));
        Assert.Equal(terms, w.A.Count);
        Assert.Equal(levels, w.L.Count);
    }

    [Fact]
    public void Two_names_are_two_universe_parameters()
    {
        var w = new World();
        int[] numbers = [0, 1, 2, 1 << 15, 1 << 16, 1 << 24, 1 << 29, (1 << 29) + 1, 1 << 30, (1 << 30) + 1, int.MaxValue - 1, int.MaxValue];
        Assert.Equal(numbers.Length, numbers.Select(n => w.L.Param(new NameId(n))).Distinct().Count());
        Assert.Equal(numbers, numbers.Select(n => w.L.ParamName(w.L.Param(new NameId(n))).Value));
        Assert.Equal(numbers.Length, numbers.Select(n => w.A.Const(new NameId(n), [])).Distinct().Count());
        Assert.Equal(numbers, numbers.Select(n => w.A.ConstName(w.A.Const(new NameId(n), [])).Value));
    }

    /// <summary>
    /// A negative number stands for a built-in that is not there yet, so a constant with such a name would be
    /// computed with like a built-in.
    /// </summary>
    [Theory]
    [InlineData(-1)]
    [InlineData(int.MinValue)]
    public void A_constant_has_a_name(int number)
    {
        var no = new NameId(number);
        (string Place, Action<World> Do)[] ways =
        [
            ("declaration", w => w.Tc.AddDeclaration(ConstantKind.Theorem, no, [], w.Harmless, w.Proof)),
            ("parameter", w => w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("foo"), [no], w.Harmless, w.Proof)),
            ("type", w => w.Tc.AddInductive(Box(w, no, w.N("mk")), w.N("rec"))),
            ("constructor", w => w.Tc.AddInductive(Box(w, w.N("Box"), no), w.N("rec"))),
            ("recursor", w => w.Tc.AddInductive(Box(w, w.N("Box"), w.N("mk")), no)),
            ("parameter of a type", w => w.Tc.AddInductive(new InductiveDecl(w.N("Box"), [no], w.A.Sort(w.L.Literal(1)), 0, 0, []), w.N("rec"))),
            ("quotient", w => w.Tc.AddQuot(new QuotNames(no, w.N("mk"), w.N("lift"), w.N("ind"), w.N("Eq")), QuotConstant.Type, no, [w.N("u")], QuotientType(w))),
            ("built-in", w => w.Tc.ReserveBuiltins(new BuiltinNames { NatAdd = no })),
        ];
        foreach ((string place, Action<World> run) in ways)
        {
            var w = new World();
            Exception? refused = Record.Exception(() => run(w));
            Assert.True(refused is ArgumentException or TypeCheckException, $"{place}: {refused?.GetType().Name ?? "accepted"}");
            Assert.Equal((place, 0), (place, w.E.Count));
            Assert.False(w.Tc.IsReservedName(no));
        }
    }

    private static InductiveDecl Box(World w, NameId name, NameId constructor)
        => new(name, [], w.A.Sort(w.L.Literal(1)), 0, 0, [new ConstructorDecl(constructor, w.A.Const(name, []))]);

    private static ExprId QuotientType(World w)
    {
        NameId none = NameId.Anonymous;
        LevelId u = w.L.Param(w.N("u"));
        ExprId sort = w.A.Sort(u), relation = w.A.Forall(none, w.A.BVar(0), w.A.Forall(none, w.A.BVar(1), w.A.Sort(LevelArena.Zero)));
        return w.A.Forall(none, sort, w.A.Forall(none, relation, LeanProfile.Renovated ? w.A.Sort(w.L.Max(w.L.Succ(LevelArena.Zero), u)) : sort));
    }

    /// <summary>
    /// The names that were taken before the one that is refused are given back. Otherwise two names could be reserved for
    /// one built-in, and the check of the first would make the kernel compute with the second, which nobody checked.
    /// </summary>
    [Fact]
    public void Built_ins_are_reserved_all_or_none()
    {
        var w = new World();
        NameId first = w.N("first"), second = w.N("second");
        Assert.Throws<ArgumentException>(() => w.Tc.ReserveBuiltins(new BuiltinNames { NatAdd = first, OptParam = first }));
        Assert.False(w.Tc.IsReservedName(first));
        Assert.Equal((0, 0), w.Tc.BuiltinCounts);
        w.Tc.ReserveBuiltins(new BuiltinNames { NatAdd = second });
        Assert.True(w.Tc.IsReservedName(second));
        Assert.False(w.Tc.IsReservedName(first));
    }
}
