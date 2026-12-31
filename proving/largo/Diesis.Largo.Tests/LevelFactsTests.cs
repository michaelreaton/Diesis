// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using Diesis.Rules;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>What levels make of a term that stays is kept from the second declaration on that asks for it. <c>Levels.lean</c> says what is declared here.</summary>
public sealed class LevelFactsTests
{
    private readonly Answers _answers;
    private readonly Core _rules;
    private readonly Steps _steps;
    private readonly Trees _trees;

    public LevelFactsTests()
    {
        var checker = new Checker(AppContext.BaseDirectory);
        Assert.Equal((Verdict.Accepted, 18), (checker.Check(Path.Combine(AppContext.BaseDirectory, "levels.ndjson")), checker.Declarations));
        _answers = checker.Answers!;
        (_rules, _steps, _trees) = (_answers.Core, _answers.Steps, new Trees(_answers.Core));
        End();
    }

    /// <summary>The number that the rules have for this name.</summary>
    private int Name(params string[] parts)
    {
        int name = parts.Aggregate(_trees.Tree(0), (before, part) => _trees.Tree(1, before, _trees.Text(part)));
        return _rules.Term(_rules.PairAt(_answers.PairOf(_trees.Tree(3, name, _trees.Tree(0)))).Term).First;
    }

    private int Level(int number) => number == 0 ? _steps.Zero : _steps.Successor(Level(number - 1));

    private int Constant(int name, params int[] levels) => _steps.Constant(name, levels.Reverse().Aggregate(_steps.NoLevels, (others, level) => _steps.Levels(level, others)));

    private int Apply(params int[] terms) => terms.Aggregate(_steps.Apply);

    /// <summary>The terms and the facts of a declaration go.</summary>
    private void End()
    {
        _steps.Forget(0);
        _rules.Release();
    }

    /// <summary>Lets some declarations one after the other ask the same.</summary>
    /// <returns>How many facts each of them has made for it.</returns>
    private int[] Ask(int declarations, Action ask)
    {
        int[] made = new int[declarations];
        for (int i = 0; i < declarations; i++)
        {
            _steps.LevelFacts.KeepAsked(_steps);
            int before = _rules.FactCount;
            ask();
            made[i] = _rules.FactCount - before;
            End();
        }
        return made;
    }

    private void Is(int kind, int left, int right, int fact) => Assert.Equal((kind, left, right), (_rules.Fact(fact).Kind, _rules.Fact(fact).Left, _rules.Fact(fact).Right));

    [Fact]
    public void TheTypeOfAConstantIsMadeTwice()
    {
        int same = Name("Levels", "Same");
        End();
        Assert.Equal([2, 2, 1, 1], Ask(4, () =>
        {
            int constant = Constant(same, Level(5)), sort = _steps.Sort(Level(5));
            Is(Says.HasType, constant, _steps.Binder(Kinds.ForAll, sort, sort), _steps.Leaf(constant, true));
        }));
    }

    [Fact]
    public void TheValueOfADefinitionIsMadeTwice()
    {
        int same = Name("Levels", "Same");
        End();
        Assert.Equal([2, 2, 1, 1], Ask(4, () =>
        {
            int constant = Constant(same, Level(5)), sort = _steps.Sort(Level(5)), variable = _steps.Bound(0);
            Is(Says.Reduces, constant, _steps.Binder(Kinds.Lambda, sort, Apply(_steps.Binder(Kinds.Lambda, sort, variable), variable)), _steps.Unfold(0, constant));
        }));
    }

    [Fact]
    public void TheRuleOfARecursorIsMadeTwice()
    {
        int recursor = Name("Levels", "Chain", "rec"), none = Name("Levels", "Chain", "none"), more = Name("Levels", "Chain", "more"), zero = Name("Nat", "zero"), successor = Name("Nat", "succ");
        End();
        int[] made = Ask(4, () =>
        {
            int type = _steps.Free(0, _steps.Sort(Level(6))), number = Constant(zero), first = _steps.Free(1, type), others = Apply(Constant(none, Level(5)), type);
            // Nobody looks at the types of these three.
            int motive = _steps.Free(2, _steps.Sort(Level(0))), ifNone = _steps.Free(3, _steps.Sort(Level(0))), ifMore = _steps.Free(4, _steps.Sort(Level(0)));
            int function = Apply(Constant(recursor, Level(7), Level(5)), type, motive, ifNone, ifMore);
            int term = Apply(function, Apply(Constant(successor), number), Apply(Constant(more, Level(5)), type, number, first, others));
            Is(Says.Reduces, term, Apply(ifMore, number, first, others, Apply(function, number, others)), new Search(_steps).ReduceFully(term));
        });
        Assert.Equal((made[0], made[2], 1), (made[1], made[3], made[0] - made[2]));
    }

    /// <summary>A constructor that is a proof has to fit to the recursor. For that its levels are compared, and its type is looked at.</summary>
    [Fact]
    public void TheLevelsOfAConstructorAreMadeTwice()
    {
        int recursor = Name("Levels", "Both", "rec"), both = Name("Levels", "Both", "mk"), equal = Name("Eq");
        End();
        int[] made = Ask(4, () =>
        {
            int type = _steps.Free(0, _steps.Sort(Level(6))), holds = _steps.Binder(Kinds.ForAll, type, Apply(Constant(equal, Level(6)), type, _steps.Bound(0), _steps.Bound(0)));
            int first = _steps.Free(1, holds), second = _steps.Free(2, holds);
            // Nobody looks at the types of these two.
            int motive = _steps.Free(3, _steps.Sort(Level(0))), ifBoth = _steps.Free(4, _steps.Sort(Level(0)));
            int term = Apply(Constant(recursor, Level(7), Level(5)), type, motive, ifBoth, Apply(Constant(both, Level(5)), type, first, second));
            Is(Says.Reduces, term, Apply(ifBoth, first, second), new Search(_steps).ReduceFully(term));
        });
        Assert.Equal((made[0], made[2], 2), (made[1], made[3], made[0] - made[2]));
    }

    [Fact]
    public void TheTypeOfAProjectionIsMadeTwice()
    {
        int carrier = Name("Levels", "Carrier");
        End();
        int[] made = Ask(4, () =>
        {
            int term = _steps.Projection(carrier, 0, _steps.Free(0, Constant(carrier, Level(5))));
            Is(Says.WouldHaveType, term, _steps.Sort(Level(6)), new Search(_steps).Infer(term, false));
        });
        Assert.Equal((made[0], made[2], 1), (made[1], made[3], made[0] - made[2]));
    }

    /// <summary>A projection out of a proposition looks at the type of the constructor, too.</summary>
    [Fact]
    public void TheTypeOfAConstructorIsMadeTwice()
    {
        int both = Name("Levels", "Both"), equal = Name("Eq");
        End();
        int[] made = Ask(4, () =>
        {
            int type = _steps.Free(0, _steps.Sort(Level(6))), term = _steps.Projection(both, 0, _steps.Free(1, Apply(Constant(both, Level(5)), type)));
            int expected = _steps.Binder(Kinds.ForAll, type, Apply(Constant(equal, Level(6)), type, _steps.Bound(0), _steps.Bound(0)));
            Is(Says.WouldHaveType, term, expected, new Search(_steps).Infer(term, false));
        });
        Assert.Equal((made[0], made[2]), (made[1], made[3]));
        Assert.InRange(made[0] - made[2], 2, made[0]);
    }

    /// <summary>The type of this constant is made for each declaration, or only for the first two of them.</summary>
    private void IsMade(int[] expected, Func<int> constant)
    {
        int type = _steps.Constants.Known(_rules.Term(constant()).First).Type;
        End();
        Assert.Equal(expected, Ask(expected.Length, () => _steps.Leaf(constant(), true)));
        // What was kept is what would be made now.
        int asked = constant(), kept = _steps.LevelFacts.Find(type, asked), made = _steps.PutAllLevels(type, asked);
        Assert.Equal(expected[^1] == 1, kept != 0);
        if (kept != 0) Assert.Equal(_rules.Fact(made), _rules.LevelFact(kept));
        End();
    }

    /// <summary>A question is noted as numbers, and the levels are made again from these.</summary>
    [Fact]
    public void LevelsOfEveryKindAreNoted()
    {
        int recursor = Name("Levels", "Chain", "rec");
        End();
        int One() => _steps.Parameter(1);
        int Other() => _steps.Parameter(2);
        int Larger(int left, int right) => _steps.Maximum(Kinds.Maximum, left, right);
        int Impredicative(int left, int right) => _steps.Maximum(Kinds.ImpredicativeMaximum, left, right);
        Func<int>[] levels =
        [
            () => Level(0), () => Level(3), One, Other, () => _steps.Successor(One()), () => Larger(One(), Other()), () => Larger(Other(), One()), () => Impredicative(One(), Other()), () => Impredicative(Other(), One()),
            () => Larger(_steps.Successor(Impredicative(One(), Level(1))), Impredicative(Larger(Level(2), Other()), One())),
        ];
        foreach (Func<int> first in levels)
        {
            foreach (Func<int> second in levels) IsMade([2, 2, 1, 1], () => Constant(recursor, first(), second()));
        }
    }

    /// <summary>A question may have 64 numbers. A longer one is not noted, and the others of the same declaration are.</summary>
    [Fact]
    public void LongLevelsAreNotNoted()
    {
        int same = Name("Levels", "Same");
        End();
        IsMade([2, 2, 1, 1], () => Constant(same, Level(60)));
        IsMade([2, 2, 2, 2], () => Constant(same, Level(70)));
        int[] levels = [7, 80, 8, 90, 9];
        int[] made = Ask(4, () =>
        {
            foreach (int level in levels) _steps.Leaf(Constant(same, Level(level)), true);
        });
        Assert.Equal([10, 10, 7, 7], made);
    }

    /// <summary>The tables for the facts that stay begin with 1,024 places.</summary>
    [Fact]
    public void ManyFactsOfOneDeclarationStay()
    {
        const int Count = 3_000;
        int same = Name("Levels", "Same");
        // The last declarations of the file have left questions, too.
        Ask(1, () => { });
        int before = _steps.LevelFacts.Count;
        int[] made = Ask(4, () =>
        {
            for (int i = 1; i <= Count; i++)
            {
                int constant = Constant(same, _steps.Parameter(i)), sort = _steps.Sort(_steps.Parameter(i));
                Is(Says.HasType, constant, _steps.Binder(Kinds.ForAll, sort, sort), _steps.Leaf(constant, true));
            }
        });
        // Two questions with the same place among the marks push each other out, so a few may be missing.
        int missing = made[2] - Count;
        Assert.InRange(missing, 0, Count / 100);
        Assert.Equal([2 * Count, 2 * Count, Count + missing, Count + missing], made);
        Assert.Equal(before + Count - missing, _steps.LevelFacts.Count);
    }

    /// <summary>What the search itself could not answer is not asked again for later declarations.</summary>
    [Fact]
    public void AQuestionWithoutAnAnswerIsNotNoted()
    {
        int same = Name("Levels", "Same");
        End();
        // It has no level for its parameter.
        int[] made = Ask(4, () => Assert.Throws<NoAnswerException>(() => _steps.Leaf(Constant(same), true)));
        Assert.Equal(new int[4], made);
    }

    /// <summary>If the facts for later can't be made, that costs the rules one declaration, and not all that come after it.</summary>
    [Fact]
    public void AQuestionWithoutAnAnswerStopsOneDeclaration()
    {
        int same = Name("Levels", "Same"), type = _steps.Constants.Known(same).Type;
        End();
        Assert.True(Declare("first"));
        void Note() => _steps.LevelFacts.Note(type, Constant(same));
        Note();
        // A question that comes for the first time is only noted.
        Assert.True(Declare("second"));
        Note();
        Assert.False(Declare("third"));
        Assert.Equal(1, _answers.Refused["a step is wrong"]);
        Assert.True(Declare("fourth"));
        IsMade([2, 2, 1, 1], () => Constant(same, Level(5)));
    }

    /// <summary>What was noted for a declaration goes when the search gives it up. Otherwise the next one would keep facts for it.</summary>
    [Fact]
    public void WhatWasAskedForADeclarationThatIsGivenUpIsNotNoted()
    {
        Assert.True(Declare("first"));
        int kept = _steps.LevelFacts.Count, none = _trees.Tree(0), level = none;
        for (int i = 0; i < 9; i++) level = _trees.Tree(1, level);
        // "Levels.Same.{9}" is no proposition.
        int same = _trees.Tree(3, _trees.Tree(1, _trees.Tree(1, none, _trees.Text("Levels")), _trees.Text("Same")), _trees.Tree(1, level, none));
        for (int i = 0; i < 3; i++) Assert.False(Declare($"wrong{i}", _trees.Tree(2, none), same));
        Assert.Equal(3, _answers.Refused["the value has another type"]);
        Assert.True(Declare("second"));
        Assert.True(Declare("third"));
        Assert.Equal(kept, _steps.LevelFacts.Count);
    }

    /// <summary>Whether the rules answer for a theorem with this name that says <c>∀ (p : Prop), p → p</c>.</summary>
    private bool Declare(string name)
    {
        int none = _trees.Tree(0), one = _trees.Tree(0, _trees.Number(0)), two = _trees.Tree(0, _trees.Number(1)), proposition = _trees.Tree(2, none);
        return Declare(name, _trees.Tree(6, proposition, _trees.Tree(6, one, two)), _trees.Tree(5, proposition, _trees.Tree(5, one, one)));
    }

    /// <summary>The same for any theorem, by the values of its type and its proof.</summary>
    private bool Declare(string name, int type, int value)
    {
        End();
        int none = _trees.Tree(0);
        return _answers.TryDeclare(_trees.Tree(2, _trees.Tree(0, _trees.Tree(1, none, _trees.Text(name)), none, type), value));
    }
}
