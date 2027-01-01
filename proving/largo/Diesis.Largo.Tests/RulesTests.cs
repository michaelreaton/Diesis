// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Rules;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>Rules that are used in a wrong way. That nothing wrong is accepted is proved, so these tests only show that a call which does not fit ends as one.</summary>
public class RulesTests
{
    [Fact]
    public void ThereIsNoConstantBeforeAnythingIsDeclared()
    {
        var rules = new Core();
        rules.UsePins(rules.Tree(0, []));
        Assert.Throws<InvalidOperationException>(rules.Skip);
        Assert.Throws<InvalidOperationException>(() => rules.Learn(1, 1, 1, 0));
    }

    [Fact]
    public void ThereIsNoConstantAfterTheLastOne()
    {
        Core rules = WithATheorem();
        rules.Skip();
        // The list is there, and it is empty. What stands behind it in the interpreter is no constant.
        Assert.Equal(0, rules.Tag(rules.Unread()));
        Assert.Throws<InvalidOperationException>(rules.Skip);
        rules = WithATheorem();
        rules.Skip();
        Assert.Throws<InvalidOperationException>(() => rules.Learn(rules.AddName(rules.Tree(0, [])), rules.AddNoLevels(), 1, 0));
    }

    [Fact]
    public void WhatLevelsMakeOfATermStaysOnlyWithItsTerms()
    {
        var (rules, name, level, type) = WithADefinition();
        int noLevels = rules.AddNoLevels(), zero = rules.AddZero(), one = rules.AddSuccessor(zero);
        int constant = rules.AddConstant(name, rules.AddLevels(zero, noLevels)), other = rules.AddConstant(name, rules.AddLevels(one, noLevels)), result = rules.AddSort(one);
        Assert.True(rules.BeginLevels(constant));
        int fact = rules.End(rules.LevelRow(type, rules.LevelRow(level, 0, 0, 0, one), 0, 0, result));
        Assert.NotEqual(0, fact);
        Assert.Equal(0, rules.KeepLevelFact(fact));
        rules.Keep();
        int typed = rules.Leaf(constant, true, fact, result);
        foreach (int wrong in new[] { 0, typed, rules.FactCount, -1, int.MaxValue, int.MinValue }) Assert.Equal(0, rules.KeepLevelFact(wrong));
        int kept = rules.KeepLevelFact(fact);
        Assert.Equal(-1, kept);
        Assert.Equal(rules.Fact(fact), rules.LevelFact(kept));

        // It is still there when the facts of the declaration have gone, and says nothing else than before.
        rules.Release();
        Assert.Equal(Says.Nothing, rules.Fact(fact).Kind);
        Fact now = rules.Fact(rules.Leaf(constant, true, kept, result));
        Assert.Equal((Says.HasType, constant, result), (now.Kind, now.Left, now.Right));
        Assert.Equal(0, rules.Leaf(other, true, kept, result));
        Assert.Equal(0, rules.Leaf(constant, true, kept, type));
        foreach (int wrong in new[] { 0, fact, kept - 1, int.MinValue })
        {
            Assert.Equal(Says.Nothing, rules.LevelFact(wrong).Kind);
            Assert.Equal(0, rules.Leaf(constant, true, wrong, result));
        }
    }

    /// <summary>Each of the three terms has to stay. If one of them went, its number would soon belong to another term.</summary>
    [Fact]
    public void AFactAboutLevelsDoesNotStayWithoutOneOfItsTerms()
    {
        var (rules, name, level, type) = WithADefinition();
        int zero = rules.AddZero(), one = rules.AddSuccessor(zero), levels = rules.AddLevels(zero, rules.AddNoLevels()), constant = rules.AddConstant(name, levels), result = rules.AddSort(one);
        rules.Keep();
        int Keep(int left, int right, int subject)
        {
            Assert.True(rules.BeginLevels(subject));
            int fact = rules.End(rules.LevelRow(left, rules.LevelRow(level, 0, 0, 0, one), 0, 0, right));
            Assert.Equal((Says.WithLevels, left, right, subject), (rules.Fact(fact).Kind, rules.Fact(fact).Left, rules.Fact(fact).Right, rules.Fact(fact).Subject));
            return rules.KeepLevelFact(fact);
        }
        // The same terms once more. These do not stay.
        int type2 = rules.AddSort(level), result2 = rules.AddSort(one), constant2 = rules.AddConstant(name, levels);
        Assert.Equal(0, Keep(type2, result, constant));
        Assert.Equal(0, Keep(type, result2, constant));
        Assert.Equal(0, Keep(type, result, constant2));
        Assert.Equal(-1, Keep(type, result, constant));
        rules.Keep();
        Assert.Equal(-2, Keep(type2, result2, constant2));
    }

    [Fact]
    public void ManyFactsAboutLevelsStay()
    {
        var (rules, name, level, type) = WithADefinition();
        int noLevels = rules.AddNoLevels(), now = rules.AddZero();
        List<(int Constant, int Result)> all = [];
        for (int i = 0; i < 3000; i++)
        {
            int next = rules.AddSuccessor(now), constant = rules.AddConstant(name, rules.AddLevels(now, noLevels)), result = rules.AddSort(next);
            Assert.True(rules.BeginLevels(constant));
            int fact = rules.End(rules.LevelRow(type, rules.LevelRow(level, 0, 0, 0, next), 0, 0, result));
            rules.Keep();
            Assert.Equal(~i, rules.KeepLevelFact(fact));
            rules.Release();
            all.Add((constant, result));
            now = next;
        }
        for (int i = 0; i < all.Count; i++)
        {
            Fact fact = rules.LevelFact(~i);
            Assert.Equal((Says.WithLevels, type, all[i].Result, all[i].Constant), (fact.Kind, fact.Left, fact.Right, fact.Subject));
        }
    }

    [Theory]
    [InlineData(1 << 20, 1)]
    [InlineData(0, 0)]
    public void AFactAboutLevelsStaysFromTheSecondDeclarationOnThatAsksForIt(int mostTerms, int expected)
    {
        var (rules, name, _, type) = WithADefinition();
        var steps = new Steps(rules);
        steps.Constants[name] = new KnownConstant { Name = name, Type = type, Value = -1, Parameters = [rules.Term(rules.Term(rules.Term(type).First).First).First], Levels = steps.NoLevels };
        steps.Keep();
        var facts = new LevelFacts(rules) { MostTerms = mostTerms };
        for (int declaration = 0; declaration < 4; declaration++)
        {
            int constant = steps.Constant(name, steps.Levels(steps.Successor(steps.Zero), steps.NoLevels));
            Assert.Equal(declaration < 2 ? 0 : expected, facts.Find(type, constant) == 0 ? 0 : 1);
            if (facts.Find(type, constant) == 0) facts.Note(type, constant);
            steps.Forget(0);
            rules.Release();
            facts.KeepAsked(steps);
            rules.Release();
            Assert.Equal(declaration == 0 ? 0 : expected, facts.Count);
        }
        if (expected == 0) return;
        int asked = steps.Constant(name, steps.Levels(steps.Successor(steps.Zero), steps.NoLevels));
        Fact fact = rules.LevelFact(facts.Find(type, asked));
        Assert.Equal((Says.WithLevels, type, steps.Sort(steps.Successor(steps.Successor(steps.Zero))), asked), (fact.Kind, fact.Left, fact.Right, fact.Subject));
    }

    /// <summary>The facts for later stop where they have made so many terms, also between the questions of one declaration.</summary>
    [Theory]
    [InlineData(1, 1)]
    [InlineData(1 << 20, 3)]
    public void FactsAboutLevelsHaveALimitOfTheirOwn(int mostTerms, int expected)
    {
        var (rules, name, _, type) = WithADefinition();
        var steps = new Steps(rules);
        steps.Constants[name] = new KnownConstant { Name = name, Type = type, Value = -1, Parameters = [rules.Term(rules.Term(rules.Term(type).First).First).First], Levels = steps.NoLevels };
        steps.Keep();
        var facts = new LevelFacts(rules) { MostTerms = mostTerms };
        int[] Constants() => [.. Enumerable.Range(1, 3).Select(i => steps.Constant(name, steps.Levels(steps.Parameter(100 + i), steps.NoLevels)))];
        for (int declaration = 0; declaration < 5; declaration++)
        {
            foreach (int constant in Constants()) facts.Note(type, constant);
            steps.Forget(0);
            rules.Release();
            facts.KeepAsked(steps);
            rules.Release();
            Assert.Equal(declaration == 0 ? 0 : expected, facts.Count);
        }
        Assert.Equal(Enumerable.Range(0, 3).Select(i => i < expected), Constants().Select(constant => facts.Find(type, constant) != 0));
    }

    /// <summary>Rules that know the definition <c>D.{u} : Sort (u+1) := Sort u</c>: its name, the level of its type, and its type.</summary>
    private static (Core Rules, int Name, int Level, int Type) WithADefinition()
    {
        var rules = new Core();
        var trees = new Trees(rules);
        rules.UsePins(trees.List([]));
        int u = trees.Tree(1, trees.Tree(0), trees.Text("u")), d = trees.Tree(1, trees.Tree(0), trees.Text("D"));
        int parameter = trees.Tree(4, u), next = trees.Tree(1, parameter), type = trees.Tree(2, next), value = trees.Tree(2, parameter);
        Assert.Equal(0, rules.Declare(trees.Tree(1, trees.Tree(0, d, trees.List([u]), type), value, trees.Tree(0))));

        int name = rules.AddName(d), parameterTerm = rules.AddParameter(rules.AddName(u)), nextTerm = rules.AddSuccessor(parameterTerm);
        int typeTerm = rules.AddSort(nextTerm), valueTerm = rules.AddSort(parameterTerm), levels = rules.AddLevels(parameterTerm, rules.AddNoLevels());
        int parameterPair = rules.AddPair(parameter, parameterTerm, u, 0, 0), nextPair = rules.AddPair(next, nextTerm, parameterPair, 0, 0);
        int typePair = rules.AddPair(type, typeTerm, nextPair, 0, 0), valuePair = rules.AddPair(value, valueTerm, parameterPair, 0, 0);
        rules.Keep();
        Assert.True(rules.Learn(name, levels, typePair, valuePair));
        return (rules, name, nextTerm, typeTerm);
    }

    /// <summary>Rules whose environment has one theorem, <c>∀ (p : Prop), p → p</c>.</summary>
    private static Core WithATheorem()
    {
        var rules = new Core();
        rules.UsePins(rules.Tree(0, []));
        int none = rules.Tree(0, []);
        int Variable(int number) => rules.Tree1(0, rules.Number(number));
        int proposition = rules.Tree1(2, none), arrow = rules.Tree2(6, Variable(0), Variable(1));
        int type = rules.Tree2(6, proposition, arrow), value = rules.Tree2(5, proposition, rules.Tree2(5, Variable(0), Variable(0)));
        int name = rules.Tree2(1, none, rules.Tree(0, []));
        Assert.Equal(0, rules.Declare(rules.Tree2(2, rules.Tree(0, [name, none, type]), value)));
        return rules;
    }
}
