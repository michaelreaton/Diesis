// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A closure is found by its term, its environment and its substitution. Here two keys differ in one
/// of them alone and share their place in the table, so each comparison has to do its own part.
/// </summary>
public sealed class ClosureKeyTests
{
    private static TDelegate Hash<TDelegate>(string name) where TDelegate : Delegate
        => typeof(ValueStore).GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!.CreateDelegate<TDelegate>();

    private static uint Places(ValueStore store, string table)
        => (uint)((Array)typeof(ValueStore).GetField(table, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(store)!).Length;

    // Pairs of words from 1 on that the function sends to one place.
    private static List<(uint, uint)> Sharing(Func<uint, uint> place)
    {
        var seen = new Dictionary<uint, uint>();
        var pairs = new List<(uint, uint)>();
        for (uint word = 1; pairs.Count < 20; word++)
            if (!seen.TryAdd(place(word), word)) pairs.Add((seen[place(word)], word));
        return pairs;
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void A_closure_is_told_apart_by_each_part_of_its_key(int part)
    {
        var hash = Hash<Func<uint, uint, uint, uint>>("ClosureHash");
        uint places = Places(new ValueStore(), "_graphIndex");
        (uint Term, uint Env, uint Sub) Key(uint word) => part switch { 0 => (word, 7, 9), 1 => (5, word, 9), _ => (5, 7, word) };
        uint Place(uint word) => hash(Key(word).Term, Key(word).Env, Key(word).Sub) & (places - 1);
        foreach (var (one, two) in Sharing(Place))
        {
            var store = new ValueStore();
            int Add(uint word) => store.FindOrAddClosureNoRecent(new ExprId(Key(word).Term), Key(word).Env, Key(word).Sub);
            int Find(uint word) => store.FindClosure(new ExprId(Key(word).Term), Key(word).Env, Key(word).Sub, out _);
            int first = Add(one);
            Assert.Equal(0, Find(two));
            int second = Add(two);
            Assert.NotEqual(first, second);
            Assert.Equal((first, second), (Add(one), Add(two)));
            Assert.Equal((first, second), (Find(one), Find(two)));
            Assert.Equal(places, Places(store, "_graphIndex"));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_exact_closure_is_told_apart_by_each_part_of_its_key(bool byEnvironment)
    {
        var hash = Hash<Func<uint, uint, uint>>("ExactClosureHash");
        var store = new ValueStore();
        uint places = Places(store, "_exactClosures");
        Assert.True(places > 1);
        (ExprId Term, uint Env) Key(uint word) => byEnvironment ? (new ExprId(5), word) : (new ExprId(word), 7);
        foreach (var (one, two) in Sharing(word => hash(Key(word).Term.Value, Key(word).Env) & (places - 1)))
        {
            store.RememberExactClosure(Key(one).Term, Key(one).Env, 11);
            Assert.Equal(11, store.ExactClosureFor(Key(one).Term, Key(one).Env));
            Assert.Equal(0, store.ExactClosureFor(Key(two).Term, Key(two).Env));
            store.RememberExactClosure(Key(two).Term, Key(two).Env, 12);
            Assert.Equal(0, store.ExactClosureFor(Key(one).Term, Key(one).Env));
            Assert.Equal(12, store.ExactClosureFor(Key(two).Term, Key(two).Env));
        }
    }
}
#endif
