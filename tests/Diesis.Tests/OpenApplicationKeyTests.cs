// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The entry of the graph for an application under binders has a way of its own, by the number of
/// variables it has. It finds the entry that every other way finds, and two applications share one
/// only if they say the same with the values written in.
/// </summary>
public sealed class OpenApplicationKeyTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private delegate int Demand(ExprId expr, in Node syntax, uint env);

    private delegate int Open(ExprId expr, uint env, uint sub, bool create);

    private static string Written(ExprArena a, uint term, uint[] registers)
    {
        Node n = a.PlacedTerm(Nth(term));
        return n.Tag switch
        {
            ExprKind.BVar => $"v{registers[registers.Length - 1 - (int)n.A]}",
            ExprKind.App => $"({Written(a, n.A, registers)} {Written(a, n.B, registers)})",
            _ => $"{n.Tag}{n.A}",
        };
    }

    private static ExportFile Read(List<string> lines)
    {
        var text = new StringBuilder();
        foreach (string line in lines) text.Append(line).Append('\n');
        return new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
    }

    // The way for applications and the way for every term, of a checker with these numbers for its terms.
    private static (Demand, Open) Ways(ExportFile file, ref ValueStore store, ushort[] numbers, object wide)
    {
        var checker = new ValueChecker(new TypeChecker(new Env(), file.Exprs), new Env(), file.Exprs, file.Levels, store);
        store = checker; // It has taken over what the store held.
        T Method<T>(string name) where T : Delegate => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<T>(checker);
        void Set(string name, object value) => typeof(ValueChecker).GetField(name, Hidden)!.SetValue(checker, value);
        Method<Action>("SyncShapeLoaded")();
        Set("_shapeNumbers", numbers);
        Set("_wideNames", wide);
        Set("_fuelGranted", long.MaxValue / 2);
        Method<Action>("RefreshBurnLimit")();
        return (Method<Demand>("DemandOpenApplication"), Method<Open>("OpenClosure"));
    }

    // Terms without numbers are described on demand, in a table where two terms this far apart have one
    // place. With the values written in, each pair here says g x y z and g z y x, or g x y and g y x.
    [Fact]
    public void Two_applications_with_one_place_in_the_table_of_names_stay_apart()
    {
        const int Apart = 1 << 19;
        var lines = new List<string> { ProfileFixtures.Header, """{"il":1,"succ":0}""", """{"in":1,"str":{"pre":0,"str":"g"}}""" };
        int next = 0;
        int Line(string body) { lines.Add(body.Replace("@", $"{next}", StringComparison.Ordinal)); return next++; }
        int g = Line("""{"const":{"name":1,"us":[]},"ie":@}""");
        int[] v = [.. Enumerable.Range(0, 6).Select(i => Line($$$"""{"bvar":{{{i}}},"ie":@}"""))];
        int App(int function, int argument) => Line($$$"""{"app":{"arg":{{{argument}}},"fn":{{{function}}}},"ie":@}""");
        int near = App(g, v[0]), far = App(g, v[4]), wide = App(App(g, v[5]), v[4]);
        int two = App(near, v[1]), three = App(two, v[2]);
        while (next < two + Apart) Line("""{"bvar":0,"ie":@}""");
        int otherTwo = App(far, v[3]), otherThree = App(wide, v[3]);
        Assert.Equal((two + Apart, three + Apart), (otherTwo, otherThree));
        ExportFile file = Read(lines);

        foreach (bool farFirst in new[] { false, true })
            foreach ((int one, int other) in new[] { (two, otherTwo), (three, otherThree) })
            {
                var store = new ValueStore();
                (Demand demand, Open open) = Ways(file, ref store, [], ShapeNumbers.WideNames.None);
                uint x = store.MkConstMono(new NameId(1000)), y = store.MkConstMono(new NameId(1001)), z = store.MkConstMono(new NameId(1002));
                uint env = store.EnvFrame([x, y, z, x, y, z]);
                var a = Nth(farFirst ? other : one);
                var b = Nth(farFirst ? one : other);
                int first = demand(a, in file.Exprs[a], env), second = demand(b, in file.Exprs[b], env);
                Assert.NotEqual(first, second);
                Assert.Equal(first, demand(a, in file.Exprs[a], env));
                Assert.Equal(second, demand(b, in file.Exprs[b], env));
                Assert.Equal(first, open(a, env, ValueStore.EmptySub, true));
                Assert.Equal(second, open(b, env, ValueStore.EmptySub, true));
            }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void An_application_has_one_entry_for_each_choice_of_all_its_values(int names)
    {
        if (names != 0 && !ProcessorParts.NamesOfTerms) return;
        const int Width = 100;
        var lines = new List<string> { ProfileFixtures.Header, """{"il":1,"succ":0}""", """{"in":1,"str":{"pre":0,"str":"g"}}""" };
        int next = 0;
        int Line(string body) { lines.Add(body.Replace("@", $"{next}", StringComparison.Ordinal)); return next++; }
        int g = Line("""{"const":{"name":1,"us":[]},"ie":@}""");
        int Spine(IEnumerable<int> variables) => variables.Aggregate(g, (head, v) =>
        {
            int variable = Line($$$"""{"bvar":{{{v}}},"ie":@}""");
            return Line($$$"""{"app":{"arg":{{{variable}}},"fn":{{{head}}}},"ie":@}""");
        });
        var terms = new List<int>();
        foreach (int at in new[] { 0, 1, 7, 25, 28, 29, 30, 31, 32, 60, 62, 63, 64, 65, 80 })
            foreach (int count in new[] { 1, 2, 3, 4, 5 })
            {
                terms.Add(Spine(Enumerable.Range(at, count)));
                terms.Add(Spine(Enumerable.Range(at, count).Reverse()));
                terms.Add(Spine(Enumerable.Range(0, count).Select(i => at + 3 * i)));
                // The first variable twice: fewer values than arguments.
                terms.Add(Spine(Enumerable.Range(at, count).Append(at)));
            }
        for (int i = 0; i < 1 << 18; i++) Line("""{"bvar":0,"ie":@}""");
        ExportFile file = Read(lines);
        if (names != 0) WideWords.Give(file.Exprs, named: names == 2);
        var store = new ValueStore();
        (Demand demand, Open open) = Ways(file, ref store, file.Exprs.LoadedShapes, file.Exprs.LoadedWideShapes);
        var entries = new Dictionary<int, string>();
        int met = 0;
        for (int seed = 0; seed < 5; seed++)
        {
            // Few values, so that far variables have what near ones have. In the last turn all are different.
            uint[] registers = [.. Enumerable.Range(0, Width).Select(i => store.MkConstMono(new NameId(1000 + (seed == 4 ? 10 + i : seed == 0 ? 0 : i * seed % (2 + seed)))))];
            uint env = store.EnvFrame(registers.AsEnumerable().Reverse().ToArray());
            foreach (int term in seed % 2 == 0 ? terms : terms.AsEnumerable().Reverse())
            {
                var expr = Nth(term);
                string says = Written(file.Exprs, (uint)term, registers);
                bool openFirst = (term + seed) % 3 == 0;
                int other = openFirst ? open(expr, env, ValueStore.EmptySub, true) : 0;
                int entry = demand(expr, in file.Exprs[expr], env);
                Assert.True(entry > 0);
                Assert.Equal(entry, demand(expr, in file.Exprs[expr], env));
                Assert.Equal(entry, openFirst ? other : open(expr, env, ValueStore.EmptySub, true));
                if (entries.TryGetValue(entry, out string? known)) { Assert.Equal(known, says); met++; }
                else entries.Add(entry, says);
            }
        }
        Assert.True(met > 200, $"{met} shared");
        Assert.True(entries.Count > 300, $"{entries.Count} entries");
    }
}
