// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples;

/// <summary>What a dictionary has for a key. When somebody else has made the dictionary, that depends on its comparer.</summary>
internal static class Lookups
{
    public static bool IsThere(Dictionary<string, int> numbers) => numbers.ContainsKey("a");
    public static int Get(Dictionary<string, int> numbers) => numbers["a"];
    public static void AddOne(Dictionary<string, int> numbers) => numbers.Add("a", 1);
    public static int GetOr(Dictionary<int, int> prices, int article, int other) => prices.TryGetValue(article, out int price) ? price : other;
    public static int GetOrZero(Dictionary<int, int> prices, int article) { prices.TryGetValue(article, out int price); return price; }
    public static bool Try(Dictionary<int, long> prices, int article, out long price) => prices.TryGetValue(article, out price);
    public static int Twice(Dictionary<int, int> prices, int article, int price) { prices[article] = price; return prices[article]; }
    public static int Other(Dictionary<int, int> prices, int article, int other, int price) { prices[article] = price; return prices[other]; }
    public static void Count(Dictionary<int, int> counts, int[] of) { foreach (int one in of) { counts.TryGetValue(one, out int before); counts[one] = before + 1; } }
    public static int CountOf(int[] of, int one) { var counts = new Dictionary<int, int>(); foreach (int next in of) counts[next] = counts.TryGetValue(next, out int before) ? before + 1 : 1; return counts.GetValueOrZero(one); }
    private static int GetValueOrZero(this Dictionary<int, int> counts, int one) => counts.TryGetValue(one, out int count) ? count : 0;
    public static int Fixed(int x) { var made = new Dictionary<string, int> { ["a"] = x, ["b"] = 2 }; made["a"] += made["b"]; return made["a"]; }
    public static int AddsTwice(int x, int y) { var made = new Dictionary<int, int> { { x, 1 } }; made.Add(y, 2); return made[x]; }
    public static int OrCaught(Dictionary<int, int> prices, int article) { try { return prices[article]; } catch (KeyNotFoundException) { return -1; } }
    public static bool ByLetterAndAnswer(Dictionary<char, bool> passed, char letter) => passed[letter] && !passed.ContainsKey('x');
    public static double Rate(Dictionary<Grade, double> rates, Grade grade) => rates.TryGetValue(grade, out double rate) ? rate / 2 : 1;
    public static int Where(Dictionary<long, (int Across, short Down)> spots, long key) => spots.TryGetValue(key, out (int Across, short Down) spot) ? spot.Across - spot.Down : spot.Across;
    public static decimal Price(Dictionary<bool, decimal> prices, bool isNet) => prices[isNet];
    public static int? Perhaps(Dictionary<int, int?> prices, int article) => prices.TryGetValue(article, out int? price) ? price : -1;
    public static int At(Dictionary<int, int> prices, int article) => prices[article];
    public static bool Has(Dictionary<int, int> prices, int article) => prices.ContainsKey(article);

    // ---- who made the dictionary ----
    public static int OfAHelper(int x) => At(new Dictionary<int, int> { [x] = 5 }, x);
    public static int MadeByAHelper(int x, int y) { Dictionary<int, int> made = Made(x); return made.TryGetValue(y, out int found) ? found : -1; }
    private static Dictionary<int, int> Made(int x) => new() { [x] = 5, [3] = x };
    public static int FromOneOfTwo(Dictionary<int, int> given, bool isNew, int x) { Dictionary<int, int> one = isNew ? new Dictionary<int, int> { [x] = 1 } : given; return one.Count(x); }
    private static int Count(this Dictionary<int, int> one, int x) => one.ContainsKey(x) ? 1 : 0;
    public static int GivenBack(Dictionary<int, int> given, int x) => Same(given)[x];
    private static Dictionary<int, int> Same(Dictionary<int, int> given) => given;
    public static int ByAProperty(Prices prices) => prices.IsKnown ? 1 : 0;
    public static int[] OrderedWhileItIsAsked(Dictionary<int, int> prices, int[] articles) => articles.OrderBy(a => { _ = prices.ContainsKey(a); return a; }).ToArray();
    public static bool AnyThatIsAsked(Dictionary<int, int> prices, int[] articles) => articles.Select(a => prices.ContainsKey(a)).Any();
    public static int OfAnException(Dictionary<int, int> prices, int article) => article > 0 ? article : throw NoPrice.Of(prices, article);
}

internal static class NoPrice
{
    public static Exception Of(Dictionary<int, int> prices, int article) => prices.ContainsKey(article) ? new ArgumentException("negative") : new KeyNotFoundException("missing");
}

/// <summary>Whoever makes it gives it the dictionary.</summary>
internal sealed class Prices(Dictionary<int, int> all)
{
    private readonly Dictionary<int, int> _all = all;
    private readonly Dictionary<int, int> _own = [];
    public bool IsKnown => _all.ContainsKey(1);
    public void Set(int article, int price) => _own[article] = price;
    public int Get(int article) => _own[article];
}
