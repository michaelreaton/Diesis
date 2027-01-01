// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Proving;

/// <summary>
/// Which objects arrive at the virtual calls and at the calls of delegates of some methods, where they are used by another one. A method that is given a comparer does not say which one it is, but who calls it can have made it. So for such a use it
/// has a model of its own, which asks for the classes that come there. All uses with the same classes have the same one.
/// </summary>
/// <remarks>
/// Nothing rests on it. The model still asks for the class of each object, and of one that is not among these it says that nobody knows what runs. So a mistake here costs an answer and never makes a wrong one.
/// </remarks>
internal sealed class Arrivals : IEquatable<Arrivals>
{
    /// <summary>A call in the model of a method. It can be in the code of a short one that stands there in the place of its call.</summary>
    /// <param name="Method">The method with the model, as it is without this.</param>
    /// <param name="Origin">Where the call is.</param>
    public readonly record struct Call(CilMethod Method, CodeOrigin Origin);

    /// <summary>What comes to a call.</summary>
    /// <param name="Classes">The classes of the objects.</param>
    /// <param name="Codes">For a delegate, the methods that it calls.</param>
    /// <param name="Runs">The methods that the call can run then.</param>
    public sealed record Comers(ImmutableArray<CilType> Classes, ImmutableArray<CilMethod> Codes, ImmutableArray<CilMethod> Runs)
    {
        public static readonly Comers None = new([], [], []);

        public Comers Or(Comers other) => new(
            [.. Classes.Concat(other.Classes).Distinct(CodeLibrary.ByHome).OrderBy(static c => c.Text, StringComparer.Ordinal)],
            [.. Codes.Union(other.Codes).OrderBy(static c => c.Display, StringComparer.Ordinal)], [.. Runs.Union(other.Runs)]);
    }

    private readonly Dictionary<Call, Comers> _all;

    /// <summary>The method that uses the others, when this is for its own model. This has the name that it has without this.</summary>
    private readonly CilMethod? _user;

    /// <summary>All of it as a text. Two with the same text are the same.</summary>
    private readonly string _text;

    private readonly Dictionary<CilMethod, CilMethod> _methods = [];

    private static Arrivals Of(CodeLibrary library, CilMethod? user, Dictionary<Call, Comers> all)
    {
        var made = new Arrivals(user, all);
        Dictionary<string, Arrivals> known = library.Arrivals;
        if (!known.TryGetValue(made._text, out Arrivals? one)) known.Add(made._text, one = made);
        return one;
    }

    private Arrivals(CilMethod? user, Dictionary<Call, Comers> all)
    {
        _user = user;
        _all = all;
        var text = new StringBuilder();
        if (user is not null) text.Append(CultureInfo.InvariantCulture, $"for {NameOf(user)}\n");
        foreach ((string call, Comers its) in all.Select(static a => ($"{NameOf(a.Key.Method)} at {NameOf(a.Key.Origin.Method)}+{a.Key.Origin.Offset:x}", a.Value)).OrderBy(static a => a.Item1, StringComparer.Ordinal))
            text.Append(CultureInfo.InvariantCulture, $"{call}: {string.Join("; ", its.Classes.Select(static c => c.Text))} | {string.Join("; ", its.Codes.Select(NameOf))}\n");
        _text = text.ToString();
        Name = Convert.ToHexStringLower(SHA256.HashData(Encoding.UTF8.GetBytes(_text)).AsSpan(0, 5));
    }

    private static string NameOf(CilMethod method) => $"{method.Display} of {method.Assembly.Name}";

    /// <summary>A short name for it, which is the same each time.</summary>
    public string Name { get; }

    public IReadOnlyDictionary<Call, Comers> All => _all;

    /// <summary>What comes to a call, or null when nobody has said more of it than the code does. In the code of a short method that stands in another one, it is the same as in its own model when there is no more known.</summary>
    public Comers? At(CilMethod method, CodeOrigin origin) => _all.GetValueOrDefault(new Call(method, origin)) ?? _all.GetValueOrDefault(new Call(origin.Method, origin));

    /// <summary>A method as it is used by another one.</summary>
    /// <param name="user">The other one, as it is without this.</param>
    /// <param name="all">What comes to the calls.</param>
    public static CilMethod For(CilMethod user, Dictionary<Call, Comers> all) => all.Count == 0 ? user : user.With(Of(user.Assembly.Library, user, all));

    /// <summary>A method that the model of one with this calls. It has as much of this as it needs for itself and for all that it calls, and nothing when it needs nothing.</summary>
    /// <param name="called">The method, as it is without this.</param>
    public CilMethod With(CilMethod called)
    {
        if (_methods.TryGetValue(called, out CilMethod? known)) return known;
        if (called.Equals(_user)) return called.With(this);
        HashSet<CilMethod> reached = ReachedFrom(called);
        Dictionary<Call, Comers> its = _all.Where(a => reached.Contains(a.Key.Method)).ToDictionary();
        known = its.Count == 0 ? called : called.With(Of(called.Assembly.Library, null, its));
        _methods.Add(called, known);
        return known;
    }

    /// <summary>Whether this is for the model of a method that uses the others, and not for one of these.</summary>
    public bool IsOfUser => _user is not null;

    /// <summary>All methods that a model can come to from one.</summary>
    private HashSet<CilMethod> ReachedFrom(CilMethod first)
    {
        var found = new HashSet<CilMethod> { first };
        var open = new Stack<CilMethod>([first]);
        while (open.TryPop(out CilMethod? next))
        {
            foreach (CilMethod one in CodeModels.WhyNotInMemory(next) is null ? CodeModels.KnownCallsOf(CodeModels.InMemoryOf(next)) : []) if (found.Add(one)) open.Push(one);
            foreach (CilMethod one in RunsOf(next)) if (found.Add(one)) open.Push(one);
        }
        return found;
    }

    private IEnumerable<CilMethod> RunsOf(CilMethod method)
    {
        _runs ??= _all.ToLookup(static a => a.Key.Method, static a => a.Value.Runs);
        return _runs[method].SelectMany(static r => r);
    }

    private ILookup<CilMethod, ImmutableArray<CilMethod>>? _runs;

    public bool Equals(Arrivals? other) => other is not null && other._text == _text;

    public override bool Equals(object? obj) => Equals(obj as Arrivals);

    public override int GetHashCode() => _text.GetHashCode(StringComparison.Ordinal);
}
