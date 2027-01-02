// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Where the objects were made. Anybody can give a comparer of their own to a <c>Dictionary</c>, but one that was made by <c>new Dictionary&lt;string, int&gt;()</c> has the usual one. So what stands in a field of an object whose maker is known is asked only
/// of the constructors that ran for it, with what this one call handed over.
/// </summary>
internal sealed partial class ClassesGiven
{
    /// <summary>With more makers of one class than this, nobody knows who made an object of it.</summary>
    private const int MostMakers = 8;

    /// <summary>How many calls are kept of those that led to where an object was made.</summary>
    private const int MostCallsBefore = 3;

    /// <summary>The call of a constructor that made an object, or a call that led to it.</summary>
    /// <param name="Method">The method with the call, with its types.</param>
    /// <param name="Call">Where the call is in its code.</param>
    /// <param name="By">The call of this method that led here. When it is null, it can be any.</param>
    public sealed record Maker(CilMethod Method, int Call, Maker? By = null)
    {
        /// <summary>
        /// Whether the object was made while the first of these methods ran that was called last. What a field gives is no such object: another call of the same method can have put it there.
        /// </summary>
        public bool IsOfThisCall { get; init; }

        /// <summary>The method of which it is not known who called it.</summary>
        public CilMethod First => By?.First ?? Method;

        private int Count => 1 + (By?.Count ?? 0);

        private Maker Behind(Maker call) => this with { By = By?.Behind(call) ?? call };

        /// <summary>The same when one of its methods is known to have been called by another one.</summary>
        /// <param name="runs">The method that was called.</param>
        /// <param name="by">Who called it.</param>
        /// <param name="call">Where.</param>
        public Maker CalledBy(CilMethod runs, CilMethod by, int call) => !IsOfThisCall || !First.Equals(runs) || Count >= MostCallsBefore ? this with { IsOfThisCall = false } : Behind(new Maker(by, call));

        /// <summary>The same without the calls that came before the last ones.</summary>
        /// <param name="count">How many are left.</param>
        public Maker Last(int count) => By is null || Count <= count ? this : this with { By = count <= 1 ? null : By.Last(count - 1), IsOfThisCall = false };

        /// <summary>The same with other types.</summary>
        public Maker With(Func<CilMethod, CilMethod> types) => this with { Method = types(Method), By = By?.With(types) };

        public override string ToString() => $"{Method.Display} of {Method.Assembly.Name}+{Call:x}{(IsOfThisCall ? "!" : "")}{(By is null ? "" : $" by {By}")}";
    }

    public sealed partial record Answer
    {
        /// <summary>
        /// Who made the objects of a class. There is nothing here for a class when it is not known of each of them.
        /// </summary>
        public ImmutableArray<(CilType Class, Maker By)> Makers { get; private init; } = [];

        /// <summary>An object that is made by a call.</summary>
        public Answer MadeBy(Maker by) => this is { IsKnown: true, Classes: [var only] } ? this with { Makers = [(only, by)] } : this;

        /// <summary>The same with others for who made them.</summary>
        public Answer WithMakers(Func<Maker, Maker> change) => Makers.Length == 0 ? this : this with { Makers = Sorted(Makers.Select(m => (m.Class, change(m.By)))) };

        /// <summary>The same with other types. Two classes can be one then.</summary>
        public Answer With(Func<CilType, CilType> types, Func<CilMethod, CilMethod> methods)
        {
            Answer all = Classes.Select(c => types(c) is var its ? None with { Classes = [its], Makers = Sorted(MakersOf(c).Select(m => (its, m.With(methods)))) } : None).Aggregate(None, static (a, b) => a.Or(b, int.MaxValue));
            return this with { Classes = all.Classes, Makers = all.Makers, Codes = [.. Codes.Select(methods)] };
        }

        /// <summary>The makers of a class. None when they are not known.</summary>
        public IEnumerable<Maker> MakersOf(CilType type) => Makers.Where(m => CodeLibrary.ByHome.Equals(m.Class, type)).Select(static m => m.By);

        /// <summary>How many calls the makers have at most. Where there were too many of them, they have fewer, and then there are fewer of them.</summary>
        private int CallsOfMakers { get; init; } = MostCallsBefore;

        /// <summary>The same in an order that does not hang on how they were found.</summary>
        private static ImmutableArray<(CilType, Maker)> Sorted(IEnumerable<(CilType Class, Maker By)> all)
            => [.. all.GroupBy(static m => (m.Class.Text, m.By with { IsOfThisCall = false })).Select(static g => (g.First().Class, By: g.Key.Item2 with { IsOfThisCall = g.All(static m => m.By.IsOfThisCall) }))
                .OrderBy(static m => m.Class.Text, StringComparer.Ordinal).ThenBy(static m => m.By.ToString(), StringComparer.Ordinal)];

        /// <summary>The makers of what two answers have together. One of a class of which one of them does not know the maker can be made by anybody.</summary>
        private static (ImmutableArray<(CilType, Maker)> All, int Calls) MakersOf(Answer a, Answer b, ImmutableArray<CilType> classes)
        {
            int calls = Math.Min(a.CallsOfMakers, b.CallsOfMakers);
            if (a.Makers.Length == 0 && b.Makers.Length == 0) return ([], calls);
            CilType[] known = classes.Length > MostClasses ? [] : [.. classes.Where(c => IsKnownTo(a, c) && IsKnownTo(b, c))];
            for (; calls > 0; calls--)
            {
                int most = calls;
                ImmutableArray<(CilType, Maker)> all = Sorted(known.SelectMany(c => a.MakersOf(c).Concat(b.MakersOf(c)).Select(m => (c, m.Last(most)))));
                if (all.Length <= MostMakers) return (all, calls);
            }
            return ([], 0);

            static bool IsKnownTo(Answer of, CilType one) => of.MakersOf(one).Any() || !of.Classes.Contains(one, CodeLibrary.ByHome);
        }
    }

    /// <summary>The constructors that run when an object is made, each with the call that runs it.</summary>
    /// <param name="Caller">The method that makes the object, and after that the constructors that call another one on it.</param>
    /// <param name="Site">The call.</param>
    /// <param name="Called">The constructor.</param>
    private readonly record struct ConstructorRun(CilMethod Caller, Site Site, CilMethod Called);

    private readonly Dictionary<(CilMethod, int), List<ConstructorRun>?> _constructorsFor = [];

    /// <summary>The constructors that run for what a call makes. Null when one of them cannot be followed.</summary>
    private List<ConstructorRun>? ConstructorsFor(Maker made)
    {
        if (_constructorsFor.TryGetValue((made.Method, made.Call), out List<ConstructorRun>? known)) return known;
        List<ConstructorRun>? found = null;
        try
        {
            found = Find();
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // Then any of them can have run.
        }
        _constructorsFor.Add((made.Method, made.Call), found);
        return found;

        List<ConstructorRun>? Find()
        {
            if (SiteAt(made) is not { Operation: ILOpCode.Newobj } site) return null;
            CilMethod first = CilMethod.Resolve(made.Method.Assembly, site.Method, made.Method.Context);
            var all = new List<ConstructorRun> { new(made.Method, site, first) };
            var open = new Stack<CilMethod>([first]);
            var seen = new HashSet<CilMethod> { first };
            while (open.TryPop(out CilMethod? one))
            {
                if (ShapeIn(one) is not { } shape) return null;
                foreach (Site call in shape.Calls)
                {
                    if (call.Operation != ILOpCode.Call || NameOf(one.Assembly, call.Method) != ".ctor") continue;
                    CilMethod called = CilMethod.Resolve(one.Assembly, call.Method, one.Context);
                    // A struct is made in this way, too.
                    if (CodeTypes.IsStruct(MemoryCode.TypeOf(called))) continue;
                    if (!IsThis(one, shape, call.Given[0])) return null;
                    all.Add(new ConstructorRun(one, call, called));
                    if (seen.Add(called)) open.Push(called);
                }
            }
            return all;
        }
    }

    private Site? SiteAt(Maker call) => ShapeIn(call.Method) is { } shape ? Array.Find(shape.Calls, c => c.Offset == call.Call) : null;

    /// <summary>Whether two are one method, whatever stands for its type parameters.</summary>
    private static bool IsOneMethod(CilMethod a, CilMethod b) => a.Assembly == b.Assembly && a.Handle == b.Handle;

    /// <summary>What a constructor was given when it ran for an object whose maker is known.</summary>
    private Answer OfArgumentFor(Question asked, Func<Question, Answer> ask)
    {
        (CilMethod method, int argument, Maker made) = (asked.Method!, asked.Argument!.Value, asked.Made!);
        if (ConstructorsFor(made) is not { } all) return Answer.NotFollowed($"an argument of {method.Display}");
        // It is this object.
        if (argument == 0) return Answer.Of(MemoryCode.TypeOf(all[0].Called)).MadeBy(made);
        if (method.Name != ".ctor") return IsKept(made) ? OfArgumentOn(asked, ask) : OfArgument(asked with { Made = null }, ask);
        Answer found = Answer.None;
        foreach (ConstructorRun run in all)
        {
            if (!IsOneMethod(run.Called, method)) continue;
            bool isFirst = run.Site.Operation == ILOpCode.Newobj;
            Answer its = ask(new Question(run.Caller, null, default, "") { Call = run.Site.Offset, Given = argument - (isFirst ? 1 : 0), Made = isFirst ? null : made });
            found = Both(found, isFirst ? HandedOver(made, run.Called, its, ask) : WithArguments(its, run.Caller, ask, made: made));
        }
        return Closed(found, argument < MemoryCode.ParametersOf(method).Count() ? MemoryCode.ParametersOf(method).ElementAt(argument).Type : null);
    }

    /// <summary>What a call handed over, where the calls before it are known as well.</summary>
    /// <param name="call">The call.</param>
    /// <param name="runs">What it runs.</param>
    /// <param name="given">What its method says of what it hands over.</param>
    /// <param name="ask">Asks for the answer of another method or field, as far as it is known by now.</param>
    private Answer HandedOver(Maker call, CilMethod runs, Answer given, Func<Question, Answer> ask)
    {
        bool isNet = call.Method.Assembly.IsPartOfDotnet;
        given = Crossed(call.Method, runs, given);
        // What the code of .NET got from somebody was its own choice.
        if (isNet && given.IsOutside) given = given.NotOfOthers($"what {call.Method.Display} hands over to {runs.Display}");
        if (given.Arguments.Length == 0) return given;
        if (call.By is not { } by) return isNet ? Both(given with { Arguments = [] }, Answer.NotFollowed($"what {call.Method.Display} is given")) : WithArguments(given, call.Method, ask);
        Answer found = given with { Arguments = [] };
        if (SiteAt(by) is not { } site) return Both(found, Answer.NotFollowed($"what {by.Method.Display} hands over"));
        foreach (int argument in given.Arguments)
        {
            int at = argument - (site.Operation == ILOpCode.Newobj ? 1 : 0);
            found = Both(found, at < 0 || at >= site.Given.Length ? Answer.NotFollowed($"what {by.Method.Display} hands over") : HandedOver(by, call.Method, ask(new Question(by.Method, null, default, "") { Call = by.Call, Given = at }), ask));
        }
        return found;
    }
}
