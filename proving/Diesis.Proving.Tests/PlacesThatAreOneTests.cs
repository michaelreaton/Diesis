// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// A method that is given two things can be given one place twice. Every kind of thing is paired with every other one here: the one is written, the other one is read, and .NET says whether the method reads what was written. Then its model needs
/// the condition that the two are different places.
/// </summary>
public sealed class PlacesThatAreOneTests
{
    /// <summary>What stands at a place.</summary>
    /// <param name="Name">The type in C#, which is also the name of its field in <c>Both</c>.</param>
    /// <param name="One">What is there before the call.</param>
    /// <param name="Nine">What is written.</param>
    /// <param name="Read">How the number of it is asked for. That is 1 before, and 9 afterwards.</param>
    private sealed record Content(string Name, string One, string Nine, string Read);

    private static readonly Content Seat = new("Seat", "new Seat { Name = \"a\", Row = 1 }", "new Seat { Name = \"a\", Row = 9 }", "{0}.Row"), Coupon = new("Coupon", "new Coupon { Text = \"a\", Worth = 1 }", "new Coupon { Text = \"a\", Worth = 9 }", "{0}.Worth"),
        Int = new("int", "1", "9", "{0}"), Uint = new("uint", "1u", "9u", "(int){0}"), Text = new("string", "\"1\"", "\"123456789\"", "{0}.Length");

    /// <summary>What the two things are of. Two types can be at one place in a struct with <c>LayoutKind.Explicit</c>, and the bytes of numbers can be shown as other numbers.</summary>
    private static readonly (Content Written, Content Read)[] Contents = [(Seat, Seat), (Seat, Coupon), (Int, Int), (Int, Uint), (Text, Text)];

    /// <summary>A place, and what has to be there for it. The name in the brackets is that of a kind which is this place and no other one.</summary>
    /// <param name="Name">What it is.</param>
    /// <param name="Made">The variables of the caller.</param>
    /// <param name="There">The place.</param>
    private sealed record Place(string Name, Func<Content, string> Made, Func<Content, string> There);

    private static readonly Place[] Places =
    [
        new("a struct with two fields at one place", static c => $"var home = new Home(); home.Both.{Field(c)} = {c.One};", static c => $"home.Both.{Field(c)}"),
        new("an array", static c => $"var array = new {c.Name}[] {{ {c.One} }};", static _ => "array[0]"),
        new("a list", static c => $"var list = new List<{c.Name}> {{ {c.One} }};", static _ => "CollectionsMarshal.AsSpan(list)[0]"),
        new("a dictionary", static c => $"var map = new Dictionary<int, {c.Name}> {{ [1] = {c.One} }};", static _ => "CollectionsMarshal.GetValueRefOrNullRef(map, 1)"),
        new("an object of a class", static c => $"var has = new Has{Field(c)} {{ It = {c.One} }};", static _ => "has.It"),
        new("a value in an object", static c => $"object box = {c.One};", static c => $"Unsafe.Unbox<{c.Name}>(box)"),
    ];

    /// <summary>The name of the field in <c>Both</c>, and the end of the name of a class with one.</summary>
    private static string Field(Content content) => char.ToUpperInvariant(content.Name[0]) + content.Name[1..];

    /// <summary>A kind of thing that a method can be given. In each text, <c>{0}</c> is the type of the content and <c>{1}</c> the name of the parameter.</summary>
    /// <param name="Name">What a model calls it: see <see cref="KindOf"/>.</param>
    /// <param name="Type">How it is declared.</param>
    /// <param name="Write">How it is written, without the value. Null when nobody writes there.</param>
    /// <param name="Read">How it is read. Null when nobody reads there.</param>
    /// <param name="IsItself">Whether it is a place of its own, and not one that shows another place.</param>
    /// <param name="Given">What the caller gives for a place. Null when this kind cannot be over it.</param>
    private sealed record Kind(string Name, string Type, string? Write, string? Read, bool IsItself, Func<Place, string, Content, string?> Given)
    {
        /// <summary>The type on which the method is called, when this is what it is called on.</summary>
        public string? CalledOn { get; init; }

        /// <summary>For a struct of which only a method can write to what it has, and puts back what was there: as what kind of thing another method gets that, and how it is called in the struct.</summary>
        public (string Kind, string What, string Type)? WrittenAs { get; init; }

        /// <summary>One that can be over every place.</summary>
        public static Kind Anywhere(string name, string type, string? write, string? read, string given) => new(name, type, write, read, false, (_, there, c) => string.Format(null, given, c.Name, there, Field(c)));

        /// <summary>One that is a place of its own.</summary>
        public static Kind Itself(string name, string type, string? write, string? read, params (string Place, string Given)[] places)
            => new(name, type, write, read, true, (place, _, c) => places.FirstOrDefault(p => p.Place == place.Name).Given is { } given ? string.Format(null, given, c.Name, "", Field(c)) : null);
    }

    private static readonly Kind[] Kinds =
    [
        Kind.Anywhere("ref", "ref {0} {1}", "{1} = ", "{1}", "ref {1}"),
        // The method gives it a value before anything else.
        Kind.Anywhere("out", "out {0} {1}", "{1} = ", "{1}", "out {1}"),
        Kind.Anywhere("in", "in {0} {1}", null, "{1}", "in {1}"),
        Kind.Anywhere("Span`1", "Span<{0}> {1}", "{1}[0] = ", "{1}[0]", "new Span<{0}>(ref {1})"),
        Kind.Anywhere("ReadOnlySpan`1", "ReadOnlySpan<{0}> {1}", null, "{1}[0]", "new ReadOnlySpan<{0}>(ref {1})"),
        Kind.Anywhere("Memory`1", "Memory<{0}> {1}", "{1}.Span[0] = ", "{1}.Span[0]", "new Over<{0}>(() => new Span<{0}>(ref {1})).Memory"),
        Kind.Anywhere("ReadOnlyMemory`1", "ReadOnlyMemory<{0}> {1}", null, "{1}.Span[0]", "new Over<{0}>(() => new Span<{0}>(ref {1})).Memory"),
        // A class with a memory in it is the same once more: what the memory is over is no part of the object.
        Kind.Anywhere("class with a memory", "Pocket{2} {1}", "{1}.All.Span[0] = ", "{1}.All.Span[0]", "new Pocket{2} {{ All = new Over<{0}>(() => new Span<{0}>(ref {1})).Memory }}"),
        Kind.Itself("array", "{0}[] {1}", "{1}[0] = ", "{1}[0]", ("an array", "array")),
        Kind.Itself("List`1", "List<{0}> {1}", "{1}[0] = ", "{1}[0]", ("a list", "list")),
        Kind.Itself("IReadOnlyList`1", "IReadOnlyList<{0}> {1}", null, "{1}[0]", ("a list", "list"), ("an array", "array")),
        Kind.Itself("IReadOnlyCollection`1", "IReadOnlyCollection<{0}> {1}", null, "First(each, {1})", ("a list", "list"), ("an array", "array")),
        Kind.Itself("IEnumerable`1", "IEnumerable<{0}> {1}", null, "First(each, {1})", ("a list", "list"), ("an array", "array")),
        Kind.Itself("Dictionary`2", "Dictionary<int, {0}> {1}", "{1}[1] = ", "{1}[1]", ("a dictionary", "map")),
        // No method that reads one has a model.
        Kind.Itself("IDictionary`2", "IDictionary<int, {0}> {1}", "{1}[1] = ", null, ("a dictionary", "map")),
        Kind.Itself("class", "Has{2} {1}", "{1}.It = ", "{1}.It", ("an object of a class", "has")),
        Kind.Itself("object", "object {1}", null, "({1} is {0} value ? value : default)", ("a value in an object", "box")),
        Kind.Itself("object of a class", "object {1}", "((Has{2}){1}).It = ", "({1} is Has{2} has ? has.It : default)", ("an object of a class", "has")),
        // The struct is a copy, but what a reference in it leads to is not. Only a called method can write there.
        Kind.Itself("struct", "With{2} {1}", null, "{1}.Get()", ("an object of a class", "new With{2} {{ Has = (Has{2})(object)has }}")) with { WrittenAs = ("class", "Has", "With{2}") },
        Kind.Anywhere("struct with a memory", "WithAll{2} {1}", null, "{1}.All.Span[0]", "new WithAll{2} {{ All = new Over<{0}>(() => new Span<{0}>(ref {1})).Memory }}") with { WrittenAs = ("ref", "All.Span[0]", "WithAll{2}") },
        // A method is given the place of the struct, or the object, that it is called on.
        Kind.Anywhere(This, "", "this = ", "this", "{1}") with { CalledOn = "{0}" },
        Kind.Itself(ThisOfAClass, "", "It = ", "It", ("an object of a class", "has")) with { CalledOn = "Has{2}" },
    ];

    private const string This = "this of a struct", ThisOfAClass = "this of a class";

    private sealed record Pair(string Name, string Code, string Another, (string Type, string Code) OfStruct, string Calls, string[] Callers, string Type, string Kinds)
    {
        /// <summary>Whether a struct is written. Some of these have no model, since no condition could name what is written.</summary>
        public bool IsOfStruct => OfStruct.Type.Length > 0;
    }

    /// <summary>
    /// Where a model asks for more than .NET needs. The object that is asked whether it is a <c>Coupon</c> has no <c>Seat</c> in it, but the two types have a text and a number each, and no more than that is looked at. And a
    /// <c>List&lt;int&gt;</c> is no <c>IReadOnlyList&lt;uint&gt;</c>, but for a list beside one of these interfaces the numbers in the two are not compared.
    /// </summary>
    private static readonly string[] AskedForMore =
    [
        .. new[] { "ref", "out", "Span`1", "Memory`1", "class with a memory", This }.Select(static k => $"{k} of Seat, object of Coupon"),
        .. new[] { "IReadOnlyList`1", "IReadOnlyCollection`1", "IEnumerable`1" }.Select(static k => $"List`1 of int, {k} of uint"),
    ];

    /// <summary>A struct that the method is given is a copy, and its model has a name for an object or a memory in it, but none for an element of that.</summary>
    private const string Counted = "1445 pairs, 851 with a condition. Of those that write a struct are refused: 20 for a copy of a struct that has an array or object, 18 for an object of a type that is not known, 74 for two references that may be to one place";

    /// <summary>A method for two kinds, and a caller for each place that both can be over.</summary>
    /// <param name="number">What makes the names different.</param>
    /// <param name="written">What is written.</param>
    /// <param name="read">What is read.</param>
    /// <param name="contents">What stands there.</param>
    private static Pair PairOf(int number, Kind written, Kind read, (Content Written, Content Read) contents)
    {
        (Content a, Content b) = contents;
        string name = $"M{number}", begins = read.Name == "out" ? $"b = {b.One}; " : "", another = "", body;
        (string, string) ofStruct = ("", "");
        string[] takes = [.. new[] { written.CalledOn is null ? Filled(written.Type, a, "a") : null, read.CalledOn is null ? Filled(read.Type, b, "b") : null }.OfType<string>()];
        bool isStatic = written.CalledOn is null && read.CalledOn is null;
        if (written.WrittenAs is { } way)
        {
            Kind into = Named(way.Kind), given = read.CalledOn is null ? read : Named(read.Name == This ? "ref" : "class"), seen = read.Name == "out" ? Named("ref") : given;
            string put = Filled(into.Write!, a, "a");
            another = $"    private static int See{number}({Filled(seen.Type, b, "b")}) {{ {Ends(seen)} }}\n"
                + $"    public static int By{number}({Filled(into.Type, a, "a")}, {Filled(given.Type, b, "b")}) {{ {begins}{a.Name} old = {Filled(into.Read!, a, "a")}; {put}{a.Nine}; int seen = See{number}({HandedOn(seen, "b")}); {put}old; return seen; }}\n";
            // Of a copy of the struct a model knows nothing. Its own method has the struct itself.
            ofStruct = (Filled(way.Type, a, ""), $"    public int Of{number}({Filled(given.Type, b, "b")}) => Methods.By{number}({HandedOn(into, way.What)}, {HandedOn(given, "b")});\n");
            body = $"=> a.Of{number}({HandedOn(given, read.CalledOn is null ? "b" : "this")});";
        }
        else body = $"{{ {begins}{Filled(written.Write!, a, "a")}{a.Nine}; {Ends(read)} }}";
        string code = $"    public {(isStatic ? "static " : "")}int {name}({string.Join(", ", takes)}) {body}\n";
        var calls = new StringBuilder();
        List<string> callers = [];
        foreach (Place place in Places)
        {
            // Only the first place has two types that are no numbers. Everywhere else, the bytes of the one number are shown as those of the other one.
            bool isFirst = place == Places[0];
            // A text is an object already.
            if ((a != b && !isFirst && a != Int) || (a == Text && place.Name == "a value in an object")) continue;
            foreach (Content owner in isFirst || a == b ? [a] : new[] { a, b })
            {
                string? first = Given(written, a), second = Given(read, b);
                if (first is null || second is null) continue;
                string caller = $"{name}Is{callers.Count}";
                string call = isStatic ? $"Methods.{name}({first}, {second})" : written.CalledOn is not null ? $"{first}.{name}({second})" : $"{second}.{name}({first})";
                calls.Append($"    public static int {caller}() {{ {place.Made(owner)} return {call}; }}\n");
                callers.Add(caller);

                string? Given(Kind kind, Content content)
                {
                    bool isShown = !isFirst && content != owner;
                    string there = isShown ? $"Unsafe.As<{owner.Name}, {content.Name}>(ref {place.There(owner)})" : place.There(content);
                    // Whether an array of the one type is one of the other type as well is for .NET to say.
                    return kind.Given(place, there, content) is not { } given ? null
                        : isShown && kind.IsItself ? kind.CalledOn is { } type ? $"(({Filled(type, content, "")})(object){given})" : $"({Filled(kind.Type, content, "").Trim()})(object){given}" : given;
                }
            }
        }
        string type = written.CalledOn is { } ofWritten ? Filled(ofWritten, a, "") : read.CalledOn is { } ofRead ? Filled(ofRead, b, "") : "Methods";
        return new Pair(name, code, another, ofStruct, calls.ToString(), [.. callers], type, $"{written.Name} of {a.Name}, {read.Name} of {b.Name}");

        string Ends(Kind kind)
        {
            string text = Filled(kind.Read!, b, "b");
            return text.StartsWith("First(", StringComparison.Ordinal) ? $"foreach ({b.Name} each in b) return {string.Format(null, b.Read, "each")}; return -1;" : $"return {string.Format(null, b.Read, text)};";
        }

        static string HandedOn(Kind kind, string name) => kind.Name is "ref" or "out" or "in" ? $"{kind.Name} {name}" : name;

        static Kind Named(string name) => Kinds.Single(k => k.Name == name);

        static string Filled(string text, Content content, string parameter) => string.Format(null, text, content.Name, parameter, Field(content));
    }

    private const string Types = """
        using System;
        using System.Buffers;
        using System.Collections.Generic;
        using System.Runtime.CompilerServices;
        using System.Runtime.InteropServices;

        [StructLayout(LayoutKind.Explicit)]
        public struct Both
        {
            [FieldOffset(0)] public Seat Seat;
            [FieldOffset(0)] public Coupon Coupon;
            [FieldOffset(16)] public int Int;
            [FieldOffset(16)] public uint Uint;
            [FieldOffset(24)] public string String;
        }

        public sealed class Home { public Both Both; }
        public sealed partial class HasSeat { public Seat It; }
        public sealed partial class HasCoupon { public Coupon It; }
        public sealed partial class HasInt { public int It; }
        public sealed partial class HasUint { public uint It; }
        public sealed partial class HasString { public string It; }
        public partial struct WithSeat { public HasSeat Has; public readonly Seat Get() => Has.It; }
        public partial struct WithCoupon { public HasCoupon Has; public readonly Coupon Get() => Has.It; }
        public partial struct WithInt { public HasInt Has; public readonly int Get() => Has.It; }
        public partial struct WithUint { public HasUint Has; public readonly uint Get() => Has.It; }
        public partial struct WithString { public HasString Has; public readonly string Get() => Has.It; }
        public partial struct WithAllSeat { public Memory<Seat> All; }
        public partial struct WithAllCoupon { public Memory<Coupon> All; }
        public partial struct WithAllInt { public Memory<int> All; }
        public partial struct WithAllUint { public Memory<uint> All; }
        public partial struct WithAllString { public Memory<string> All; }
        public sealed class PocketSeat { public Memory<Seat> All; }
        public sealed class PocketCoupon { public Memory<Coupon> All; }
        public sealed class PocketInt { public Memory<int> All; }
        public sealed class PocketUint { public Memory<uint> All; }
        public sealed class PocketString { public Memory<string> All; }

        public delegate Span<T> Shows<T>();

        public sealed class Over<T>(Shows<T> shows) : MemoryManager<T>
        {
            public override Span<T> GetSpan() => shows();
            public override MemoryHandle Pin(int elementIndex = 0) => throw new NotSupportedException();
            public override void Unpin() { }
            protected override void Dispose(bool disposing) { }
        }


        """;

    [Fact]
    public void Two_things_of_any_kind_that_can_be_one_place_need_a_condition()
    {
        List<Pair> pairs = [];
        foreach ((Content, Content) contents in Contents)
        {
            foreach (Kind written in Kinds.Where(static k => k.Write is not null || k.WrittenAs is not null))
            {
                foreach (Kind read in Kinds.Where(static k => k.Read is not null))
                {
                    // No method is called on two things, and a number or a text has no method of ours. A text in an object is the text itself.
                    if ((written.CalledOn is not null && read.CalledOn is not null) || ((written.Name == This || read.Name == This) && contents.Item1 != Seat) || (read.Name == "object" && contents.Item1 == Text)) continue;
                    pairs.Add(PairOf(pairs.Count, written, read, contents));
                }
            }
        }
        string code = Types + "public struct Seat\n{\n    public string Name; public int Row;\n" + Of("Seat") + "}\n\npublic struct Coupon\n{\n    public string Text; public int Worth;\n" + Of("Coupon") + "}\n\n"
            + string.Concat(pairs.Select(static p => p.Type).Where(static t => t.StartsWith("Has", StringComparison.Ordinal)).Distinct().Select(t => $"public sealed partial class {t}\n{{\n{Of(t)}}}\n\n")) + string.Concat(pairs.Select(static p => p.OfStruct.Type).Where(static t => t.Length > 0).Distinct().Select(t => $"public partial struct {t}\n{{\n{string.Concat(pairs.Where(p => p.OfStruct.Type == t).Select(static p => p.OfStruct.Code))}}}\n\n"))
            + "public static class Methods\n{\n" + Of("Methods") + string.Concat(pairs.Select(static p => p.Another))
            + "}\n\npublic static class Calls\n{\n" + string.Concat(pairs.Select(static p => p.Calls)) + "}\n";
        string folder = Directory.CreateTempSubdirectory("places").FullName;
        try
        {
            string path = WrittenCSharp.Compile(code, folder, "Places");
            Assembly running = Assembly.Load(File.ReadAllBytes(path));
            using var library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            Dictionary<string, CilMethod> methods = assembly.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Name.StartsWith('M') && !m.Name.Contains("Is", StringComparison.Ordinal)).ToDictionary(static m => m.Name);
            List<string> wrong = [], more = [], refused = [];
            SortedDictionary<string, int> refusedOfStructs = new(StringComparer.Ordinal);
            int conditions = 0;
            foreach (Pair pair in pairs)
            {
                bool isSeen = pair.Callers.Any(c => ReadsNine(running.GetType("Calls")!.GetMethod(c)!));
                bool hasCondition;
                try
                {
                    hasCondition = CodeModels.ModelOf(methods[pair.Name]).Apart.Count > 0;
                }
                catch (NotModeledException problem)
                {
                    if (pair.IsOfStruct) refusedOfStructs[problem.Construct] = refusedOfStructs.GetValueOrDefault(problem.Construct) + 1;
                    else refused.Add($"{problem.Construct}: {pair.Code}");
                    continue;
                }
                if (hasCondition) conditions++;
                if (isSeen && !hasCondition) wrong.Add(pair.Code);
                if (!isSeen && hasCondition) more.Add(pair.Kinds);
            }
            Assert.True(wrong.Count == 0, $"{wrong.Count} of {pairs.Count} have a model without a condition:\n{string.Concat(wrong.Take(40))}");
            Assert.True(refused.Count == 0, $"{refused.Count} refused:\n{string.Join("", refused.Take(60))}");
            string counted = $"{pairs.Count} pairs, {conditions} with a condition. Of those that write a struct are refused: {string.Join(", ", refusedOfStructs.Select(static r => $"{r.Value} for {r.Key}"))}";
            Assert.True(counted == Counted, counted);
            Assert.Equal(AskedForMore, more);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }

        static bool ReadsNine(MethodInfo caller)
        {
            try
            {
                return Equals(9, caller.Invoke(null, null));
            }
            catch (TargetInvocationException problem) when (problem.InnerException is InvalidCastException)
            {
                return false;
            }
        }

        string Of(string type) => string.Concat(pairs.Where(p => p.Type == type).Select(static p => p.Code));
    }

    /// <summary>What kind of thing a parameter is, by the name that it has above. Null for a value, which is no place.</summary>
    private static string? KindOf(CodeParameter parameter)
        => parameter.IsThis ? parameter.Way != ParameterWay.Value ? This : parameter.IsPlace ? ThisOfAClass : null
            : parameter.Way != ParameterWay.Value ? parameter.Way.ToString().ToLowerInvariant()
            : parameter.IsTested ? parameter.Type.IsReference ? "object of a class" : "object"
            : !parameter.IsPlace ? HasAReference(parameter.Type) ? "struct" : null
            : parameter.Type.Kind == CilTypeKind.Array ? "array"
            : parameter.Type is { Kind: CilTypeKind.Generic, Element.Text: { } text } && text.StartsWith("System.", StringComparison.Ordinal) ? text[(text.LastIndexOf('.') + 1)..]
            : "class";

    /// <summary>Whether a struct has something in it that a caller can have as well.</summary>
    private static bool HasAReference(CilType type)
    {
        try
        {
            return CodeTypes.Of(type).HasReferences;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>A kind of parameter that is new here has to be paired with all others above.</summary>
    [Fact]
    public void Every_kind_of_thing_that_a_sample_is_given_is_paired_with_all_others()
    {
        string path = CompiledCodeSupport.Samples(true);
        using var library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        HashSet<string> known = [.. Kinds.Select(static k => k.Name)], met = [];
        foreach (CilMethod method in samples.Metadata.TypeDefinitions.Where(t => !samples.IsMadeByCompiler(t)).SelectMany(t => CilMethod.OfType(samples, t)).Where(static m => m.Address != 0))
        {
            if (method.Parameters.All(p => KindOf(p) is not { } seen || met.Contains(seen))) continue;
            MethodModel model;
            try
            {
                model = CodeModels.ModelOf(method);
            }
            catch (NotModeledException)
            {
                continue;
            }
            foreach (CodeParameter parameter in model.Method.Parameters)
                if (KindOf(parameter) is { } kind && met.Add(kind)) Assert.True(known.Contains(kind), $"{method.Display} is given a {kind} ({parameter.Type.Text})");
        }
        Assert.Equal(known.Except(["class with a memory", "struct with a memory"]).Order(), met.Order());
    }

    /// <summary>A model is silent about a field that it has no type for, and a memory can be over that, too.</summary>
    [Fact]
    public void A_memory_can_be_over_what_a_model_leaves_out()
    {
        string folder = Directory.CreateTempSubdirectory("places").FullName;
        try
        {
            string path = WrittenCSharp.Compile(Types + """
                public struct Seat { public string Name; public int Row; }
                public struct Coupon { public string Text; public int Worth; }
                [StructLayout(LayoutKind.Explicit)] public struct Color { [FieldOffset(0)] public int All; [FieldOffset(0)] public byte Red; }
                public struct Paint { public Color Color; public string Name; }
                public sealed class Lobby { public Paint Paint; }

                public static class Methods
                {
                    public static int AMemoryAndWhatIsLeftOut(Memory<int> a, ref Paint b) { b = default; return a.Span[0]; }
                    public static int InAnArray(Memory<int> a, Paint[] b) { b[0] = default; return a.Span[0]; }
                    public static int InAnObject(Memory<int> a, Lobby b) { b.Paint = default; return a.Span[0]; }
                    public static int AMemoryAndWhatIsLeftOutIs() { var p = new Lobby(); p.Paint.Color.All = 1; return AMemoryAndWhatIsLeftOut(new Over<int>(() => new Span<int>(ref p.Paint.Color.All)).Memory, ref p.Paint); }
                    public static int InAnArrayIs() { var p = new Paint[1]; p[0].Color.All = 1; return InAnArray(new Over<int>(() => new Span<int>(ref p[0].Color.All)).Memory, p); }
                    public static int InAnObjectIs() { var p = new Lobby(); p.Paint.Color.All = 1; return InAnObject(new Over<int>(() => new Span<int>(ref p.Paint.Color.All)).Memory, p); }
                }
                """, folder, "Places");
            Type running = Assembly.Load(File.ReadAllBytes(path)).GetType("Methods")!;
            using var library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            foreach (string name in (string[])["AMemoryAndWhatIsLeftOut", "InAnArray", "InAnObject"])
            {
                // With two places it would be 1.
                Assert.Equal(0, running.GetMethod(name + "Is")!.Invoke(null, null));
                Assert.Equal((name, "a and b"), (name, string.Join("; ", CodeModels.ModelOf(Assert.Single(CodeModels.Find(assembly, "Methods." + name))).DifferentPlaces().Select(static p => $"{p.First} and {p.Second}"))));
            }
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>A type that gets a model one day, and of which nobody has said then what it can be over, can be over everything. No type is like that today, so the question is asked directly here, with a set for which somebody has made the model of an array.</summary>
    [Fact]
    public void A_thing_that_nobody_has_said_anything_about_can_be_one_place_with_all_others()
    {
        string folder = Directory.CreateTempSubdirectory("places").FullName;
        try
        {
            string path = WrittenCSharp.Compile("using System; using System.Collections.Generic; public sealed class Things { public HashSet<int> New; public long[] Row; public List<long> List; public Dictionary<long, long> Table; public Memory<long> Memory; public long Number; }",
                folder, "Things");
            using var library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            Dictionary<string, CilType> codes = assembly.Metadata.FieldDefinitions.Select(assembly.Metadata.GetFieldDefinition).ToDictionary(f => assembly.Metadata.GetString(f.Name), f => f.DecodeSignature(assembly.Types, CilContext.None));
            var unknown = MethodTranslator.GroundOf(isWithin: false, isInABox: false, ModelType.ArrayOf(ModelType.Bits32), codes["New"]);
            Assert.Equal(MethodTranslator.Ground.Unknown, unknown.Ground);
            foreach ((string name, bool isWithin, bool isInABox, MethodTranslator.Ground ground) in new[]
            {
                ("Row", false, false, MethodTranslator.Ground.Itself), ("List", false, false, MethodTranslator.Ground.Itself), ("Table", false, false, MethodTranslator.Ground.Itself),
                ("Memory", false, false, MethodTranslator.Ground.Anywhere), ("Number", true, false, MethodTranslator.Ground.Anywhere), ("Number", true, true, MethodTranslator.Ground.InABox),
            })
            {
                var other = MethodTranslator.GroundOf(isWithin, isInABox, CodeTypes.Of(codes[name]), codes[name]);
                Assert.Equal((name, ground), (name, other.Ground));
                Assert.True(MethodTranslator.MayMeet(library.LoadedTypes, unknown, other) && MethodTranslator.MayMeet(library.LoadedTypes, other, unknown), name);
            }
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>A memory that is taken out of an array or a list can be over the same as another one, also where neither shows anything of the type that the other shows.</summary>
    [Fact]
    public void A_memory_out_of_an_array_can_be_over_a_place_of_another_type()
    {
        string folder = Directory.CreateTempSubdirectory("places").FullName;
        try
        {
            string path = WrittenCSharp.Compile(Types + """
                public struct Seat { public string Name; public int Row; }
                public struct Coupon { public string Text; public int Worth; }

                public static class Methods
                {
                    public static int Clear(Memory<Seat> a, Memory<Coupon> b) { a.Span[0] = default; return b.Span[0].Worth; }
                    public static int OutOfAnArray(Memory<Seat>[] a, Memory<Coupon> b) => Clear(a[0], b);
                    public static int OutOfAList(List<Memory<Seat>> a, Memory<Coupon> b) => Clear(a[0], b);
                    public static int TheOtherOne(Memory<Seat> a, Memory<Coupon>[] b) => Clear(a, b[0]);
                }

                public static class Calls
                {
                    private static Memory<Seat> SeatOf(Home home) => new Over<Seat>(() => new Span<Seat>(ref home.Both.Seat)).Memory;
                    private static Memory<Coupon> CouponOf(Home home) => new Over<Coupon>(() => new Span<Coupon>(ref home.Both.Coupon)).Memory;

                    public static int Clear() { var home = new Home(); home.Both.Coupon.Worth = 1; return Methods.Clear(SeatOf(home), CouponOf(home)); }
                    public static int OutOfAnArray() { var home = new Home(); home.Both.Coupon.Worth = 1; return Methods.OutOfAnArray([SeatOf(home)], CouponOf(home)); }
                    public static int OutOfAList() { var home = new Home(); home.Both.Coupon.Worth = 1; return Methods.OutOfAList([SeatOf(home)], CouponOf(home)); }
                    public static int TheOtherOne() { var home = new Home(); home.Both.Coupon.Worth = 1; return Methods.TheOtherOne(SeatOf(home), [CouponOf(home)]); }
                }
                """, folder, "Places");
            Type running = Assembly.Load(File.ReadAllBytes(path)).GetType("Calls")!;
            using var library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            // With two places each would be 1.
            foreach (string name in (string[])["Clear", "OutOfAnArray", "OutOfAList", "TheOtherOne"]) Assert.Equal((name, 0), (name, running.GetMethod(name)!.Invoke(null, null)));
            Assert.Equal((0, 1), Assert.Single(ModelOf("Clear").Apart) is var apart ? (apart.First, apart.Second) : default);
            foreach (string name in (string[])["OutOfAnArray", "OutOfAList", "TheOtherOne"])
                Assert.Equal((name, MethodTranslator.OnePlace), (name, Assert.Throws<NotModeledException>(() => ModelOf(name)).Construct));

            MethodModel ModelOf(string name) => CodeModels.ModelOf(Assert.Single(CodeModels.Find(assembly, "Methods." + name)));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }
}
