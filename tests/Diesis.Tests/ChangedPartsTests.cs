// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;
using System.Text.Json.Nodes;
using Diesis.Cli;
using Diesis.Cli.Changed;
using Microsoft.Win32.SafeHandles;
using Xunit;

namespace Diesis.Tests;

/// <summary>The parts of <c>--changed</c>, each against another way to get the same result.</summary>
public sealed class ChangedPartsTests : IDisposable
{
    private const int Leaf = LeafDigests.LeafBytes;

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-changed-parts-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    private string Write(byte[] bytes, string name = "file")
    {
        string path = Path.Combine(_dir, name);
        File.WriteAllBytes(path, bytes);
        return path;
    }

    private static byte[] Noise(int length, int seed = 1)
    {
        var bytes = new byte[length];
        new Random(seed).NextBytes(bytes);
        return bytes;
    }

    private static Fingerprint[] Plain(byte[] bytes)
        => [.. Enumerable.Range(0, LeafDigests.CountFor(bytes.Length))
            .Select(i => Fingerprint.Of(bytes.AsSpan(i * Leaf, Math.Min(Leaf, bytes.Length - (i * Leaf)))))];

    // ---- digests ---------------------------------------------------------------------------

    [Theory]
    [InlineData(64)]
    [InlineData(192)]
    [InlineData(8192)]
    [InlineData(65536)]
    public void Eight_messages_side_by_side_have_the_digests_of_SHA_256(int length)
    {
        byte[] data = Noise(8 * length, length);
        var digests = new Fingerprint[8];
        LeafDigests.HashEight(data, digests);
        for (int i = 0; i < 8; i++) Assert.Equal(Fingerprint.Of(data.AsSpan(i * length, length)), digests[i]);
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(Leaf)]
    [InlineData((8 * Leaf) - 1)]
    [InlineData(8 * Leaf)]
    [InlineData((17 * Leaf) + 5)]
    public void Every_leaf_has_the_digest_of_its_own_bytes(int length)
    {
        byte[] data = Noise(length);
        var digests = new Fingerprint[LeafDigests.CountFor(length)];
        LeafDigests.Hash(data, digests);
        Assert.Equal(Plain(data), digests);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(5)]
    public void The_common_beginning_ends_at_the_first_leaf_that_differs(int jobs)
    {
        byte[] data = Noise((40 * Leaf) + 100);
        Fingerprint[] recorded = Plain(data);
        int Same(byte[] now, Fingerprint[] old)
        {
            using SafeFileHandle file = File.OpenHandle(Write(now));
            var digests = new Fingerprint[LeafDigests.CountFor(now.Length)];
            int same = LeafDigests.CountSame(file, now.Length, old, digests, jobs);
            Assert.Equal(Plain(now).AsSpan(0, same), digests.AsSpan(0, same));
            return same;
        }
        Assert.Equal(41, Same(data, recorded));
        foreach (int leaf in (int[])[0, 1, 7, 8, 9, 23, 39, 40])
        {
            byte[] other = [.. data];
            other[Math.Min(other.Length - 1, (leaf * Leaf) + (Leaf - 1))]++;
            // A second difference must not hide the first.
            other[^1]++;
            Assert.Equal(leaf, Same(other, recorded));
        }
        Assert.Equal(20, Same(data[..(20 * Leaf)], recorded));
        Assert.Equal(20, Same(data[..((20 * Leaf) + 1)], recorded));
        Assert.Equal(20, Same(data, recorded[..20]));
        Assert.Equal(0, Same(data, []));
    }

    [Fact]
    public void The_reader_and_the_digests_get_the_same_bytes()
    {
        byte[] data = Noise((9 * Leaf) + 77);
        using SafeFileHandle file = File.OpenHandle(Write(data));
        using var stream = new DigestingStream(file, data.Length, 3);
        // The end first, as the reader does.
        var end = new byte[100];
        stream.Seek(-100, SeekOrigin.End);
        stream.ReadExactly(end);
        Assert.Equal(data[^100..], end);
        stream.Position = 0;
        using var copy = new MemoryStream();
        var buffer = new byte[70_001];
        int read;
        while ((read = stream.Read(buffer, 0, buffer.Length)) > 0) copy.Write(buffer, 0, read);
        Assert.Equal(data, copy.ToArray());
        Assert.Equal(Plain(data), stream.Finish());
    }

    [Fact]
    public void A_file_that_was_not_read_to_its_end_has_no_digests()
    {
        byte[] data = Noise(3 * Leaf);
        using SafeFileHandle file = File.OpenHandle(Write(data));
        using var stream = new DigestingStream(file, data.Length, 1);
        stream.ReadExactly(new byte[2 * Leaf]);
        Assert.Null(stream.Finish());
    }

    // ---- threads ---------------------------------------------------------------------------

    [Theory]
    [InlineData(1)]
    [InlineData(6)]
    public void Work_is_done_once_and_a_failure_is_not_lost(int jobs)
    {
        var done = new int[1000];
        Workers.Each(jobs, done.Length, i => System.Threading.Interlocked.Increment(ref done[i]));
        Assert.All(done, n => Assert.Equal(1, n));
        Workers.Each(jobs, 0, _ => throw new InvalidOperationException());
        Assert.Throws<NotCoveredException>(() => Workers.Each(jobs, 50, i =>
        {
            if (i == 37) throw new NotCoveredException("x");
        }));
    }

    // ---- lines -----------------------------------------------------------------------------

    // Three leaves long, with everything the fixture has at the end.
    private static byte[] LongExport()
    {
        ExportModel model = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));
        model.Pad();
        return Encoding.UTF8.GetBytes(model.Write());
    }

    private ExportTables Read(byte[] export, Place start, int before, Skeletons skeletons, int jobs, int partBytes, out Fingerprint[] digests)
    {
        using SafeFileHandle file = File.OpenHandle(Write(export));
        digests = new Fingerprint[LeafDigests.CountFor(export.Length)];
        return ExportTables.Read(file, export.Length, start, before, skeletons, digests, jobs, partBytes);
    }

    private static Place AfterHeader(byte[] export) => new(export.AsSpan().IndexOf((byte)'\n') + 1, 0, 0, 0, 0, 0, 0);

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void Parts_that_several_threads_read_make_the_tables_of_one(int jobs)
    {
        byte[] export = LongExport();
        Assert.True(export.Length > 3 * Leaf);
        Skeletons one = new(), many = new();
        ExportTables whole = Read(export, AfterHeader(export), 0, one, 1, 8 * Leaf, out _);
        ExportTables parts = Read(export, AfterHeader(export), 0, many, jobs, Leaf, out Fingerprint[] digests);
        Assert.Equal(Plain(export), digests);
        AssertSame(whole, one, parts, many, 0);

        // And from any declaration on, what is after it.
        foreach (int before in (int[])[1, 5, whole.Declarations.Length / 2, whole.Declarations.Length - 1, whole.Declarations.Length])
        {
            var rest = new Skeletons();
            Place start = whole.Declarations[before - 1];
            ExportTables after = Read(export, start, before, rest, jobs, Leaf, out _);
            AssertSame(whole, one, after, rest, before);
        }
    }

    private static void AssertSame(ExportTables whole, Skeletons one, ExportTables rest, Skeletons other, int before)
    {
        Place start = rest.Start;
        Assert.Equal(whole.NamePrefix[(int)start.Names..], rest.NamePrefix);
        Assert.Equal(whole.NameEnd[(int)start.Names..], rest.NameEnd);
        Assert.Equal(whole.Text[(int)start.Text..], rest.Text);
        Assert.Equal(whole.LevelKind[(int)start.Levels..], rest.LevelKind);
        Assert.Equal(whole.LevelA[(int)start.Levels..], rest.LevelA);
        Assert.Equal(whole.LevelB[(int)start.Levels..], rest.LevelB);
        Assert.Equal(whole.TermKind[(int)start.Terms..], rest.TermKind);
        Assert.Equal(whole.TermA[(int)start.Terms..], rest.TermA);
        Assert.Equal(whole.TermB[(int)start.Terms..], rest.TermB);
        Assert.Equal(whole.Further[(int)start.Further..], rest.Further);
        Assert.Equal(whole.Declarations[before..], rest.Declarations);
        Assert.Equal(whole.Numbers[(int)start.Numbers..], rest.Numbers);
        Assert.Equal(whole.Skeleton[before..].Select(s => one.Text((int)s)), rest.Skeleton.Select(s => other.Text((int)s)));
    }

    [Fact]
    public void The_tables_say_what_a_JSON_reader_says()
    {
        byte[] export = LongExport();
        var skeletons = new Skeletons();
        ExportTables t = Read(export, AfterHeader(export), 0, skeletons, 2, Leaf, out _);
        int names = 0, levels = 0, terms = 0, declarations = 0;
        static uint U(JsonNode? n) => n!.GetValue<uint>();
        foreach (string line in Encoding.UTF8.GetString(export).TrimEnd('\n').Split('\n').Skip(1))
        {
            JsonObject o = JsonNode.Parse(line)!.AsObject();
            if (o["in"] is not null)
            {
                Assert.Equal((uint)names + 1, U(o["in"]));
                JsonNode body = o["str"] ?? o["num"]!;
                Assert.Equal(U(body["pre"]), t.NamePrefix[names]);
                ReadOnlySpan<byte> text = new NameParts(0, t.NamePrefix, t.NameEnd, t.Text, 0).Component(names, out bool number);
                Assert.Equal(o["num"] is not null, number);
                Assert.Equal(number ? BitConverter.GetBytes(body["i"]!.GetValue<long>()) : Encoding.UTF8.GetBytes(body["str"]!.GetValue<string>()), text.ToArray());
                names++;
            }
            else if (o["il"] is not null)
            {
                (string key, JsonNode? value) = o.Single(p => p.Key != "il");
                Assert.Equal(key, ((LevelKind)t.LevelKind[levels]).ToString(), ignoreCase: true);
                Assert.Equal(value is JsonArray pair ? (U(pair[0]), U(pair[1])) : (U(value), 0u), (t.LevelA[levels], t.LevelB[levels]));
                levels++;
            }
            else if (o["ie"] is not null)
            {
                Assert.Equal((uint)terms, U(o["ie"]));
                (string key, JsonNode? v) = o.Single(p => p.Key != "ie");
                uint a = t.TermA[terms], b = t.TermB[terms];
                terms++;
                if (key is "natVal" or "strVal")
                {
                    byte[] text = Encoding.UTF8.GetBytes(v!.GetValue<string>());
                    Assert.Equal((uint)text.Length, t.Further[b]);
                    Assert.Equal(text, MemoryMarshal.AsBytes(t.Further.AsSpan((int)b + 1))[..text.Length].ToArray());
                    continue;
                }
                uint[] found = key switch
                {
                    "bvar" or "sort" => [a],
                    "const" => [a, .. t.Further.AsSpan((int)b + 1, (int)t.Further[b])],
                    "proj" => [a, t.Further[b], t.Further[b + 1]],
                    "letE" => [a, t.Further[b], t.Further[b + 1]],
                    "app" or "lam" or "forallE" => [a, b],
                    _ => throw new InvalidOperationException(key),
                };
                uint[] expected = key switch
                {
                    "bvar" or "sort" => [U(v)],
                    "const" => [U(v!["name"]), .. v["us"]!.AsArray().Select(U)],
                    "proj" => [U(v!["typeName"]), U(v["idx"]), U(v["struct"])],
                    "letE" => [U(v!["type"]), U(v["value"]), U(v["body"])],
                    "app" => [U(v!["fn"]), U(v["arg"])],
                    _ => [U(v!["type"]), U(v["body"])],
                };
                Assert.Equal(expected, found);
            }
            else
            {
                Place place = t.Declarations[declarations];
                Assert.Equal((names, levels, terms), ((int)place.Names, (int)place.Levels, (int)place.Terms));
                int first = declarations == 0 ? 0 : (int)t.Declarations[declarations - 1].Numbers;
                var numbers = new Queue<uint>(t.Numbers[first..(int)place.Numbers]);
                string text = string.Concat(skeletons.Text((int)t.Skeleton[declarations]).Select(c => c == '#' ? numbers.Dequeue().ToString(System.Globalization.CultureInfo.InvariantCulture) : c.ToString()));
                Assert.Equal(line, text);
                Assert.Empty(numbers);
                declarations++;
            }
        }
        Assert.Equal((t.NamePrefix.Length, t.LevelKind.Length, t.TermKind.Length, t.Declarations.Length), (names, levels, terms, declarations));
    }

    [Theory]
    [InlineData(null, 1)]
    [InlineData("not defined before", 2)]
    [InlineData("not consecutive", 1, "{\"bvar\":0,\"ie\":3}")]
    [InlineData("not consecutive", 1, "{\"il\":3,\"succ\":0}")]
    [InlineData("not defined before", 1, "{\"ie\":2,\"sort\":2}")]
    [InlineData("not defined before", 1, "{\"const\":{\"name\":4000,\"us\":[]},\"ie\":2}")]
    public void What_a_line_refers_to_may_be_in_another_part_but_must_be_before_it(string? reason, int type, string? line = null)
    {
        // Two parts of names only, and the lines in a part in which nothing says what is before it.
        var export = new StringBuilder("{\"meta\":{}}\n").AppendJoin('\n', Before).Append('\n');
        int name = 1;
        while (export.Length < 2 * Leaf) export.Append(System.Globalization.CultureInfo.InvariantCulture, $"{{\"in\":{++name},\"str\":{{\"pre\":0,\"str\":\"{new string('n', 100)}{name}\"}}}}\n");
        Assert.InRange(name, 100, 3999);
        if (line is not null) export.Append(line).Append('\n');
        export.Append(After.Replace("\"type\":0", $"\"type\":{type}", StringComparison.Ordinal)).Append('\n');
        byte[] bytes = Encoding.UTF8.GetBytes(export.ToString());
        foreach (int partBytes in (int[])[Leaf, 8 * Leaf])
        {
            ExportTables Tables() => Read(bytes, AfterHeader(bytes), 0, new Skeletons(), 1, partBytes, out _);
            if (reason is null) Assert.Single(Tables().Declarations);
            else if (partBytes == Leaf) Assert.Contains(reason, Assert.Throws<NotCoveredException>(Tables).Message, StringComparison.Ordinal);
            else Assert.Throws<NotCoveredException>(Tables);
        }
    }

    private static readonly string[] Before =
    [
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}", "{\"il\":1,\"succ\":0}", "{\"ie\":0,\"sort\":1}", "{\"bvar\":0,\"ie\":1}",
    ];

    private const string After = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}";

    private static ExportLines Lines(params string[] lines)
    {
        var read = new ExportLines();
        read.Read(Encoding.UTF8.GetBytes(string.Concat(lines.Select(l => l + "\n"))), 0);
        return read;
    }

    [Theory]
    [InlineData("{\"in\":2,\"str\":{\"pre\":1,\"str\":\"a\\u0041\\n\\\"\"}}")]
    [InlineData("{\"in\":2,\"num\":{\"i\":9223372036854775807,\"pre\":1}}")]
    [InlineData("{\"ie\":2,\"natVal\":\"0\"}")]
    [InlineData("{\"ie\":2,\"natVal\":\"123456789012345678901234567890\"}")]
    [InlineData("{\"ie\":2,\"strVal\":\"\\u0000é\"}")]
    [InlineData("{\"bvar\":4294967295,\"ie\":2}")]
    [InlineData("{\"il\":2,\"imax\":[1,0]}")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[1,0]},\"ie\":2}")]
    [InlineData("{\"ie\":2,\"letE\":{\"body\":1,\"name\":0,\"nondep\":true,\"type\":0,\"value\":1}}")]
    [InlineData("{\"ie\":2,\"proj\":{\"idx\":3,\"struct\":1,\"typeName\":1}}")]
    public void A_line_as_the_exporter_writes_it_is_covered(string line) => _ = Lines([.. Before, line, After]);

    [Theory]
    [InlineData("")]
    [InlineData("{}")]
    [InlineData(" {\"bvar\":0,\"ie\":2}")]
    [InlineData("{\"bvar\":0,\"ie\":2} ")]
    [InlineData("{\"bvar\":0,\"ie\":2,\"ie\":3}")]
    [InlineData("{\"bvar\":00,\"ie\":2}")]
    [InlineData("{\"bvar\":-1,\"ie\":2}")]
    [InlineData("{\"bvar\":,\"ie\":2}")]
    [InlineData("{\"bvar\":4294967296,\"ie\":2}")]
    [InlineData("{\"bvar\":99999999999999999999999,\"ie\":2}")]
    [InlineData("{\"bvar\":0,\"ie\":3}")]
    [InlineData("{\"bvar\":0,\"ie\":1}")]
    [InlineData("{\"app\":{\"arg\":2,\"fn\":0},\"ie\":2}")]
    [InlineData("{\"ie\":2,\"lam\":{\"binderInfo\":\"other\",\"body\":0,\"name\":0,\"type\":0}}")]
    [InlineData("{\"ie\":2,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"name\":2,\"type\":0}}")]
    [InlineData("{\"ie\":2,\"natVal\":\"\"}")]
    [InlineData("{\"ie\":2,\"natVal\":\"01\"}")]
    [InlineData("{\"ie\":2,\"natVal\":\"1a\"}")]
    [InlineData("{\"ie\":2,\"natVal\":1}")]
    [InlineData("{\"ie\":2,\"strVal\":\"\\ud800\"}")]
    [InlineData("{\"ie\":2,\"strVal\":\"\\x\"}")]
    [InlineData("{\"ie\":2,\"strVal\":\"\t\"}")]
    [InlineData("{\"ie\":2,\"strVal\":\"open}")]
    [InlineData("{\"ie\":2,\"mdata\":{\"data\":{},\"expr\":1}}")]
    [InlineData("{\"in\":2,\"num\":{\"i\":9223372036854775808,\"pre\":1}}")]
    [InlineData("{\"in\":2,\"str\":{\"pre\":2,\"str\":\"x\"}}")]
    [InlineData("{\"il\":2,\"max\":[1]}")]
    [InlineData("{\"il\":2,\"succ\":2}")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[1,]},\"ie\":2}")]
    [InlineData("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"other\":1,\"type\":0}}")]
    [InlineData("{\"axiom\":{\"isUnsafe\":false, \"levelParams\":[],\"name\":1,\"type\":0}}")]
    [InlineData("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":2}}")]
    [InlineData("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}")]
    [InlineData("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"n\\u0061me\":1,\"type\":0}}")]
    [InlineData("{\"unknown\":{\"name\":1,\"type\":0}}")]
    public void Any_other_line_is_not(string line)
        => Assert.Throws<NotCoveredException>(() => Lines([.. Before, line, After]));

    [Fact]
    public void Text_that_is_not_UTF_8_is_not_covered()
    {
        byte[] line = Encoding.UTF8.GetBytes(string.Join('\n', Before) + "\n{\"ie\":2,\"strVal\":\"?\"}\n");
        line[Array.IndexOf(line, (byte)'?')] = 0xFF;
        Assert.Throws<NotCoveredException>(() => new ExportLines().Read(line, 0));
    }

    // ---- names -----------------------------------------------------------------------------

    private static NameParts Parts(uint before, params (uint Prefix, object Component)[] names)
    {
        var text = new List<byte>();
        var ends = new List<ulong>();
        foreach ((_, object component) in names)
        {
            text.AddRange(component is long number ? BitConverter.GetBytes(number) : Encoding.UTF8.GetBytes((string)component));
            ends.Add((ulong)(uint)text.Count | (component is long ? ExportLines.NumericComponent : 0));
        }
        return new NameParts(before, [.. names.Select(n => n.Prefix)], [.. ends], [.. text], 0);
    }

    private static NameMatch Match(NameParts old, NameParts now)
        => new(old, now, null, _ => throw new InvalidOperationException(), 1);

    [Fact]
    public void Names_are_the_same_if_all_their_components_are()
    {
        NameParts old = Parts(0, (0, "a"), (1, "b"), (0, "b"), (3, "a"), (0, 98L));
        NameMatch match = Match(old, Parts(0, (0, "b"), (0, "a"), (1, "b"), (1, "a"), (2, "b"), (0, 98L), (0, "ab"), (2, 98L)));
        Assert.Equal([3, 1, NameMatch.None, 4, 2, 5, NameMatch.None, NameMatch.None], Enumerable.Range(1, 8).Select(i => match[(uint)i]));
        Assert.Equal([3u, 7u, 8u], match.New);
        Assert.Equal(0u, match[0]);
    }

    [Fact]
    public void A_name_is_not_confused_with_a_number_of_the_same_bytes()
    {
        string eight = "ABCDEFGH";
        NameMatch match = Match(Parts(0, (0, eight)), Parts(0, (0, BitConverter.ToInt64(Encoding.UTF8.GetBytes(eight)))));
        Assert.Equal(NameMatch.None, match[1]);
    }

    [Fact]
    public void Names_with_one_hash_are_told_apart_by_what_they_are()
    {
        NameMatch.SameHashForTesting = true;
        try
        {
            Names_are_the_same_if_all_their_components_are();
            A_name_is_not_confused_with_a_number_of_the_same_bytes();
            A_name_that_is_stated_twice_is_noticed_whether_or_not_the_record_has_it(true);
            A_name_that_is_stated_twice_is_noticed_whether_or_not_the_record_has_it(false);
        }
        finally { NameMatch.SameHashForTesting = false; }
    }

    [Fact]
    public void Many_names_are_all_found()
    {
        (uint, object)[] names = [.. Enumerable.Range(0, 3000).Select(i => ((uint)(i / 2), (object)$"n{i % 7}{(i % 2 == 0 ? "" : i)}{i / 14}"))];
        NameMatch match = Match(Parts(0, names), Parts(0, names));
        Assert.All(Enumerable.Range(0, 3001), i => Assert.Equal((uint)i, match[(uint)i]));
        Assert.Equal(3000, Match(Parts(0), Parts(0, names)).New.Count);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_name_that_is_stated_twice_is_noticed_whether_or_not_the_record_has_it(bool recorded)
        => Assert.Throws<NotCoveredException>(() => Match(recorded ? Parts(0, (0, "a"), (1, "b")) : Parts(0), Parts(0, (0, "a"), (1, "b"), (1, "b"))));

    [Fact]
    public void Every_constant_the_kernel_is_given_by_name_is_among_the_known_ones()
    {
        var names = new NameTable();
        CheckExport.NamesKnownToKernel(names);
        int known = names.Count;
        BuiltinNames builtins = CheckExport.BuiltinNamesOf(names);
        foreach (string[] parts in (string[][])[["eagerReduce"], ["Quot"], ["Quot", "mk"], ["Quot", "lift"], ["Quot", "ind"], ["Eq"], ["Eq", "refl"]])
            names.FromParts(parts);
        Assert.Equal(known, names.Count);
        // None of the built-ins was left without a name.
        foreach (System.Reflection.PropertyInfo property in typeof(BuiltinNames).GetProperties())
            if (property.PropertyType == typeof(NameId)) Assert.InRange(((NameId)property.GetValue(builtins)!).Value, 1, known - 1);

        // And they are found in an export, whatever else is there.
        (uint, object)[] export = [(0, "x"), (0, "Nat"), (2, "add"), (1, "Nat"), (0, "Eq"), (5, "refl"), (4, "add")];
        uint[] ids = KnownNames.In(Parts(0, export));
        string[] all = [.. Enumerable.Range(1, known - 1).Select(i => names.Format(new NameId(i)))];
        Assert.Equal(["Eq.refl=6", "Eq=5", "Nat.add=3", "Nat=2"],
            all.Select((name, i) => (name, id: ids[i])).Where(p => p.id != 0).Select(p => $"{p.name}={p.id}").Order(StringComparer.Ordinal));
    }

    // ---- the comparison --------------------------------------------------------------------

    /// <summary>What each declaration of an export is to a record of another.</summary>
    private Dictionary<string, Status> Compare(string recorded, string now, bool settled = true)
        => Compared(recorded, now, settled, changes =>
        {
            var names = new NameTable();
            return Enumerable.Range(0, changes.DeclarationCount)
                .ToDictionary(i => names.Format(changes.InternDeclaration(names, i)), i => changes.States[i]);
        });

    /// <summary>The lines of an export that are checked if there is a record of another.</summary>
    private string[] Selected(string recorded, string now) => Compared(recorded, now, settled: true, changes =>
    {
        byte[] export = Encoding.UTF8.GetBytes(now);
        using SafeFileHandle file = File.OpenHandle(Write(export));
        var selection = new Selection(changes);
        if (selection.IsEmpty) return [];
        selection.Copy(file, export.Length, export[..(int)AfterHeader(export).Bytes], Plain(export), 1);
        using var text = new StreamReader(selection.OpenText());
        return text.ReadToEnd().TrimEnd('\n').Split('\n');
    });

    private T Compared<T>(string recorded, string now, bool settled, Func<Changes, T> then)
    {
        byte[] old = Encoding.UTF8.GetBytes(recorded), export = Encoding.UTF8.GetBytes(now);
        var skeletons = new Skeletons();
        ExportTables tables = Read(old, AfterHeader(old), 0, skeletons, 1, Leaf, out Fingerprint[] digests);
        string path = Path.Combine(_dir, "record");
        byte[] header = old[..(int)AfterHeader(old).Bytes];
        CheckRecord.Write(path, CheckRecord.OfWhole("kernel", old.Length, header, digests, skeletons, tables, 1), 1);
        using CheckRecord record = CheckRecord.Open(path, "kernel");
        ExportTables after = Read(export, AfterHeader(export), 0, record.Skeletons, 1, Leaf, out _);
        var changes = new Changes(record, after, 1);
        Assert.Equal(settled, changes.EveryConstantDeclared);
        return then(changes);
    }

    // An axiom about every kind of term. None of it needs to be well typed here.
    private static readonly string[] Every =
    [
        "{\"meta\":{}}",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"C\"}}",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"u\"}}",
        "{\"in\":3,\"num\":{\"i\":7,\"pre\":1}}",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"D\"}}",
        "{\"il\":1,\"param\":2}",
        "{\"il\":2,\"succ\":1}",
        "{\"ie\":0,\"sort\":2}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":1,\"type\":0}}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":4,\"type\":0}}",
        "{\"il\":3,\"max\":[1,2]}",
        "{\"il\":4,\"imax\":[2,1]}",
        "{\"const\":{\"name\":1,\"us\":[3]},\"ie\":1}",
        "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"const\"}}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":5,\"type\":1}}",
        "{\"const\":{\"name\":4,\"us\":[4,1]},\"ie\":2}",
        "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"const2\"}}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":6,\"type\":2}}",
        "{\"bvar\":0,\"ie\":3}",
        "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"app\"}}",
        "{\"app\":{\"arg\":0,\"fn\":3},\"ie\":4}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":7,\"type\":4}}",
        "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"lam\"}}",
        "{\"bvar\":1,\"ie\":5}",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":4,\"type\":0}}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":8,\"type\":6}}",
        "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"forall\"}}",
        "{\"forallE\":{\"binderInfo\":\"implicit\",\"body\":5,\"name\":4,\"type\":0},\"ie\":7}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":9,\"type\":7}}",
        "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"let\"}}",
        "{\"ie\":8,\"letE\":{\"body\":5,\"name\":4,\"nondep\":false,\"type\":0,\"value\":3}}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":10,\"type\":8}}",
        "{\"in\":11,\"str\":{\"pre\":0,\"str\":\"proj\"}}",
        "{\"ie\":9,\"proj\":{\"idx\":2,\"struct\":3,\"typeName\":1}}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":11,\"type\":9}}",
        "{\"in\":12,\"str\":{\"pre\":0,\"str\":\"nat\"}}",
        "{\"ie\":10,\"natVal\":\"12345\"}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":12,\"type\":10}}",
        "{\"in\":13,\"str\":{\"pre\":0,\"str\":\"str\"}}",
        "{\"ie\":11,\"strVal\":\"12345\"}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":13,\"type\":11}}",
        "{\"in\":14,\"str\":{\"pre\":0,\"str\":\"def\"}}",
        "{\"def\":{\"all\":[14],\"hints\":{\"regular\":1},\"levelParams\":[2],\"name\":14,\"safety\":\"safe\",\"type\":0,\"value\":1}}",
        "{\"in\":15,\"str\":{\"pre\":0,\"str\":\"all\"}}",
        "{\"app\":{\"arg\":6,\"fn\":7},\"ie\":12}",
        "{\"app\":{\"arg\":8,\"fn\":9},\"ie\":13}",
        "{\"app\":{\"arg\":13,\"fn\":12},\"ie\":14}",
        "{\"app\":{\"arg\":2,\"fn\":14},\"ie\":15}",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":15,\"type\":15}}",
    ];

    [Fact]
    public void Every_reference_and_every_number_in_a_term_or_a_declaration_is_compared()
    {
        string original = ExportModel.Parse(string.Join('\n', Every)).Write();
        Assert.All(Compare(original, original).Values, s => Assert.Equal(Status.Unchanged, s));
        int compared = 0;
        ExportModel first = ExportModel.Parse(original);
        for (int d = 2; d < first.Declarations.Count; d++)
        {
            // Each part of the line of the declaration, and of the term it is about.
            foreach (bool inTerm in (bool[])[false, true])
            {
                int parts = (inTerm ? first.Declarations[d]["type"] : first.Declarations[d]).Parts.Count;
                for (int k = 0; k < 2 * parts + 1; k++)
                {
                    ExportModel model = ExportModel.Parse(original);
                    ExportModel.Node declaration = model.Declarations[d], node = inTerm ? declaration["type"] : declaration;
                    string name = model.NameOf(declaration);
                    bool counts = true;
                    if (k < parts)
                    {
                        if (node.Parts[k] is not { } part) continue;
                        string key = System.Text.RegularExpressions.Regex.Matches(string.Concat(node.Text.Take(k + 1)), "\"(\\w+)\":")[^1].Groups[1].Value;
                        if (!inTerm && key == "name") continue;
                        // The name of a binder is the last to be compared, as it is not.
                        counts = !(inTerm && key == "name" && node.Whole.Contains("\"body\"", StringComparison.Ordinal));
                        node.Parts[k] = part.Table switch
                        {
                            'n' => model.Name("other"),
                            'l' => Another(part),
                            _ => ExportModel.Variable(77),
                        };
                    }
                    else
                    {
                        // A number, or the text of a literal, that refers to nothing.
                        int digit = node.Text[k - parts].IndexOfAny([.. "123456789"]);
                        if (digit < 0) continue;
                        node.Text[k - parts] = node.Text[k - parts][..digit] + "9" + node.Text[k - parts][(digit + 1)..];
                    }
                    Status found = Compare(original, model.Write(), settled: !model.Write().Contains("\"other\"", StringComparison.Ordinal) || !counts || !IsConstant(node))[name];
                    Assert.True(counts == (found == Status.Changed), $"{name}, {(inTerm ? "term" : "line")}, {k} of {parts}: {found}");
                    compared++;
                }
            }
        }
        Assert.InRange(compared, 45, 200);

        static bool IsConstant(ExportModel.Node node) => node.Text[0].StartsWith("{\"const\"", StringComparison.Ordinal) || node.Whole.Contains("\"proj\"", StringComparison.Ordinal);
        static ExportModel.Node Another(ExportModel.Node level)
            => new('l', ["{\"il\":", ",\"succ\":", "}"], [null, new ExportModel.Node('l', ["{\"il\":", ",\"succ\":", "}"], [null, level])]);
    }

    [Theory]
    [InlineData("\"succ\":1", "\"param\":2")]
    [InlineData("\"max\":[1,2]", "\"imax\":[1,2]")]
    [InlineData("\"max\":[1,2]", "\"max\":[2,2]")]
    [InlineData("\"max\":[1,2]", "\"max\":[1,1]")]
    public void Levels_are_the_same_if_they_are_made_the_same_way(string from, string to)
    {
        string original = string.Join('\n', Every) + "\n";
        Dictionary<string, Status> found = Compare(original, original.Replace(from, to, StringComparison.Ordinal));
        Assert.Equal(Status.Changed, found["const"]);
        Assert.Equal(from.Contains("succ", StringComparison.Ordinal) ? Status.Changed : Status.Unchanged, found["C"]);
        Assert.Equal(from.Contains("succ", StringComparison.Ordinal) ? Status.Changed : Status.Unchanged, found["app"]);
    }

    [Theory]
    [InlineData("const2", "\"us\":[4,1]", "\"us\":[4]")]
    [InlineData("const", "\"us\":[3]", "\"us\":[3,1]")]
    [InlineData("nat", "\"natVal\":\"12345\"", "\"natVal\":\"1234\"")]
    [InlineData("nat", "\"natVal\":\"12345\"", "\"natVal\":\"12346\"")]
    [InlineData("nat", "\"natVal\":\"12345\"", "\"strVal\":\"12345\"")]
    [InlineData("str", "\"strVal\":\"12345\"", "\"strVal\":\"1234\"")]
    [InlineData("str", "\"strVal\":\"12345\"", "\"strVal\":\"12345\\u0000\"")]
    public void A_term_that_is_only_shorter_or_longer_is_another(string name, string from, string to)
    {
        string original = string.Join('\n', Every) + "\n";
        Assert.Equal(Status.Changed, Compare(original, original.Replace(from, to, StringComparison.Ordinal))[name]);
    }

    [Theory]
    [InlineData("C", "const,def,proj,all")]
    [InlineData("D", "const2,all")]
    [InlineData("lam", "")]
    public void What_names_a_changed_constant_anywhere_is_affected(string changed, string affected)
    {
        string original = string.Join('\n', Every);
        ExportModel model = ExportModel.Parse(original);
        model.Declaration(changed)["type"] = ExportModel.Variable(77);
        Dictionary<string, Status> found = Compare(original + "\n", model.Write());
        Assert.Equal(changed, Assert.Single(found, f => f.Value == Status.Changed).Key);
        Assert.Equal(affected.Split(',', StringSplitOptions.RemoveEmptyEntries).Order(), found.Where(f => f.Value == Status.Affected).Select(f => f.Key).Order());
    }

    [Theory]
    [InlineData("lam")]
    [InlineData("forall")]
    [InlineData("let")]
    [InlineData("app")]
    [InlineData("proj")]
    public void A_change_is_followed_through_every_kind_of_term(string kind)
    {
        // The constant C in each place of the term in turn.
        string original = string.Join('\n', Every);
        int places = ExportModel.Parse(original).Declaration(kind)["type"].Parts.Count(p => p is { Table: 'e' });
        for (int place = 0; place < places; place++)
        {
            ExportModel model = ExportModel.Parse(original);
            ExportModel.Node term = model.Declaration(kind)["type"];
            int at = Enumerable.Range(0, term.Parts.Count).Where(i => term.Parts[i] is { Table: 'e' }).ElementAt(place);
            term.Parts[at] = model.Declaration("const")["type"];
            // Not by the structure that a projection names.
            if (kind == "proj") term["typeName"] = model.Declaration("D")["name"];
            string recorded = model.Write();
            model.Declaration("C")["type"] = ExportModel.Variable(77);
            Assert.Equal(Status.Affected, Compare(recorded, model.Write())[kind]);
        }
    }

    [Fact]
    public void What_is_selected_has_every_new_line_and_every_constant_the_kernel_knows()
    {
        string[] original = [.. Every[..^1], "{\"in\":16,\"str\":{\"pre\":0,\"str\":\"Nat\"}}",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[2],\"name\":16,\"type\":0}}", Every[^1]];
        string[] added =
        [
            "{\"in\":17,\"str\":{\"pre\":0,\"str\":\"new\"}}", "{\"il\":5,\"succ\":4}", "{\"bvar\":55,\"ie\":16}",
        ];
        string Text(IEnumerable<string> lines) => string.Concat(lines.Select(l => l + "\n"));
        Assert.Empty(Selected(Text(original), Text(original)));
        foreach (string[] some in (string[][])[added, [added[0]], [added[1]], [added[2]]])
        {
            string[] selected = Selected(Text(original), Text([.. original[..^1], .. some, original[^1]]));
            Assert.Equal(original[0], selected[0]);
            Assert.Equal(some, selected.Intersect(some));
            Assert.Contains(original[^2], selected);
            // And what these rest on, and no more.
            Assert.Contains("{\"ie\":0,\"sort\":2}", selected);
            Assert.DoesNotContain(selected, l => l.Contains("\"strVal\"", StringComparison.Ordinal));
        }
    }

    [Fact]
    public void A_record_is_only_written_of_an_export_in_which_constants_are_declared_before_they_are_named()
    {
        ExportModel model = ExportModel.Parse(string.Join('\n', Every));
        string good = model.Write();
        ExportModel.Node axiom = model.Declaration("C");
        model.Declarations.Remove(axiom);
        model.Declarations.Add(axiom);
        Assert.Throws<NotCoveredException>(() => Compare(model.Write(), good));
        _ = Compare(good, model.Write(), settled: false);
        model.Declarations.Insert(0, axiom);
        Assert.Throws<NotCoveredException>(() => Compare(model.Write(), good));
    }

    // ---- the hook in the check -------------------------------------------------------------

    [Fact]
    public void What_is_vouched_for_has_a_new_name_and_no_free_variable()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var names = new NameTable();
        var kernel = new TypeChecker(env, arena);
        ExprId sort = arena.Sort(LevelArena.Zero);
        void Admit(string name, ConstantKind kind, ExprId type, ExprId? value)
            => kernel.AdmitVouched(kind, names.FromParts(name), [], type, value, ReducibilityKind.Regular, null);
        Admit("a", ConstantKind.Axiom, sort, null);
        Assert.Throws<TypeCheckException>(() => Admit("a", ConstantKind.Axiom, sort, null));
        Assert.Throws<ArgumentException>(() => Admit("b", ConstantKind.Axiom, sort, sort));
        Assert.Throws<ArgumentException>(() => Admit("b", ConstantKind.Theorem, sort, null));
        Assert.Throws<ArgumentOutOfRangeException>(() => Admit("b", ConstantKind.Constructor, sort, null));
        Assert.Throws<TypeCheckException>(() => Admit("b", ConstantKind.Axiom, arena.FVar(1), null));
        Assert.Null(env.Find(names.FromParts("b")));
        Admit("b", ConstantKind.Theorem, sort, sort);
    }

    [Fact]
    public void A_part_with_another_number_of_declarations_than_was_selected_is_not_checked()
    {
        string path = ExportText.FixturePath("gate-a.ndjson");
        var part = new PartialCheck(() => File.OpenRead(path), [true]);
        Assert.ThrowsAny<Exception>(() => CheckExport.RunCli(path, null, 1, null, host: new PartHost(part)));
        Assert.False(part.Reached);
    }

    private sealed class PartHost(PartialCheck part) : CheckHost
    {
        public override PartialCheck? Part => part;
    }
}
