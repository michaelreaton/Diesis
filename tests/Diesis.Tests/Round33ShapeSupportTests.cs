// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Round 33: an application takes its support from its parts while they are numbered. A missing or
/// foreign variable would give two different terms one representative, so every recorded support
/// and every class is set beside a slow reference that walks the whole term.
/// </summary>
public sealed class Round33ShapeSupportTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic;

    private static FieldInfo Field(string name)
        => typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name);

    private static object? Call(ValueChecker checker, string name, params object[] args)
        => (typeof(ValueChecker).GetMethod(name, Hidden) ?? throw new MissingMethodException(name)).Invoke(checker, args);

    // Terms of an export, each beside its structure for the reference.
    private sealed class Terms
    {
        internal sealed record Term(int Id, char Kind, int Index, Term[] Parts, int Loose);

        private readonly List<string> _lines = [ProfileFixtures.Header, """{"il":1,"succ":0}"""];
        private readonly Dictionary<string, Term> _terms = [];
        private int _names, _exprs;

        internal int Name(string text)
        {
            _lines.Add($$$"""{"in":{{{++_names}}},"str":{"pre":0,"str":"{{{text}}}"}}""");
            return _names;
        }

        private Term Make(string body, char kind, int index, int loose, params Term[] parts)
        {
            if (_terms.TryGetValue(body, out Term? known)) return known;
            var made = new Term(_exprs++, kind, index, parts, loose);
            _lines.Add(body.Replace("@", made.Id.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal));
            _terms.Add(body, made);
            return made;
        }

        internal Term Const(int name) => Make($$$"""{"const":{"name":{{{name}}},"us":[]},"ie":@}""", 'c', name, 0);
        internal Term Var(int i) => Make($$$"""{"bvar":{{{i}}},"ie":@}""", 'v', i, i + 1);
        internal Term App(Term f, Term a)
            => Make($$$"""{"app":{"arg":{{{a.Id}}},"fn":{{{f.Id}}}},"ie":@}""", 'a', 0, Math.Max(f.Loose, a.Loose), f, a);
        internal Term Proj(int name, int field, Term e)
            => Make($$$"""{"ie":@,"proj":{"idx":{{{field}}},"struct":{{{e.Id}}},"typeName":{{{name}}}}}""", 'p', field, e.Loose, e);
        internal Term Lam(int x, Term d, Term b)
            => Make($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{b.Id}}},"name":{{{x}}},"type":{{{d.Id}}}}}""", 'l', x, Math.Max(d.Loose, b.Loose - 1), d, b);
        internal Term Pi(int x, Term d, Term b)
            => Make($$$"""{"forallE":{"binderInfo":"default","body":{{{b.Id}}},"name":{{{x}}},"type":{{{d.Id}}}},"ie":@}""", 'f', x, Math.Max(d.Loose, b.Loose - 1), d, b);

        internal ExportFile Load()
        {
            var text = new StringBuilder();
            foreach (string line in _lines) text.Append(line).Append('\n');
            for (int i = 0; i < 1 << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(_exprs++).Append("}\n");
            return new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        }

        // The term with each loose variable written as its rank among all of
        // them. Two terms are copies exactly if these texts agree.
        internal static string Reference(Term t)
        {
            var loose = new SortedSet<int>();
            Collect(t, 0, loose);
            var rank = new Dictionary<int, int>();
            foreach (int v in loose) rank.Add(v, rank.Count);
            var text = new StringBuilder();
            Write(t, 0, rank, text);
            return text.ToString();
        }

        private static void Collect(Term t, int depth, SortedSet<int> into)
        {
            if (t.Loose <= depth) return;
            if (t.Kind == 'v') into.Add(t.Index - depth);
            for (int i = 0; i < t.Parts.Length; i++) Collect(t.Parts[i], depth + (t.Kind is 'l' or 'f' ? i : 0), into);
        }

        private static void Write(Term t, int depth, Dictionary<int, int> rank, StringBuilder text)
        {
            text.Append(t.Kind);
            if (t.Kind == 'v') text.Append(t.Index < depth ? 'b' : 'r').Append(t.Index < depth ? t.Index : rank[t.Index - depth]);
            // The name of a binder is no part of what it means.
            else if (t.Kind is not ('l' or 'f')) text.Append(t.Index);
            text.Append('(');
            for (int i = 0; i < t.Parts.Length; i++) Write(t.Parts[i], depth + (t.Kind is 'l' or 'f' ? i : 0), rank, text);
            text.Append(')');
        }
    }

    private static ValueChecker Checker(ExportFile file)
    {
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        ValueChecker checker = new(tc, new Env(), file.Exprs, new LevelArena());
        Call(checker, "SyncShapeLoaded");
        return checker;
    }

    private static uint Describe(ValueChecker checker, ExportFile file, int expr)
        => Place(((ExprId)Call(checker, "ShapeOfFirst", Nth(expr), file.Exprs[Nth(expr)])!).Value);

    private static ulong Support(Terms.Term t, int depth = 0)
    {
        if (t.Loose <= depth) return 0;
        if (t.Kind == 'v') return 1UL << (t.Index - depth);
        ulong all = 0;
        for (int i = 0; i < t.Parts.Length; i++) all |= Support(t.Parts[i], depth + (t.Kind is 'l' or 'f' ? i : 0));
        return all;
    }

    // The entry a description left for its term, or null if another took the place.
    private static (uint Rep, ulong Support)? Entry(ValueChecker checker, int expr)
    {
        var memo = (Array)Field("_shapeMemo").GetValue(checker)!;
        uint number = Nth(expr).Value;
        object slot = memo.GetValue((int)number & (memo.Length - 1))!;
        object Get(string name) => slot.GetType().GetField(name, Hidden)!.GetValue(slot)!;
        return (uint)Get("Expr") == number ? (Place((uint)Get("Rep")), (ulong)Get("Support")) : null;
    }

    // Every described term has its exact support, or zero past the masks, and
    // two of them share a representative only if they are copies.
    private static int Verify(ValueChecker checker, ExportFile file, IEnumerable<Terms.Term> terms)
    {
        var classes = new Dictionary<uint, string>();
        int copies = 0;
        foreach (Terms.Term t in terms)
        {
            uint rep = Describe(checker, file, t.Id);
            var entry = Entry(checker, t.Id);
            Assert.NotNull(entry);
            Assert.Equal(rep, entry.Value.Rep);
            Assert.Equal(t.Loose > 64 ? 0UL : Support(t), entry.Value.Support);
            string text = Terms.Reference(t);
            if (classes.TryGetValue(rep, out string? known)) Assert.Equal(known, text);
            else classes.Add(rep, text);
            if (rep != (uint)t.Id) copies++;
        }
        return copies;
    }

    // Spines around the longest row, with a constant, a variable or a
    // projection at the head, at distances on both sides of every mask.
    [Theory]
    [InlineData(0)]
    [InlineData(11)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(47)]
    public void Spines_have_the_union_of_their_parts(int shift)
    {
        var t = new Terms();
        int s = t.Name("S");
        Terms.Term g = t.Const(t.Name("g"));
        var made = new List<Terms.Term>();
        foreach (int length in new[] { 1, 2, 13, 14, 15, 16, 17, 31, 33 })
            for (int head = 0; head < 3; head++)
                for (int step = 0; step < 3; step++)
                    foreach (int at in new[] { 0, shift })
                    {
                        Terms.Term next = head switch { 0 => g, 1 => t.Var(at + 1), _ => t.Proj(s, 0, t.Var(at + 2)) };
                        for (int i = 0; i < length; i++)
                        {
                            Terms.Term arg = t.Var(at + i * step % 17);
                            next = t.App(next, i % 5 == 4 ? t.App(g, arg) : i % 7 == 6 ? g : arg);
                        }
                        if (next.Loose != 0) made.Add(next);
                    }
        ExportFile file = t.Load();
        int copies = Verify(Checker(file), file, made);
        if (shift != 0) Assert.True(copies > 20, $"{copies} copies");
    }

    // The number alone decides for a term that has one. A term of another kind and a bare variable
    // stand for themselves, whatever their word says, and a copy stands for a term like it.
    [Theory]
    [InlineData(false, false)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void Every_kind_of_term_stands_for_itself_or_for_a_copy(bool numbered, bool named)
    {
        if (numbered && !ProcessorParts.NamesOfTerms) return;
        var t = new Terms();
        int s = t.Name("S"), x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g"));
        var made = new List<Terms.Term> { g };
        foreach (int at in new[] { 0, 1, 4, 30, 31, 32, 70 })
        {
            Terms.Term v = t.Var(at), w = t.Var(at + 2);
            made.AddRange([v, w, t.App(g, v), t.App(t.App(g, v), w), t.App(t.App(g, w), v), t.App(g, g), t.Proj(s, 1, v), t.Proj(s, 1, w),
                t.Lam(x, v, w), t.Pi(x, v, w), t.Lam(x, g, t.Var(0)), t.Pi(x, g, t.App(g, w)), t.Lam(x, g, t.App(g, w))]);
        }
        ExportFile file = t.Load();
        if (numbered)
            WideWords.Give(file.Exprs, named);
        ValueChecker checker = Checker(file);
        var texts = new Dictionary<uint, string>();
        foreach (Terms.Term one in made) texts[(uint)one.Id] = Terms.Reference(one);
        int copies = 0;
        // Twice, so that the second look finds what the first one noted.
        for (int round = 0; round < 2; round++)
            foreach (Terms.Term one in made)
            {
                var id = Nth((uint)one.Id);
                uint shape = Place(((ExprId)Call(checker, "ShapeOf", id, file.Exprs[id])!).Value);
                if (one.Kind is 'v' or 'c') Assert.Equal((uint)one.Id, shape);
                else Assert.Equal(texts[(uint)one.Id], texts[shape]);
                if (shape != (uint)one.Id) copies++;
            }
        Assert.True(copies > 40, $"{copies} copies");
    }

    // The names made in advance cover a term that reads a variable past the 63rd as well, unless there was no
    // memory for them. Then it is described on demand. Either way a part of it gets one name
    // wherever its variables lie: the two terms are copies, and so are the parts, on both sides of that border.
    [Theory]
    [InlineData(28, 30, false, true)]
    [InlineData(28, 30, true, true)]
    [InlineData(29, 30, false, true)]
    [InlineData(29, 30, true, true)]
    [InlineData(31, 30, false, true)]
    [InlineData(31, 30, true, true)]
    [InlineData(60, 62, false, false)]
    [InlineData(60, 62, false, true)]
    [InlineData(60, 62, true, false)]
    [InlineData(60, 62, true, true)]
    [InlineData(61, 62, false, false)]
    [InlineData(61, 62, false, true)]
    [InlineData(61, 62, true, false)]
    [InlineData(61, 62, true, true)]
    [InlineData(63, 62, false, false)]
    [InlineData(63, 62, false, true)]
    [InlineData(63, 62, true, false)]
    [InlineData(63, 62, true, true)]
    public void A_part_has_one_name_on_both_sides_of_the_last_near_variable(int shift, int width, bool farFirst, bool named)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var t = new Terms();
        int s = t.Name("S"), x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g")), h = t.Const(t.Name("h"));
        var pairs = new List<(Terms.Term Near, Terms.Term Far)>();
        // Every kind of part, below an application and below a binder.
        // The near body reads the 64th variable and none behind it, since a binder over such a body has only its own name.
        Terms.Term[] Wide(int at)
        {
            Terms.Term v = t.Var(at), w = t.Var(at + 1), end = t.Var(at + width + (at == 0 ? 1 : 0));
            Terms.Term app = t.App(t.App(g, v), w), proj = t.Proj(s, 1, app), lam = t.Lam(x, app, t.App(h, t.Var(0))), pi = t.Pi(x, app, t.App(h, t.Var(at + 2)));
            return [t.App(t.App(h, app), end), t.App(t.App(h, proj), end), t.App(t.App(h, lam), end), t.App(t.App(h, pi), end),
                t.Lam(x, app, end), t.App(t.App(h, t.App(h, t.App(h, pi))), end)];
        }
        Terms.Term[] near = Wide(0), far = Wide(shift);
        for (int i = 0; i < near.Length; i++) { Assert.Equal(Terms.Reference(near[i]), Terms.Reference(far[i])); pairs.Add((near[i], far[i])); }
        ExportFile file = t.Load();
        WideWords.Give(file.Exprs, named);
        ValueChecker checker = Checker(file);
        uint Shape(Terms.Term one) { var id = Nth((uint)one.Id); return Place(((ExprId)Call(checker, "ShapeOf", id, file.Exprs[id])!).Value); }
        foreach ((Terms.Term a, Terms.Term b) in pairs)
        {
            uint one = farFirst ? Shape(b) : Shape(a), other = farFirst ? Shape(a) : Shape(b);
            Assert.Equal(one, other);
        }
    }

    // Terms near the front have a name from the reader. A copy further out has the same one from there, or
    // it has none. Then a wide term shows that the two are copies, and it goes by the name the others have.
    [Theory]
    [InlineData(31, false)]
    [InlineData(31, true)]
    [InlineData(40, false)]
    [InlineData(40, true)]
    [InlineData(61, false)]
    [InlineData(61, true)]
    [InlineData(62, false)]
    [InlineData(62, true)]
    public void A_far_copy_takes_the_name_its_near_copies_have(int far, bool named)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var t = new Terms();
        int x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g")), h = t.Const(t.Name("h"));
        Terms.Term App(int at) => t.App(t.App(g, t.Var(at)), t.Var(at + 1));
        Terms.Term Lam(int at) => t.Lam(x, App(at), t.App(h, t.Var(1 + at)));
        // The first copy gives the name. The second one stands in the wide term.
        Terms.Term firstApp = App(5), firstLam = Lam(5), nearApp = App(2), nearLam = Lam(2), farApp = App(far), farLam = Lam(far);
        Terms.Term wide = t.App(t.App(t.App(h, nearApp), nearLam), t.Var(63));
        ExportFile file = t.Load();
        WideWords.Give(file.Exprs, named);
        ValueChecker checker = Checker(file);
        uint Shape(Terms.Term one) { var id = Nth((uint)one.Id); return Place(((ExprId)Call(checker, "ShapeOf", id, file.Exprs[id])!).Value); }
        Assert.Equal((uint)firstApp.Id, Shape(nearApp));
        Assert.Equal((uint)firstLam.Id, Shape(nearLam));
        Shape(wide);
        Assert.Equal((uint)firstApp.Id, Shape(farApp));
        Assert.Equal((uint)firstLam.Id, Shape(farLam));
        object[] number = [Nth(farApp.Id).Value, 0u, 0UL];
        Assert.True((bool)Call(checker, "TryNumbered", number)!);
        Assert.Equal(((uint)firstApp.Id, 1UL << far | 1UL << (far + 1)), (Place((uint)number[1]), (ulong)number[2]));
        // Only a term that reads the 64th variable goes without a name from there.
        if (!named && far == 62) Assert.Equal(1UL << far | 1UL << (far + 1), Entry(checker, farApp.Id)!.Value.Support);
    }

    // Copies on both sides of the 64th variable have one name, and nothing else has it. Every kind of
    // term stands at every distance, with parts that lie on one side or on both.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Terms_past_the_masks_share_the_names_of_their_copies(bool farFirst)
    {
        var t = new Terms();
        int x = t.Name("x"), s = t.Name("S");
        Terms.Term g = t.Const(t.Name("g")), h = t.Const(t.Name("h"));
        int[] shifts = [0, 7, 31, 60, 61, 62, 63, 64, 65, 100, 126, 127, 128, 190, 255], spreads = [1, 2, 33, 63, 64, 65, 130];
        var made = new List<Terms.Term>();
        foreach (int at in shifts)
            foreach (int far in spreads)
            {
                Terms.Term v = t.Var(at), w = t.Var(at + far), v1 = t.Var(at + 1), w1 = t.Var(at + far + 1), end = t.Var(at + far + 3);
                Terms.Term two = t.App(t.App(g, v), w), turned = t.App(t.App(g, w), v), same = t.App(t.App(g, v), v);
                Terms.Term under = t.App(t.App(t.App(h, t.Var(0)), v1), w1), closedUnder = t.App(t.App(h, v1), w1);
                Terms.Term lam = t.Lam(x, two, under), plain = t.Lam(x, two, closedUnder), pi = t.Pi(x, v, under), bare = t.Lam(x, v, w1), bound = t.Lam(x, w, t.Var(0));
                Terms.Term proj = t.Proj(s, 1, two), other = t.Proj(s, 0, two), nested = t.Lam(x, v, t.Lam(x, w1, t.App(t.App(under, t.Var(1)), t.Var(at + far + 2))));
                made.AddRange([two, turned, same, under, closedUnder, lam, plain, pi, bare, bound, proj, other, nested, t.App(v, w), t.App(lam, end), t.App(t.App(h, proj), end),
                    t.App(t.App(h, nested), end), t.App(t.App(h, end), nested), t.App(t.App(t.App(h, lam), pi), two)]);
                Terms.Term spine = v;
                for (int i = 0; i < 18; i++) spine = t.App(spine, i % 3 == 0 ? w : i % 3 == 1 ? lam : g);
                made.Add(spine);
            }
        if (farFirst) made.Reverse();
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        Assert.True(Verify(checker, file, made) > 500);
        // A function whose body alone reaches past the masks keeps its own name.
        static bool Kept(Terms.Term one) => (one.Kind is 'l' or 'f' && one.Loose == 64 && one.Parts[1].Loose == 65) || Array.Exists(one.Parts, Kept);
        var names = new Dictionary<string, uint>();
        foreach (Terms.Term one in made)
        {
            if (Kept(one)) continue;
            uint name = Describe(checker, file, one.Id);
            if (names.TryGetValue(Terms.Reference(one), out uint known)) Assert.Equal(known, name);
            else names.Add(Terms.Reference(one), name);
        }
    }

    // As many variables as a relation can name, and one more, all of them or the last one past the masks.
    [Theory]
    [InlineData(31, 60)]
    [InlineData(31, 100)]
    [InlineData(32, 60)]
    [InlineData(32, 100)]
    [InlineData(30, 64)]
    public void Many_far_captures_are_told_apart(int count, int shift)
    {
        var t = new Terms();
        int x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g"));
        Terms.Term Row(int at, int changed)
        {
            Terms.Term next = g;
            for (int i = 0; i < count; i++) next = t.App(next, t.Var(at + (i == changed ? (i + 1) % count : i)));
            return next;
        }
        var made = new List<Terms.Term>();
        for (int changed = -1; changed < count; changed++)
            foreach (int at in new[] { 1, shift, shift + 5 })
            {
                made.Add(Row(at, changed));
                made.Add(t.Lam(x, Row(at, -1), Row(at + 1, changed)));
                made.Add(t.Lam(x, g, t.App(Row(at + 1, changed), t.Var(0))));
                // With one capture too many the last variable would look like the bound one.
                made.Add(t.Lam(x, Row(at, -1), t.Var(0)));
                made.Add(t.Lam(x, Row(at, -1), t.Var(at + count)));
            }
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        int copies = Verify(checker, file, made);
        Assert.Equal(count <= 31, Describe(checker, file, made[5].Id) == Describe(checker, file, made[0].Id));
        Assert.True(copies > count);
    }

    // A term as deep as a file may hold must not exhaust the stack.
    [Fact]
    public void A_deep_term_past_the_masks_ends()
    {
        var t = new Terms();
        Terms.Term g = t.Const(t.Name("g")), next = t.App(g, t.Var(90));
        for (int i = 0; i < 200_000; i++) next = i % 2 == 0 ? t.App(g, next) : t.App(next, g);
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        try { Assert.Equal((uint)next.Id, Describe(checker, file, next.Id)); }
        catch (TargetInvocationException e) { Assert.IsType<BudgetExceededException>(e.InnerException); }
    }

    // Values at listed places have the key of the same values anywhere else.
    [Theory]
    [InlineData(0, 200)]
    [InlineData(5, 190)]
    [InlineData(63, 70)]
    [InlineData(64, 70)]
    [InlineData(65, 70)]
    [InlineData(150, 0)]
    public void Far_values_are_those_of_single_lookups(int pushes, int framed)
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        var values = new uint[pushes + framed];
        for (int i = 0; i < values.Length; i++) values[i] = store.MkNatSmall((ulong)(1000 + i));
        uint env = framed == 0 ? ValueStore.EmptyEnv : store.EnvFrame(values.AsSpan(pushes));
        for (int i = pushes; i-- > 0;) env = store.EnvPush(env, values[i]);
        var random = new Random(pushes);
        for (int round = 0; round < 3000; round++)
        {
            var places = new SortedSet<uint>();
            int count = 1 + random.Next(31);
            while (places.Count < count) places.Add((uint)random.Next(values.Length));
            uint[] at = [.. places], picked = Array.ConvertAll(at, p => values[p]);
            var support = new ulong[(values.Length >> 6) + 1];
            foreach (uint p in at) support[p >> 6] |= 1UL << (int)(p & 63);
            int id = store.FindOrAddCapturedFar(77, env, support, create: true);
            Assert.True(id > 0);
            ulong dense = ValueStore.LowBitsPortable(ulong.MaxValue, count);
            Assert.Equal(id, store.FindOrAddCaptured(77, store.EnvFrame(picked), dense, create: false));
            Assert.NotEqual(id, store.FindOrAddCapturedFar(78, env, support, create: true));
            picked[random.Next(count)] = values[0] == picked[0] ? values[1] : values[0];
            if (!picked.AsSpan().SequenceEqual(Array.ConvertAll(at, p => values[p])))
                Assert.NotEqual(id, store.FindOrAddCaptured(77, store.EnvFrame(picked), dense, create: true));
        }
        var missing = new ulong[(values.Length >> 6) + 1];
        missing[0] = 1;
        missing[values.Length >> 6] |= 1UL << (values.Length & 63);
        Assert.Equal(-1, store.FindOrAddCapturedFar(77, env, missing, create: true));
    }

    // One more variable than a relation can name, and an index past the masks.
    [Theory]
    [InlineData(31, 0)]
    [InlineData(32, 0)]
    [InlineData(31, 33)]
    [InlineData(32, 32)]
    [InlineData(31, 34)]
    [InlineData(64, 0)]
    [InlineData(65, 0)]
    public void Many_captures_keep_their_exact_support(int count, int shift)
    {
        var t = new Terms();
        Terms.Term g = t.Const(t.Name("g")), next = g, nested = g;
        for (int i = 0; i < count; i++)
        {
            next = t.App(next, t.Var(i + shift));
            nested = t.App(g, t.App(nested, t.Var(i + shift)));
        }
        Terms.Term both = t.App(next, nested);
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        Verify(checker, file, [next, nested, both]);
        if (count > 31) Assert.Equal((uint)next.Id, Describe(checker, file, next.Id));
    }

    // The bound variable is no capture, and every other variable of a body
    // moves down by one. Domain and body share captures or do not.
    [Fact]
    public void Binders_and_projections_have_the_union_of_their_parts()
    {
        var t = new Terms();
        int x = t.Name("x"), y = t.Name("y"), s = t.Name("S");
        Terms.Term g = t.Const(t.Name("g"));
        int[] places = [0, 1, 2, 11, 12, 30, 31, 32, 33, 62, 63, 64, 65];
        var made = new List<Terms.Term>();
        Terms.Term Two(int a, int b) => t.App(t.App(g, t.Var(a)), t.Var(b));
        foreach (int d in places)
            foreach (int b in places)
            {
                Terms.Term[] domains = [g, t.Var(d), Two(d, 3)], bodies = [g, t.Var(b), Two(b, 0), Two(b, 4), t.Lam(x, t.Var(b), Two(b, 1))];
                foreach (Terms.Term domain in domains)
                    foreach (Terms.Term body in bodies)
                    {
                        made.Add(t.Lam(x, domain, body));
                        made.Add(t.Pi(b % 2 == 0 ? x : y, domain, body));
                        made.Add(t.Proj(s, d % 2, body));
                        made.Add(t.App(made[^3], made[^2]));
                    }
            }
        made.RemoveAll(m => m.Loose == 0);
        ExportFile file = t.Load();
        Assert.True(Verify(Checker(file), file, made) > 100);
    }

    // The variables of domain and body together pass what a relation can
    // name, although neither part does alone.
    [Theory]
    [InlineData(15, 16)]
    [InlineData(16, 16)]
    [InlineData(31, 1)]
    [InlineData(30, 1)]
    [InlineData(1, 31)]
    [InlineData(31, 32)]
    public void A_binder_counts_the_captures_of_both_parts(int left, int right)
    {
        var t = new Terms();
        int x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g"));
        Terms.Term Many(int from, int count)
        {
            Terms.Term all = g;
            for (int i = 0; i < count; i++) all = t.App(all, t.Var(from + i));
            return all;
        }
        var made = new List<Terms.Term>();
        for (int bound = 0; bound < 2; bound++)
            for (int shift = 0; shift < 2 && left + right + shift <= 63; shift++)
                made.Add(t.Lam(x, Many(shift, left), Many(shift + left + 1 - bound, right + bound)));
        for (int shift = 0; shift < 2 && left + right + shift <= 63; shift++)
            made.Add(t.Pi(x, Many(shift, left), t.App(Many(shift + left + 1, right), t.Var(0))));
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        Verify(checker, file, made);
        if (left + right > 31) foreach (Terms.Term m in made) Assert.Equal((uint)m.Id, Describe(checker, file, m.Id));
    }

    // Two spines that differ in one variable only, at each place in turn.
    [Fact]
    public void Another_variable_at_any_place_is_another_class()
    {
        var t = new Terms();
        Terms.Term g = t.Const(t.Name("g"));
        var made = new List<Terms.Term>();
        for (int moved = -1; moved < 18; moved++)
            foreach (int shift in new[] { 0, 9, 40 })
            {
                Terms.Term next = t.Var(shift + (moved == 17 ? 1 : 0));
                for (int i = 0; i < 17; i++) next = t.App(next, i % 3 == 0 ? t.App(g, t.Var(shift + (i == moved ? 2 : 3))) : t.Var(shift + (i == moved ? 2 : i % 4)));
                made.Add(next);
            }
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        Assert.True(Verify(checker, file, made) >= 2 * 18);
        for (int i = 0; i < made.Count; i += 3)
        {
            uint rep = Describe(checker, file, made[i].Id);
            Assert.Equal(rep, Describe(checker, file, made[i + 1].Id));
            Assert.Equal(rep, Describe(checker, file, made[i + 2].Id));
        }
    }

    // A part past the visit limit or the last level keeps its own id. The
    // support of the whole term must still hold all of its variables.
    [Theory]
    [InlineData(70, 1)]
    [InlineData(120, 1)]
    [InlineData(40, 60)]
    public void A_part_that_is_not_visited_still_counts(int depth, int width)
    {
        var t = new Terms();
        Terms.Term g = t.Const(t.Name("g"));
        var tops = new List<Terms.Term>();
        foreach (int shift in new[] { 0, 12, 33 })
        {
            Terms.Term deep = t.Var(shift);
            for (int d = 0; d < depth; d++)
            {
                Terms.Term level = t.App(g, deep);
                for (int w = 0; w < width; w++) level = t.App(g, t.App(level, t.App(g, t.App(t.Var(shift + w % 29), t.Var(shift + d % 30)))));
                deep = t.App(level, t.Var(shift + d % 31));
            }
            tops.Add(deep);
        }
        ExportFile file = t.Load();
        Verify(Checker(file), file, tops);
    }

    [Fact]
    public void A_closed_application_represents_itself()
    {
        var t = new Terms();
        Terms.Term g = t.Const(t.Name("g")), h = t.Const(t.Name("h"));
        Terms.Term a = t.App(g, h), b = t.App(t.App(g, h), a);
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        foreach (Terms.Term c in new[] { a, b })
        {
            Assert.Equal((uint)c.Id, Describe(checker, file, c.Id));
            Assert.Equal(((uint)c.Id, 0UL), Entry(checker, c.Id)!.Value);
        }
    }

    // The pool runs out inside a description, either below its limit, where
    // it grows, or at the limit, where all classes start over. The row that
    // had no room must land where the next search for it begins, although
    // every second slot of the table is held by another row.
    [Theory]
    [InlineData(1 << 12, 0)]
    [InlineData(1 << 12, 23)]
    [InlineData(1 << 20, 0)]
    [InlineData(1 << 20, 19)]
    [InlineData(1 << 20, 20)]
    [InlineData(1 << 20, 47)]
    public void A_row_without_room_is_found_again(int length, int room)
    {
        var t = new Terms();
        Terms.Term g = t.Const(t.Name("g"));
        var made = new List<Terms.Term>();
        foreach (int shift in new[] { 0, 7 })
            for (int k = 0; k < 6; k++)
            {
                Terms.Term next = g;
                for (int i = 0; i <= k + 2; i++) next = t.App(next, t.App(t.App(g, t.Var(shift + i)), t.Var(shift + k)));
                made.Add(next);
            }
        Terms.Term first = t.App(g, t.Var(3));
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        Describe(checker, file, first.Id);
        uint epoch = (uint)Field("_shapeEpoch").GetValue(checker)!;
        var table = (Array)Field("_shapeTable").GetValue(checker)!;
        for (int i = 0; i < table.Length; i += 2)
        {
            object slot = table.GetValue(i)!;
            slot.GetType().GetField("Hash", Hidden)!.SetValue(slot, (uint)i ^ 0x80000000u);
            slot.GetType().GetField("Epoch", Hidden)!.SetValue(slot, epoch);
            table.SetValue(slot, i);
        }
        Field("_shapeWords").SetValue(checker, new ulong[length]);
        Field("_shapeWordCount").SetValue(checker, length - room);
        Verify(checker, file, made);
        Assert.Equal(length == 1 << 20, epoch != (uint)Field("_shapeEpoch").GetValue(checker)!);
        // No entry gives way to another while the table lasts.
        if (length != 1 << 20)
            for (int i = 0; i < table.Length; i += 2)
            {
                object slot = table.GetValue(i)!;
                Assert.Equal((uint)i ^ 0x80000000u, (uint)slot.GetType().GetField("Hash", Hidden)!.GetValue(slot)!);
            }
        // A restart may part a term from a copy that came before it. Once all
        // terms are described in one epoch, every copy is found.
        Array.Clear((Array)Field("_shapeMemo").GetValue(checker)!);
        Assert.Equal(made.Count / 2, Verify(checker, file, made));
        var reps = new List<uint>();
        foreach (Terms.Term m in made) reps.Add(Describe(checker, file, m.Id));
        int words = (int)Field("_shapeWordCount").GetValue(checker)!;
        Array.Clear((Array)Field("_shapeMemo").GetValue(checker)!);
        for (int i = made.Count; i-- > made.Count / 2;) Assert.Equal(reps[i], Describe(checker, file, made[i].Id));
        Assert.Equal(words, (int)Field("_shapeWordCount").GetValue(checker)!);
    }

    [Fact]
    public void Low_bits_match_a_direct_count()
    {
        ulong[] sets = [0, 1, 1UL << 63, ulong.MaxValue, 0xA5A5_0FF0_1234_8001];
        foreach (ulong set in sets)
            for (int count = 0; count <= 64; count++)
            {
                ulong expected = 0;
                for (int i = 0; i < count; i++) expected |= set & (1UL << i);
                Assert.Equal(expected, ValueStore.LowBits(set, count));
                Assert.Equal(expected, ValueStore.LowBitsPortable(set, count));
            }
    }

    // Captures on both sides of the last push and of the last place of a
    // support, read as one key and compared with single lookups.
    [Theory]
    [InlineData(0, 70)]
    [InlineData(1, 63)]
    [InlineData(31, 33)]
    [InlineData(62, 5)]
    [InlineData(63, 1)]
    [InlineData(63, 0)]
    [InlineData(64, 0)]
    [InlineData(64, 6)]
    [InlineData(65, 3)]
    [InlineData(90, 0)]
    public void Captured_values_are_those_of_single_lookups(int pushes, int framed)
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        uint Value(int i) => store.MkNatSmall((ulong)(1000 + i));
        var values = new uint[pushes + framed];
        for (int i = 0; i < values.Length; i++) values[i] = Value(i);
        uint env = framed == 0 ? ValueStore.EmptyEnv : store.EnvFrame(values.AsSpan(pushes));
        for (int i = pushes; i-- > 0;) env = store.EnvPush(env, values[i]);

        int seen = Math.Min(values.Length, 64);
        ulong all = ValueStore.LowBitsPortable(ulong.MaxValue, seen);
        var supports = new List<ulong> { all, 1, 1UL << (seen - 1), 1 | (1UL << (seen - 1)) };
        for (int i = 0; i + 1 < seen; i++) supports.Add(3UL << i);
        var random = new Random(pushes * 100 + framed);
        for (int i = 0; i < 40; i++) supports.Add(((ulong)random.NextInt64() ^ ((ulong)random.NextInt64() << 1)) & all);
        foreach (ulong support in supports)
        {
            if (support == 0) continue;
            var picked = new List<uint>();
            for (int i = 0; i < seen; i++) if ((support >> i & 1) != 0) picked.Add(store.EnvLookup(env, (uint)i));
            for (int i = 0, k = 0; i < seen; i++) if ((support >> i & 1) != 0) Assert.Equal(values[i], picked[k++]);
            int id = store.FindOrAddCaptured(77, env, support, create: true);
            Assert.True(id > 0);
            ulong dense = ValueStore.LowBitsPortable(ulong.MaxValue, picked.Count);
            Assert.Equal(id, store.FindOrAddCaptured(77, store.EnvFrame(picked.ToArray()), dense, create: false));
            int at = random.Next(picked.Count);
            picked[at] = Value(5000);
            Assert.NotEqual(id, store.FindOrAddCaptured(77, store.EnvFrame(picked.ToArray()), dense, create: true));
        }
        if (values.Length < 64)
            Assert.Equal(-1, store.FindOrAddCaptured(77, env, all | (1UL << values.Length), create: true));
    }

    // The walk over a whole term may take the answer from the memo. It must
    // be the same without an entry, with one, with the entry of another term
    // in the place, and for another file that gives the same id to another term.
    [Fact]
    public void The_walk_agrees_with_the_memo_and_takes_no_foreign_entry()
    {
        (Terms, List<Terms.Term>) Make(int shift)
        {
            var t = new Terms();
            int x = t.Name("x");
            Terms.Term g = t.Const(t.Name("g"));
            var made = new List<Terms.Term>();
            foreach (int far in new[] { 13, 31, 40, 58 })
            {
                Terms.Term a = t.App(t.App(t.App(g, t.Var(shift)), t.Var(far - shift)), t.Var(5));
                Terms.Term b = t.Lam(x, a, t.App(a, t.Var(far + shift)));
                made.AddRange([a, b, t.App(b, t.App(g, t.Var(far + 2 * shift)))]);
            }
            return (t, made);
        }
        void Walk(ValueChecker checker, List<Terms.Term> made)
        {
            foreach (Terms.Term m in made) Assert.Equal(Support(m), (ulong)Call(checker, "GetWide1Support", Nth((uint)m.Id))!);
        }
        void Forget(ValueChecker checker) => Array.Clear((Array)Field("_wide1Slots").GetValue(checker)!);

        (Terms t, List<Terms.Term> one) = Make(0);
        (Terms u, List<Terms.Term> two) = Make(2);
        ExportFile file = t.Load(), next = u.Load();
        ValueChecker checker = Checker(file);
        Walk(checker, one);
        Forget(checker);
        Verify(checker, file, one);
        Walk(checker, one);

        var memo = (Array)Field("_shapeMemo").GetValue(checker)!;
        for (int i = 0; i < memo.Length; i++)
        {
            object slot = memo.GetValue(i)!;
            uint expr = (uint)slot.GetType().GetField("Expr", Hidden)!.GetValue(slot)!;
            if (expr == 0) continue;
            slot.GetType().GetField("Expr", Hidden)!.SetValue(slot, expr + (uint)memo.Length * TermNodes.Step);
            slot.GetType().GetField("Support", Hidden)!.SetValue(slot, 0x5555UL);
            memo.SetValue(slot, i);
        }
        Forget(checker);
        Walk(checker, one);

        Array.Clear(memo);
        Verify(checker, file, one);
        Forget(checker);
        checker.RebindForNextRound(new TypeChecker(new Env(), next.Exprs) { UseValueChecker = true }, next.Exprs, new LevelArena());
        Walk(checker, two);
        Forget(checker);
        Call(checker, "SyncShapeLoaded");
        Verify(checker, next, two);
        Walk(checker, two);
    }

    // A relation names at most 31 variables, or a bit would fall off its
    // word. These terms read the same variables and differ only in the one
    // that stands last, up to and past that bound, alone and in a body.
    [Theory]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(34)]
    [InlineData(40)]
    [InlineData(60)]
    public void A_variable_past_the_relation_is_not_lost(int count)
    {
        var t = new Terms();
        int x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g")), all = g, inner = g;
        for (int i = 0; i < count; i++)
        {
            all = t.App(g, t.App(all, t.Var(i)));
            inner = t.App(g, t.App(inner, t.Var(i + 1)));
        }
        var made = new List<Terms.Term>();
        for (int i = 0; i < count; i++)
        {
            made.Add(t.App(all, t.Var(i)));
            made.Add(t.App(t.App(g, all), t.App(g, t.Var(i))));
            made.Add(t.Lam(x, g, t.App(inner, t.Var(i + 1))));
            made.Add(t.Pi(x, t.Var(i), inner));
        }
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        Assert.Equal(0, Verify(checker, file, made));
    }

    // An environment that was built while the views showed others can be
    // deeper than the buffer. A view of it must neither reach into the other
    // half nor past the end. Both halves are in use, and each takes its turn.
    [Theory]
    [InlineData(62)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(65)]
    [InlineData(66)]
    [InlineData(72)]
    [InlineData(127)]
    [InlineData(129)]
    [InlineData(200)]
    public void A_view_deeper_than_the_buffer_leaves_the_other_one_alone(int depth)
    {
        for (int order = 0; order < 2; order++)
        {
            var store = new ValueStore();
            store.MkSort(LevelArena.Zero);
            uint Value(int chain, int i) => store.MkNatSmall((ulong)(1000 * (chain + 1) + i));
            int[] depths = [60, 61, depth];
            var envs = new uint[3];
            for (int c = 0; c < 3; c++) envs[c] = store.EnvFrame([Value(c, 900), Value(c, 901), Value(c, 902)]);
            // Growing the chains in turn keeps every view behind them.
            var show = store.EnvPush(store.EnvFrame([Value(3, 1), Value(3, 2)]), Value(3, 3));
            store.SyncFlatEnv(show);
            for (int i = 0; i < 200; i++)
                for (int c = 0; c < 3; c++)
                    if (i < depths[c]) envs[c] = store.EnvPush(envs[c], Value(c, i));
            Assert.Equal(64, (int)typeof(ValueStore).GetField("_flatStride", Hidden)!.GetValue(store)!);

            uint Expected(int c, int index) => index < depths[c] ? Value(c, depths[c] - 1 - index) : Value(c, 900 + index - depths[c]);
            void Read(int c)
            {
                foreach (int index in new[] { 0, 1, depths[c] / 2, depths[c] - 1, depths[c], depths[c] + 2 })
                    Assert.Equal(Expected(c, index), store.EnvLookup(envs[c], (uint)index));
            }
            void View(int c)
            {
                store.SyncFlatEnv(envs[c]);
                Assert.Equal(envs[c], store.FlatEnvId);
                Assert.Equal(depths[c], store.FlatPushLen);
                Assert.True(store.FlatTop < store.FlatPool.Length);
                for (int i = 0; i < depths[c]; i++) Assert.Equal(Expected(c, i), store.FlatPool[store.FlatTop - i]);
                Read(c);
            }
            if (order == 1) View(0);
            View(1);
            View(2);
            Read(1);
            View(1);
            View(2);
            View(0);
            Read(2);
            View(2);
        }
    }
}
