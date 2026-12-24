// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Text;
using Xunit;
using Xunit.Abstractions;

namespace Diesis.Tests;

/// <summary>
/// The production checker against the reference checker on generated terms: weak head normal
/// forms, inferred types, definitional equality and the admission of declarations.
/// </summary>
/// <remarks>
/// <para>
/// An optimisation of the production checker can make it give a wrong answer, and the worst
/// wrong answer is to accept. A library does not show it: a library exercises the fast paths by
/// definition. So the same questions are put to <see cref="Ref.RefChecker"/>, which has no fast
/// paths, on terms a generator makes (<see cref="DiffGen"/>): well typed by construction over a
/// small environment (<see cref="DiffWorld"/>), and single mutations of those. Where the
/// generator knows the answer itself (a term and an expansion of it are equal; two numerals in
/// disguise are equal exactly when their values are; a term has the type it was made at) both
/// checkers are held to that as well, which is a third opinion the two do not share.
/// </para>
/// <para>
/// Everything is determined by a seed. Each case draws from its own generator, seeded from the
/// run's seed, the family of the case and its index, so a case can be run again by itself. The
/// cases of a family share a checker in batches of <see cref="BatchSize"/>, so that what the
/// production checker remembers from one question is there for the next; each batch starts from
/// a fresh checker and a handful of generated declarations the cases may name.
/// </para>
/// <para>
/// To run more cases, or others, set these in the environment (all optional):
/// <c>DIESIS_DIFFERENTIAL_SCALE</c> multiplies every family's number of cases,
/// <c>DIESIS_DIFFERENTIAL_SEED</c> replaces the seed (decimal, or hexadecimal after <c>0x</c>),
/// and <c>DIESIS_DIFFERENTIAL_FROM</c> with <c>DIESIS_DIFFERENTIAL_COUNT</c> runs a range of case
/// indices, which is how a failure names its own reproduction. For example
/// <c>DIESIS_DIFFERENTIAL_SCALE=100 dotnet test -c Release --no-build --filter
/// FullyQualifiedName~RandomizedDifferentialTests</c>.
/// </para>
/// <para>
/// Neither checker is given a ceiling on its steps, as neither has one by default, so a checker
/// that never finishes a case hangs the test instead of failing it. To find such a case, set
/// <c>DIESIS_DIFFERENTIAL_STEPS</c>: every case then has that many steps of each checker, and a
/// case that needs more is reported as a failure, with its seed and index like any other. No
/// case of the default run needs 200,000 steps of the checkers as they were when this was
/// written, so <c>DIESIS_DIFFERENTIAL_STEPS=2000000</c> stops a loop and nothing else.
/// </para>
/// </remarks>
public abstract class RandomizedDifferentialTestsBase(ITestOutputHelper output, ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const ulong DefaultSeed = 0x2026_1213_0D1E_5150UL;
    private const int BatchSize = 64;
    private const int PreludeDeclarations = 6;

    private const ulong WellTypedFamily = 1;
    private const ulong MutantFamily = 2;
    private const ulong DefEqFamily = 3;
    private const ulong DeclarationFamily = 4;
    private const ulong PreludeFamily = 5;
    private const ulong LetHeadFamily = 6;

    private static readonly string[] FreeLevels = ["u", "v"];

    // ---- settings --------------------------------------------------------

    private readonly record struct Settings(ulong Seed, int First, int Count, bool Whole);

    private static ulong? ReadNumber(string variable)
    {
        string? text = Environment.GetEnvironmentVariable(variable);
        if (string.IsNullOrWhiteSpace(text)) return null;
        text = text.Trim();
        return text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? ulong.Parse(text.AsSpan(2), NumberStyles.HexNumber, CultureInfo.InvariantCulture)
            : ulong.Parse(text, NumberStyles.None, CultureInfo.InvariantCulture);
    }

    /// <summary>The steps each checker may take on a case, when a ceiling was asked for.</summary>
    private static long? StepCeiling
        => ReadNumber("DIESIS_DIFFERENTIAL_STEPS") is { } steps ? checked((long)steps) : null;

    private static DiffWorld NewWorld(int runTerms, bool useValueChecker)
    {
        var world = new DiffWorld(runTerms, useValueChecker);
        StartCounting(world);
        return world;
    }

    private DiffWorld NewWorld(int runTerms = 0) => NewWorld(runTerms, UseValueChecker);

    /// <summary>Starts both checkers' step counts afresh, when a ceiling was asked for.</summary>
    private static void StartCounting(DiffWorld world)
    {
        if (StepCeiling is not { } steps) return;
        world.Tc.FuelPerDeclaration = steps;
        world.Tc.ResetFuel();
        world.Ref.ResetFuel(steps);
    }

    /// <summary>
    /// A checker that stopped without an answer. Out of stack, nothing was answered, which is
    /// counted; with a ceiling on steps asked for, the case is the one being looked for.
    /// </summary>
    private static string? NotAnswered(Run run, BudgetExceededException e)
    {
        if (StepCeiling is { } steps)
            return $"not answered within {steps} steps (DIESIS_DIFFERENTIAL_STEPS), or out of stack: {e.Message}";

        run.Count("not answered: a checker ran out of stack");
        run.Note("ran out of stack", e.Message);
        return null;
    }

    private static DiffGen Generator(DiffRng rng, IEnumerable<PoolDecl>? pool)
        => new(rng, FreeLevels, pool);

    private static Settings Read(int cases)
    {
        ulong seed = ReadNumber("DIESIS_DIFFERENTIAL_SEED") ?? DefaultSeed;
        ulong scale = ReadNumber("DIESIS_DIFFERENTIAL_SCALE") ?? 1;
        ulong? from = ReadNumber("DIESIS_DIFFERENTIAL_FROM");
        ulong? count = ReadNumber("DIESIS_DIFFERENTIAL_COUNT");
        return new Settings(
            seed,
            checked((int)(from ?? 0)),
            checked((int)(count ?? (ulong)cases * scale)),
            Whole: from is null && count is null);
    }

    // ---- the record of a run ---------------------------------------------

    private sealed class Run(string test, Settings settings)
    {
        private const int FailuresShownInFull = 6;

        private readonly SortedDictionary<string, long> _tally = new(StringComparer.Ordinal);
        private readonly List<string> _failures = [];
        private readonly List<string> _notes = [];

        public Settings Settings { get; } = settings;
        public int Failed { get; private set; }

        /// <summary>
        /// Whether the next failure is printed in full. Working out its details (the smallest
        /// failing subterm) costs many fresh checkers, so it is done only for those.
        /// </summary>
        public bool ShowsNextFailure => _failures.Count < FailuresShownInFull;

        /// <summary>The case being run, for notes.</summary>
        public int Current { get; set; }

        public void Count(string what, long by = 1) => _tally[what] = _tally.GetValueOrDefault(what) + by;

        public long Of(string what) => _tally.GetValueOrDefault(what);

        /// <summary>Keeps a few examples of something worth reading in the report.</summary>
        public void Note(string what, string text)
        {
            int same = 0;
            foreach (string note in _notes)
                if (note.StartsWith(what, StringComparison.Ordinal)) same++;
            if (same < 3) _notes.Add($"{what}: case {Current}: {text}");
        }

        public void Fail(int index, string what, params (string Label, string Text)[] details)
        {
            Failed++;
            Count("FAILED");
            Count("FAILED, " + (what.Length > 72 ? what[..72] : what));
            if (!ShowsNextFailure) return;

            var text = new StringBuilder();
            text.Append(CultureInfo.InvariantCulture, $"case {index} (seed 0x{Settings.Seed:X}): {what}\n");
            foreach ((string label, string detail) in details)
                text.Append(CultureInfo.InvariantCulture, $"    {label}: {detail}\n");
            int batchStart = index / BatchSize * BatchSize;
            text.Append(CultureInfo.InvariantCulture,
                $"    again, alone: DIESIS_DIFFERENTIAL_SEED=0x{Settings.Seed:X} DIESIS_DIFFERENTIAL_FROM={index} DIESIS_DIFFERENTIAL_COUNT=1 dotnet test -c Release --no-build --filter FullyQualifiedName~{nameof(RandomizedDifferentialTests)}.{test}\n");
            text.Append(CultureInfo.InvariantCulture,
                $"    again, after the cases that shared its checker: DIESIS_DIFFERENTIAL_FROM={batchStart} DIESIS_DIFFERENTIAL_COUNT={index - batchStart + 1}\n");
            _failures.Add(text.ToString());
        }

        public string Report()
        {
            var text = new StringBuilder();
            text.Append(CultureInfo.InvariantCulture,
                $"{test}: seed 0x{Settings.Seed:X}, cases {Settings.First}..{Settings.First + Settings.Count - 1}\n");
            foreach ((string what, long count) in _tally)
                text.Append(CultureInfo.InvariantCulture, $"  {count,8}  {what}\n");
            foreach (string note in _notes) text.Append("  note  ").Append(note).Append('\n');
            if (Failed > 0)
            {
                text.Append(CultureInfo.InvariantCulture, $"{Failed} failure(s); the first {_failures.Count}:\n");
                foreach (string failure in _failures) text.Append(failure);
            }

            return text.ToString();
        }
    }

    private void Finish(Run run)
    {
        string report = run.Report();
        output.WriteLine(report);
        if (run.Failed > 0) Assert.Fail(report);
    }

    /// <summary>
    /// Holds a claim about the run as a whole, when the whole default range was run: that the
    /// cases reached what the test is for, and did not pass by being empty.
    /// </summary>
    private static void Reached(Run run, bool condition, string claim)
    {
        if (run.Settings.Whole && !condition)
            Assert.Fail($"The run did not exercise what it is for: {claim}.\n{run.Report()}");
    }

    // ---- checkers shared by a batch of cases ------------------------------

    private sealed class Worlds(ulong seed, Run run, bool useValueChecker)
    {
        private DiffWorld? _world;
        private PoolDecl[] _pool = [];
        private int _batch = -1;

        public IReadOnlyList<PoolDecl> Pool => _pool;

        public DiffWorld For(int index)
        {
            int batch = index / BatchSize;
            if (_world is null || batch != _batch)
            {
                _world = Build(batch, out _pool, index);
                _batch = batch;
            }

            return _world;
        }

        /// <summary>The next case starts from a fresh checker.</summary>
        public void Drop() => _world = null;

        /// <summary>
        /// A fresh checker with the batch's generated declarations admitted. Each must be admitted
        /// by the production checker and pass the reference: they are not mutated.
        /// </summary>
        public DiffWorld Build(int batch, out PoolDecl[] pool, int index)
        {
            var world = NewWorld(0, useValueChecker);
            var gen = new DiffGen(new DiffRng(DiffRng.Mix(seed, PreludeFamily, (ulong)batch)), []);
            for (int i = 0; i < PreludeDeclarations; i++)
            {
                PlannedDecl decl = gen.PlanDecl($"g{i}", 3 + (i % 2), mutatePercent: 0);
                ExprId type = world.Compile(decl.Type), value = world.Compile(decl.Value);
                bool reference = ReferenceAdmits(world, decl.Kind, type, value);
                bool production = ProductionAdmits(world, decl, type, value);
                if (production && reference) continue;

                run.Fail(index, $"a declaration made for batch {batch} is well typed by construction, but "
                    + $"the production checker {Verdict(production)} it and the reference {Verdict(reference)} it",
                    ("type", decl.Type.Render()), ("value", decl.Value.Render()));
                pool = [];
                return NewWorld(0, useValueChecker);
            }

            pool = [.. gen.Pool];
            return world;
        }
    }

    private static string Verdict(bool admitted) => admitted ? "admits" : "rejects";

    // ---- the comparisons --------------------------------------------------

    private static bool Accepts(Func<ExprId, ExprId> infer, ExprId term, out ExprId type, out string why)
    {
        try
        {
            type = infer(term);
            why = "";
            return true;
        }
        catch (TypeCheckException e)
        {
            type = default;
            why = e.Message;
            return false;
        }
    }

    /// <summary>
    /// Inference in both checkers: both reject, or both accept at types the reference holds
    /// definitionally equal. Returns what is wrong, or null.
    /// </summary>
    private static string? CompareInfer(Run run, DiffWorld w, ExprId term, out bool accepted, out ExprId type)
    {
        bool production = Accepts(w.Tc.Infer, term, out ExprId pType, out string pWhy);
        bool reference = Accepts(w.Ref.Infer, term, out ExprId rType, out string rWhy);
        accepted = production && reference;
        type = rType;

        if (production && !reference)
            return $"Infer: the production checker ACCEPTS (at {Show(w, pType)}) what the reference rejects ({rWhy})";
        if (reference && !production)
            return $"Infer: the production checker rejects ({pWhy}) what the reference accepts (at {Show(w, rType)})";
        if (!production)
        {
            run.Count("infer: rejected by both");
            return null;
        }

        if (pType == rType)
        {
            run.Count("infer: accepted by both at the identical type");
            return null;
        }

        if (!w.Ref.IsDefEq(pType, rType))
            return $"Infer: the types differ: production {Show(w, pType)}, reference {Show(w, rType)}";
        run.Count("infer: accepted by both at types equal only by definitional equality");
        return null;
    }

    private static (ExprId Head, int Args) Head(ExprArena a, ExprId e)
    {
        int args = 0;
        while (a.Kind(e) == ExprKind.App)
        {
            e = a.AppFn(e);
            args++;
        }

        return (e, args);
    }

    private static bool IsNumeralHead(DiffWorld w, ExprId head)
        => w.Arena.Kind(head) == ExprKind.Lit
           || (w.Arena.Kind(head) == ExprKind.Const
               && (w.Arena.ConstName(head) == w.Name("Nat.zero") || w.Arena.ConstName(head) == w.Name("Nat.succ")));

    /// <summary>
    /// Whether two weak head normal forms have the same head: the same constant, projection or
    /// variable applied to as many arguments, or the same kind of binder or universe. A numeral
    /// and a constructor of <c>Nat</c> are two spellings of one head.
    /// </summary>
    private static bool HeadsAgree(DiffWorld w, ExprId p, ExprId r)
    {
        ExprArena a = w.Arena;
        (ExprId hp, int np) = Head(a, p);
        (ExprId hr, int nr) = Head(a, r);
        if (a.Kind(hp) == ExprKind.Lit || a.Kind(hr) == ExprKind.Lit)
            return IsNumeralHead(w, hp) && IsNumeralHead(w, hr);
        if (a.Kind(hp) != a.Kind(hr)) return false;
        return a.Kind(hp) switch
        {
            ExprKind.Const => a.ConstName(hp) == a.ConstName(hr) && np == nr,
            ExprKind.Proj => a.ProjStruct(hp) == a.ProjStruct(hr) && a.ProjIndex(hp) == a.ProjIndex(hr) && np == nr,
            ExprKind.BVar or ExprKind.FVar => hp == hr && np == nr,
            _ => np == nr,
        };
    }

    /// <summary>
    /// Weak head normal forms in both checkers: the identical term, or else two terms that are
    /// both in weak head normal form by the reference's rules, have the same head, and are
    /// definitionally equal by the reference.
    /// </summary>
    private static string? CompareWhnf(Run run, DiffWorld w, ExprId term, out ExprId p, out ExprId r)
    {
        p = w.Tc.Whnf(term);
        r = w.Ref.Whnf(term);
        if (p == r)
        {
            run.Count("whnf: the identical term");
            return null;
        }

        string both = $"production {Show(w, p)}, reference {Show(w, r)}";
        if (w.Ref.Whnf(p) != p)
            return $"Whnf: the production checker's result is not in weak head normal form by the reference's rules: {both}";
        if (w.Tc.Whnf(p) != p)
            return $"Whnf: the production checker reduces its own result further: {both}";
        if (!HeadsAgree(w, p, r))
            return $"Whnf: the two results have different heads: {both}";
        if (!w.Ref.IsDefEq(p, r))
            return $"Whnf: the two results are not definitionally equal: {both}";

        if (IsNumeralHead(w, Head(w.Arena, p).Head))
        {
            run.Count("whnf: equal only by definitional equality, numeral against constructor");
        }
        else
        {
            run.Count("whnf: equal only by definitional equality, otherwise");
            run.Note("whnf differing other than as numerals", both);
        }

        return null;
    }

    private static string? CompareDefEq(Run run, DiffWorld w, ExprId x, ExprId y, bool? expected, string label)
    {
        bool production = w.Tc.IsDefEq(x, y);
        bool reference = w.Ref.IsDefEq(x, y);
        if (production != reference)
        {
            return production
                ? $"IsDefEq ({label}): the production checker says EQUAL, the reference says not"
                : $"IsDefEq ({label}): the production checker says not equal, the reference says equal";
        }

        if (expected is { } known && production != known)
            return $"IsDefEq ({label}): both checkers say {(production ? "equal" : "not equal")}, and by construction it is the other";
        run.Count($"defeq, {label}: {(production ? "equal" : "not equal")}");
        return null;
    }

    /// <summary>A term that is well typed by construction: its type, its normal form, and both against it.</summary>
    private static string? CheckWellTyped(Run run, DiffWorld w, Tm term, Tm? intended)
    {
        ExprId e = w.Compile(term);
        string? bad = CompareInfer(run, w, e, out bool accepted, out ExprId type);
        if (bad is not null) return bad;
        if (!accepted) return "both checkers reject a term that is well typed by construction";

        if (intended is not null)
        {
            ExprId wanted = w.Compile(intended);
            if (!w.Ref.IsDefEq(type, wanted))
                return $"Infer: both checkers give {Show(w, type)}, and the term was made at {intended.Render()}";
            if (!w.Tc.IsDefEq(type, wanted))
                return $"IsDefEq: the production checker denies that {Show(w, type)} is {intended.Render()}, which the reference holds";
            run.Count("infer: the type is the one the term was made at");
        }

        bad = CompareWhnf(run, w, e, out ExprId p, out ExprId r);
        if (bad is not null) return bad;

        bad = CompareDefEq(run, w, e, p, true, "a term against the production checker's normal form of it")
            ?? CompareDefEq(run, w, r, e, true, "the reference's normal form of a term against the term");
        if (bad is not null) return bad;

        // What the checker remembers of the comparisons must not change an answer already given.
        ExprId again = w.Tc.Whnf(e);
        return again == p
            ? null
            : $"Whnf: asked again after the comparisons, the production checker gives {Show(w, again)}; it gave {Show(w, p)}";
    }

    /// <summary>
    /// The body of a lambda, reduced by itself: its binders are not there, and the variables
    /// they bound are loose. Both checkers must leave them as they are and reduce around them.
    /// </summary>
    /// <remarks>
    /// The results are compared as for a closed term, with one difference. The reference types a
    /// variable from its binder and so can only be asked about equality of closed terms: where the
    /// two results are not the identical term each is put back under the lambdas first; and both,
    /// put back, must be equal to the lambda they came from. For the same reason the reference
    /// cannot always reduce an open term (it types the recursive fields of a constructor to
    /// reduce a recursor); then the production checker's result is held to the last check alone.
    /// The production checker types such a field too, without typing its arguments, and so
    /// declines only when the field is itself a loose variable. Lean's kernel never reduces a
    /// term with a loose variable, so declining is no fault; a wrong result is.
    /// </remarks>
    private static string? CheckOpen(Run run, DiffWorld w, int[] binders, Tm[] domains, Tm body)
    {
        var doms = new ExprId[binders.Length];
        for (int i = 0; i < doms.Length; i++) doms[i] = w.CompileUnder(domains[i], binders.AsSpan(0, i));
        ExprId open = w.CompileUnder(body, binders);

        ExprId Close(ExprId e)
        {
            for (int i = doms.Length - 1; i >= 0; i--) e = w.Arena.Lam(w.Name("x"), doms[i], e);
            return e;
        }

        ExprId closed = Close(open);
        string? bad = CompareInfer(run, w, closed, out bool accepted, out _);
        if (bad is not null) return bad;
        if (!accepted) return "both checkers reject a term that is well typed by construction";

        ExprId p;
        try
        {
            p = w.Tc.Whnf(open);
        }
        catch (TypeCheckException)
        {
            run.Count("whnf of an open body: the production checker cannot reduce it open");
            return null;
        }

        ExprId r;
        try
        {
            r = w.Ref.Whnf(open);
        }
        catch (TypeCheckException)
        {
            run.Count("whnf of an open body: the reference cannot reduce it open, production's result compared closed");
            if (w.Tc.Whnf(p) != p)
                return $"Whnf: the production checker reduces its own result further: production {Show(w, p)}";
            if (!w.Ref.IsDefEq(Close(p), closed))
                return $"Whnf: the reference denies that the production checker's result, put back under its binders, is the term: production {Show(w, p)}";
            if (!w.Tc.IsDefEq(Close(p), closed))
                return $"IsDefEq: the production checker denies that its result, put back under its binders, is the term: production {Show(w, p)}";
            return null;
        }

        string both = $"production {Show(w, p)}, reference {Show(w, r)}";
        if (p == r)
        {
            run.Count("whnf of an open body: the identical term");
        }
        else
        {
            if (w.Ref.Whnf(p) != p)
                return $"Whnf: the production checker's result is not in weak head normal form by the reference's rules: {both}";
            if (w.Tc.Whnf(p) != p)
                return $"Whnf: the production checker reduces its own result further: {both}";
            if (!HeadsAgree(w, p, r))
            {
                // The reference stops where a rule needs the type of a term with a loose
                // variable in it (structure eta or K on the major premise of a recursor). The
                // production checker must then get from the reference's result to its own.
                ExprId further = w.Tc.Whnf(r);
                if (further != p && !HeadsAgree(w, further, p))
                    return $"Whnf: the two results have different heads, and the production checker does not reduce the reference's to its own: {both}";
                run.Count("whnf of an open body: the reference stops at a term it cannot type, the production checker goes on");
            }

            if (!w.Ref.IsDefEq(Close(p), Close(r)))
                return $"Whnf: the two results, put back under their binders, are not definitionally equal: {both}";
            run.Count("whnf of an open body: equal only by definitional equality");
        }

        if (!w.Ref.IsDefEq(Close(p), closed))
            return $"Whnf: the reference denies that the production checker's result, put back under its binders, is the term: {both}";
        if (!w.Tc.IsDefEq(Close(p), closed) || !w.Tc.IsDefEq(closed, Close(r)))
            return $"IsDefEq: the production checker denies that a result, put back under its binders, is the term: {both}";
        return null;
    }

    /// <summary>What <see cref="Census"/> looks for in a term.</summary>
    private static readonly string[] Features =
    [
        "a let", "a projection", "a recursor with a recursive field", "a recursor of an indexed family",
        "Eq.rec", "a recursor of the mutual family", "a recursor of the nested family", "a quotient",
        "a definition with universe parameters", "a numeral",
    ];

    /// <summary>Counts, once for a term, each of <see cref="Features"/> it contains.</summary>
    private static void Census(Run run, Tm term)
    {
        var found = new HashSet<string>(StringComparer.Ordinal);
        Walk(term);
        foreach (string feature in Features)
            if (found.Contains(feature)) run.Count($"uses {feature}");

        void Walk(Tm node)
        {
            string? feature = node switch
            {
                Tm.Let => "a let",
                Tm.Proj => "a projection",
                Tm.Lit => "a numeral",
                Tm.Const c => c.Name switch
                {
                    "Nat.rec" or "Lst.rec" => "a recursor with a recursive field",
                    "Vec.rec" => "a recursor of an indexed family",
                    "Eq.rec" => "Eq.rec",
                    "Even.rec" or "Odd.rec" => "a recursor of the mutual family",
                    "Tree.rec" or "Tree.rec_1" => "a recursor of the nested family",
                    "Quot.lift" or "Quot.ind" => "a quotient",
                    "pid" or "pid2" or "pconst" or "pswap" or "papp" or "ptw" or "prev" or "pfst" or "psnd"
                        => "a definition with universe parameters",
                    _ => null,
                },
                _ => null,
            };
            if (feature is not null) found.Add(feature);
            foreach (Tm child in node.Children()) Walk(child);
        }
    }

    /// <summary>A single mutation of a well-typed term: accepted or rejected alike, and if accepted, compared further.</summary>
    private static string? CheckMutant(Run run, DiffWorld w, Tm original, Tm mutant, string kind)
    {
        ExprId m = w.Compile(mutant);
        string? bad = CompareInfer(run, w, m, out bool accepted, out ExprId mType);
        if (bad is not null) return bad;
        run.Count(accepted ? "mutant: accepted by both" : "mutant: rejected by both");
        run.Count($"mutant, {kind}: {(accepted ? "accepted" : "rejected")}");
        if (!accepted) return null;

        bad = CompareWhnf(run, w, m, out _, out _);
        if (bad is not null) return bad;

        // A mutant that is still well typed at the original's type is a near miss of it.
        ExprId o = w.Compile(original);
        if (!Accepts(w.Ref.Infer, o, out ExprId oType, out string why))
            return $"the reference rejects a term that is well typed by construction ({why})";
        if (!w.Ref.IsDefEq(oType, mType))
        {
            run.Count("mutant: accepted at another type than the original's");
            return null;
        }

        if (!Accepts(w.Tc.Infer, o, out _, out why))
            return $"Infer: the production checker rejects ({why}) a term that is well typed by construction";
        return CompareDefEq(run, w, o, m, null, "a term against a well-typed mutant of it")
            ?? CompareDefEq(run, w, m, o, null, "a well-typed mutant against the term");
    }

    /// <summary>
    /// Definitional equality of two terms, asked both ways round. With
    /// <paramref name="wellTyped"/> the pair is of one type by construction. Without, a pair with
    /// an ill-typed term is counted and only its inference compared; and two well-typed terms of
    /// two types are compared all the same, for they cannot be equal: equal terms have equal
    /// types.
    /// </summary>
    private static string? CheckPair(
        Run run, DiffWorld w, Tm left, Tm right, bool? expected, bool wellTyped, string label)
    {
        ExprId x = w.Compile(left), y = w.Compile(right);
        bool xOk = Accepts(w.Ref.Infer, x, out ExprId xType, out string xWhy);
        bool yOk = Accepts(w.Ref.Infer, y, out ExprId yType, out string yWhy);
        bool oneType = xOk && yOk && w.Ref.IsDefEq(xType, yType);
        if (!oneType && wellTyped)
            return $"the reference does not hold the two terms well typed at one type, as they are by construction ({xWhy} {yWhy})";
        if (!xOk || !yOk)
        {
            run.Count($"defeq, {label}: not compared, the second term is ill typed");
            return CompareInfer(run, w, y, out _, out _);
        }

        if (!oneType)
        {
            if (expected == true) return "the generator holds two terms equal that the reference gives two types";
            expected = false;
            label += ", of two types";
        }

        if (!Accepts(w.Tc.Infer, x, out _, out string why) || !Accepts(w.Tc.Infer, y, out _, out why))
            return $"Infer: the production checker rejects ({why}) a term the reference accepts";
        string? bad = CompareDefEq(run, w, x, y, expected, label) ?? CompareDefEq(run, w, y, x, expected, label + ", the other way round");
        if (bad is not null) return bad;

        // Reduced only now, after being compared: a comparison reduces by cheaper rules than
        // Whnf does, and what it remembers must not be taken for a weak head normal form.
        bad = CompareWhnf(run, w, x, out _, out _) ?? CompareWhnf(run, w, y, out _, out _);
        return bad is null ? null : "after the comparison, " + bad;
    }

    /// <summary>
    /// <c>(let x := v; f) a</c> inside some term, against the same term with
    /// <c>(fun x => f) v a</c> in its place.
    /// </summary>
    /// <remarks>
    /// The beta form is put to both checkers as any well-typed term is. The production checker's
    /// answers about the let form are held to the ones it gave for the beta form, which the
    /// reference has just confirmed: the same type, and the same weak head normal form. Where the
    /// two normal forms are not the identical term, the let form was not at the head (it is under
    /// a binder, or is the major premise of a recursor that is stuck), and they must have the same
    /// head and be equal. The reference must then give the let form the beta form's type and hold
    /// the two equal.
    /// </remarks>
    private static string? CheckLetHead(Run run, DiffWorld w, Tm letForm, Tm betaForm, Tm intended)
    {
        string? bad = CheckWellTyped(run, w, betaForm, intended);
        if (bad is not null) return "on the beta form: " + bad;

        ExprId l = w.Compile(letForm), b = w.Compile(betaForm);
        ExprId bType = w.Ref.Infer(b);
        if (!Accepts(w.Tc.Infer, l, out ExprId lType, out string why))
            return $"Infer: the production checker rejects the let form ({why})";
        if (!w.Ref.IsDefEq(lType, bType))
            return $"Infer: the production checker gives the let form the type {Show(w, lType)}, and the beta form has {Show(w, bType)}";

        ExprId p = w.Tc.Whnf(l), q = w.Tc.Whnf(b);
        if (p == q)
        {
            run.Count("let form: its normal form is the beta form's, the identical term");
        }
        else
        {
            string both = $"of the let form {Show(w, p)}, of the beta form {Show(w, q)}";
            if (w.Tc.Whnf(p) != p)
                return $"Whnf: the production checker reduces its own result further: {both}";
            if (!HeadsAgree(w, p, q))
                return $"Whnf: the production checker's normal forms have different heads: {both}";
            if (!w.Tc.IsDefEq(p, q) || !w.Tc.IsDefEq(q, p))
                return $"Whnf: the production checker holds its two normal forms unequal: {both}";
            run.Count("let form: its normal form differs from the beta form's below the head");
        }

        if (!w.Tc.IsDefEq(l, b) || !w.Tc.IsDefEq(b, l))
            return "IsDefEq: the production checker denies that the let form is the beta form";
        if (!w.Tc.IsDefEq(l, p) || !w.Tc.IsDefEq(q, l))
            return "IsDefEq: the production checker denies that the let form is its normal form";

        // The reference is asked about the let form itself, as about any term.
        if (!Accepts(w.Ref.Infer, l, out ExprId refLType, out string refWhy))
            return $"Infer: the reference rejects the let form ({refWhy})";
        if (!w.Ref.IsDefEq(refLType, bType))
            return $"Infer: the reference gives the let form the type {Show(w, refLType)}, and the beta form has {Show(w, bType)}";
        if (!w.Ref.IsDefEq(l, b) || !w.Ref.IsDefEq(b, l))
            return "IsDefEq: the reference denies that the let form is the beta form";
        return null;
    }

    // ---- declarations -----------------------------------------------------

    /// <summary>
    /// The reference's verdict on a declaration: the type is a type (a proposition, for a
    /// theorem), and the value's inferred type is definitionally equal to it.
    /// </summary>
    private static bool ReferenceAdmits(DiffWorld w, ConstantKind kind, ExprId type, ExprId value)
    {
        try
        {
            ExprId sort = w.Ref.Whnf(w.Ref.Infer(type));
            if (w.Arena.Kind(sort) != ExprKind.Sort) return false;
            if (kind == ConstantKind.Theorem && !w.Levels.IsZero(w.Levels.Normalize(w.Arena.SortLevel(sort))))
                return false;
            return w.Ref.IsDefEq(w.Ref.Infer(value), type);
        }
        catch (TypeCheckException)
        {
            return false;
        }
    }

    /// <summary>The production checker's verdict, through the entry point every declaration goes through.</summary>
    private static bool ProductionAdmits(DiffWorld w, PlannedDecl decl, ExprId type, ExprId value)
    {
        try
        {
            w.Tc.AddDeclaration(decl.Kind, w.Name(decl.Name), w.NamesOf(decl.LevelParams), type, value, decl.Reducibility);
            return true;
        }
        catch (TypeCheckException)
        {
            return false;
        }
    }

    /// <summary>
    /// Admits the declarations one after another in one checker. Their terms are all built first,
    /// so that with runs of declarations on nothing comes between two declarations but what
    /// <paramref name="queryEvery"/> asks for: every so many declarations, questions put to the
    /// checker from outside, which end the open run; and, with <paramref name="recheck"/>, after
    /// each declaration admitted, the reference re-checking it, which makes terms above the run's
    /// and gives them back (<see cref="Ref.RefChecker.Recheck"/>), so that the next declaration
    /// is checked in ids the reference has used.
    /// </summary>
    private static bool[] AdmitInSequence(DiffWorld w, PlannedDecl[] plan, int queryEvery, bool recheck = false)
    {
        var types = new ExprId[plan.Length];
        var values = new ExprId[plan.Length];
        for (int i = 0; i < plan.Length; i++)
        {
            types[i] = w.Compile(plan[i].Type);
            values[i] = w.Compile(plan[i].Value);
        }

        var admitted = new bool[plan.Length];
        for (int i = 0; i < plan.Length; i++)
        {
            if (queryEvery > 0 && i % queryEvery == queryEvery - 1)
            {
                if (Accepts(w.Tc.Infer, values[i], out ExprId inferred, out _))
                {
                    w.Tc.Whnf(values[i]);
                    w.Tc.IsDefEq(inferred, types[i]);
                }
            }

            admitted[i] = ProductionAdmits(w, plan[i], types[i], values[i]);

            if (recheck && admitted[i])
            {
                int count = w.Arena.Count;
                try { w.Ref.Recheck(w.Env.Get(w.Name(plan[i].Name))); }
                catch (TypeCheckException) { }
                if (w.Arena.Count != count)
                    throw new InvalidOperationException(
                        $"The reference's re-check of declaration {i} left {w.Arena.Count - count} terms in the arena.");
            }
        }

        return admitted;
    }

    // ---- minimising a failure ---------------------------------------------

    private static bool HasFree(Tm node, List<int> bound)
    {
        switch (node)
        {
            case Tm.Var v:
                return !bound.Contains(v.Id);
            case Tm.Loose:
                return true;
        }

        Tm[] children = node.Children();
        for (int i = 0; i < children.Length; i++)
        {
            bool binds = node.BinderId >= 0 && i == children.Length - 1;
            if (binds) bound.Add(node.BinderId);
            bool free = HasFree(children[i], bound);
            if (binds) bound.RemoveAt(bound.Count - 1);
            if (free) return true;
        }

        return false;
    }

    private static void ClosedSubterms(Tm node, List<Tm> into)
    {
        foreach (Tm child in node.Children()) ClosedSubterms(child, into);
        if (!HasFree(node, [])) into.Add(node);
    }

    /// <summary>
    /// The smallest closed proper subterm on which a fresh checker fails the same check, if
    /// there is one: where to start reading a failure.
    /// </summary>
    private static string Smallest(Tm term, Worlds worlds, int index, Func<Run, DiffWorld, Tm, string?> check)
    {
        var subterms = new List<Tm>();
        ClosedSubterms(term, subterms);
        subterms.Sort((x, y) => x.Size().CompareTo(y.Size()));
        int whole = term.Size();
        foreach (Tm subterm in subterms)
        {
            if (subterm.Size() >= whole) break;
            var scratch = new Run("minimising", default);
            DiffWorld fresh = worlds.Build(index / BatchSize, out _, index);
            try
            {
                if (check(scratch, fresh, subterm) is { } found) return $"{subterm.Render()}  ({found})";
            }
            catch (Exception e) when (e is BudgetExceededException or InvalidOperationException or ArgumentException)
            {
                // A subterm the check cannot be put to is not the one being looked for.
            }
        }

        return "none: no closed proper subterm fails by itself in a fresh checker";
    }

    /// <summary>
    /// Runs one case. A checker that runs out of stack has answered nothing, which is counted; any
    /// other exception than a rejection is a failure of the case. Either way the next case starts
    /// from a fresh checker, since this one stopped half way.
    /// </summary>
    private static void Case(Run run, Worlds worlds, int index, Func<string?> check, Func<(string, string)[]> details)
    {
        string? bad;
        run.Current = index;
        StartCounting(worlds.For(index));
        try
        {
            bad = check();
        }
        catch (BudgetExceededException e)
        {
            bad = NotAnswered(run, e);
            if (bad is null)
            {
                worlds.Drop();
                return;
            }
        }
        catch (Exception e) when (e is not Xunit.Sdk.XunitException)
        {
            bad = $"{e.GetType().Name}: {e.Message}";
        }

        if (bad is null) return;
        run.Fail(index, bad, run.ShowsNextFailure ? details() : []);
        worlds.Drop();
    }

    // ---- the tests --------------------------------------------------------

    /// <summary>
    /// The fixed environment is admitted by the production checker (that is how it was made);
    /// every definition and theorem in it also passes the reference.
    /// </summary>
    [Fact]
    public void The_reference_checker_accepts_the_environment_the_terms_are_written_in()
    {
        var w = NewWorld();
        int values = 0;
        foreach (ConstantInfo info in w.Env.Constants)
        {
            if (info.Value is null) continue;
            w.Ref.Recheck(info);
            values++;
        }

        Assert.True(values >= 20, $"Only {values} constants of the environment have a value.");
    }

    /// <summary>
    /// Terms that are well typed by construction: both checkers accept them at the type they were
    /// made at, reduce them to the same weak head normal form, and hold each equal to its normal
    /// form.
    /// </summary>
    [Fact]
    public void Well_typed_terms_get_the_same_type_and_the_same_weak_head_normal_form()
    {
        Settings settings = Read(cases: 1600);
        var run = new Run(nameof(Well_typed_terms_get_the_same_type_and_the_same_weak_head_normal_form), settings);
        var worlds = new Worlds(settings.Seed, run, UseValueChecker);

        for (int index = settings.First; index < settings.First + settings.Count; index++)
        {
            DiffWorld w = worlds.For(index);
            var rng = new DiffRng(DiffRng.Mix(settings.Seed, WellTypedFamily, (ulong)index));
            DiffGen gen = Generator(rng, worlds.Pool);
            int fuel = 2 + rng.Next(4);
            int shapeDrawn = rng.Next(12);
            if (shapeDrawn >= 10)
            {
                (int[] binders, Tm[] domains, Tm body) = gen.OpenTerm(fuel);
                run.Count("shape: the body of a lambda, its variables loose");
                Census(run, body);
                Case(run, worlds, index,
                    () => CheckOpen(run, w, binders, domains, body),
                    () => [("body", body.Render()), ("binders", string.Join(", ", binders))]);
                continue;
            }

            (Tm term, Tm? type, string shape) = shapeDrawn switch
            {
                < 4 => With(gen.Closed(fuel), "a closed term"),
                < 7 => With(gen.AppliedLambda(fuel), "a lambda applied"),
                < 9 => With(gen.ClosedLambda(fuel), "a lambda over a telescope"),
                _ => (gen.PolymorphicUse(), null, "a polymorphic definition, partly applied"),
            };

            run.Count($"shape: {shape}");
            Census(run, term);
            Case(run, worlds, index,
                () => CheckWellTyped(run, w, term, type),
                () =>
                [
                    ("term", term.Render()),
                    ("made at", type?.Render() ?? "(not stated)"),
                    ("smallest failing subterm", Smallest(term, worlds, index, (r, fresh, t) => CheckWellTyped(r, fresh, t, null))),
                ]);
        }

        Finish(run);
        Reached(run, run.Of("whnf: the identical term") > settings.Count / 2,
            "most weak head normal forms are the identical term");
        Reached(run, run.Of("infer: the type is the one the term was made at") > settings.Count / 2,
            "most terms are checked against the type they were made at");
        Reached(run, run.Of("whnf of an open body: the identical term") > settings.Count / 20,
            "bodies with loose variables are reduced");
        foreach (string feature in Features)
            Reached(run, run.Of($"uses {feature}") > settings.Count / 100, $"terms use {feature}");
        Reached(run, run.Of("not answered: a checker ran out of stack") * 50 < settings.Count,
            "fewer than one case in fifty is left unanswered");

        static (Tm, Tm?, string) With((Tm Term, Tm? Type) made, string shape) => (made.Term, made.Type, shape);
    }

    /// <summary>
    /// Single mutations of well-typed terms, of every kind in turn: both checkers reject, or both
    /// accept at the same type; a mutant both accept is reduced by both, and compared with the
    /// term it came from when it still has that term's type.
    /// </summary>
    [Fact]
    public void Mutated_terms_are_accepted_or_rejected_by_both_checkers_alike()
    {
        Settings settings = Read(cases: 1700);
        var run = new Run(nameof(Mutated_terms_are_accepted_or_rejected_by_both_checkers_alike), settings);
        var worlds = new Worlds(settings.Seed, run, UseValueChecker);
        DiffMutation[] kinds = Enum.GetValues<DiffMutation>();

        for (int index = settings.First; index < settings.First + settings.Count; index++)
        {
            DiffWorld w = worlds.For(index);
            var rng = new DiffRng(DiffRng.Mix(settings.Seed, MutantFamily, (ulong)index));
            DiffGen gen = Generator(rng, worlds.Pool);
            int fuel = 2 + rng.Next(3);
            Tm term = rng.Next(3) switch
            {
                0 => gen.Closed(fuel).Term,
                1 => gen.AppliedLambda(fuel).Term,
                _ => gen.ClosedLambda(fuel).Term,
            };
            DiffMutation kind = kinds[index % kinds.Length];
            Tm mutant = DiffMutator.Mutate(term, rng, FreeLevels, kind, out string note);
            string applied = note[..note.IndexOf(' ', StringComparison.Ordinal)];

            Case(run, worlds, index,
                () => CheckMutant(run, w, term, mutant, applied),
                () =>
                [
                    ("mutant", mutant.Render()),
                    ("mutation", note),
                    ("original", term.Render()),
                    ("smallest failing subterm", Smallest(mutant, worlds, index, (r, fresh, t) =>
                        CompareInfer(r, fresh, fresh.Compile(t), out _, out _))),
                ]);
        }

        Finish(run);
        Reached(run, run.Of("mutant: rejected by both") > settings.Count / 2, "most mutants are ill typed");
        Reached(run, run.Of("mutant: accepted by both") > settings.Count / 20, "some mutants are still well typed");
        foreach (DiffMutation kind in kinds)
        {
            Reached(run, run.Of($"mutant, {kind}: rejected") + run.Of($"mutant, {kind}: accepted") > 0,
                $"a mutation of kind {kind} was made");
        }
    }

    /// <summary>
    /// Definitional equality, asked both ways round, of: a term and an expansion of it (equal by
    /// construction); two terms of one type made apart; two numerals in disguise (equal exactly
    /// when their values are); a term and a near miss of it that differs in one leaf; two terms
    /// that only a rule which is no reduction makes equal (eta, the unit rule, proof irrelevance,
    /// K), or that only look as if one did. Each term is reduced by both checkers afterwards.
    /// </summary>
    [Fact]
    public void Definitional_equality_is_decided_by_both_checkers_alike()
    {
        Settings settings = Read(cases: 2000);
        var run = new Run(nameof(Definitional_equality_is_decided_by_both_checkers_alike), settings);
        var worlds = new Worlds(settings.Seed, run, UseValueChecker);

        for (int index = settings.First; index < settings.First + settings.Count; index++)
        {
            DiffWorld w = worlds.For(index);
            var rng = new DiffRng(DiffRng.Mix(settings.Seed, DefEqFamily, (ulong)index));
            DiffGen gen = Generator(rng, worlds.Pool);
            int fuel = 2 + rng.Next(3);

            Tm left, right;
            bool? expected = null;
            bool wellTyped = true;
            string label;
            switch (index % 5)
            {
                case 0:
                    (left, right) = gen.EqualPair(fuel);
                    expected = true;
                    label = "a term against an expansion of it";
                    break;
                case 1:
                    (left, right) = gen.SameTypePair(fuel);
                    label = "two terms of one type";
                    break;
                case 2:
                    (left, right, bool equal) = gen.NatValuePair();
                    expected = equal;
                    label = "two numerals in disguise";
                    break;
                case 3:
                    (left, right, expected) = gen.RulePair();
                    wellTyped = false;
                    label = "two terms that only a rule which is no reduction could make equal";
                    break;
                default:
                    left = rng.Chance(50) ? gen.ClosedLambda(fuel).Term : gen.Closed(fuel).Term;
                    right = DiffMutator.Mutate(left, rng, FreeLevels,
                        rng.Next(16) == 0 ? DiffMutation.OtherVariable : DiffMutation.LeafSwap, out _);
                    wellTyped = false;
                    label = "a term against a near miss of it";
                    break;
            }

            Case(run, worlds, index,
                () => CheckPair(run, w, left, right, expected, wellTyped, label),
                () => [("left", left.Render()), ("right", right.Render())]);
        }

        Finish(run);
        Reached(run, run.Of("defeq, two terms of one type: equal") > 0 && run.Of("defeq, two terms of one type: not equal") > 0,
            "terms of one type made apart are sometimes equal and sometimes not");
        Reached(run, run.Of("defeq, a term against a near miss of it: not equal") > settings.Count / 100,
            "near misses that are still well typed are mostly not equal");
        Reached(run, run.Of("defeq, two terms that only a rule which is no reduction could make equal: equal") > settings.Count / 20
                     && run.Of("defeq, two terms that only a rule which is no reduction could make equal: not equal") > settings.Count / 100,
            "eta, the unit rule, proof irrelevance and K are asked for, where they apply and where they do not");
        Reached(run, run.Of("defeq, two terms that only a rule which is no reduction could make equal, of two types: not equal") > settings.Count / 200,
            "proofs of different propositions are compared");
        Reached(run, run.Of("defeq, two numerals in disguise: not equal") > settings.Count / 20,
            "numerals of different values are compared");
    }

    /// <summary>
    /// The smallest application headed by a <c>let</c>:
    /// <c>(let x : Nat := 0; fun y : Nat =&gt; y) 1</c> is <c>1</c>, as it is in Lean's kernel, whose
    /// <c>whnf_core</c> reduces the head of an application before anything else.
    /// </summary>
    [Fact]
    public void A_let_at_the_head_of_an_application_is_reduced()
    {
        var w = NewWorld();
        var b = new TmBinders(0);
        Tm nat = Tm.C("Nat");
        ExprId term = w.Compile(Tm.Ap(new Tm.Let(b.Fresh(), nat, Tm.N(0), b.Lam(nat, y => y)), Tm.N(1)));
        ExprId one = w.Arena.NatLit(1);

        Assert.Equal(w.Compile(nat), w.Tc.Infer(term));
        Assert.Equal(one, w.Tc.Whnf(term));
        Assert.True(w.Tc.IsDefEq(term, one));

        // The reference too: until 13 December 2026 it returned the term unreduced and held it
        // unequal to 1.
        Assert.Equal(w.Compile(nat), w.Ref.Infer(term));
        Assert.Equal(one, w.Ref.Whnf(term));
        Assert.True(w.Ref.IsDefEq(term, one));
    }

    /// <summary>
    /// A <c>let</c> of function type applied to an argument, inside a surrounding term: the
    /// production checker gives it the type, the weak head normal form and the equalities that
    /// the reference gives the same term with the <c>let</c> written as a beta redex.
    /// </summary>
    [Fact]
    public void A_let_at_the_head_of_an_application_behaves_as_the_beta_redex_it_abbreviates()
    {
        Settings settings = Read(cases: 500);
        var run = new Run(nameof(A_let_at_the_head_of_an_application_behaves_as_the_beta_redex_it_abbreviates), settings);
        var worlds = new Worlds(settings.Seed, run, UseValueChecker);

        for (int index = settings.First; index < settings.First + settings.Count; index++)
        {
            DiffWorld w = worlds.For(index);
            var rng = new DiffRng(DiffRng.Mix(settings.Seed, LetHeadFamily, (ulong)index));
            DiffGen gen = Generator(rng, worlds.Pool);
            (Tm letForm, Tm betaForm, Tm type) = gen.LetHeadPair(2 + rng.Next(3));

            Case(run, worlds, index,
                () => CheckLetHead(run, w, letForm, betaForm, type),
                () => [("let form", letForm.Render()), ("beta form", betaForm.Render()), ("made at", type.Render())]);
        }

        Finish(run);
        Reached(run, run.Of("let form: its normal form is the beta form's, the identical term") > settings.Count / 2,
            "most let forms reduce to the identical term their beta forms reduce to");
    }

    /// <summary>
    /// Sequences of generated declarations, a third of them mutated, each admitted through
    /// <see cref="TypeChecker.AddDeclaration"/>: the production checker's verdict is the
    /// reference's, and it is the same whether the declarations are checked in one checker that
    /// keeps what it learned across them (runs of declarations on), in one that keeps nothing,
    /// in one whose runs are cut short by questions from outside, in one where the reference
    /// re-checks each declaration as soon as it is admitted and gives back the terms it made, or
    /// each in a checker of its own.
    /// </summary>
    [Fact]
    public void Declarations_are_admitted_or_rejected_alike_whatever_the_checker_remembers()
    {
        Settings settings = Read(cases: 36);
        var run = new Run(nameof(Declarations_are_admitted_or_rejected_alike_whatever_the_checker_remembers), settings);

        for (int index = settings.First; index < settings.First + settings.Count; index++)
        {
            var rng = new DiffRng(DiffRng.Mix(settings.Seed, DeclarationFamily, (ulong)index));
            var gen = new DiffGen(rng, []);
            var plan = new PlannedDecl[8 + rng.Next(5)];
            for (int i = 0; i < plan.Length; i++)
                plan[i] = gen.PlanDecl($"g{i}", 2 + rng.Next(4), mutatePercent: 35);

            try
            {
                CheckSequence(run, index, plan);
            }
            catch (BudgetExceededException e)
            {
                if (NotAnswered(run, e) is { } unanswered) run.Fail(index, unanswered);
            }
            catch (Exception e) when (e is not Xunit.Sdk.XunitException)
            {
                run.Fail(index, $"{e.GetType().Name}: {e.Message}");
            }
        }

        Finish(run);
        Reached(run, run.Of("declarations checked with what the ones before them left") > settings.Count,
            "runs of declarations are continued");
        Reached(run, run.Of("declaration, mutated: rejected by all") > settings.Count,
            "mutated declarations are mostly rejected");
        Reached(run, run.Of("declaration, as generated: admitted by all") > 4 * settings.Count,
            "unmutated declarations are admitted");
    }

    private void CheckSequence(Run run, int index, PlannedDecl[] plan)
    {
        // One checker with runs of declarations on and nothing in between.
        var keeping = NewWorld(runTerms: 1 << 20);
        bool[] kept = AdmitInSequence(keeping, plan, queryEvery: 0);
        run.Count("declarations checked with what the ones before them left", keeping.Tc.DeclarationsContinuingARun);

        // One with runs on, cut short by questions from outside.
        bool[] interrupted = AdmitInSequence(NewWorld(runTerms: 1 << 20), plan, queryEvery: 3);

        // One with runs on, and the reference re-checking each declaration once it is admitted.
        bool[] rechecked = AdmitInSequence(NewWorld(runTerms: 1 << 20), plan, queryEvery: 0, recheck: true);

        // One that keeps nothing from one declaration to the next, with the reference asked
        // about each declaration in the environment it is about to be added to.
        var forgetting = NewWorld(runTerms: 0);
        var forgot = new bool[plan.Length];
        var reference = new bool[plan.Length];
        for (int i = 0; i < plan.Length; i++)
        {
            ExprId type = forgetting.Compile(plan[i].Type), value = forgetting.Compile(plan[i].Value);
            reference[i] = ReferenceAdmits(forgetting, plan[i].Kind, type, value);
            forgot[i] = ProductionAdmits(forgetting, plan[i], type, value);
        }

        // A checker of its own for each declaration, holding only the ones admitted before it.
        var alone = new bool[plan.Length];
        for (int i = 0; i < plan.Length; i++)
        {
            var fresh = NewWorld(runTerms: 0);
            for (int j = 0; j < i; j++)
            {
                if (!forgot[j]) continue;
                if (!ProductionAdmits(fresh, plan[j], fresh.Compile(plan[j].Type), fresh.Compile(plan[j].Value)))
                {
                    run.Fail(index, $"declaration {j} was admitted in a sequence and is rejected when admitted again in a fresh checker",
                        ("type", plan[j].Type.Render()), ("value", plan[j].Value.Render()));
                }
            }

            alone[i] = ProductionAdmits(fresh, plan[i], fresh.Compile(plan[i].Type), fresh.Compile(plan[i].Value));
        }

        for (int i = 0; i < plan.Length; i++)
        {
            PlannedDecl decl = plan[i];
            bool same = kept[i] == reference[i] && interrupted[i] == reference[i]
                && rechecked[i] == reference[i] && forgot[i] == reference[i] && alone[i] == reference[i];
            string origin = decl.Mutation is null ? "as generated" : "mutated";
            if (same && (reference[i] || decl.Mutation is not null))
            {
                run.Count($"declaration, {origin}: {(reference[i] ? "admitted" : "rejected")} by all");
                continue;
            }

            string what = same
                ? $"declaration {i} is well typed by construction and every checker rejects it"
                : $"declaration {i}: the reference {Verdict(reference[i])} it; the production checker {Verdict(kept[i])} it "
                  + $"with runs of declarations kept, {Verdict(interrupted[i])} it with runs cut short, "
                  + $"{Verdict(rechecked[i])} it with the reference re-checking in between, "
                  + $"{Verdict(forgot[i])} it keeping nothing, {Verdict(alone[i])} it in a checker of its own";
            run.Fail(index, what,
                ("declaration", $"{decl.Kind} {decl.Name}.{{{string.Join(", ", decl.LevelParams)}}}"),
                ("type", decl.Type.Render()),
                ("value", decl.Value.Render()),
                ("mutation", decl.Mutation ?? "none"));
        }
    }

    // ---- printing a term of the arena --------------------------------------

    private static string Show(DiffWorld w, ExprId e)
    {
        var text = new StringBuilder();
        Show(w, e, text, atom: false);
        return text.ToString();
    }

    private static void Show(DiffWorld w, ExprId e, StringBuilder text, bool atom)
    {
        ExprArena a = w.Arena;
        switch (a.Kind(e))
        {
            case ExprKind.BVar:
                text.Append('#').Append(a.BVarIndex(e));
                break;
            case ExprKind.FVar:
                text.Append("?f").Append(a.FVarId(e));
                break;
            case ExprKind.Sort:
                text.Append(atom ? "(Sort " : "Sort ").Append(w.Levels.Format(a.SortLevel(e), w.Names)).Append(atom ? ")" : "");
                break;
            case ExprKind.Const:
            {
                text.Append(w.Names.Format(a.ConstName(e)));
                ReadOnlySpan<LevelId> levels = a.ConstLevels(e);
                if (levels.Length > 0)
                {
                    text.Append(".{");
                    for (int i = 0; i < levels.Length; i++)
                        text.Append(i > 0 ? ", " : "").Append(w.Levels.Format(levels[i], w.Names));
                    text.Append('}');
                }

                break;
            }
            case ExprKind.App:
            {
                var args = new List<ExprId>();
                ExprId head = e;
                while (a.Kind(head) == ExprKind.App)
                {
                    args.Add(a.AppArg(head));
                    head = a.AppFn(head);
                }

                if (atom) text.Append('(');
                Show(w, head, text, atom: true);
                for (int i = args.Count - 1; i >= 0; i--)
                {
                    text.Append(' ');
                    Show(w, args[i], text, atom: true);
                }

                if (atom) text.Append(')');
                break;
            }
            case ExprKind.Lam:
            case ExprKind.ForallE:
                text.Append(a.Kind(e) == ExprKind.Lam ? "(fun (_ : " : "((_ : ");
                Show(w, a.BindingDomain(e), text, atom: false);
                text.Append(a.Kind(e) == ExprKind.Lam ? ") => " : ") -> ");
                Show(w, a.BindingBody(e), text, atom: false);
                text.Append(')');
                break;
            case ExprKind.LetE:
                text.Append("(let _ : ");
                Show(w, a.LetType(e), text, atom: false);
                text.Append(" := ");
                Show(w, a.LetValue(e), text, atom: false);
                text.Append("; ");
                Show(w, a.LetBody(e), text, atom: false);
                text.Append(')');
                break;
            case ExprKind.Proj:
                Show(w, a.ProjExpr(e), text, atom: true);
                text.Append(".[").Append(w.Names.Format(a.ProjStruct(e))).Append('.').Append(a.ProjIndex(e)).Append(']');
                break;
            case ExprKind.Lit:
            {
                LiteralValue literal = a.Literal(e);
                text.Append(literal.Kind == LiteralKind.Nat
                    ? literal.AsBigInteger().ToString(CultureInfo.InvariantCulture)
                    : "\"" + literal.Str + "\"");
                break;
            }
            default:
                text.Append('?').Append(a.Kind(e));
                break;
        }
    }
}

public sealed class RandomizedDifferentialTests(ITestOutputHelper output, ValueKernelClassGuard guard) : RandomizedDifferentialTestsBase(output, guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class RandomizedDifferentialTests_TermKernel(ITestOutputHelper output, ValueKernelClassGuard guard) : RandomizedDifferentialTestsBase(output, guard)
{
    protected override bool UseValueChecker => false;
}
