using System;
using System.Collections.Generic;
using System.Reflection;
using BenchmarkDotNet.Attributes;
using LeanSharp;

namespace LeanSharp.Bench;

/// <summary>
/// The M0 data-layout gate.
/// </summary>
/// <remarks>
/// M0 has no reducer, so there is nothing yet to compare against the C++ kernel. What M0
/// actually decides is whether the arena representation can carry a 10^8-node export at all,
/// and that is what these measure: construction throughput, intern lookup, and whether the
/// cached loose-bvar range really does make substitution over a closed subterm constant time.
/// </remarks>
[MemoryDiagnoser]
[SimpleJob(warmupCount: 2, iterationCount: 5)]
public class ArenaBench
{
    private const int N = 100_000;

    private NameTable _names = null!;
    private LevelArena _levels = null!;
    private ExprArena _arena = null!;
    private ExprId _f;
    private ExprId _closedDeep;
    private ExprId _openDeep;
    private ExprId _fvarDeep;
    private ExprId _arg;
    private ExprId _sharedDag;
    private ExprId _mediumSharedDag;
    private ExprId _instantiateBody;
    private ExprId _spineHead;
    private ExprId _spineTerm;
    private ExprId _binderType;
    private ExprId _binderBody;
    private NameId _levelListName;
    private NameId _binderName;
    private LevelId[] _levelListLevels = null!;
    private ExprId[] _instantiateArgs = null!;
    private TypeChecker _checker = null!;
    private int _cacheGeneration;
    private TypeChecker _localChecker = null!;
    private ExprId _localSort;
    private MethodInfo _pushLocal = null!;
    private MethodInfo _discardTermCaches = null!;
    private FieldInfo _fvarTypesField = null!;
    private PropertyInfo _localCapacity = null!;
    private object[] _localPushArgs = null!;
    private int _spineGeneration;

    [GlobalSetup]
    public void Setup()
    {
        _names = new NameTable();
        _levels = new LevelArena();
        _arena = new ExprArena(_levels, blockShift: 18);
        _checker = new TypeChecker(new Env(), _arena);
        _localChecker = new TypeChecker(new Env(), _arena);
        _localSort = _arena.Sort(LevelArena.Zero);
        _pushLocal = typeof(TypeChecker).GetMethod(
            "PushLocal", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("PushLocal method is missing.");
        _discardTermCaches = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        _fvarTypesField = typeof(TypeChecker).GetField(
            "_fvarTypes", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("_fvarTypes field is missing.");
        _localCapacity = typeof(List<ExprId>).GetProperty("Capacity")
            ?? throw new InvalidOperationException("List capacity property is missing.");
        _localPushArgs = [_localSort];

        _f = _arena.Const(_names.FromParts("f"), ReadOnlySpan<LevelId>.Empty);
        _arg = _arena.Const(_names.FromParts("c"), ReadOnlySpan<LevelId>.Empty);
        _spineHead = _arena.Const(_names.FromParts("spine"), ReadOnlySpan<LevelId>.Empty);
        _spineTerm = _spineHead;
        for (int i = 0; i < 8; i++)
            _spineTerm = _arena.App(_spineTerm, _arena.BVar((uint)(100_000 + i)));
        _binderType = _arena.Sort(LevelArena.Zero);
        _binderBody = _arena.BVar(0);
        _binderName = _names.FromParts("x");
        _arena.Lam(_binderName, _binderType, _binderBody);

        _levelListName = _names.FromParts("List");
        LevelId u = _levels.Param(_names.FromParts("u"));
        _levelListLevels = [u, _levels.Succ(u), _levels.Succ(_levels.Succ(u))];
        _arena.Const(_levelListName, _levelListLevels);

        // Two spines of equal size. The open one ends in a loose bound variable so that
        // substitution must walk it; the closed one cannot be affected and should be
        // returned untouched.
        ExprId open = _arena.BVar(0);
        ExprId closed = _arg;
        for (int i = 0; i < 10_000; i++)
        {
            open = _arena.App(_f, open);
            closed = _arena.App(_f, closed);
        }

        _openDeep = open;
        _closedDeep = closed;

        ExprId fvarOpen = _arena.FVar(0);
        for (int i = 0; i < 10_000; i++)
            fvarOpen = _arena.App(_f, fvarOpen);
        _fvarDeep = fvarOpen;

        // A shared application DAG exercises the memoized traversal without making the
        // benchmark itself cross the high-water release threshold. The larger retention case
        // is covered by the deterministic test, so this method measures the normal hot path.
        ExprId shared = _arena.App(_arena.BVar(0), _arena.BVar(2));
        for (int i = 0; i < 100_000; i++)
            shared = _arena.App(shared, shared);
        _sharedDag = shared;

        ExprId medium = _arena.App(_arena.BVar(0), _arena.BVar(2));
        for (int i = 0; i < 300_000; i++)
            medium = _arena.App(medium, medium);
        _mediumSharedDag = medium;
        _instantiateArgs = [_arg, _arg];
        _instantiateBody = _arena.App(_arena.BVar(0), _arena.BVar(1));
    }

    /// <summary>
    /// Block shift the construction benchmark builds with.
    /// </summary>
    /// <remarks>
    /// A real parameter rather than a literal. The arena's chunk size trades a larger allocation
    /// against fewer of them, and it is the sort of thing worth being able to sweep — expressing
    /// it as a BenchmarkDotNet parameter also makes the benchmark genuinely depend on instance
    /// state, which it should, rather than being a static method wearing an instance signature.
    /// </remarks>
    [Params(18)]
    public int BlockShift { get; set; } = 18;

    /// <summary>Construction of distinct nodes: the load path's throughput ceiling.</summary>
    [Benchmark(OperationsPerInvoke = N)]
    public int ConstructDistinctNodes()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels, blockShift: BlockShift);
        ExprId f = arena.Const(new NameId(0), ReadOnlySpan<LevelId>.Empty);

        for (int i = 0; i < N; i++)
            arena.App(f, arena.BVar((uint)i));

        return arena.Count;
    }

    /// <summary>Re-offering nodes that already exist: the intern-lookup path.</summary>
    [Benchmark(OperationsPerInvoke = N)]
    public int InternExistingNodes()
    {
        int last = 0;
        for (int i = 0; i < N; i++)
            last = (int)_arena.App(_f, _arena.BVar((uint)(i % 64))).Value;
        return last;
    }

    /// <summary>Re-offering one named binder that already exists: the binder-name hit path.</summary>
    [Benchmark(OperationsPerInvoke = N)]
    public int InternExistingBinders()
    {
        int last = 0;
        for (int i = 0; i < N; i++)
            last = (int)_arena.Lam(_binderName, _binderType, _binderBody).Value;
        return last;
    }

    /// <summary>Re-offering an existing universe-level list: the allocation-sensitive hit path.</summary>
    [Benchmark(OperationsPerInvoke = N)]
    public int InternExistingLevelLists()
    {
        int last = 0;
        for (int i = 0; i < N; i++)
            last = (int)_arena.Const(_levelListName, _levelListLevels).Value;
        return last;
    }

    /// <summary>
    /// Substitution over a 10,000-deep term with no loose variables. The cached loose-bvar
    /// range should make this constant time regardless of depth.
    /// </summary>
    [Benchmark]
    public ExprId InstantiateOverClosedSpine() => Subst.Instantiate1(_arena, _closedDeep, _arg);

    /// <summary>The same shape, but with a loose variable at the bottom, so it must walk.</summary>
    [Benchmark]
    public ExprId InstantiateOverOpenSpine() => Subst.Instantiate1(_arena, _openDeep, _arg);

    /// <summary>Memoized substitution over a large shared DAG.</summary>
    [Benchmark]
    public ExprId InstantiateOverSharedDag() => Subst.Instantiate(_arena, _sharedDag, _instantiateArgs);

    /// <summary>Single-argument substitution without the former one-element array allocation.</summary>
    [Benchmark(OperationsPerInvoke = 128)]
    public ExprId Instantiate1SteadyState()
    {
        ExprId result = default;
        for (int i = 0; i < 128; i++)
            result = Subst.Instantiate1(_arena, _instantiateBody, _arg);
        return result;
    }

    /// <summary>Two-argument substitution without temporary argument storage.</summary>
    [Benchmark(OperationsPerInvoke = 128)]
    public ExprId InstantiateTwoArgumentsSteadyState()
    {
        ExprId result = default;
        for (int i = 0; i < 128; i++)
            result = Subst.Instantiate(_arena, _instantiateBody, _instantiateArgs);
        return result;
    }

    /// <summary>Medium high-water substitution should trim without affecting the ordinary path.</summary>
    [Benchmark]
    public long InstantiateOverMediumSharedDag()
    {
        _ = Subst.Instantiate(_arena, _mediumSharedDag, _instantiateArgs);
        return Subst.RetainedBytes.TrackedBytes;
    }

    /// <summary>The cached free-variable range used to skip closed subtrees.</summary>
    [Benchmark]
    public uint MaxFVarPlus1OverDeepSpine() => _arena.MaxFVarPlus1(_fvarDeep);

    /// <summary>Miss-path cache bookkeeping over distinct inert terms.</summary>
    /// <remarks>
    /// Each invocation creates fresh applications so the dictionary insertion path is measured,
    /// not the much cheaper hit path. The default four-million ceiling is not reached by this
    /// characterization; eviction and resource-stop behavior are deterministic tests.
    /// </remarks>
    [Benchmark(OperationsPerInvoke = 1_000)]
    public int TypeCheckerCacheMissPath()
    {
        const int count = 1_000;
        int start = _cacheGeneration * count;
        int last = 0;
        for (int i = 0; i < count; i++)
        {
            ExprId term = _arena.App(_f, _arena.BVar((uint)(start + i)));
            last = (int)_checker.Whnf(term).Value;
        }

        _cacheGeneration++;
        return last;
    }

    /// <summary>Fresh short application spines exercise the former per-walk list allocation.</summary>
    [Benchmark(OperationsPerInvoke = 128)]
    public int TypeCheckerApplicationSpinePath()
    {
        int last = 0;
        for (int i = 0; i < 128; i++)
        {
            ExprId term = _spineHead;
            for (int arg = 0; arg < 8; arg++)
            {
                int id = checked(_spineGeneration++);
                term = _arena.App(term, _arena.BVar((uint)id));
            }

            last = (int)_checker.Whnf(term).Value;
        }

        return last;
    }

    /// <summary>Repeated cache-miss walks isolate spine storage from term construction.</summary>
    [Benchmark]
    public long TypeCheckerApplicationSpineSteadyState()
    {
        long before = GC.GetAllocatedBytesForCurrentThread();
        for (int i = 0; i < 128; i++)
        {
            _discardTermCaches.Invoke(_checker, null);
            _ = _checker.Whnf(_spineTerm);
        }

        return GC.GetAllocatedBytesForCurrentThread() - before;
    }

    /// <summary>Repeated ordinary local contexts should stay warm and allocation-free.</summary>
    [Benchmark(OperationsPerInvoke = 100)]
    public long TypeCheckerLocalContextSteadyState()
    {
        for (int iteration = 0; iteration < 100; iteration++)
        {
            for (int i = 0; i < 128; i++)
                _pushLocal.Invoke(_localChecker, _localPushArgs);
            _discardTermCaches.Invoke(_localChecker, null);
        }

        return LocalContextCapacity(_localChecker);
    }

    /// <summary>One pathological local context must not retain its full high-water array.</summary>
    [Benchmark]
    public long TypeCheckerLocalContextLargeHighWater()
    {
        var checker = new TypeChecker(new Env(), _arena);
        for (int i = 0; i < 100_000; i++)
            _pushLocal.Invoke(checker, _localPushArgs);
        _discardTermCaches.Invoke(checker, null);
        return LocalContextCapacity(checker);
    }

    private long LocalContextCapacity(TypeChecker checker)
    {
        object locals = _fvarTypesField.GetValue(checker)
            ?? throw new InvalidOperationException("_fvarTypes value is missing.");
        return (int)(_localCapacity.GetValue(locals)
            ?? throw new InvalidOperationException("local capacity value is missing."));
    }
}
