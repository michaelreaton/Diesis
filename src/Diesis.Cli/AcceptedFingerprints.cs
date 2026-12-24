// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// The statement fingerprints of a file whose every declaration was accepted, on several threads.
/// They are the ones a <see cref="Fingerprinter"/> gives that recorded the file in order.
/// </summary>
/// <remarks>
/// <para>
/// A statement's fingerprint covers the declarations its type names, and those that they name.
/// Only these are hashed, and of the rest only the names are counted. The built-ins that a literal
/// stands for are always among them, because a fingerprint can cover them without naming them.
/// </para>
/// <para>
/// The declarations are hashed in layers: each after all it names, and after every earlier
/// built-in. Within a layer none needs another, so the threads share it. What they found is
/// recorded between the layers, when none of them runs.
/// </para>
/// </remarks>
internal sealed class AcceptedFingerprints
{
    private readonly ExportFile _file;
    private readonly int _workers;
    private readonly Fingerprinter[] _fingerprinters;
    private readonly Dictionary<int, int> _placeOf = [];

    public AcceptedFingerprints(ExportFile file, int workers)
    {
        _file = file;
        _workers = workers;
        for (int place = 0; place < file.Declarations.Count; place++)
            foreach (int name in Fingerprinter.NamesOf(file.Declarations[place]))
                _placeOf.TryAdd(name, place);
        _fingerprinters = Fingerprinter.ForWorkers(file, _placeOf, workers);
    }

    /// <summary>The names the file declares.</summary>
    public int NameCount => _placeOf.Count;

    /// <summary>The fingerprints of statements, in the order given.</summary>
    /// <param name="positional">For each, whether it is wanted in version 2.</param>
    public Fingerprint[] Of(IReadOnlyList<(NameId[] LevelParams, ExprId Type, bool Positional)> statements)
    {
        if (statements.Count == 0) return [];
        HashWhatTheyCover(statements);
        var result = new Fingerprint[statements.Count];
        SharedWork.Run(statements.Count, _workers, (worker, i) =>
        {
            (NameId[] levelParams, ExprId type, bool positional) = statements[i];
            result[i] = positional
                ? _fingerprinters[worker].OfPositionalStatement(levelParams, type)
                : _fingerprinters[worker].OfStatement(levelParams, type);
        });
        return result;
    }

    private void HashWhatTheyCover(IReadOnlyList<(NameId[] LevelParams, ExprId Type, bool Positional)> statements)
    {
        var walkers = new NameWalker[_workers];
        for (int w = 0; w < _workers; w++) walkers[w] = new NameWalker(_file.Exprs);

        // What each declaration names, for all that a statement leads to.
        var names = new int[]?[_file.Declarations.Count];
        var reached = new bool[names.Length];
        var frontier = new List<int>();
        void Reach(int name)
        {
            if (!_placeOf.TryGetValue(name, out int place) || reached[place]) return;
            reached[place] = true;
            frontier.Add(place);
        }

        var builtins = new List<int>();
        foreach (NameId builtin in _fingerprinters[0].LiteralBuiltins)
        {
            Reach(builtin.Value);
            if (_placeOf.TryGetValue(builtin.Value, out int place) && !builtins.Contains(place)) builtins.Add(place);
        }

        var inTypes = new int[statements.Count][];
        SharedWork.Run(inTypes.Length, _workers, (worker, i) => inTypes[i] = walkers[worker].In([statements[i].Type]));
        foreach (int[] list in inTypes)
            foreach (int name in list) Reach(name);

        while (frontier.Count != 0)
        {
            List<int> wave = frontier;
            frontier = [];
            SharedWork.Run(wave.Count, _workers, (worker, i) =>
                names[wave[i]] = walkers[worker].In(Fingerprinter.TermsOf(_file.Declarations[wave[i]])));
            foreach (int place in wave)
                foreach (int name in names[place]!) Reach(name);
        }

        var layers = new List<List<int>>();
        var layerOf = new int[names.Length];
        for (int place = 0; place < names.Length; place++)
        {
            if (names[place] is not { } named) continue;
            int layer = 0;
            foreach (int name in named)
                if (_placeOf.TryGetValue(name, out int before) && before < place && layerOf[before] >= layer)
                    layer = layerOf[before] + 1;
            foreach (int before in builtins)
                if (before < place && layerOf[before] >= layer)
                    layer = layerOf[before] + 1;
            layerOf[place] = layer;
            if (layer == layers.Count) layers.Add([]);
            layers[layer].Add(place);
        }

        foreach (List<int> layer in layers)
        {
            var found = new (Fingerprint Declaration, Fingerprinter.Cone Literals)[layer.Count];
            SharedWork.Run(layer.Count, _workers, (worker, i) =>
                found[i] = _fingerprinters[worker].OfDeclarationAt(_file.Declarations[layer[i]], layer[i]));
            for (int i = 0; i < found.Length; i++)
                _fingerprinters[0].Record(_file.Declarations[layer[i]], found[i].Declaration, found[i].Literals);
        }
    }

    /// <summary>The names a fingerprint covers by reference: of constants and of projected structures.</summary>
    private sealed class NameWalker(ExprArena a)
    {
        private HashSet<uint> _seen = [];
        private readonly HashSet<int> _found = [];
        private readonly Stack<ExprId> _stack = new();

        public int[] In(IEnumerable<ExprId> terms)
        {
            foreach (ExprId term in terms) _stack.Push(term);
            while (_stack.TryPop(out ExprId e))
            {
                if (!_seen.Add(e.Value)) continue;
                switch (a.Kind(e))
                {
                    case ExprKind.Const:
                        _found.Add(a.ConstName(e).Value);
                        break;
                    case ExprKind.App:
                        _stack.Push(a.AppFn(e));
                        _stack.Push(a.AppArg(e));
                        break;
                    case ExprKind.Lam:
                    case ExprKind.ForallE:
                        _stack.Push(a.BindingDomain(e));
                        _stack.Push(a.BindingBody(e));
                        break;
                    case ExprKind.LetE:
                        _stack.Push(a.LetType(e));
                        _stack.Push(a.LetValue(e));
                        _stack.Push(a.LetBody(e));
                        break;
                    case ExprKind.Proj:
                        _found.Add(a.ProjStruct(e).Value);
                        _stack.Push(a.ProjExpr(e));
                        break;
                }
            }

            int[] names = [.. _found];
            _found.Clear();
            // Clearing a set costs as much as the largest one it has held.
            if (_seen.Capacity > 1 << 14) _seen = [];
            else _seen.Clear();
            return names;
        }
    }
}
