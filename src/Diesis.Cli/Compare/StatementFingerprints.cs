// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using Diesis.Load;

namespace Diesis.Cli.Compare;

/// <summary>
/// The statement fingerprints the gate would give to a few constants of a file, each computed
/// from the declarations it covers and not from the whole file.
/// </summary>
internal sealed class StatementFingerprints(ExportSide side)
{
    private readonly Fingerprinter _fingerprints = new(side.File, sparse: true);
    private readonly HashSet<int> _recorded = [];

    public StatementFingerprints(ExportFile file) : this(new ExportSide(file, new StructuralNumbers()))
    {
    }

    /// <summary>The fingerprint of a constant's statement, or null when the file has no such constant.</summary>
    public Fingerprint? Of(NameId name)
        => side.Find(side.NameNumber(name)) is >= 0 and int constant ? Of(constant) : null;

    /// <summary>The same for a constant by its place in <see cref="ExportSide.Constants"/>.</summary>
    public Fingerprint Of(int constant)
    {
        // A declaration names earlier ones only, so file order records what each needs before it.
        var needed = new SortedSet<int>();
        var stack = new Stack<int>();
        stack.Push(side.Constants[constant].Declaration);
        while (stack.TryPop(out int d))
            if (!_recorded.Contains(d) && needed.Add(d))
                foreach (int name in side.EverythingNamedBy(d))
                    if (side.Find(name) is >= 0 and int at) stack.Push(side.Constants[at].Declaration);

        foreach (int d in needed)
        {
            ExportedDeclaration declaration = side.File.Declarations[d];
            _fingerprints.Record(declaration, _fingerprints.OfDeclaration(declaration));
            _recorded.Add(d);
        }
        return _fingerprints.OfStatement(side.Constants[constant].LevelParams, side.Constants[constant].Type);
    }
}
