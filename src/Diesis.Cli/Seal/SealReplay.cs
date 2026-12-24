// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using Diesis.Cli.Compare;
using Diesis.Load;

namespace Diesis.Cli.Seal;

/// <summary>
/// One replay of an accepted file. Nothing here is installed in the checker that checked the
/// input. The driver reads no second copy, writes no manifest, and never calls its acceptance hook.
/// </summary>
internal sealed class SealReplay(ExportFile file, SealTrial trial) : CheckHost
{
    public ExportFile File => file;
    public SealTrial Trial => trial;
    public override TextWriter Out => TextWriter.Null;
    public override bool WantsReport => false;
    public override void Problem(string declaration, string reason) => trial.Unavailable(reason);
    public override void Accepted(ExportFile file, TypeChecker checker, IResourceBudget? budget)
        => throw new InvalidOperationException("A diagnostic replay must end at its own gate.");
}

/// <summary>
/// Direct dependencies in file order, restricted to the union of the requested definitions and
/// their users. One walk for all trials. A family is one record, including the stated rules.
/// </summary>
internal sealed class SealIndex(ExportSide side, HashSet<NameId> subjects, IResourceBudget? budget)
{
    public ExportFile File => side.File;
    public TermText Text { get; } = new(side, CompareOptions.DefaultWidth);
    public int[]?[] Edges { get; } = Build(side, subjects, budget);

    // As in --changed, a name the kernel can look up on its own counts as a
    // dependency of every later declaration. Include its entire family.
    private static HashSet<int> KnownToKernel(ExportSide side)
    {
        var known = new NameTable();
        CheckExport.NamesKnownToKernel(known);
        var ids = new NameId[known.Count];
        var declarations = new HashSet<int>();
        for (int i = 1; i < ids.Length; i++)
        {
            known.TryDecompose(new NameId(i), out NameId prefix, out string? text, out long number);
            ids[i] = text is null ? side.File.Names.Num(ids[prefix.Value], number)
                : side.File.Names.Str(ids[prefix.Value], text);
            if (side.Find(side.NameNumber(ids[i])) is >= 0 and int at)
                declarations.Add(side.Constants[at].Declaration);
        }
        return declarations;
    }

    private static int[]?[] Build(ExportSide side, HashSet<NameId> subjects, IResourceBudget? budget)
    {
        List<ExportedDeclaration> declarations = side.File.Declarations;
        var edges = new int[]?[declarations.Count];
        HashSet<int> known = KnownToKernel(side);
        int lastKnown = -1;
        bool started = false;
        var earlier = new List<int>();
        for (int i = 0; i < declarations.Count; i++)
        {
            budget?.Check("finding dependencies", i);
            bool subject = subjects.Contains(declarations[i].Name);
            if (started)
            {
                earlier.Clear();
                if (lastKnown >= 0) earlier.Add(lastKnown);
                foreach (int name in side.EverythingNamedBy(i))
                {
                    if (side.Find(name) is not (>= 0 and int at)) continue;
                    int j = side.Constants[at].Declaration;
                    if (j < i && edges[j] is not null) earlier.Add(j);
                }
            }
            if (subject || earlier.Count > 0)
            {
                edges[i] = [.. earlier];
                // Earlier such dependencies are already included through this one.
                if (known.Contains(i)) lastKnown = i;
            }
            started |= subject;
        }
        return edges;
    }
}

/// <summary>
/// Changes one definition to opaque with the same value. Checks a failed theorem's statement as
/// an assumption so its users can still be tried. A failed definition loses its body too, so
/// nothing downstream of that experiment counts as a definite break.
/// </summary>
internal sealed class SealTrial(SealIndex index, Env original, NameId subject, SealResult result) : DeclarationGate
{
    private enum State : byte { Unchanged, Affected, Uncertain, Missing }
    private readonly record struct Status(State State, int Cause);

    private readonly Status[] _status = new Status[index.Edges.Length];
    private TypeChecker _checker = null!;
    private int _current = -1;
    private int _stopAt = -1;

    public override void Attach(ExportFile file, Env env, TypeChecker tc) => _checker = tc;

    public override bool TryAdmit(ExportedDeclaration declaration)
    {
        int i = ++_current;
        bool seal = declaration.Name == subject;
        Status status = seal ? new(State.Affected, i) : default;
        if (index.Edges[i] is { } edges)
            foreach (int previous in edges)
                if (_status[previous].State > status.State) status = _status[previous];

        // A built-in can be consulted without an explicit reference.
        if (_stopAt >= 0) status = new(State.Missing, _stopAt);
        _status[i] = status;
        if (status.State == State.Missing)
        {
            result.Block(declaration, Cause(status));
            return true;
        }
        if (!seal && status.State != State.Unchanged) result.Dependents++;

        // The ordinary driver checks all family records, quotient constants and built-ins.
        if (declaration is ExportedInductive or ExportedQuot || _checker.IsReservedName(declaration.Name))
            return false;

        ConstantInfo c = original.Get(declaration.Name);
        if (seal)
        {
            _checker.AddDeclaration(ConstantKind.Opaque, c.Name, c.LevelParams, c.Type, c.Value, ReducibilityKind.Opaque);
            return true;
        }
        if (status.State == State.Unchanged)
        {
            // The very same terms and everything below them passed in the first run.
            _checker.AdmitVouched(c.Kind, c.Name, c.LevelParams, c.Type, c.Value, c.Reducibility, c.Height);
            Admitted++;
            return true;
        }

        try
        {
            _checker.AddDeclaration(c.Kind, c.Name, c.LevelParams, c.Type, c.Value, c.Reducibility, c.Height);
        }
        catch (TypeCheckException ex) when (c.Value is not null)
        {
            // Never let an ill-typed body enter even the diagnostic environment. If the
            // type itself fails, the driver's ordinary failure path marks it unavailable.
            _checker.AddDeclaration(ConstantKind.Axiom, c.Name, c.LevelParams, c.Type, null);
            result.Break(index, c, ex, status.State == State.Uncertain ? Cause(status) : null);
            if (c.Kind != ConstantKind.Theorem && status.State != State.Uncertain)
                _status[i] = new(State.Uncertain, i);
        }
        return true;
    }

    private NameId Cause(Status status) => index.File.Declarations[status.Cause].Name;

    public void Unavailable(string reason)
    {
        ExportedDeclaration d = index.File.Declarations[_current];
        // A failure outside the index (e.g. a budget exhausted on an unrelated
        // family) has no recorded edges by which to find all its users.
        if (_status[_current].State == State.Unchanged || _checker.IsReservedName(d.Name))
            _stopAt = _current;
        _status[_current] = new(State.Missing, _current);
        result.Unavailable(d, reason);
    }

    public override void Entered(ExportedDeclaration declaration) { }

    public override int Conclude(int kernelExit, string kernelLine, int checkedCount, int assumed, int failed, int declined, int notReached)
    {
        if (notReached != 0 || _current + 1 != _status.Length || failed > result.Missing || declined > result.Missing)
            throw new InvalidOperationException("The diagnostic replay did not account for all declarations.");
        return kernelExit == CheckExport.ExitAccepted && result.Passed ? CheckExport.ExitAccepted : CheckExport.ExitRefused;
    }
}
