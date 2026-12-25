// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>What the loop over the declarations of a file asks before and after each of them.</summary>
internal abstract class DeclarationGate
{
    /// <summary>Declarations admitted on the word of an earlier run, without being checked.</summary>
    public int Admitted { get; protected set; }

    /// <summary>Called once the export is read and before anything is checked.</summary>
    public abstract void Attach(ExportFile file, Env env, TypeChecker tc);

    /// <summary>True when the declaration was admitted; false when the caller must check it.</summary>
    public abstract bool TryAdmit(ExportedDeclaration declaration);

    /// <summary>Called after a declaration is in the environment, checked or not.</summary>
    public abstract void Entered(ExportedDeclaration declaration);

    /// <summary>Called at the end of the run with its result; returns the exit status.</summary>
    public abstract int Conclude(
        int kernelExit, string kernelLine, int checkedCount, int assumed, int failed, int declined, int notReached);
}

/// <summary>
/// A check of a part of an export, in which the caller says which declarations are known to be
/// valid (<c>--changed</c>), or of a whole one that is read from a stream.
/// </summary>
/// <remarks>
/// Given to one run by <see cref="CheckHost.Part"/>. Definitions, theorems, opaque constants and
/// axioms that are vouched for are admitted without a check. Inductive and quotient declarations and
/// the built-ins are always checked, because what the kernel derives from them is not on record.
/// </remarks>
internal sealed class PartialCheck(Func<Stream> open, IReadOnlyList<bool>? vouched)
{
    public Stream Open() => open();

    /// <summary>Whether the lines are a selection. Whoever selects has seen that the export's numbers are consecutive.</summary>
    public bool IsExcerpt => vouched is not null;

    public DeclarationGate? NewGate(TextWriter report) => vouched is null ? null : new VouchedDeclarations(this, vouched, report);

    /// <summary>Whether the lines were read and the kernel was given the first declaration.</summary>
    public bool Reached { get; private set; }

    /// <summary>Declarations that the last run checked, and those it admitted without.</summary>
    public (int Checked, int Admitted) Counts { get; private set; }

    private sealed class VouchedDeclarations(PartialCheck part, IReadOnlyList<bool> vouched, TextWriter report) : DeclarationGate
    {
        private TypeChecker? _tc;
        private int _next;

        public override void Attach(ExportFile file, Env env, TypeChecker tc)
        {
            if (file.Declarations.Count != vouched.Count)
                throw new InvalidOperationException("The selected lines hold another number of declarations than were selected.");
            _tc = tc;
            part.Reached = true;
        }

        public override bool TryAdmit(ExportedDeclaration declaration)
        {
            if (!vouched[_next++] || _tc!.IsReservedName(declaration.Name)) return false;
            switch (declaration)
            {
                case ExportedTheorem thm:
                    _tc.AdmitVouched(ConstantKind.Theorem, thm.Name, thm.LevelParams, thm.Type, thm.Value, ReducibilityKind.Regular, null);
                    break;
                case ExportedDefinition def:
                    _tc.AdmitVouched(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value,
                        CheckExport.ReducibilityOf(def.Hints), CheckExport.HeightOf(def.Hints));
                    break;
                case ExportedOpaque op:
                    _tc.AdmitVouched(ConstantKind.Opaque, op.Name, op.LevelParams, op.Type, op.Value, ReducibilityKind.Opaque, null);
                    break;
                case ExportedAxiom ax:
                    _tc.AdmitVouched(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null, ReducibilityKind.Regular, null);
                    break;
                default:
                    return false;
            }
            Admitted++;
            return true;
        }

        public override void Entered(ExportedDeclaration declaration) { }

        public override int Conclude(
            int kernelExit, string kernelLine, int checkedCount, int assumed, int failed, int declined, int notReached)
        {
            part.Counts = (vouched.Count - Admitted, Admitted);
            report.WriteLine(kernelLine);
            return kernelExit;
        }
    }
}
