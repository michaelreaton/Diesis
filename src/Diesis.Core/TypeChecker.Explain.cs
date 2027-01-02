// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis;

internal sealed partial class TypeChecker
{
    /// <summary>Names the reduction rule that fired, for diagnostics.</summary>
    internal enum ReductionRule
    {
        Beta,
        Zeta,
        Delta,
        Iota,
        Projection,
        ProjectionAtHead,
        Quotient,
        NatLiteral,
        Stuck,
    }

    /// <summary>
    /// Performs a single reduction step and reports which rule fired.
    /// </summary>
    /// <remarks>
    /// Deliberately mirrors <see cref="Whnf"/>'s rule order rather than sharing code with it.
    /// Sharing would mean the diagnostic could only ever agree with the implementation; keeping
    /// them separate means a divergence between the two is itself informative.
    /// </remarks>
    private bool TryStep(ExprId e, out ExprId result, out ReductionRule rule)
    {
        result = default;
        rule = ReductionRule.Stuck;

        if (_a.Kind(e) == ExprKind.LetE)
        {
            result = Subst.Instantiate1(_a, _a.LetBody(e), _a.LetValue(e));
            rule = ReductionRule.Zeta;
            return true;
        }

        if (_a.Kind(e) == ExprKind.App)
        {
            using Spine spine = SpineOf(e);
            ExprId head = spine.Head;

            if (_a.Kind(head) == ExprKind.Lam && spine.Count > 0)
            {
                ExprId reduced = Subst.Instantiate1(_a, _a.BindingBody(head), spine[0]);
                result = Rebuild(reduced, in spine, 1);
                rule = ReductionRule.Beta;
                return true;
            }

            if (_a.Kind(head) == ExprKind.Proj && TryProj(head, out ExprId field))
            {
                result = Rebuild(field, in spine, 0);
                rule = ReductionRule.ProjectionAtHead;
                return true;
            }
        }

        if (TryIota(e, out result)) { rule = ReductionRule.Iota; return true; }
        if (TryProj(e, out result)) { rule = ReductionRule.Projection; return true; }
        if (TryQuot(e, out result)) { rule = ReductionRule.Quotient; return true; }
        if (TryNatOp(e, out result)) { rule = ReductionRule.NatLiteral; return true; }
        if (TryUnfoldHead(e, out result)) { rule = ReductionRule.Delta; return true; }

        return false;
    }

    /// <summary>
    /// Reduces step by step, recording each rule and the term it produced.
    /// </summary>
    /// <remarks>
    /// Built because inspecting a stuck term stopped being enough. A failure like
    /// <c>n - (m+1)</c> against <c>pred (n - m)</c> runs through half a dozen class
    /// projections and instances, every one of which is implemented; what is needed is not
    /// another hypothesis about which rule is missing but the point at which the chain
    /// actually stops.
    /// </remarks>
    public List<(ReductionRule Rule, ExprId Term)> ExplainWhnf(ExprId e, int maxSteps = 2000)
    {
        _a.RequireTerm(e);
        if (_runIdle) EndRun();
        var steps = new List<(ReductionRule, ExprId)>();
        ExprId current = e;

        for (int i = 0; i < maxSteps; i++)
        {
            if (!TryStep(current, out ExprId next, out ReductionRule rule))
                break;

            steps.Add((rule, next));
            current = next;
        }

        return steps;
    }
}
