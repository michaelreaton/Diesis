// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Cli.Compare;

/// <summary>Two texts that show where an old and a new term differ.</summary>
/// <param name="Part">What the texts are of: the value, the statement, or the part of it that differs.</param>
internal sealed record TextPair(string Part, string Before, string After);

/// <summary>Finds and writes the difference between a term of the old export and one of the new.</summary>
internal sealed class TermDifference(ExportSide old, ExportSide @new, int width)
{
    private readonly TermText _oldText = new(old, width), _newText = new(@new, width);

    /// <summary>
    /// The two terms in full when both fit, and otherwise the smallest part around everything
    /// that differs. Null when the terms are the same.
    /// </summary>
    public TextPair? Between(string part, ExprId before, ExprId after)
    {
        if (Same(before, after)) return null;
        Scope oldScope = new(), newScope = new();
        for (int full = 0; full < 2; full++)
        {
            (string b, bool wholeB) = _oldText.Write(before, oldScope, full == 1);
            (string a, bool wholeA) = _newText.Write(after, newScope, full == 1);
            if (wholeB && wholeA && a != b) return new TextPair(part, b, a);
        }

        bool moved = Narrow(ref before, ref after, oldScope, newScope);
        string where = moved ? part + ", where it differs" : part;
        string shownBefore = "", shownAfter = "";
        for (int full = 0; full < 2; full++)
        {
            (shownBefore, _) = _oldText.Write(before, oldScope, full == 1);
            (shownAfter, _) = _newText.Write(after, newScope, full == 1);
            if (shownBefore != shownAfter) return new TextPair(where, shownBefore, shownAfter);
        }
        return new TextPair(where + " past the width shown (--width)", shownBefore, shownAfter);
    }

    public string New(ExprId term) => _newText.Write(term, new Scope(), full: false).Text;

    private bool Same(ExprId before, ExprId after) => old.TermNumber(before) == @new.TermNumber(after);

    /// <summary>Steps into the one part that differs for as long as there is only one.</summary>
    private bool Narrow(ref ExprId before, ref ExprId after, Scope oldScope, Scope newScope)
    {
        ExprArena o = old.File.Exprs, n = @new.File.Exprs;
        bool moved = false;
        while (o.Kind(before) == n.Kind(after))
        {
            (ExprId, ExprId)? only = null;
            int differing = 0;
            bool under = false;
            void Part(ExprId b, ExprId a, bool body = false)
            {
                if (Same(b, a)) return;
                differing++;
                only = (b, a);
                under = body;
            }

            switch (o.Kind(before))
            {
                case ExprKind.App:
                {
                    (ExprId headB, List<ExprId> argsB) = Spine(o, before);
                    (ExprId headA, List<ExprId> argsA) = Spine(n, after);
                    if (argsB.Count != argsA.Count || !Same(headB, headA)) return moved;
                    for (int i = 0; i < argsB.Count; i++) Part(argsB[i], argsA[i]);
                    break;
                }
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    Part(o.BindingDomain(before), n.BindingDomain(after));
                    Part(o.BindingBody(before), n.BindingBody(after), body: true);
                    break;
                case ExprKind.LetE:
                    Part(o.LetType(before), n.LetType(after));
                    Part(o.LetValue(before), n.LetValue(after));
                    Part(o.LetBody(before), n.LetBody(after), body: true);
                    break;
                case ExprKind.Proj:
                    if (o.ProjIndex(before) != n.ProjIndex(after)
                        || old.NameNumber(o.ProjStruct(before)) != @new.NameNumber(n.ProjStruct(after))) return moved;
                    Part(o.ProjExpr(before), n.ProjExpr(after));
                    break;
            }
            if (differing != 1) return moved;
            if (under)
            {
                _oldText.Enter(before, oldScope);
                _newText.Enter(after, newScope);
            }
            (before, after) = only!.Value;
            moved = true;
        }
        return moved;
    }

    private static (ExprId Head, List<ExprId> Args) Spine(ExprArena a, ExprId e)
    {
        var args = new List<ExprId>();
        while (a.Kind(e) == ExprKind.App) { args.Add(a.AppArg(e)); e = a.AppFn(e); }
        return (e, args);
    }
}
