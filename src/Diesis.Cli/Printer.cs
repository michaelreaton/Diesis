// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Text;

namespace Diesis.Cli;

/// <summary>
/// A compact term printer, for diagnostics only.
/// </summary>
/// <remarks>
/// Deliberately outside the kernel: nothing the kernel decides may depend on how a term
/// renders. Depth-limited, because a real proof term printed in full is a wall of syntax
/// that hides the difference it was meant to reveal.
/// </remarks>
internal sealed class Printer(ExprArena arena, NameTable names, int maxDepth = 14)
{
    private readonly ExprArena _a = arena;
    private readonly NameTable _n = names;

    public string Print(ExprId e)
    {
        var sb = new StringBuilder();
        Render(e, sb, maxDepth);
        return sb.ToString();
    }

    private void Render(ExprId e, StringBuilder sb, int depth)
    {
        if (depth <= 0) { sb.Append('…'); return; }

        switch (_a.Kind(e))
        {
            case ExprKind.BVar:
                sb.Append('#').Append(_a.BVarIndex(e));
                break;

            case ExprKind.FVar:
                sb.Append("?f").Append(_a.FVarId(e));
                break;

            case ExprKind.MVar:
                sb.Append("?m").Append(_a.MVarId(e));
                break;

            case ExprKind.Sort:
                sb.Append("Sort ").Append(_a.Levels.Format(_a.SortLevel(e), _n));
                break;

            case ExprKind.Const:
            {
                sb.Append(_n.Format(_a.ConstName(e)));
                ReadOnlySpan<LevelId> us = _a.ConstLevels(e);
                if (us.Length > 0)
                {
                    sb.Append(".{");
                    for (int i = 0; i < us.Length; i++)
                    {
                        if (i > 0) sb.Append(", ");
                        sb.Append(_a.Levels.Format(us[i], _n));
                    }
                    sb.Append('}');
                }
                break;
            }

            case ExprKind.App:
            {
                // Flattened, because nested binary applications are unreadable.
                var args = new List<ExprId>();
                ExprId head = e;
                while (_a.Kind(head) == ExprKind.App) { args.Add(_a.AppArg(head)); head = _a.AppFn(head); }
                args.Reverse();

                sb.Append('(');
                Render(head, sb, depth - 1);
                foreach (ExprId arg in args)
                {
                    sb.Append(' ');
                    Render(arg, sb, depth - 1);
                }
                sb.Append(')');
                break;
            }

            case ExprKind.Lam:
            case ExprKind.ForallE:
            {
                bool pi = _a.Kind(e) == ExprKind.ForallE;
                (string open, string close) = _a.Binder(e) switch
                {
                    BinderInfo.Implicit => ("{", "}"),
                    BinderInfo.StrictImplicit => ("⦃", "⦄"),
                    BinderInfo.InstImplicit => ("[", "]"),
                    _ => ("(", ")"),
                };

                sb.Append(pi ? "∀ " : "fun ").Append(open);
                sb.Append(NameOrUnderscore(_a.BinderName(e))).Append(" : ");
                Render(_a.BindingDomain(e), sb, depth - 1);
                sb.Append(close).Append(pi ? ", " : " => ");
                Render(_a.BindingBody(e), sb, depth - 1);
                break;
            }

            case ExprKind.LetE:
                sb.Append("let ").Append(NameOrUnderscore(_a.BinderName(e))).Append(" : ");
                Render(_a.LetType(e), sb, depth - 1);
                sb.Append(" := ");
                Render(_a.LetValue(e), sb, depth - 1);
                sb.Append("; ");
                Render(_a.LetBody(e), sb, depth - 1);
                break;

            case ExprKind.Lit:
            {
                LiteralValue lit = _a.Literal(e);
                if (lit.Kind == LiteralKind.Nat) sb.Append(lit.AsBigInteger());
                else sb.Append('"').Append(lit.Str).Append('"');
                break;
            }

            case ExprKind.Proj:
                Render(_a.ProjExpr(e), sb, depth - 1);
                sb.Append('.').Append(_a.ProjIndex(e));
                break;

            default:
                sb.Append("<?>");
                break;
        }
    }

    private string NameOrUnderscore(NameId n) => n.IsAnonymous ? "_" : _n.Format(n);
}
