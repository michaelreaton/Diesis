// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Cli.Compare;

/// <summary>
/// Writes a term much as Lean would, up to a number of characters. For people only: no answer
/// of the comparison is read off it.
/// </summary>
/// <remarks>
/// Bound variables have names, implicit arguments and the types of a function's variables are left
/// out, and a few operators are infix.
/// <see cref="Write"/> with <c>full</c> leaves nothing out, for two terms that read the same
/// otherwise. A term with n nested parts needs more than n characters, so the depth of the walk
/// is held to the width as well; a very large width still cannot overrun the stack, because the
/// walk stops where the stack does.
/// </remarks>
internal sealed class TermText(ExportSide side, int width)
{
    private readonly ExprArena _a = side.File.Exprs;
    private readonly NameTable _n = side.File.Names;
    private readonly Dictionary<int, string> _names = [];

    private StringBuilder _out = new();
    private Scope _scope = new();
    private bool _full, _cut;
    private int _depth;

    // How tightly the text around a term binds, by Lean's own numbers.
    private const int Loose = 0, ArrowLeft = 26, Tightest = 1024;

    /// <summary>The text, and whether it is all of the term.</summary>
    public (string Text, bool Whole) Write(ExprId term, Scope scope, bool full)
    {
        _out = new StringBuilder();
        _scope = scope;
        _full = full;
        _cut = false;
        _depth = 0;
        int outside = scope.Count;
        Term(term, Loose);
        scope.Leave(outside);
        return (_cut ? _out.ToString() + "…" : _out.ToString(), !_cut);
    }

    /// <summary>Enters a binder and returns the name it goes by below it.</summary>
    public string Enter(ExprId binder, Scope scope)
    {
        NameId name = _a.BinderName(binder);
        string text = name.IsAnonymous ? "x" : NameText(name);
        // What a macro adds to keep its names apart says nothing to a reader.
        int macro = text.IndexOf("._@", StringComparison.Ordinal);
        return scope.Add(macro > 0 ? text[..macro] : text);
    }

    private void Put(string text)
    {
        if (_cut) return;
        int room = width - _out.Length;
        if (text.Length <= room) { _out.Append(text); return; }
        if (room > 0 && char.IsHighSurrogate(text[room - 1])) room--;
        _out.Append(text, 0, room);
        _cut = true;
    }

    private string NameText(NameId name)
    {
        if (!_names.TryGetValue(name.Value, out string? text))
            _names.Add(name.Value, text = SafeText.Name(_n, name));
        return text;
    }

    private void Term(ExprId e, int around)
    {
        if (_cut) return;
        if (_depth >= width || !RuntimeHelpers.TryEnsureSufficientExecutionStack())
        {
            _cut = true;
            return;
        }
        _depth++;
        switch (_a.Kind(e))
        {
            case ExprKind.BVar:
            {
                long at = _scope.Count - 1 - (long)_a.BVarIndex(e);
                Put(at >= 0 ? _scope[(int)at] : string.Create(CultureInfo.InvariantCulture, $"#{_a.BVarIndex(e)}"));
                break;
            }
            case ExprKind.Sort: Sort(_a.SortLevel(e), around); break;
            case ExprKind.Const: Constant(e); break;
            case ExprKind.App: Application(e, around); break;
            case ExprKind.Lam:
            case ExprKind.ForallE:
            case ExprKind.LetE: Binders(e, around); break;
            case ExprKind.Lit: Literal(_a.Literal(e)); break;
            case ExprKind.Proj:
                Term(_a.ProjExpr(e), Tightest);
                Put(string.Create(CultureInfo.InvariantCulture, $".{(long)_a.ProjIndex(e) + 1}"));
                break;
            default: Put("?"); break;
        }
        _depth--;
    }

    private void Literal(LiteralValue literal)
    {
        if (literal.Kind == LiteralKind.Str)
        {
            string s = literal.Str!;
            // No more of it than can be shown is looked at.
            string start = s.Length > width ? s[..width] : s;
            Put("\"" + SafeText.Of(start.Replace("\\", "\\\\", StringComparison.Ordinal)
                .Replace("\"", "\\\"", StringComparison.Ordinal).Replace("\n", "\\n", StringComparison.Ordinal)) + "\"");
            if (s.Length > width) _cut = true;
            return;
        }
        BigInteger value = literal.AsBigInteger();
        // A digit is worth more than three bits, so this many bits cannot fit either.
        long bits = value.GetBitLength();
        Put(bits / 4 > width
            ? string.Create(CultureInfo.InvariantCulture, $"<a number of {bits} bits>")
            : value.ToString(CultureInfo.InvariantCulture));
    }

    private void Constant(ExprId e)
    {
        Put((_full ? "@" : "") + NameText(_a.ConstName(e)));
        ReadOnlySpan<LevelId> levels = _a.ConstLevels(e);
        if (!_full || levels.Length == 0) return;
        Put(".{");
        for (int i = 0; i < levels.Length && !_cut; i++)
        {
            if (i > 0) Put(", ");
            Level(levels[i]);
        }
        Put("}");
    }

    private void Sort(LevelId level, int around)
    {
        LevelArena levels = _a.Levels;
        if (levels.IsZero(level)) { Put("Prop"); return; }
        if (levels.Kind(level) == LevelKind.Succ && levels.IsZero(levels.ChildA(level))) { Put("Type"); return; }
        bool paren = around >= Tightest;
        if (paren) Put("(");
        bool type = levels.Kind(level) == LevelKind.Succ;
        Put(type ? "Type " : "Sort ");
        Level(type ? levels.ChildA(level) : level);
        if (paren) Put(")");
    }

    private void Level(LevelId level)
    {
        if (_cut) return;
        if (_depth >= width || !RuntimeHelpers.TryEnsureSufficientExecutionStack()) { _cut = true; return; }
        LevelArena levels = _a.Levels;
        long added = 0;
        while (levels.Kind(level) == LevelKind.Succ) { level = levels.ChildA(level); added++; }
        _depth++;
        switch (levels.Kind(level))
        {
            case LevelKind.Zero:
                Put(added.ToString(CultureInfo.InvariantCulture));
                added = 0;
                break;
            case LevelKind.Max:
            case LevelKind.IMax:
                Put(levels.Kind(level) == LevelKind.Max ? "(max " : "(imax ");
                Level(levels.ChildA(level));
                Put(" ");
                Level(levels.ChildB(level));
                Put(")");
                break;
            case LevelKind.Param: Put(NameText(levels.ParamName(level))); break;
            default: Put("?"); break;
        }
        if (added > 0) Put(string.Create(CultureInfo.InvariantCulture, $"+{added}"));
        _depth--;
    }

    private void Binders(ExprId e, int around)
    {
        bool paren = around > Loose;
        if (paren) Put("(");
        int before = _scope.Count;
        ExprKind last = ExprKind.BVar;
        while (!_cut)
        {
            ExprKind kind = _a.Kind(e);
            if (kind == ExprKind.LetE)
            {
                if (last == ExprKind.Lam) Put(" => ");
                else if (last == ExprKind.ForallE) Put(", ");
                string local = Enter(e, _scope);
                _scope.Hide();
                Put("let " + local + " : ");
                Term(_a.LetType(e), Loose);
                Put(" := ");
                Term(_a.LetValue(e), Loose);
                Put("; ");
                _scope.Show();
                e = _a.LetBody(e);
                last = kind;
                continue;
            }

            if (kind is not (ExprKind.Lam or ExprKind.ForallE)) break;
            if (kind == ExprKind.ForallE && !_a.UsesBVar0(_a.BindingBody(e)) && _a.Binder(e) == BinderInfo.Default)
            {
                if (last == ExprKind.Lam) Put(" => ");
                else if (last == ExprKind.ForallE) Put(", ");
                Term(_a.BindingDomain(e), ArrowLeft);
                Put(" → ");
                _scope.AddUnused();
                last = ExprKind.LetE;   // nothing separates an arrow from what follows it
            }
            else
            {
                if (last == ExprKind.Lam && kind == ExprKind.ForallE) Put(" => ");
                else if (last == ExprKind.ForallE && kind == ExprKind.Lam) Put(", ");
                Put(last == kind ? " " : kind == ExprKind.Lam ? "fun " : "∀ ");
                (string open, string close) = _a.Binder(e) switch
                {
                    BinderInfo.Implicit => ("{", "}"),
                    BinderInfo.StrictImplicit => ("⦃", "⦄"),
                    BinderInfo.InstImplicit => ("[", "]"),
                    _ => ("(", ")"),
                };
                string name = Enter(e, _scope);
                if (kind == ExprKind.Lam && !_full)
                {
                    // Lean leaves out the type of a function's variable too.
                    Put(_a.Binder(e) == BinderInfo.Default ? name : open + name + close);
                }
                else
                {
                    Put(open + name + " : ");
                    // The variable is not in scope in its own type.
                    _scope.Hide();
                    Term(_a.BindingDomain(e), Loose);
                    _scope.Show();
                    Put(close);
                }
                last = kind;
            }
            e = _a.BindingBody(e);
        }
        if (last == ExprKind.Lam) Put(" => ");
        else if (last == ExprKind.ForallE) Put(", ");
        Term(e, Loose);
        _scope.Leave(before);
        if (paren) Put(")");
    }

    /// <summary>An operator with its number of arguments and the place of its first operand.</summary>
    private readonly record struct Operator(string Sign, int Arguments, int First, int Level, int Left, int Right);

    private static Operator? OperatorOf(string name) => name switch
    {
        "Eq" => new(" = ", 3, 1, 50, 51, 51),
        "Ne" => new(" ≠ ", 3, 1, 50, 51, 51),
        "Iff" => new(" ↔ ", 2, 0, 20, 21, 21),
        "And" => new(" ∧ ", 2, 0, 35, 36, 35),
        "Or" => new(" ∨ ", 2, 0, 30, 31, 30),
        "LE.le" => new(" ≤ ", 4, 2, 50, 51, 51),
        "LT.lt" => new(" < ", 4, 2, 50, 51, 51),
        "GE.ge" => new(" ≥ ", 4, 2, 50, 51, 51),
        "GT.gt" => new(" > ", 4, 2, 50, 51, 51),
        "HAdd.hAdd" => new(" + ", 6, 4, 65, 65, 66),
        "HSub.hSub" => new(" - ", 6, 4, 65, 65, 66),
        "HAppend.hAppend" => new(" ++ ", 6, 4, 65, 65, 66),
        "HMul.hMul" => new(" * ", 6, 4, 70, 70, 71),
        "HDiv.hDiv" => new(" / ", 6, 4, 70, 70, 71),
        "HMod.hMod" => new(" % ", 6, 4, 70, 70, 71),
        "HPow.hPow" => new(" ^ ", 6, 4, 75, 76, 75),
        "List.cons" => new(" :: ", 3, 1, 67, 68, 67),
        _ => null,
    };

    private void Application(ExprId e, int around)
    {
        var args = new List<ExprId>();
        ExprId head = e;
        while (_a.Kind(head) == ExprKind.App) { args.Add(_a.AppArg(head)); head = _a.AppFn(head); }
        args.Reverse();

        if (!_full && _a.Kind(head) == ExprKind.Const)
        {
            string name = NameText(_a.ConstName(head));
            if (OperatorOf(name) is { } op && args.Count == op.Arguments)
            {
                bool wrap = around > op.Level;
                if (wrap) Put("(");
                Term(args[op.First], op.Left);
                Put(op.Sign);
                Term(args[op.First + 1], op.Right);
                if (wrap) Put(")");
                return;
            }
            if (name == "OfNat.ofNat" && args.Count == 3)
            {
                Term(args[1], around);
                return;
            }
            if (name == "Not" && args.Count == 1)
            {
                bool wrap = around > 75;
                if (wrap) Put("(");
                Put("¬");
                Term(args[0], 75);
                if (wrap) Put(")");
                return;
            }
            if (name == "Exists" && args.Count == 2 && _a.Kind(args[1]) == ExprKind.Lam)
            {
                if (around > Loose) Put("(");
                int before = _scope.Count;
                Put("∃ " + Enter(args[1], _scope) + ", ");
                Term(_a.BindingBody(args[1]), Loose);
                _scope.Leave(before);
                if (around > Loose) Put(")");
                return;
            }
        }

        List<bool>? hidden = _full ? null : HiddenArguments(head, args.Count);
        bool shown = _full || hidden is null || hidden.Count < args.Count || hidden.Contains(false);
        bool paren = shown && around >= Tightest;
        if (paren) Put("(");
        Term(head, Tightest);
        for (int i = 0; i < args.Count && !_cut; i++)
        {
            if (hidden is not null && i < hidden.Count && hidden[i]) continue;
            Put(" ");
            Term(args[i], Tightest);
        }
        if (paren) Put(")");
    }

    /// <summary>Which arguments of a constant Lean would fill in by itself, by the constant's own type.</summary>
    private List<bool>? HiddenArguments(ExprId head, int count)
    {
        if (_a.Kind(head) != ExprKind.Const || side.Find(side.NameNumber(_a.ConstName(head))) is not (>= 0 and int at)) return null;
        var hidden = new List<bool>();
        ExprId type = side.Constants[at].Type;
        while (hidden.Count < count && _a.Kind(type) == ExprKind.ForallE)
        {
            hidden.Add(_a.Binder(type) != BinderInfo.Default);
            type = _a.BindingBody(type);
        }
        return hidden;
    }
}
