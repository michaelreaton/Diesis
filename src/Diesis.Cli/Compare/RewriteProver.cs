// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Load;

namespace Diesis.Cli.Compare;

/// <summary>What the kernel said about an old and a new version of one declaration.</summary>
internal enum RewriteAnswer
{
    /// <summary>The kernel accepted a proof, by reflexivity, that the two are equal.</summary>
    Equal,

    /// <summary>The kernel rejected that proof.</summary>
    NotEqual,

    /// <summary>The kernel reached a limit first. Counted as not equal.</summary>
    Undecided,

    /// <summary>The two are not of a kind that can be put to the kernel. Counted as not equal.</summary>
    NotAsked,
}

/// <summary>
/// Asks the kernel whether the old version of a rewritten declaration is equal to the new one by
/// definition.
/// </summary>
/// <remarks>
/// <para>
/// The question is an ordinary declaration given to <see cref="TypeChecker.AddDeclaration"/>, the
/// same entry every declaration of a file goes through, in the environment of the new export. For
/// two types it is <c>fun (x : Old) => x</c> at the type <c>Old → New</c>. For two values of the
/// type T it is <c>fun (P : T → Prop) (h : P old) => h</c> at the type
/// <c>∀ P : T → Prop, P old → P new</c>, which is Leibniz's equality and needs no constant. The
/// kernel accepts either only if the two terms are well typed and equal by definition.
/// </para>
/// <para>
/// The old terms are read with the new export's constants, so the caller asks only when every
/// constant they name means in the new export what it meant in the old one.
/// </para>
/// </remarks>
internal sealed class RewriteProver
{
    private readonly TypeChecker _checker;
    private readonly ExportSide _old, _new;
    private readonly ExprArena _from, _to;
    private readonly long _steps;
    private readonly NameId _prefix;
    private long _asked;

    public RewriteProver(TypeChecker checker, ExportSide old, ExportSide @new, long steps)
    {
        _checker = checker;
        _old = old;
        _new = @new;
        _from = old.File.Exprs;
        _to = @new.File.Exprs;
        _steps = steps;
        _prefix = @new.File.Names.FromParts("diesis compare");
    }

    public RewriteAnswer Ask(ExportedDeclaration before, ExportedDeclaration after)
    {
        if (before.LevelParams.Length != after.LevelParams.Length) return RewriteAnswer.NotAsked;
        ExprId oldType, newType;
        ExprId? oldValue = null, newValue = null;
        switch (before, after)
        {
            case (ExportedAxiom b, ExportedAxiom a): (oldType, newType) = (b.Type, a.Type); break;
            case (ExportedTheorem b, ExportedTheorem a): (oldType, newType) = (b.Type, a.Type); break;
            case (ExportedDefinition b, ExportedDefinition a) when b.Safety == a.Safety:
                (oldType, newType, oldValue, newValue) = (b.Type, a.Type, b.Value, a.Value);
                break;
            case (ExportedOpaque b, ExportedOpaque a) when b.IsUnsafe == a.IsUnsafe:
                (oldType, newType, oldValue, newValue) = (b.Type, a.Type, b.Value, a.Value);
                break;
            default: return RewriteAnswer.NotAsked;
        }

        long previous = _checker.FuelPerDeclaration;
        _checker.FuelPerDeclaration = Math.Min(previous, _steps);
        try
        {
            var copied = new Dictionary<uint, ExprId>();
            if (Copy(oldType, before.LevelParams, after.LevelParams, copied) is not { } type) return RewriteAnswer.NotAsked;
            ExprId arrow = _to.Forall(NameId.Anonymous, type, newType);
            ExprId identity = _to.Lam(NameId.Anonymous, type, _to.BVar(0));
            _checker.AddDeclaration(ConstantKind.Definition, FreshName(), after.LevelParams, arrow, identity, ReducibilityKind.Opaque);

            if (oldValue is { } ov && newValue is { } nv)
            {
                if (Copy(ov, before.LevelParams, after.LevelParams, copied) is not { } value) return RewriteAnswer.NotAsked;
                ExprId predicate = _to.Forall(NameId.Anonymous, newType, _to.Sort(LevelArena.Zero));
                // The terms are closed, so they stand under the binders as they are.
                ExprId holdsOld = _to.App(_to.BVar(0), value);
                ExprId statement = _to.Forall(NameId.Anonymous, predicate,
                    _to.Forall(NameId.Anonymous, holdsOld, _to.App(_to.BVar(1), nv)));
                ExprId proof = _to.Lam(NameId.Anonymous, predicate, _to.Lam(NameId.Anonymous, holdsOld, _to.BVar(0)));
                _checker.AddDeclaration(ConstantKind.Theorem, FreshName(), after.LevelParams, statement, proof);
            }
            return RewriteAnswer.Equal;
        }
        catch (TypeCheckException)
        {
            return RewriteAnswer.NotEqual;
        }
        catch (BudgetExceededException)
        {
            return RewriteAnswer.Undecided;
        }
        finally
        {
            _checker.FuelPerDeclaration = previous;
        }
    }

    private NameId FreshName()
    {
        NameTable names = _new.File.Names;
        while (true)
        {
            NameId name = names.Num(_prefix, _asked++);
            if (_new.Find(_new.NameNumber(name)) < 0) return name;
        }
    }

    /// <summary>
    /// The old term in the new export's tables, or null when it names a constant or a universe
    /// parameter that is not there.
    /// </summary>
    private ExprId? Copy(ExprId root, NameId[] oldParams, NameId[] newParams, Dictionary<uint, ExprId> copied)
    {
        var stack = new Stack<ExprId>();
        stack.Push(root);
        while (stack.TryPeek(out ExprId e))
        {
            if (copied.ContainsKey(e.Value)) { stack.Pop(); continue; }
            ExprId a = default, b = default, c = default;
            bool ready = true;
            void Need(ExprId child, ref ExprId copy)
            {
                if (copied.TryGetValue(child.Value, out copy)) return;
                stack.Push(child);
                ready = false;
            }

            ExprKind kind = _from.Kind(e);
            switch (kind)
            {
                case ExprKind.App: Need(_from.AppFn(e), ref a); Need(_from.AppArg(e), ref b); break;
                case ExprKind.Lam:
                case ExprKind.ForallE: Need(_from.BindingDomain(e), ref a); Need(_from.BindingBody(e), ref b); break;
                case ExprKind.LetE: Need(_from.LetType(e), ref a); Need(_from.LetValue(e), ref b); Need(_from.LetBody(e), ref c); break;
                case ExprKind.Proj: Need(_from.ProjExpr(e), ref a); break;
            }
            if (!ready) continue;
            stack.Pop();

            ExprId copy;
            switch (kind)
            {
                case ExprKind.BVar: copy = _to.BVar(_from.BVarIndex(e)); break;
                case ExprKind.Sort:
                {
                    if (CopyLevel(_from.SortLevel(e), oldParams, newParams) is not { } level) return null;
                    copy = _to.Sort(level);
                    break;
                }
                case ExprKind.Const:
                {
                    if (NewName(_from.ConstName(e)) is not { } name) return null;
                    LevelId[] levels = _from.ConstLevels(e).ToArray();
                    for (int i = 0; i < levels.Length; i++)
                    {
                        if (CopyLevel(levels[i], oldParams, newParams) is not { } level) return null;
                        levels[i] = level;
                    }
                    copy = _to.Const(name, levels);
                    break;
                }
                case ExprKind.App: copy = _to.App(a, b); break;
                case ExprKind.Lam: copy = _to.Lam(NameId.Anonymous, a, b); break;
                case ExprKind.ForallE: copy = _to.Forall(NameId.Anonymous, a, b); break;
                case ExprKind.LetE: copy = _to.Let(NameId.Anonymous, a, b, c); break;
                case ExprKind.Proj:
                {
                    if (NewName(_from.ProjStruct(e)) is not { } name) return null;
                    copy = _to.Proj(name, _from.ProjIndex(e), a);
                    break;
                }
                case ExprKind.Lit:
                {
                    LiteralValue literal = _from.Literal(e);
                    copy = literal.Kind == LiteralKind.Str ? _to.StrLit(literal.Str!) : _to.NatLit(literal.AsBigInteger());
                    break;
                }
                default: return null;
            }
            copied.Add(e.Value, copy);
        }
        return copied[root.Value];
    }

    private NameId? NewName(NameId old)
        => _new.Find(_old.NameNumber(old)) is >= 0 and int at ? _new.Constants[at].Name : null;

    private LevelId? CopyLevel(LevelId root, NameId[] oldParams, NameId[] newParams)
    {
        LevelArena from = _from.Levels, to = _to.Levels;
        var copied = new Dictionary<int, LevelId>();
        var stack = new Stack<LevelId>();
        stack.Push(root);
        while (stack.TryPeek(out LevelId l))
        {
            if (copied.ContainsKey(l.Value)) { stack.Pop(); continue; }
            LevelKind kind = from.Kind(l);
            LevelId a = default, b = default;
            if (kind is LevelKind.Succ or LevelKind.Max or LevelKind.IMax)
            {
                bool ready = copied.TryGetValue(from.ChildA(l).Value, out a);
                if (!ready) stack.Push(from.ChildA(l));
                if (kind != LevelKind.Succ && !copied.TryGetValue(from.ChildB(l).Value, out b))
                {
                    stack.Push(from.ChildB(l));
                    ready = false;
                }
                if (!ready) continue;
            }
            stack.Pop();
            switch (kind)
            {
                case LevelKind.Zero: copied.Add(l.Value, LevelArena.Zero); break;
                case LevelKind.Succ: copied.Add(l.Value, to.Succ(a)); break;
                case LevelKind.Max: copied.Add(l.Value, to.MaxAsWritten(a, b)); break;
                case LevelKind.IMax: copied.Add(l.Value, to.IMaxAsWritten(a, b)); break;
                case LevelKind.Param:
                {
                    int place = Array.IndexOf(oldParams, from.ParamName(l));
                    if (place < 0) return null;
                    copied.Add(l.Value, to.Param(newParams[place]));
                    break;
                }
                default: return null;
            }
        }
        return copied[root.Value];
    }
}
