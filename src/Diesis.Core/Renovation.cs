// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis;

// The fresh arguments are shared by the two terms. Only continue if
// applying through the major premise actually exposed an iota step.
// The unit-like memo lives for one comparison, in one store and scope.
public sealed partial class TypeChecker
{
    private bool TryPartialRecursor(ExprId s, ExprId t)
    {
        ExprId head = SpineHead(s, out int count);
        if (_a.Kind(head) != ExprKind.Const || FindRecursor(_a.ConstName(head)) is not { } rec
            || count >= rec.Arity || (!rec.IsK && !TryEtaStructureConstructor(rec.InductiveName, out _)))
            return false;
        uint scope = _scopeTop;
        try
        {
            ExprId type = InferOnly(s);
            if (!IsDefEq(type, InferOnly(t))) return false;
            for (; count < rec.Arity; count++)
            {
                Burn();
                type = Whnf(type);
                if (_a.Kind(type) != ExprKind.ForallE) return false;
                ExprId local = PushScoped(_a.BindingDomain(type));
                t = _a.App(t, local);
                s = _a.App(s, local);
                type = Subst.Instantiate1(_a, _a.BindingBody(type), local);
            }
            return TryIota(s, out ExprId reduced) && IsDefEq(t, reduced);
        }
        finally { _scopeTop = scope; }
    }

    private bool UnitLike(ExprId type, HashSet<ExprId> proven)
    {
        Burn();
        if (proven.Contains(type)) return true;
        uint scope = _scopeTop;
        try
        {
            ExprId result = Whnf(type);
            while (_a.Kind(result) == ExprKind.ForallE)
            {
                Burn();
                ExprId local = PushScoped(_a.BindingDomain(result));
                result = Whnf(Subst.Instantiate1(_a, _a.BindingBody(result), local));
            }
            using Spine spine = SpineOf(result);
            ExprId head = spine.Head;
            if (_a.Kind(head) != ExprKind.Const || !TryEtaStructureConstructor(_a.ConstName(head), out NameId sole)
                || FindConstructor(sole) is not { } meta || meta.NumParams != spine.Count
                || FindConstant(sole) is not { } ctor) return false;
            ExprId fields = InstantiateLevelsIn(ctor.Type, ctor.LevelParams, _a.ConstLevels(head));
            for (int i = 0; i < spine.Count; i++)
                fields = Subst.Instantiate1(_a, _a.BindingBody(fields), spine[i]);
            for (int i = 0; i < meta.NumFields; i++)
            {
                ExprId domain = _a.BindingDomain(fields);
                if (!IsProp(domain) && !UnitLike(domain, proven)) return false;
                fields = Subst.Instantiate1(_a, _a.BindingBody(fields), PushScoped(domain));
            }
            proven.Add(type);
            return true;
        }
        finally { _scopeTop = scope; }
    }
}

internal sealed partial class ValueChecker
{
    private bool TryPartialRecursor(uint s, uint t)
    {
        ValNode app = _store.Nodes[s];
        int count = app.Kind == ValKind.NeuApp ? (int)app.C : 0;
        uint head = count == 0 ? s : app.A;
        ValNode h = _store.Nodes[head];
        if (h.Kind != ValKind.NeuConst || FindVisibleRecursor(new NameId((int)h.A)) is not { } rec
            || count >= rec.Arity || (!rec.IsK && !TryVisibleEtaStructureConstructor(rec.InductiveName, out _)))
            return false;
        uint depth = _depth;
        try
        {
            uint type = TypeOf(s);
            if (!IsDefEq(type, TypeOf(t))) return false;
            for (; count < rec.Arity; count++)
            {
                Burn();
                type = Whnf(type);
                if (!IsForallKind(_store.Nodes[type].Kind)) return false;
                uint local = OpenLocal(ForallDomain(type));
                t = Apply1(t, local);
                s = Apply1(s, local);
                type = InstForall(type, local);
            }
            ValNode full = _store.Nodes[s];
            if (full.Kind != ValKind.NeuApp || full.A != head || full.C != rec.Arity) return false;
#if DIESIS_V5
            return TryReduceRec(head, (int)full.B, count, rec, out uint reduced) && IsDefEq(t, reduced);
#else
            return TryReduceRec(head, (int)full.B, count, out uint reduced) && IsDefEq(t, reduced);
#endif
        }
        finally { _depth = depth; }
    }

    private bool UnitLike(uint type, HashSet<uint> proven)
    {
        Burn();
        if (proven.Contains(type)) return true;
        uint depth = _depth;
        try
        {
            uint result = Whnf(type);
            while (IsForallKind(_store.Nodes[result].Kind))
            {
                Burn();
                result = Whnf(InstForall(result, OpenLocal(ForallDomain(result))));
            }
            ValNode app = _store.Nodes[result];
            int count = app.Kind == ValKind.NeuApp ? (int)app.C : 0;
            ValNode head = _store.Nodes[count == 0 ? result : app.A];
            if (head.Kind != ValKind.NeuConst || !TryVisibleEtaStructureConstructor(new NameId((int)head.A), out NameId sole)
                || FindVisibleConstructor(sole) is not { } meta || meta.NumParams != count
                || FindConstant(sole) is not { } ctor) return false;
            uint fields = GetConstType(ctor, head.B);
            for (int i = 0; i < count; i++)
                fields = InstForall(fields, _store.SpinePool[(int)app.B + i]);
            for (int i = 0; i < meta.NumFields; i++)
            {
                uint domain = ForallDomain(fields);
                if (!IsPropVal(domain) && !UnitLike(domain, proven)) return false;
                fields = InstForall(fields, OpenLocal(domain));
            }
            proven.Add(type);
            return true;
        }
        finally { _depth = depth; }
    }
}
