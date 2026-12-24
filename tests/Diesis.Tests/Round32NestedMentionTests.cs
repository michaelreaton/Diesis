// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The search for nested occurrences skips terms that are older than the first mention of the
/// type. A container can have such a term as one parameter and the type itself as another.
/// </summary>
public sealed class Round32NestedMentionTests
{
    // T with one constructor, T.c : field -> T, where `field` is Pair applied to T and to a
    // term made before anything mentions T.
    private static string Check(bool loaded, string shape)
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        NameId N(string s) => names.FromParts(s.Split('.'));
        NameId x = N("x");
        if (loaded) a.BeginBulkLoad();
        ExprId type0 = a.Sort(a.Levels.Succ(LevelArena.Zero));
        ExprId Pi(ExprId d, ExprId b) => a.Forall(x, d, b, BinderInfo.Default);
        ExprId nat = a.Const(N("N"), []), box = a.Const(N("Box"), []), pair = a.Const(N("Pair"), []), tag = a.Const(N("Tag"), []);
        InductiveDecl[] before =
        [
            new(N("N"), [], type0, 0, 0, [new(N("N.zero"), nat)]),
            new(N("Box"), [], Pi(type0, type0), 1, 0, [new(N("Box.mk"), Pi(type0, Pi(a.BVar(0), a.App(box, a.BVar(1)))))]),
            new(N("Pair"), [], Pi(type0, Pi(type0, type0)), 2, 0,
                [new(N("Pair.mk"), Pi(type0, Pi(type0, Pi(a.BVar(1), Pi(a.BVar(1), a.App(a.App(pair, a.BVar(3)), a.BVar(2)))))))]),
            // One parameter and one index, both types.
            new(N("Tag"), [], Pi(type0, Pi(type0, type0)), 1, 1,
                [new(N("Tag.mk"), Pi(type0, a.App(a.App(tag, a.BVar(0)), a.BVar(0))))]),
        ];
        ExprId old = a.App(box, nat), oldFunction = Pi(nat, old);
        ExprId t = a.Const(N("T"), []);
        ExprId field = shape switch
        {
            "old last" => a.App(a.App(pair, t), old),
            "old first" => a.App(a.App(pair, old), t),
            "old function last" => a.App(a.App(pair, t), oldFunction),
            "deeper" => a.App(box, a.App(a.App(pair, a.App(box, t)), old)),
            "old parameter, type in the index" => a.App(a.App(tag, old), t),
            "negative beside an old one" => a.App(a.App(pair, Pi(t, nat)), old),
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };
        var family = new InductiveDecl(N("T"), [], type0, 0, 0, [new(N("T.c"), Pi(field, t))]);
        if (loaded) a.EndBulkLoad();

        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true, MotiveUniverse = N("motive") };
        foreach (InductiveDecl d in before) tc.AddInductiveFamily([d], [N(names.Format(d.Name) + ".rec")]);
        try
        {
            RecursorMeta[] made = tc.AddInductiveFamily([family], [N("T.rec")], k => N("T.rec_" + k));
            return "taken with " + made.Length;
        }
        catch (Exception e) when (e is TypeCheckException or InductiveException)
        {
            return e.Message;
        }
    }

    [Theory]
    [InlineData("old last", true)]
    [InlineData("old first", true)]
    [InlineData("old function last", true)]
    [InlineData("deeper", true)]
    [InlineData("old parameter, type in the index", false)]
    [InlineData("negative beside an old one", false)]
    public void An_old_parameter_beside_the_type_changes_no_answer(string shape, bool taken)
    {
        // Terms that were not loaded carry no claim about where a name is first mentioned.
        string plain = Check(loaded: false, shape);
        Assert.Equal(taken, plain.StartsWith("taken", StringComparison.Ordinal));
        Assert.Equal(plain, Check(loaded: true, shape));
    }
}
#endif
