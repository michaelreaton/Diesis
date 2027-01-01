// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Looks for the steps that show the type of a term, or that two terms are equal.</summary>
/// <remarks>
/// It works like an ordinary checker, and nothing here needs trust: what it gives back is the number of a fact that the rules have made, or a <see cref="NoAnswerException"/>.
/// Its "no" says only that it has found no way, so nothing is ever rejected because of it.
/// How deep it can go must not depend on when the runtime optimizes a method, and frames of code that is not optimized are much larger. So the methods that call each other ask for optimized code at once.
/// </remarks>
public sealed partial class Search
{
    /// <summary>For a reduction: the term stays as it is. For an equality: the search has not found the terms equal.</summary>
    private const int None = -1;

    private readonly Steps _steps;
    private readonly TermFacts _known = new();
    private readonly PairMemory _equalities = new();

    public Search(Steps steps) => _steps = steps;

    /// <summary>Forgets everything about the terms of one declaration. This has to come before the rules drop these terms.</summary>
    public void Forget(int largeNumbers)
    {
        _known.Clear();
        _equalities.Clear();
        _depth = 0;
        _steps.Forget(largeNumbers);
    }

    // How deep the search is.
    private int _depth;

    /// <summary>One call deeper. There is always room for the next ones, so it is enough to look at the stack now and then.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void GoDeeper()
    {
        if ((++_depth & 15) == 0) RuntimeHelpers.EnsureSufficientExecutionStack();
    }

    /// <summary>Back again, with this answer.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int GoBack(int answer)
    {
        _depth--;
        return answer;
    }

    private int Kind(int term) => _steps.Kind(term);

    /// <summary>Whether the head of the term is this constant.</summary>
    private bool IsHeadedBy(int term, int name)
    {
        Node head = _steps.Term(_steps.Head(term));
        return head.Kind == Kinds.Constant && head.First == name;
    }
}
