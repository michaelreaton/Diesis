// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Globalization;

namespace Diesis.Cli.Compare;

/// <summary>
/// The names of the bound variables around a place in a term, no two alike: a second <c>x</c>
/// goes by <c>x_1</c>, so that no text can say something else than its term.
/// </summary>
internal sealed class Scope
{
    private readonly List<string> _names = [];
    private readonly HashSet<string> _used = [];
    private readonly Dictionary<string, int> _suffix = [];
    private readonly Stack<string> _hidden = new();

    public int Count => _names.Count;

    public string this[int index] => _names[index];

    public string Add(string name)
    {
        string unique = name;
        while (!_used.Add(unique))
        {
            int next = _suffix.GetValueOrDefault(name) + 1;
            _suffix[name] = next;
            unique = string.Create(CultureInfo.InvariantCulture, $"{name}_{next}");
        }
        _names.Add(unique);
        return unique;
    }

    /// <summary>Enters a binder whose variable is never used, which so needs no name.</summary>
    public void AddUnused() => _names.Add("");

    /// <summary>Takes the innermost variable out until <see cref="Show"/>; its name stays taken.</summary>
    public void Hide()
    {
        _hidden.Push(_names[^1]);
        _names.RemoveAt(_names.Count - 1);
    }

    public void Show() => _names.Add(_hidden.Pop());

    public void Leave(int count)
    {
        for (int i = count; i < _names.Count; i++) _used.Remove(_names[i]);
        _names.RemoveRange(count, _names.Count - count);
    }
}
