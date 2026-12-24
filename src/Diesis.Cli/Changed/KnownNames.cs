// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Text;

namespace Diesis.Cli.Changed;

/// <summary>
/// The constants that the kernel looks up by name, without a term that names them: what it needs for
/// literals, and the ones it computes with. Which of them are there is part of what a declaration
/// was checked against, so a run that skips checks has to know.
/// </summary>
internal static class KnownNames
{
    // Every name the kernel is given ends up in this table, and so do the prefixes of those.
    private static NameTable Table()
    {
        var table = new NameTable();
        CheckExport.NamesKnownToKernel(table);
        if (table.Count - 1 > 128) throw new InvalidOperationException("There are more built-in names than bits for them.");
        return table;
    }

    /// <summary>For each of the names its id among <paramref name="names"/>, which are all of a file, or 0.</summary>
    public static uint[] In(NameParts names)
    {
        NameTable table = Table();
        // For each prefix what comes after it.
        var after = new List<(int Name, byte[] Text)>[table.Count];
        for (int i = 0; i < after.Length; i++) after[i] = [];
        for (int i = 1; i < after.Length; i++)
        {
            table.TryDecompose(new NameId(i), out NameId prefix, out string? text, out _);
            after[prefix.Value].Add((i, Encoding.UTF8.GetBytes(text!)));
        }
        var prefixes = new Dictionary<uint, int> { [0] = 0 };

        // Prefixes come first in both, so one pass finds a name after its prefix.
        var ids = new uint[table.Count];
        for (int i = 0; i < names.Count; i++)
        {
            if (!prefixes.TryGetValue(names.Prefix[i], out int prefix)) continue;
            ReadOnlySpan<byte> component = names.Component(i, out bool number);
            if (number) continue;
            foreach ((int name, byte[] text) in after[prefix])
            {
                if (!component.SequenceEqual(text)) continue;
                ids[name] = names.Before + (uint)i + 1;
                prefixes.Add(ids[name], name);
            }
        }
        return ids[1..];
    }

    /// <summary>The same for a file of which the names up to some id are those of a record.</summary>
    public static uint[] After(uint[] recorded, NameMatch match, NameParts now)
    {
        NameTable table = Table();
        var ids = new uint[table.Count];
        var wanted = new Dictionary<uint, int>();
        for (int k = 1; k < ids.Length; k++)
        {
            uint old = recorded[k - 1];
            if (old == 0) continue;
            if (old <= now.Before) ids[k] = old;
            else wanted.Add(old, k);
        }
        if (wanted.Count > 0)
            for (uint id = now.Before + 1; id <= now.Before + (uint)now.Count; id++)
                if (wanted.TryGetValue(match[id], out int k)) ids[k] = id;

        // And those that the record does not have.
        foreach (uint id in match.New)
        {
            ReadOnlySpan<byte> component = now.Component((int)(id - now.Before - 1), out bool number);
            if (number) continue;
            for (int k = 1; k < ids.Length; k++)
            {
                if (recorded[k - 1] != 0) continue;
                table.TryDecompose(new NameId(k), out NameId prefix, out string? text, out _);
                if (now.Prefix[id - now.Before - 1] == ids[prefix.Value] && (prefix.IsAnonymous || ids[prefix.Value] != 0)
                    && component.SequenceEqual(Encoding.UTF8.GetBytes(text!)))
                    ids[k] = id;
            }
        }
        return ids[1..];
    }
}
