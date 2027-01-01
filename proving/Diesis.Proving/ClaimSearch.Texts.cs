// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>Texts for a search. By chance alone two of them are never equal, and none is one that the code asks for.</summary>
internal sealed partial class ClaimSearch
{
    /// <summary>The texts that stand in the code.</summary>
    private readonly List<string> _texts = [];

    /// <summary>Whether texts are compared without regard to case.</summary>
    private readonly bool _ignoresCase;

    /// <summary>The single characters that stand in the code.</summary>
    private readonly List<char> _letters = [];

    /// <summary>Those that the inputs of this try have already.</summary>
    private readonly List<string> _made = [];

    /// <returns>A text, or <see cref="ModelRunner.NoText"/> for null.</returns>
    private object AnyText(int size)
    {
        if (_random.Next(10) == 0) return ModelRunner.NoText;
        List<string> known = _made.Count > 0 && (_texts.Count == 0 || _random.Next(2) == 0) ? _made : _texts;
        string text = _random.Next(10) switch
        {
            0 => "",
            <= 4 when known.Count > 0 => known[_random.Next(known.Count)],
            5 when known.Count > 0 => Neighbour(known[_random.Next(known.Count)]),
            <= 7 when known.Count > 0 => Joined(known),
            _ => Letters(size),
        };
        if (_ignoresCase && _random.Next(3) == 0) text = InAnotherCase(text);
        _made.Add(text);
        return text;
    }

    /// <summary>
    /// The same text with all letters of ASCII in capitals, all small, or one of them changed. A method that compares without regard to case takes it for equal, and two such texts are never found by chance. Other letters stay:
    /// what their capitals are is not the same on every computer.
    /// </summary>
    private string InAnotherCase(string text)
    {
        int only = _random.Next(Math.Max(text.Length, 1)), how = _random.Next(3);
        return string.Concat(text.Select((c, i) => !char.IsAsciiLetter(c) ? c : how == 0 ? (char)(c & ~' ') : how == 1 ? (char)(c | ' ') : i == only ? (char)(c ^ ' ') : c));
    }

    /// <summary>
    /// Known texts in a row, with something between them, or before and behind them. A method that asks how a text begins or ends says yes to such a one, and
    /// chance alone finds none.
    /// </summary>
    private string Joined(List<string> known)
    {
        string first = known[_random.Next(known.Count)], second = known[_random.Next(known.Count)];
        return _random.Next(5) switch
        {
            0 => Filling() + first,
            1 => first + Filling(),
            2 => Filling() + first + Filling() + second + Filling(),
            _ => first + Filling() + second,
        };
    }

    /// <summary>Nothing, one character or some.</summary>
    private string Filling() => _random.Next(4) switch { 0 => "", 1 => Letters(4), _ => AnyLetter().ToString() };

    private string Letters(int most) => string.Concat(Enumerable.Range(0, _random.Next(most + 1)).Select(_ => AnyLetter()));

    /// <summary>A text that differs from this one in one character, or has one more or one less.</summary>
    private string Neighbour(string text)
    {
        if (text.Length == 0) return AnyLetter().ToString();
        int at = _random.Next(text.Length);
        return _random.Next(4) switch
        {
            0 => text[..^1],
            1 => text.Insert(_random.Next(text.Length + 1), AnyLetter().ToString()),
            // A small letter for a capital one and the other way round.
            2 when char.IsAsciiLetter(text[at]) => string.Concat(text.AsSpan(0, at), ((char)(text[at] ^ ' ')).ToString(), text.AsSpan(at + 1)),
            _ => string.Concat(text.AsSpan(0, at), AnyLetter().ToString(), text.AsSpan(at + 1)),
        };
    }

    /// <summary>One character of 16 bits. Some of them are half of a letter, as in .NET.</summary>
    private char AnyLetter() => _random.Next(9) switch
    {
        8 when _letters.Count > 0 => _letters[_random.Next(_letters.Count)],
        0 when _numbers.Count > 0 && _numbers[_random.Next(_numbers.Count)] is var number && number <= char.MaxValue => (char)((int)number + _random.Next(-1, 2)),
        1 => (char)_random.Next(char.MaxValue + 1),
        2 => (char)_random.Next('0', '9' + 1),
        3 => " -./"[_random.Next(4)],
        4 or 5 => (char)_random.Next('A', 'Z' + 1),
        _ => (char)_random.Next('a', 'z' + 1),
    };

    private static IEnumerable<string> SimplerTexts(string text)
    {
        for (int count = text.Length; count > 0; count /= 2)
            for (int from = 0; from + count <= text.Length; from += count)
                yield return text.Remove(from, count);
        for (int i = 0; i < text.Length; i++)
            if (text[i] != 'a') yield return string.Concat(text.AsSpan(0, i), "a", text.AsSpan(i + 1));
    }
}
