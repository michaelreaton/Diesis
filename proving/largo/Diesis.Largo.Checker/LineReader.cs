// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Largo;

/// <summary>Reads one line that is written exactly as lean4export writes it. Every question moves on only if the answer is yes.</summary>
/// <remarks>It knows no blanks, no other order of members and no escaped characters. Such lines are for the reader that knows all of JSON.</remarks>
internal ref struct LineReader(ReadOnlySpan<byte> line)
{
    private ReadOnlySpan<byte> _rest = line;

    public readonly bool IsAtEnd => _rest.IsEmpty;

    public bool Is(ReadOnlySpan<byte> text)
    {
        if (!_rest.StartsWith(text)) return false;
        _rest = _rest[text.Length..];
        return true;
    }

    /// <summary>A number with at most nine digits, and with no zero before others.</summary>
    public bool Number(out int number)
    {
        // A file of a large library has hundreds of millions of digits, and both of these are faster than what they stand for.
        ReadOnlySpan<byte> rest = _rest;
        int read = 0;
        number = 0;
        int length = 0;
        while (length < rest.Length && (uint)(rest[length] - '0') <= 9)
        {
            if (length == 9) return false;
            read = 10 * read + (rest[length] - '0');
            length++;
        }
        if (length == 0 || (length > 1 && rest[0] == '0')) return false;
        number = read;
        _rest = rest[length..];
        return true;
    }

    /// <summary>A text of visible ASCII characters, with the mark at its end.</summary>
    public bool Text(out ReadOnlySpan<byte> text)
    {
        int length = 0;
        while (length < _rest.Length && _rest[length] is >= 0x20 and < 0x7F and not (byte)'"' and not (byte)'\\') length++;
        text = _rest[..length];
        if (length == _rest.Length || _rest[length] != '"') return false;
        _rest = _rest[(length + 1)..];
        return true;
    }
}
