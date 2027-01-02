// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Text;
using System.Text.Json;

namespace Diesis.LargeFiles;

/// <summary>
/// What a line says that defines a name. The same name can be written in many ways: with spaces, with the end of a line of Windows, in another
/// order, or with <c>\u03b1</c> in place of <c>α</c>. A checker takes them all for one.
/// </summary>
/// <param name="Parent">The number of the name in front of it.</param>
/// <param name="Last">Its own part.</param>
/// <param name="IsText">Whether that part is a text. Otherwise it is a number.</param>
/// <param name="End">The byte of the line at which that part ends.</param>
internal readonly record struct NameLine(long Parent, string Last, bool IsText, int End)
{
    /// <summary>Reads a line, without its end. Null if it is no JSON, or has anything else in it than a name has, or something twice.</summary>
    public static NameLine? Of(ReadOnlySpan<byte> line)
    {
        var reader = new Utf8JsonReader(line);
        try
        {
            return Of(ref reader);
        }
        catch (Exception e) when (e is JsonException or InvalidOperationException) // the second one is for a value of another type, and for half of a character
        {
            return null;
        }
    }

    private static NameLine? Of(ref Utf8JsonReader reader)
    {
        bool numbered = false, isText = false;
        long? parent = null;
        string? last = null;
        int end = 0;
        if (!reader.Read() || reader.TokenType != JsonTokenType.StartObject) return null;
        while (reader.Read() && reader.TokenType == JsonTokenType.PropertyName)
        {
            if (reader.ValueTextEquals("in"u8))
            {
                if (numbered || !reader.Read() || reader.TokenType != JsonTokenType.Number) return null;
                numbered = true;
                continue;
            }
            isText = reader.ValueTextEquals("str"u8);
            if (last is not null || (!isText && !reader.ValueTextEquals("num"u8)) || !reader.Read() || reader.TokenType != JsonTokenType.StartObject) return null;
            while (reader.Read() && reader.TokenType == JsonTokenType.PropertyName)
            {
                if (reader.ValueTextEquals("pre"u8))
                {
                    if (parent is not null || !reader.Read() || !reader.TryGetInt64(out long number)) return null;
                    parent = number;
                    continue;
                }
                if (last is not null || !reader.ValueTextEquals(isText ? "str"u8 : "i"u8) || !reader.Read() || reader.TokenType != (isText ? JsonTokenType.String : JsonTokenType.Number)) return null;
                last = isText ? reader.GetString() : Encoding.ASCII.GetString(reader.ValueSpan);
                end = (int)reader.BytesConsumed - (isText ? 1 : 0);
            }
            if (parent is null || last is null) return null;
        }
        // Nothing may come behind it.
        return numbered && last is not null && parent is { } before && !reader.Read() ? new(before, last, isText, end) : null;
    }
}
