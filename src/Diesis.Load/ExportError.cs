// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Load;

/// <summary>
/// Names the specific validation that rejected an export file.
/// </summary>
/// <remarks>
/// Not decoration. Parser strictness is a documented conformance surface: the historical
/// leanchecker/trepplein divergence included a case where one checker skipped validation of
/// unused lines and accepted malformed input the other rejected. A test must be able to
/// assert *which* check fired, because a coincidental rejection masks a missing one.
/// </remarks>
internal enum ExportErrorCode
{
    /// <summary>The line is not well-formed JSON, or not a JSON object.</summary>
    MalformedJson,

    /// <summary>A record carried a property this format does not define.</summary>
    UnknownProperty,

    /// <summary>A record matched no known kind.</summary>
    UnknownRecordKind,

    /// <summary>A record was missing a property the format requires.</summary>
    MissingProperty,

    /// <summary>A property held the wrong JSON type.</summary>
    WrongPropertyType,

    /// <summary>A record declared more than one kind discriminator.</summary>
    AmbiguousRecordKind,

    /// <summary>The declared table index was negative, or beyond the addressable range.</summary>
    IndexOutOfRange,

    /// <summary>The declared table index was already defined.</summary>
    DuplicateIndex,

    /// <summary>The declared table index skipped or repeated a position.</summary>
    NonSequentialIndex,

    /// <summary>A reference pointed at a table entry that was not yet defined.</summary>
    ForwardReference,

    /// <summary>An enumeration-valued property held a value outside its domain.</summary>
    InvalidEnumValue,

    /// <summary>A natural-number literal was not a valid non-negative integer.</summary>
    InvalidLiteral,

    /// <summary>The file header was absent or unrecognized.</summary>
    BadHeader,

    /// <summary>
    /// The file has more distinct terms than the term table can hold. The table's bound is the
    /// largest array the runtime allows, so this says nothing about the file except its size.
    /// </summary>
    TermTableFull,

    /// <summary>
    /// An inductive type, constructor, recursor or quotient constant contains an annotation
    /// (mdata). Lean compares annotations there, and this reader does not keep them.
    /// </summary>
    AnnotatedDeclaration,

    /// <summary>An object of a record has the same property twice.</summary>
    DuplicateProperty,

    /// <summary>
    /// The export is from a version of Lean whose kernel may run compiled code to check one of its
    /// declarations. This checker does not do that.
    /// </summary>
    NeedsNativeCode,

    /// <summary>The input begins as a compressed file does. Only a file can be unpacked, and not a pipe or a text in memory.</summary>
    Compressed,
}

/// <summary>Raised when an export file fails validation.</summary>
internal sealed class ExportFormatException : Exception
{
    public ExportErrorCode Code { get; }

    /// <summary>1-based line number, or 0 when not attributable to a line.</summary>
    public long Line { get; }

    public ExportFormatException(ExportErrorCode code, long line, string message)
        : base(line == 0 ? $"{code}: {message}" : $"{code} at line {line}: {message}")
    {
        Code = code;
        Line = line;
    }
}
