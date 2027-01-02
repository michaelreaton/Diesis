// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Reflection;
using System.Text;
using Diesis.Load;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests.ReaderRoads;

/// <summary>What a reader makes of a text: all of the export, or the error with its code, line and message.</summary>
internal sealed class ReadResult
{
    private ExportFile? _file;
    private string? _error;
    private long _lines;

    public bool IsAccepted => _error is null;

    public string Error => _error ?? "none";

    /// <summary>
    /// A text that says it has the length of a large file. The reader then makes room for many terms at once and
    /// enters them in a way of its own, which a text of this size would not reach.
    /// </summary>
    private sealed class SaysItIsLarge(byte[] text, int length) : MemoryStream(text, 0, length, writable: false)
    {
        public override long Length => 59L << 19;
    }

    public static ReadResult Of(byte[] text, int length, ExportReaderOptions options, bool asLarge = false)
    {
        var reader = new ExportReader(options);
        var result = new ReadResult();
        try
        {
            result._file = reader.Read(asLarge ? new SaysItIsLarge(text, length) : new MemoryStream(text, 0, length, writable: false));
        }
        catch (ExportFormatException problem)
        {
            result._error = $"{problem.Code} at {problem.Line}: {problem.Message}";
        }
        catch (ResourceLimitException problem)
        {
            result._error = "limit: " + problem.Message;
        }

        result._lines = reader.Lines;
        return result;
    }

    /// <summary>The first difference between two results, or null.</summary>
    public string? DifferenceFrom(ReadResult other)
    {
        if (_error != other._error) return $"error [{Error}], not [{other.Error}]";
        if (_file is not { } mine) return null;
        ExportFile theirs = other._file!;
        if (_lines != other._lines) return $"{_lines} lines, not {other._lines}";
        if (mine.Metadata != theirs.Metadata) return "metadata";
        return Names(mine.Names, theirs.Names)
            ?? Levels(mine.Levels, theirs.Levels)
            ?? Terms(mine.Exprs, theirs.Exprs)
            ?? Notes(mine.Exprs)
            ?? Declarations(mine.Declarations, theirs.Declarations);
    }

    private static string? Names(NameTable a, NameTable b)
    {
        if (a.Count != b.Count) return $"{a.Count} names, not {b.Count}";
        for (int i = 0; i < a.Count; i++)
        {
            bool isName = a.TryDecompose(new NameId(i), out NameId prefix, out string? text, out long number);
            if (isName != b.TryDecompose(new NameId(i), out NameId otherPrefix, out string? otherText, out long otherNumber)
                || prefix != otherPrefix || text != otherText || number != otherNumber)
                return $"name {i}: {prefix.Value} {text} {number}, not {otherPrefix.Value} {otherText} {otherNumber}";
        }

        return null;
    }

    private static string? Levels(LevelArena a, LevelArena b)
    {
        if (a.Count != b.Count) return $"{a.Count} levels, not {b.Count}";
        for (int i = 0; i < a.Count; i++)
        {
            var level = new LevelId(i);
            LevelKind kind = a.Kind(level);
            bool same = kind == b.Kind(level) && kind switch
            {
                LevelKind.Succ => a.ChildA(level) == b.ChildA(level),
                LevelKind.Max or LevelKind.IMax => a.ChildA(level) == b.ChildA(level) && a.ChildB(level) == b.ChildB(level),
                LevelKind.Param => a.ParamName(level) == b.ParamName(level),
                _ => true,
            };
            if (!same) return $"level {i}, {kind}";
        }

        return null;
    }

    private static string? Terms(ExprArena a, ExprArena b)
    {
        if (a.Count != b.Count) return $"{a.Count} terms, not {b.Count}";
        for (uint i = 0; i < (uint)a.Count; i++)
        {
            var term = Nth(i);
            ExprKind kind = a.Kind(term);
            if (kind != b.Kind(term)) return $"term {i}: {kind}, not {b.Kind(term)}";
            if (a.Flags(term) != b.Flags(term)) return $"term {i}, {kind}: flags {a.Flags(term)}, not {b.Flags(term)}";
            if (a.LooseBVars(term) != b.LooseBVars(term)) return $"term {i}, {kind}: loose {a.LooseBVars(term)}, not {b.LooseBVars(term)}";
            if (a.SupportMask(term) != b.SupportMask(term)) return $"term {i}, {kind}: support {a.SupportMask(term):x}, not {b.SupportMask(term):x}";
            if (!SameParts(a, b, term, kind)) return $"term {i}, {kind}: parts";
        }

        return null;
    }

    private static bool SameParts(ExprArena a, ExprArena b, ExprId term, ExprKind kind) => kind switch
    {
        ExprKind.App => a.AppFn(term) == b.AppFn(term) && a.AppArg(term) == b.AppArg(term),
        ExprKind.Lam or ExprKind.ForallE => a.BindingDomain(term) == b.BindingDomain(term) && a.BindingBody(term) == b.BindingBody(term)
            && a.Binder(term) == b.Binder(term) && a.BinderName(term) == b.BinderName(term),
        ExprKind.LetE => a.LetType(term) == b.LetType(term) && a.LetValue(term) == b.LetValue(term)
            && a.LetBody(term) == b.LetBody(term) && a.BinderName(term) == b.BinderName(term),
        ExprKind.Const => a.ConstName(term) == b.ConstName(term) && a.ConstLevels(term).SequenceEqual(b.ConstLevels(term)),
        ExprKind.Sort => a.SortLevel(term) == b.SortLevel(term),
        ExprKind.BVar => a.BVarIndex(term) == b.BVarIndex(term),
        ExprKind.Proj => a.ProjStruct(term) == b.ProjStruct(term) && a.ProjIndex(term) == b.ProjIndex(term) && a.ProjExpr(term) == b.ProjExpr(term),
        ExprKind.Lit => a.Literal(term).Equals(b.Literal(term)),
        _ => false,
    };

    /// <summary>
    /// What the arena notes beside the terms, compared with the terms: the head of each application, the
    /// first constant with each name and the projections.
    /// </summary>
    private static string? Notes(ExprArena a)
    {
        for (uint i = 0; i < (uint)a.Count; i++)
        {
            var term = Nth(i);
            if (a.Kind(term) != ExprKind.App) continue;
            ExprId head = a.AppFn(term);
            while (a.Kind(head) == ExprKind.App) head = a.AppFn(head);
            if (a.AppHead(term) != head) return $"term {i}: head {a.AppHead(term).Value}, not {head.Value}";
        }

        uint covered = a.NamingTerms(out ReadOnlySpan<uint> first, out ReadOnlySpan<uint> projections);
        if (covered == 0) return null;
        var seen = new HashSet<int>();
        int met = 0;
        for (uint i = 0; i < Place(covered); i++)
        {
            var term = Nth(i);
            ExprKind kind = a.Kind(term);
            if (kind == ExprKind.Proj && (met >= projections.Length || projections[met++] != term.Value)) return $"projection {i}";
            if (kind != ExprKind.Const || a.ConstName(term).Value is var name && !seen.Add(name)) continue;
            if (name >= first.Length || first[name] != term.Value + 1) return $"the first constant with the name {name} is {i}";
        }

        int noted = 0;
        foreach (uint one in first) noted += one == 0 ? 0 : 1;
        if (noted != seen.Count || met != projections.Length) return "something is noted that no term is";
        return null;
    }

    private static string? Declarations(List<ExportedDeclaration> a, List<ExportedDeclaration> b)
    {
        if (a.Count != b.Count) return $"{a.Count} declarations, not {b.Count}";
        for (int i = 0; i < a.Count; i++)
        {
            string mine = Describe(a[i]), theirs = Describe(b[i]);
            if (mine != theirs) return $"declaration {i}: {mine}, not {theirs}";
        }

        return null;
    }

    /// <summary>All properties of a declaration and of what they hold, so that none is left out that is added later.</summary>
    internal static string Describe(object? value)
    {
        var text = new StringBuilder();
        Describe(text, value);
        return text.ToString();
    }

    private static void Describe(StringBuilder text, object? value)
    {
        switch (value)
        {
            case null or string or bool or Enum or IFormattable:
                text.Append(value ?? "null");
                return;
            case NameId name:
                text.Append('n').Append(name.Value);
                return;
            case ExprId term:
                text.Append('e').Append(term.Value);
                return;
            case Type type:
                text.Append(type.Name);
                return;
            case IEnumerable many:
                text.Append('[');
                foreach (object? one in many)
                {
                    Describe(text, one);
                    text.Append(',');
                }

                text.Append(']');
                return;
        }

        text.Append(value.GetType().Name).Append('{');
        // Most of what a declaration holds is internal, so the open properties alone would leave it out.
        foreach (PropertyInfo property in value.GetType().GetProperties(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance))
        {
            if (property.GetIndexParameters().Length != 0) continue;
            text.Append(property.Name).Append('=');
            Describe(text, property.PropertyType.IsByRefLike ? Spanned(property, value) : property.GetValue(value));
            text.Append(' ');
        }

        text.Append('}');
    }

    /// <summary>What is in a span that a property gives. Reflection cannot hand over a span itself.</summary>
    private static object? Spanned(PropertyInfo property, object value)
    {
        Type span = property.PropertyType;
        if (!span.IsGenericType || span.GetGenericTypeDefinition() != typeof(ReadOnlySpan<>))
            throw new InvalidOperationException($"{property.DeclaringType}.{property.Name} gives a {span}, which cannot be described.");
        return typeof(ReadResult).GetMethod(nameof(Copied), BindingFlags.NonPublic | BindingFlags.Static)!
            .MakeGenericMethod(property.DeclaringType!, span.GetGenericArguments()[0])
            .Invoke(null, [property.GetMethod, value]);
    }

    private static T[] Copied<TOwner, T>(MethodInfo getter, TOwner owner)
        => getter.CreateDelegate<Func<TOwner, ReadOnlySpan<T>>>()(owner).ToArray();
}
