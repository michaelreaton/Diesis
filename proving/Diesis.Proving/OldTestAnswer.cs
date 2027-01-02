// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Proving;

/// <summary>What the process says in which an old test ran. It goes through a file, since the test may write to the console.</summary>
/// <param name="Outcome">How it ended.</param>
/// <param name="Text">Why, when it did not end well.</param>
/// <param name="Dotnet">The folder of the .NET that it ran with.</param>
/// <param name="Modules">Each file with code from which something ran. One without a path did not come from a file.</param>
/// <param name="Ran">What ran, each method once.</param>
/// <param name="Types">The types that .NET has loaded, without its own.</param>
internal sealed record OldTestAnswer(OldTestOutcome Outcome, string Text, string Dotnet, IReadOnlyList<OldTestModule> Modules, IReadOnlyList<OldTestMethod> Ran, IReadOnlyList<OldTestType> Types)
{
    // Whoever finds this at the end has all that was written.
    private const string End = "That is all.";

    public void Write(string path)
    {
        using var to = new BinaryWriter(File.Create(path), Encoding.UTF8);
        to.Write((int)Outcome);
        to.Write(Text);
        to.Write(Dotnet);
        to.Write(Modules.Count);
        foreach (OldTestModule module in Modules)
        {
            to.Write(module.Path);
            to.Write(module.IsDynamic);
        }
        to.Write(Ran.Count);
        foreach (OldTestMethod method in Ran)
        {
            to.Write(method.Module);
            to.Write(method.Token);
            to.Write(method.Name);
            to.Write(method.IsNative);
        }
        to.Write(Types.Count);
        foreach (OldTestType type in Types)
        {
            to.Write(type.Path);
            to.Write(type.Token);
            to.Write(type.Name);
        }
        to.Write(End);
    }

    /// <returns>The answer, or null when the process ended before it had written all of it.</returns>
    public static OldTestAnswer? Read(string path)
    {
        try
        {
            using var from = new BinaryReader(File.OpenRead(path), Encoding.UTF8);
            var outcome = (OldTestOutcome)from.ReadInt32();
            string text = from.ReadString(), dotnet = from.ReadString();
            OldTestModule[] modules = [.. Enumerable.Range(0, from.ReadInt32()).Select(_ => new OldTestModule(from.ReadString(), from.ReadBoolean()))];
            OldTestMethod[] ran = [.. Enumerable.Range(0, from.ReadInt32()).Select(_ => new OldTestMethod(from.ReadInt32(), from.ReadInt32(), from.ReadString(), from.ReadBoolean()))];
            OldTestType[] types = [.. Enumerable.Range(0, from.ReadInt32()).Select(_ => new OldTestType(from.ReadString(), from.ReadInt32(), from.ReadString()))];
            return from.ReadString() == End ? new OldTestAnswer(outcome, text, dotnet, modules, ran, types) : null;
        }
        catch (EndOfStreamException)
        {
            return null;
        }
    }
}

internal enum OldTestOutcome
{
    /// <summary>It ran to its end, and everything that ran is in the answer.</summary>
    Passed = 1,

    /// <summary>It has thrown something, as it does when it fails.</summary>
    Failed = 2,

    /// <summary>It was not run, or not everything that ran can be told.</summary>
    Refused = 3,
}

/// <param name="Path">Its file, or what .NET writes in place of one.</param>
/// <param name="IsDynamic">Whether the program has made it while it ran. What such code calls is told by itself.</param>
internal sealed record OldTestModule(string Path, bool IsDynamic);

/// <param name="Module">Which of the modules it is in.</param>
/// <param name="Token">Its number there.</param>
/// <param name="Name">Its type and its name, for messages.</param>
/// <param name="IsNative">Whether .NET has made a way to a function outside of .NET for it.</param>
internal sealed record OldTestMethod(int Module, int Token, string Name, bool IsNative);

/// <param name="Path">The file of its assembly, or nothing when it does not come from one.</param>
/// <param name="Token">Its number there.</param>
/// <param name="Name">For messages.</param>
internal sealed record OldTestType(string Path, int Token, string Name);

/// <summary>The fields of an object, as a text. The process for an old test makes an object of its own, and both have to be alike.</summary>
internal static class OldTestObject
{
    /// <exception cref="CodeNotReadException">A field has an object. Then nobody can tell whether another one is like it.</exception>
    [RequiresUnreferencedCode("It reads the fields of a class that nothing else has to name.")]
    public static string Of(object self)
    {
        var text = new StringBuilder();
        Write(self, text);
        return text.ToString();
    }

    [RequiresUnreferencedCode("It reads the fields of a class that nothing else has to name.")]
    private static void Write(object self, StringBuilder text)
    {
        for (Type? type = self.GetType(); type is not null; type = type.BaseType)
        {
            foreach (FieldInfo field in type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly).OrderBy(static f => f.MetadataToken))
            {
                object? value = field.GetValue(self);
                // What a struct has is told field by field. So no time and no number looks like one that is only near it.
                string? plain = value switch
                {
                    null => "",
                    string all => all,
                    // There is more than one NaN, and each is written alike.
                    double.NaN => $"NaN {BitConverter.DoubleToInt64Bits((double)value)}",
                    float.NaN => $"NaN {BitConverter.SingleToInt32Bits((float)value)}",
                    _ => value is Enum || value.GetType().IsPrimitive ? Convert.ToString(value, CultureInfo.InvariantCulture) : null,
                };
                string name = value?.GetType().AssemblyQualifiedName ?? "";
                // How long each part is comes before it. So no two objects are told alike.
                text.Append(CultureInfo.InvariantCulture, $"{type}.{field.Name} {name.Length}:{name} {plain?.Length ?? 0}:{plain};");
                if (plain is not null) continue;
                // Of a struct that is a row of values, only the first one is a field.
                if (value is not ValueType || value.GetType().IsDefined(typeof(InlineArrayAttribute), false) || value.GetType().IsDefined(typeof(UnsafeValueTypeAttribute), false)) throw new CodeNotReadException($"The object of the old test has something in {type.Name}.{field.Name}, and another object cannot be known to have the same. {Advice(self.GetType())}");
                Write(value, text);
            }
        }
    }

    /// <summary>What to write, so that the process of the old test makes the object.</summary>
    public static string Advice(Type type, string arguments = "") => $"Let Otherwise make it, as in static _ => new {type.Name}({arguments}).OldTest().";
}
