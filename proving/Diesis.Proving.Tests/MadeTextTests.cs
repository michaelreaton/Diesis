// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text;
using System.Text.RegularExpressions;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Texts that a method makes of others and of numbers: a model with one memory says each character of them, in the culture that the machine has.</summary>
public sealed class MadeTextTests : IDisposable
{
    private readonly Assembly _loaded = typeof(MadeTextSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(MadeTextSamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));
    private readonly CultureInfo _before = CultureInfo.CurrentCulture;

    public void Dispose()
    {
        CultureInfo.CurrentCulture = _before;
        _library.Dispose();
    }

    private static MethodInfo[] Methods(Type type) => type.GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    public static TheoryData<string> Made => [.. Methods(typeof(MadeTextSamples)).Concat(Methods(typeof(EnumTextSamples))).Concat(Methods(typeof(EncodingSamples))).Concat(Methods(typeof(DateSamples))).Concat(Methods(typeof(KnownSamples))).Concat(Methods(typeof(TypeNameSamples))).Select(static m => m.Name)];

    public static TheoryData<string> HalfMade => [.. Methods(typeof(HalfMadeTextSamples)).Select(static m => m.Name)];

    /// <summary>No call is left of which nobody knows what it does, and no text of which nobody says what is in it.</summary>
    [Theory, MemberData(nameof(Made))]
    public void A_model_says_each_character_of_a_text_that_is_made(string name)
    {
        string text = WithAll(MadeBy(name));
        foreach (string gap in new[] { ".unknown ", "unknownText", "whether the compiler knows" }) Assert.DoesNotContain(gap, text, StringComparison.Ordinal);
        // The messages of its exceptions .NET has in a table for each language.
        Assert.Equal(Regex.Count(text, "tellName \"System\\.SR\\."), Regex.Count(text, "\\.giveText"));
    }

    [Theory, MemberData(nameof(Made))]
    public void A_text_that_is_made_is_that_of_Dotnet_in_each_culture(string name) => Compare(MadeBy(name));

    [Theory, MemberData(nameof(HalfMade))]
    public void A_text_that_others_decide_about_is_that_of_Dotnet_in_each_culture(string name) => Compare(Methods(typeof(HalfMadeTextSamples)).Single(m => m.Name == name));

    public static TheoryData<string> Copied => [.. Methods(typeof(CopiedHandlerSamples)).Select(static m => m.Name)];

    /// <summary>In .NET the copy of a handler writes into the same array, and in a model each has characters of its own.</summary>
    [Theory, MemberData(nameof(Copied))]
    public void A_model_does_not_say_what_a_handler_does_after_it_was_copied(string name)
    {
        MethodInfo method = Methods(typeof(CopiedHandlerSamples)).Single(m => m.Name == name);
        if (name == nameof(CopiedHandlerSamples.TwoThatSomebodyGives)) Assert.Contains("two handlers", Assert.Throws<NotModeledException>(() => ModelOf(method)).Message, StringComparison.Ordinal);
        else Assert.Matches("because of a (copy of a )?handler of an interpolated text that", WithAll(method));
    }

    /// <summary>A handler with a room asks each value to write itself there. A model says that it does so as soon as there is enough place.</summary>
    [Fact]
    public void A_value_of_Dotnet_writes_itself_into_a_span_as_soon_as_its_text_fits()
    {
        object[] values =
        [
            (sbyte)-5, (byte)7, (short)-300, (ushort)9, -12345, 12345u, long.MinValue, ulong.MaxValue, Int128.MinValue, UInt128.MaxValue, (nint)(-4), (nuint)4, 'c', 1.5f, -1e300, (Half)2.25, -12.50m, double.NaN, new Rune(0x1F600),
            new DateTime(2024, 2, 29, 23, 59, 58, 7), new DateTimeOffset(2024, 2, 29, 23, 59, 58, TimeSpan.FromMinutes(-90)), new DateOnly(1, 12, 31), new TimeOnly(13, 4, 5, 6), new TimeSpan(-3, 4, 5, 6, 7), new Guid(1, 2, 3, [4, 5, 6, 7, 8, 9, 10, 11]),
            new Version(1, 20, 300, 4000), new Version(7, 8), default(Guid), TimeSpan.Zero, DayOfWeek.Friday, (DayOfWeek)(-70), AttributeTargets.Class | AttributeTargets.Enum, (AttributeTargets)(1 << 20),
        ];
        Type[] others = [.. typeof(object).Assembly.GetTypes().Where(static t => t.IsPublic && !t.IsEnum && !t.IsInterface && !t.IsGenericType && t.IsAssignableTo(typeof(ISpanFormattable))).Except(values.Select(static v => v.GetType()))];
        // One version of .NET has more of them than another.
        Assert.Equal([typeof(Enum)], others.Where(static t => !t.IsValueType));
        foreach (CultureInfo culture in RealCultures.All)
            foreach (ISpanFormattable value in values.Concat(others.Where(static t => t.IsValueType).Select(static t => Activator.CreateInstance(t)!)).Cast<ISpanFormattable>())
            {
                string text = value.ToString(null, culture);
                for (int length = 0; length < text.Length + 3; length++)
                {
                    var room = new char[length];
                    Assert.Equal(length >= text.Length, value.TryFormat(room, out int written, default, culture));
                    if (length >= text.Length) Assert.Equal(text, new string(room, 0, written));
                }
            }
    }

    /// <summary>The culture of the machine writes a number below zero, and the invariant one always writes it the same way.</summary>
    [Theory]
    [InlineData(nameof(MadeTextSamples.EachSignedNumber), true)]
    [InlineData(nameof(MadeTextSamples.EachUnsignedNumber), false)]
    [InlineData(nameof(MadeTextSamples.HolesWithOtherDigits), false)]
    [InlineData(nameof(MadeTextSamples.InTheInvariantCulture), false)]
    [InlineData(nameof(MadeTextSamples.FormatOfFour), false)]
    public void A_model_asks_the_culture_only_where_Dotnet_does(string name, bool asks)
        => Assert.Equal(asks, ModelOf(Methods(typeof(MadeTextSamples)).Single(m => m.Name == name)).Conditions().Any(static c => c.Kind == ConditionKind.PlainCulture));

    /// <summary>A method that a class can replace does not always do what .NET wrote. Such a call is asked for the class of its object first, so no meaning may stand for it before that.</summary>
    [Fact]
    public void No_meaning_stands_for_a_method_that_a_class_can_replace()
    {
        CodeAssembly core = _library.Load("System.Private.CoreLib");
        CilMethod[] replaceable = [.. core.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(core, t)).Where(static m => m.IsOverridable && MemoryTranslator.HasMeaning(m) && !MemoryTranslator.IsForOneClass(m))];
        // Before .NET 11 a delegate has two classes above it. Each delegate has the second one, and no other class can be derived from them. What that one replaces has the same meaning there,
        // and no delegate replaces a method of it.
        Assert.True(core.TryFindType("System.MulticastDelegate", out TypeDefinitionHandle each));
        Assert.All(CilMethod.OfType(core, each).Where(m => replaceable.Any(r => r.TypeName == "System.Delegate" && r.Name == m.Name && r.Signature.ParameterTypes.Length == m.Signature.ParameterTypes.Length)), static m => Assert.True(MemoryTranslator.HasMeaning(m), m.Display));
        string[] replaced = [.. replaceable.Where(static m => m.TypeName is not ("System.Delegate" or "System.MulticastDelegate")).Select(static m => m.Display)];
        // Those of a type ask themselves for the class that .NET has for it, and no enum has methods of its own.
        Assert.True(Array.TrueForAll(replaced, static name => name.StartsWith("System.Type.", StringComparison.Ordinal) || name.StartsWith("System.Enum.", StringComparison.Ordinal) || name.StartsWith("System.Reflection.MemberInfo.", StringComparison.Ordinal)), string.Join('\n', replaced));
    }

    /// <summary>What <c>string.Format</c> makes of a format, for many made of the characters that say something in it.</summary>
    [Fact]
    public void A_format_is_taken_apart_as_Dotnet_does_it()
    {
        const string signs = "{{{}}}00112,,:- x";
        var random = new Random(7);
        object[] given = [-5, "ab", 300L];
        int taken = 0;
        for (int i = 0; i < 200_000; i++)
        {
            string format = new([.. Enumerable.Range(0, random.Next(1, 14)).Select(_ => signs[random.Next(signs.Length)])]);
            string? expected;
            try
            {
                expected = string.Format(CultureInfo.InvariantCulture, format, given);
            }
            catch (FormatException)
            {
                expected = null;
            }
            string? said = MemoryTranslator.PiecesOf(format) is { } pieces && pieces.TrueForAll(p => p.Hole is null || p.Hole < given.Length) ? string.Concat(pieces.Select(Written)) : null;
            Assert.True(expected == said, $"{format}: .NET makes '{expected}' of it, and the model '{said}'");
            if (expected is not null) taken++;
        }
        Assert.InRange(taken, 20_000, 180_000);

        string Written(MemoryTranslator.FormatPiece piece)
        {
            if (piece.Hole is not { } hole) return piece.Text;
            string text = given[hole] is IFormattable number ? number.ToString(piece.Format, CultureInfo.InvariantCulture) : (string)given[hole];
            return piece.Width < 0 ? text.PadRight(-piece.Width) : text.PadLeft(piece.Width);
        }
    }

    /// <summary>What .NET writes for a date or a length of time in a format, for many made of the characters that say something in it. A model takes the format apart before, and says whether .NET throws for it.</summary>
    [Fact]
    public void A_format_of_a_date_is_taken_apart_as_Dotnet_does_it()
    {
        const string signs = "ddddMMMyyyyHHhmmsfFtgzK:/'\"\\%-. T";
        var random = new Random(11);
        var taken = new int[4];
        for (int i = 0; i < 200_000; i++)
        {
            string format = new([.. Enumerable.Range(0, random.Next(2, 12)).Select(_ => signs[random.Next(signs.Length)])]);
            long ticks = TicksOf(random.Next(8), random), length = LengthOf(random.Next(8), random.NextInt64(long.MinValue, long.MaxValue), random);
            int minutes = random.Next(-840, 841);
            var time = new DateTimeOffset(Math.Clamp(ticks, TimeSpan.TicksPerDay, DateTime.MaxValue.Ticks - TimeSpan.TicksPerDay), TimeSpan.FromMinutes(minutes));
            (DateOnly day, TimeOnly clock) = (DateOnly.FromDateTime(new DateTime(ticks)), TimeOnly.FromDateTime(new DateTime(ticks)));
            bool isDate = DateTexts.PartsOf(format, isSpan: false) is not null;
            Same(0, time, isDate ? DateTexts.Date(format, (ulong)time.Ticks | (1UL << 63), minutes * TimeSpan.TicksPerMinute) : null);
            Same(1, day, isDate && DateTexts.IsForOnly(format, isTime: false) ? DateTexts.Date(format, (ulong)day.DayNumber * TimeSpan.TicksPerDay, 0) : null);
            Same(2, clock, isDate && DateTexts.IsForOnly(format, isTime: true) ? DateTexts.Date(format, (ulong)clock.Ticks, 0) : null);
            Same(3, new TimeSpan(length), DateTexts.PartsOf(format, isSpan: true) is not null ? DateTexts.SpanInFormat(format, length) : null);

            void Same(int kind, IFormattable value, string? said)
            {
                string? expected;
                try
                {
                    expected = value.ToString(format, CultureInfo.InvariantCulture);
                }
                catch (FormatException)
                {
                    expected = null;
                }
                Assert.True(expected == said, $"{value.GetType().Name} in {format}: .NET makes '{expected}' of it, and the model '{said}'");
                if (expected is not null) taken[kind]++;
            }
        }
        Assert.All(taken, static count => Assert.InRange(count, 2_000, 198_000));
    }

    /// <summary>The tables in the library of the models are those that this .NET has.</summary>
    [Theory, InlineData("rowsToLarge", "ToUpper"), InlineData("rowsToSmall", "ToLower")]
    public void The_letters_in_the_library_are_those_of_Dotnet(string table, string method)
    {
        string text = CodeModels.LibraryFile("Dotnet.lean");
        int begin = text.IndexOf($"def {table} ", StringComparison.Ordinal);
        int[][] rows = [.. Regex.Matches(text[begin..text.IndexOf(" ]", begin, StringComparison.Ordinal)], @"\((\d+), (\d+), (\d+), (-?\d+)\)").Select(static m => m.Groups.Values.Skip(1).Select(static g => int.Parse(g.Value, CultureInfo.InvariantCulture)).ToArray())];
        var said = new Dictionary<int, int>();
        foreach (int[] row in rows)
            for (int i = 0; i < row[1]; i++) said.Add(row[0] + (i * row[2]), row[0] + (i * row[2]) + row[3]);
        Func<uint, uint> inDotnet = typeof(CharUnicodeInfo).GetMethod(method, BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic, [typeof(uint)])!.CreateDelegate<Func<uint, uint>>();
        for (int letter = 0; letter <= 0x10FFFF; letter++) Assert.True(said.GetValueOrDefault(letter, letter) == (int)inDotnet((uint)letter), $"{letter:x}");
    }

    /// <summary>The names of all enums in the library of .NET, with the one that it says when a value has some of them.</summary>
    [Fact]
    public void A_model_has_the_names_of_an_enum_as_Dotnet_has_them()
    {
        CodeAssembly core = _library.Load("System.Private.CoreLib");
        int checkedOnes = 0;
        foreach (TypeDefinitionHandle handle in core.Metadata.TypeDefinitions.Skip(1))
        {
            Type type = typeof(object).Module.ResolveType(MetadataTokens.GetToken(handle));
            if (!type.IsEnum || type.ContainsGenericParameters) continue;
            EnumTable? table = EnumTable.Of(core.Types.GetTypeFromDefinition(core.Metadata, handle, (byte)SignatureTypeKind.ValueType));
            if (table is null)
            {
                Assert.Contains(Type.GetTypeCode(Enum.GetUnderlyingType(type)), new[] { TypeCode.Char, TypeCode.Boolean, TypeCode.Object });
                continue;
            }
            Assert.Equal(type.IsDefined(typeof(FlagsAttribute), inherit: false), table.AreFlags);
            Assert.Equal(Enum.GetNames(type), table.All.Select(static a => a.Name));
            foreach ((ulong value, string name) in table.Said(table.AreFlags)) Assert.Equal(Enum.ToObject(type, value).ToString(), name);
            foreach ((ulong value, string name) in table.Said(asFlags: false)) Assert.Equal(Enum.GetName(type, Enum.ToObject(type, value)), name);
            checkedOnes++;
        }
        Assert.InRange(checkedOnes, 200, int.MaxValue);
    }

    /// <summary>The texts of all types in the library of .NET, of arrays of them, and of generic ones with an argument.</summary>
    [Fact]
    public void A_model_has_the_texts_of_a_type_as_Dotnet_has_them()
    {
        CodeAssembly core = _library.Load("System.Private.CoreLib");
        CilType number = core.Types.GetPrimitiveType(PrimitiveTypeCode.Int32);
        var said = new Dictionary<string, int>();
        foreach (TypeDefinitionHandle handle in core.Metadata.TypeDefinitions.Skip(1))
        {
            Type type = typeof(object).Module.ResolveType(MetadataTokens.GetToken(handle));
            CilType named = CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, handle, 0));
            Same(type, named);
            if (!type.IsByRefLike && type != typeof(void)) Same(type.MakeArrayType(), core.Types.GetSZArrayType(named));
            // An argument can be one that the type does not take.
            if (type.IsGenericTypeDefinition && type.GetGenericArguments() is var all && Array.TrueForAll(all, static a => a.GetGenericParameterConstraints().Length == 0 && (a.GenericParameterAttributes & GenericParameterAttributes.ReferenceTypeConstraint) == 0))
                Same(type.MakeGenericType([.. all.Select(static _ => typeof(int))]), core.Types.GetGenericInstantiation(named, [.. all.Select(_ => number)]));
        }
        foreach (PrimitiveTypeCode code in Enum.GetValues<PrimitiveTypeCode>().Where(static c => c != PrimitiveTypeCode.TypedReference)) Same(typeof(object).Assembly.GetType("System." + code, throwOnError: true)!, core.Types.GetPrimitiveType(code));
        foreach (string question in new[] { "Name", "ToString", "FullName", "Namespace" }) Assert.InRange(said.GetValueOrDefault(question), 4_000, int.MaxValue);

        void Same(Type type, CilType named)
        {
            foreach ((string question, string? expected) in new[] { ("Name", type.Name), ("ToString", type.ToString()), ("FullName", type.FullName), ("Namespace", type.Namespace) })
            {
                if (!ReflectedNames.TryGet(named, question, out string? text)) continue;
                Assert.True(expected == text, $"{question} of {type}: .NET says '{expected}', and the model '{text}'");
                said[question] = said.GetValueOrDefault(question) + 1;
            }
        }
    }

    /// <summary>A message of .NET asks nobody of the program when what stands in it is of .NET.</summary>
    [Theory]
    [InlineData("WithANumber", false)]
    [InlineData("WithNumbersThatHaveNoSign", false)]
    [InlineData("WithAText", false)]
    [InlineData("WithAnyObject", true)]
    public void A_message_with_an_object_of_Dotnet_is_no_call_that_nobody_knows(string name, bool isCall)
    {
        MethodInfo method = typeof(MessageSamples).GetMethod(name)!;
        // A run has no text of .NET to give to a call.
        if (!isCall) Compare(method);
        string text = WithAll(method);
        Assert.Equal(isCall, text.Contains(" \"virtual string System.SR.Format(", StringComparison.Ordinal));
        Assert.Equal(isCall ? 2 : 1, Regex.Count(text + "System.SR.Format(", @"System\.SR\.Format\("));
    }

    /// <summary>Some messages get their objects in an array. The code that fills the holes is not followed then, either.</summary>
    [Fact]
    public void A_message_with_an_array_of_objects_is_one_text_of_Dotnet()
    {
        MethodInfo method = typeof(MessageSamples).GetMethod(nameof(MessageSamples.WithARow))!;
        Compare(method);
        string text = WithAll(method);
        Assert.Contains(".tellName \"System.SR.Format(string, object[])\"", text, StringComparison.Ordinal);
        Assert.DoesNotContain("AppendFormatHelper", text, StringComparison.Ordinal);
        Assert.DoesNotContain(".unknown ", text, StringComparison.Ordinal);
    }

    /// <summary>A number below zero is written as the culture of the thread has it. A builder is asked for its text, and the message has that in it.</summary>
    [Fact]
    public void A_message_with_a_number_and_a_builder_asks_the_culture_and_no_call_that_nobody_knows()
    {
        MethodInfo method = typeof(object).Assembly.GetType("System.Text.DecoderExceptionFallbackBuffer")!.GetMethod("Throw", BindingFlags.Static | BindingFlags.Instance | BindingFlags.NonPublic)!;
        string text = WithAll(method);
        Assert.Contains(".tellName \"System.SR.Format(string, object, object)\"", text, StringComparison.Ordinal);
        Assert.Contains("(_plain : Dotnet.PlainCulture)", text, StringComparison.Ordinal);
        Assert.DoesNotContain(".unknown ", text, StringComparison.Ordinal);
        if (method.IsStatic) Compare(method);
    }

    /// <summary>A type writes its name. An object of another class that is derived from <c>Type</c> says itself how it is written.</summary>
    [Fact]
    public void A_message_with_a_type_asks_whether_it_is_one_of_Dotnet()
    {
        // .NET 10 has the first of them, and .NET 11 the second one.
        MethodInfo method = typeof(object).Assembly.GetType("System.ThrowHelper")!.GetMethods(BindingFlags.Static | BindingFlags.NonPublic).Single(static m => m.Name is "ThrowInvalidTypeWithPointersNotSupported" or "ThrowArgument_TypeContainsReferences");
        string text = WithAll(method);
        Assert.Contains(".isOf targetType \"System.RuntimeType\"", text, StringComparison.Ordinal);
        Assert.Contains(" \"virtual string System.SR.Format(string, object)\"", text, StringComparison.Ordinal);
        Assert.Contains(".tellName \"System.SR.Format(string, object)\"", text, StringComparison.Ordinal);
        Compare(method);
    }

    private string WithAll(MethodInfo method)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(method));
        return models.Write();
    }

    /// <summary>The text of an exception begins with that of its class. What comes after it, the message, is virtual.</summary>
    [Fact]
    public void The_text_of_an_exception_begins_with_the_name_of_its_class()
    {
        string text = WithAll(typeof(Exception).GetMethod("ToString", [])!);
        foreach (string asked in new[] { "Dotnet.typeText v1 \"ToString\"", "m.keptTypeText v1 \"ToString\"" })
        {
            Assert.Contains(asked, text, StringComparison.Ordinal);
        }
    }

    private static MethodInfo MadeBy(string name) => Methods(typeof(MadeTextSamples)).Concat(Methods(typeof(EnumTextSamples))).Concat(Methods(typeof(EncodingSamples))).Concat(Methods(typeof(DateSamples))).Concat(Methods(typeof(KnownSamples))).Concat(Methods(typeof(TypeNameSamples))).Single(m => m.Name == name);

    private void Compare(MethodInfo method)
    {
        MethodModel model = ModelOf(method);
        Type[] parameters = [.. method.GetParameters().Select(static p => p.ParameterType)];
        foreach (CultureInfo culture in Cultures().ToArray())
        {
            CultureInfo.CurrentCulture = culture;
            var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true };
            for (int seed = 0; seed < 30; seed++)
            {
                object?[] Given()
                {
                    CultureInfo.CurrentCulture = culture;
                    var make = new Random(seed);
                    return [.. parameters.Select(p => p.IsByRef ? PlaceOf(ValueOf(p.GetElementType()!, make)!) : ValueOf(p, make))];
                }
                (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(model, new RealCall(method), Given);
                Assert.True(outcome == MemoryRunOutcome.Same, $"{method.Name} with {string.Join(", ", Given().Select(static o => o ?? "null"))} in {culture.Name}: {outcome}, {about}");
            }
        }
    }

    private static RealPlace PlaceOf(object value)
    {
        var one = Array.CreateInstance(value.GetType(), 1);
        one.SetValue(value, 0);
        return new RealPlace(one, 0);
    }

    private static IEnumerable<CultureInfo> Cultures() => RealCultures.All.Prepend(RealCultures.Asked(CultureInfo.CurrentCulture)).Distinct();

    private static readonly long[] s_numbers = [0, 1, 7, 9, 10, 42, 99, 255, 299, 300, 301, 12345, 65535, int.MaxValue, int.MinValue, uint.MaxValue, long.MaxValue, long.MinValue, -1, -9, -10, -42, -128, -299, -300, -32768];
    private static readonly string?[] s_texts = [null, "", "a", "xyz", "0", "{0}", "{0,4}|{0:x}", "{1}", "}", "a long text with \u00e9 in it", "A", "XYZ", "aXyZa", "xY", "Stra\u00dfe \u0130\u0131 \u017f", "STRASSE i", "\ud801\udc28x\ud801", "\ud801\udc00X", "two words", "Zwei W\u00d6rter",
        "Red", " blue", "Read, Write", "All,Run ", "HIGH", "Nothing", "Last,First", "Green,", "5", "-1", " +42 ", "256", "-129\0", "2147483648", "-9223372036854775808", "18446744073709551616"];

    private static object? ValueOf(Type type, Random random)
    {
        long number = random.Next(3) == 0 ? random.NextInt64(long.MinValue, long.MaxValue) >> random.Next(64) : s_numbers[random.Next(s_numbers.Length)];
        string? text = s_texts[random.Next(s_texts.Length)];
        int kind = random.Next(8);
        if (type == typeof(sbyte)) return (sbyte)number;
        if (type == typeof(byte)) return (byte)number;
        if (type == typeof(short)) return (short)number;
        if (type == typeof(ushort)) return (ushort)number;
        if (type == typeof(int)) return (int)number;
        if (type == typeof(uint)) return (uint)number;
        if (type == typeof(long)) return number;
        if (type == typeof(ulong)) return (ulong)number;
        if (type == typeof(nint)) return (nint)number;
        if (type == typeof(nuint)) return (nuint)(ulong)number;
        if (type == typeof(int?)) return kind < 2 ? null : (int)number;
        if (type == typeof(long?)) return kind < 2 ? null : number;
        if (type == typeof(bool)) return kind < 4;
        if (type == typeof(char)) return (char)('a' + kind);
        if (type == typeof(string)) return text;
        if (type == typeof(char[])) return new char[random.Next(16)];
        if (type == typeof(byte[])) return kind switch { 0 => null, < 4 => Encoding.UTF8.GetBytes(text + number), 4 => [], _ => [.. Enumerable.Range(0, random.Next(40)).Select(_ => (byte)random.Next(256))] };
        if (type == typeof(string[])) return kind < 2 ? null : new[] { text };
        if (type == typeof(Encoding)) return kind switch { 0 => null, 1 => Encoding.UTF8, 2 => new UTF8Encoding(false, true), 3 => Encoding.ASCII, 4 => Encoding.Latin1, 5 => Encoding.Unicode, 6 => WithOther("x\0y"), _ => WithOther("<>") };
        if (type == typeof(ReadOnlySpan<char>)) return new RealSpan((text ?? "abcdef").ToCharArray(), 0, (text ?? "abcdef").Length);
        if (type == typeof(StringBuilder)) return kind == 0 ? null : new StringBuilder(text, random.Next(1, 20));
        if (type == typeof(MadeTextSamples.ShownNumber)) return kind == 0 ? null : new MadeTextSamples.ShownNumber((int)number);
        if (type == typeof(MadeTextSamples.NamedNumber)) return new MadeTextSamples.NamedNumber { Number = (int)number, Name = text };
        if (type == typeof(EnumTextSamples.Paint?)) return kind < 2 ? null : (EnumTextSamples.Paint)(number % 9);
        if (type.IsEnum) return Enum.ToObject(type, kind < 4 ? number % 8 : number);
        if (type == typeof(HalfMadeTextSamples.Counted)) return kind switch { 0 => null, < 4 => new HalfMadeTextSamples.Twice { Count = (int)number }, _ => new HalfMadeTextSamples.Counted { Count = (int)number } };
        if (type == typeof(Action)) return kind < 3 ? s_changes : s_stays;
        if (type == typeof(DateTime)) return new DateTime(TicksOf(kind, random), (DateTimeKind)random.Next(3));
        if (type == typeof(DateTime?)) return kind < 2 ? null : new DateTime(TicksOf(kind, random));
        if (type == typeof(DateTimeOffset)) return new DateTimeOffset(Math.Clamp(TicksOf(kind, random), TimeSpan.TicksPerDay, DateTime.MaxValue.Ticks - TimeSpan.TicksPerDay), TimeSpan.FromMinutes(kind % 2 == 0 ? 0 : random.Next(-840, 841)));
        if (type == typeof(DateOnly)) return DateOnly.FromDateTime(new DateTime(TicksOf(kind, random)));
        if (type == typeof(TimeOnly)) return TimeOnly.FromDateTime(new DateTime(TicksOf(kind, random)));
        if (type == typeof(TimeSpan)) return new TimeSpan(LengthOf(kind, number, random));
        if (type == typeof(TimeSpan?)) return kind < 2 ? null : new TimeSpan(number);
        if (type == typeof(DateTimeFormatInfo)) return kind == 0 ? null : RealCultures.All[random.Next(RealCultures.All.Count)].DateTimeFormat;
        if (type == typeof(CultureInfo)) return kind switch { 0 => null, < 3 => RealCultures.Asked(new HalfMadeTextSamples.AskedCulture()), _ => RealCultures.All[random.Next(RealCultures.All.Count)] };
        if (type == typeof(IFormatProvider)) return kind switch { 0 => null, < 3 => CultureInfo.InvariantCulture, < 5 => RealCultures.WithOtherSign, _ => NumberFormatInfo.CurrentInfo };
        if (type == typeof(Type)) return kind switch { 0 => null, 1 => typeof(List<>), 2 => typeof(List<>).GetGenericArguments()[0], 3 => typeof(List<int>.Enumerator), 4 => typeof(Dictionary<,>).MakeGenericType(typeof(int), typeof(List<>).GetGenericArguments()[0]), 5 => typeof(int[,]), _ => typeof(MadeTextSamples.NamedNumber) };
        if (type == typeof(object)) return kind switch { 0 => null, 1 => text, 2 => (int)number, 3 => (double)number, 4 => new HalfMadeTextSamples.Twice { Count = 4 }, 5 => new MadeTextSamples.NamedNumber { Name = text }, 6 => new object(), _ => 'c' };
        throw new NotSupportedException($"a value of {type}");
    }

    /// <summary>A point in time, often one with a zero where a format leaves it out.</summary>
    private static long TicksOf(int kind, Random random) => kind switch
    {
        0 => 0, 1 => DateTime.MaxValue.Ticks, 2 => random.NextInt64(3_652_059) * TimeSpan.TicksPerDay, 3 => random.NextInt64(315_537_897_600) * TimeSpan.TicksPerSecond, 4 => random.NextInt64(315_537_897_600_000) * TimeSpan.TicksPerMillisecond,
        _ => random.NextInt64(DateTime.MaxValue.Ticks + 1),
    };

    private static long LengthOf(int kind, long number, Random random) => kind < 4 ? number : random.NextInt64(-100_000_000, 100_000_000) * (kind < 6 ? TimeSpan.TicksPerSecond : 1);

    private static Encoding WithOther(string text)
    {
        var other = (Encoding)Encoding.UTF8.Clone();
        (other.EncoderFallback, other.DecoderFallback) = (new EncoderReplacementFallback(text), new DecoderReplacementFallback(text));
        return other;
    }

    private static readonly Action s_changes = static () => CultureInfo.CurrentCulture = RealCultures.WithOtherSign, s_stays = static () => { };

    private MethodModel ModelOf(MethodInfo method)
    {
        CilMethod compiled = CompiledOf(method);
        CodeModels.InMemoryWithCallees(compiled);
        return CodeModels.InMemoryOf(compiled);
    }

    private CilMethod CompiledOf(MethodInfo method)
        => CilMethod.OfType(method.Module == typeof(object).Module ? _library.Load("System.Private.CoreLib") : _library.Open(_loaded.Location), MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);
}
