// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using System.Runtime.Serialization;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal class BaseOrderException : InvalidOperationException
{
    public int Code { get; }

    public BaseOrderException() { }

    public BaseOrderException(string? message) : base(message ?? "order error") { }

    public BaseOrderException(int code, string? message) : base(message ?? "order error")
    {
        Code = code;
        HResult = unchecked((int)0x80131600);
    }

    public BaseOrderException(string? message, Exception? inner) : base(message, inner) { }
}

internal sealed class MissingOrderException : BaseOrderException
{
    public long? Position { get; }

    public MissingOrderException(int code) : this(code, null, null) { }

    public MissingOrderException(int code, long? position, string? message) : base(code, message)
    {
        Position = position;
    }
}

internal sealed class CustomRootException : Exception
{
    public CustomRootException(string? message) : base(string.IsNullOrEmpty(message) ? "default" : message) { }
}

internal sealed class ThrowingCtorException : Exception
{
    public ThrowingCtorException(int x)
    {
        if (x == 0) throw new ArgumentException("bad");
    }
}

internal sealed class DividingCtorException : Exception
{
    public int Ratio { get; }

    public DividingCtorException(int x) => Ratio = 10 / x;
}

internal sealed class MutatingCtorException : Exception
{
    public MutatingCtorException(int[] items) => items[0] = 99;
}

internal sealed class LoopingCtorException : Exception
{
    public int Steps { get; }

    public LoopingCtorException(int n)
    {
        int s = 0;
        while (n > 0) { n--; s++; }
        Steps = s;
    }
}

internal class VirtualCtorException : Exception
{
    public VirtualCtorException() => Note();

    protected virtual void Note() { }
}

internal sealed class DerivedVirtualCtorException : VirtualCtorException
{
    protected override void Note() { }
}

internal sealed class StaticEffectException : Exception
{
    static StaticEffectException() => Console.Out.Flush();
}

internal sealed class GenericCustomException<T> : Exception
{
    public T? Detail { get; }
    public GenericCustomException(T detail) => Detail = detail;
}

internal sealed class FormattedSpanException : Exception
{
    public FormattedSpanException(TimeSpan span)
        : base(string.Format("The span {0} is out of range.", span)) { }
}

internal sealed class FormattedInvariantDateException : Exception
{
    public FormattedInvariantDateException(DateOnly date)
        : base(string.Format(CultureInfo.InvariantCulture, "Date {0} is out of range.", date)) { }
}

internal sealed class BadFormatCtorException : Exception
{
    public BadFormatCtorException(int x)
        : base(string.Format("bad {0:Z}", x)) { }
}

internal sealed class NonConstantFormatCtorException : Exception
{
    public NonConstantFormatCtorException(string format, int x)
        : base(string.Format(format, x)) { }
}

internal sealed class UntrackedObjectFormatCtorException : Exception
{
    public UntrackedObjectFormatCtorException(object value)
        : base(string.Format("value {0}", value)) { }
}

internal sealed class NonInvariantDateCtorException : Exception
{
    public NonInvariantDateCtorException(DateOnly date)
        : base(string.Format("Date {0}", date)) { }
}

internal sealed class CurrentCultureFormatCtorException : Exception
{
    public CurrentCultureFormatCtorException(int x)
        : base(string.Format(CultureInfo.CurrentCulture, "x={0}", x)) { }
}

/// <summary>Both change something of the program when the constructor of an exception sets <c>Source</c>.</summary>
internal static class SourcesSet
{
    public static int Count;
}

internal class QuietSourceException : Exception
{
    public QuietSourceException()
    {
        Source = "here";
        HelpLink = "there";
        HResult = 5;
    }
}

internal sealed class LoudSourceException : Exception
{
    public override string? Source { get => base.Source; set { SourcesSet.Count++; base.Source = value; } }

    public LoudSourceException() => Source = "here";
}

internal sealed class LoudBelowException : QuietSourceException
{
    public override string? Source { get => base.Source; set { SourcesSet.Count++; base.Source = value; } }
}

/// <summary>Two variables have one array of the pool, and each gives it back.</summary>
internal sealed class TwoTextsException : Exception
{
    public TwoTextsException()
    {
        var one = new DefaultInterpolatedStringHandler(256, 0);
        DefaultInterpolatedStringHandler two = one;
        _ = one.ToStringAndClear();
        _ = two.ToStringAndClear();
    }
}

internal class RowException : Exception
{
    private int _row;

    public RowException() => Row = 5;

    public virtual int Row { get => _row; set => _row = value; }
}

internal sealed class LoudRowException : RowException
{
    public override int Row { get => base.Row; set => SourcesSet.Count++; }
}

/// <summary>There is no thirteenth month.</summary>
internal sealed class DayException : Exception
{
    private readonly DateTime _day;

    public DayException(int month) => _day = new DateTime(2026, month, 1);

    public DateTime Day => _day;
}

internal sealed class TwoDaysException : Exception
{
    private readonly DateTime _first, _second;

    public TwoDaysException(int month)
    {
        var day = new DateTime(2026, month, 1);
        _first = day;
        _second = day;
    }

    public long Ticks => _first.Ticks + _second.Ticks;
}

internal static class LoudField
{
    public static readonly int Row;

    static LoudField()
    {
        SourcesSet.Count++;
        Row = 5;
    }
}

internal sealed class LoudFieldException : Exception
{
    public LoudFieldException() => HResult = LoudField.Row;
}

/// <summary>Numbers have no format of this name.</summary>
internal sealed class FormattedRowException(int row) : Exception($"{row:Q7}");

/// <summary>A culture that someone made can do anything when it is asked how to write a number.</summary>
internal sealed class WrittenForException(IFormatProvider? provider) : Exception(string.Format(provider, "{0}", 1));

/// <summary>Here the text of the other exception is made.</summary>
internal sealed class JoinedObjectsException(Exception? inner) : Exception(string.Concat(inner, 1));

/// <summary>Methods exercising custom exceptions and exception factories. They are read in their compiled form.</summary>
internal static class ProposedCustomExceptions
{
    private static MissingOrderException MakeSingle(int code) => new(code);

    private static Exception MakeByCode(int code) => code switch
    {
        0 => new MissingOrderException(code, 12L, "missing"),
        1 => new BaseOrderException(code, null),
        2 => new CustomRootException(""),
        _ => new ArgumentOutOfRangeException(nameof(code)),
    };

    private static Exception? MakeMaybe(int code) => code switch
    {
        0 => null,
        1 => new MissingOrderException(code),
        _ => new CustomRootException("bad"),
    };

    private static MissingOrderException MakeOrThrow(int x)
    {
        if (x < 0) throw new BaseOrderException("negative");
        return new MissingOrderException(x);
    }

    private static BaseOrderException WrapInner(string message, Exception? inner) => new(message, inner);

    private static void ThrowViaFactory(int code) => throw MakeByCode(code);

    public static int ThrowOwnDirect(int x)
    {
        if (x < 0) throw new MissingOrderException(x);
        if (x == 0) throw new CustomRootException(null);
        return x + 1;
    }

    public static int ThrowQuietSource(int x) => x > 0 ? x : throw new QuietSourceException();

    public static int RefusedLoudSource(int x) => x > 0 ? x : throw new LoudSourceException();

    public static int RefusedLoudBelow(int x) => x > 0 ? x : throw new LoudBelowException();

    public static int RefusedLoudRow(int x) => x > 0 ? x : throw new LoudRowException();

    public static int RefusedDay(int x) => x > 0 ? x : throw new DayException(x);

    public static int RefusedTwoDays(int x) => x > 0 ? x : throw new TwoDaysException(x);

    public static int RefusedLoudField(int x) => x > 0 ? x : throw new LoudFieldException();

    public static int RefusedFormattedRow(int x) => x > 0 ? x : throw new FormattedRowException(x);

    public static int RefusedWrittenFor(int x) => x > 0 ? x : throw new WrittenForException(null);

    public static int RefusedJoinedObjects(int x) => x > 0 ? x : throw new JoinedObjectsException(null);

    public static int RefusedTwoTexts(int x) => x > 0 ? x : throw new TwoTextsException();

    internal sealed class NestedException : Exception { }

    /// <summary>The name of a nested type has a plus in .NET.</summary>
    public static int ThrowNested(int x) => x > 0 ? x : throw new NestedException();

    public static int ThrowFromSingleFactory(int x)
    {
        if (x < 0) throw MakeSingle(x);
        return x * 2;
    }

    public static int ThrowFromBranchingFactory(int code)
    {
        if (code < 0) return -code;
        throw MakeByCode(code);
    }

    public static int ThrowViaVoidHelper(int code)
    {
        if (code < 0) return code + 10;
        ThrowViaFactory(code);
        return 0;
    }

    public static int ThrowIfFactoryReturnsException(int code)
    {
        Exception? problem = MakeMaybe(code);
        if (problem is not null) throw problem;
        return 42;
    }

    public static int ThrowNullableDirectly(int code)
    {
        throw MakeMaybe(code)!;
    }

    public static int ThrowFromThrowingFactory(int x)
    {
        if (x > 10) return x;
        throw MakeOrThrow(x);
    }

    public static int CatchCustomHierarchy(int which)
    {
        try
        {
            if (which == 0) throw new MissingOrderException(1);
            if (which == 1) throw new BaseOrderException("base");
            if (which == 2) throw new CustomRootException("root");
            if (which == 3) throw MakeByCode(0);
            if (which == 4) throw MakeMaybe(0)!;
            return 100;
        }
        catch (MissingOrderException)
        {
            return 10;
        }
        catch (BaseOrderException)
        {
            return 20;
        }
        catch (InvalidOperationException)
        {
            return 30;
        }
        catch (NullReferenceException)
        {
            return 40;
        }
        catch (CustomRootException)
        {
            return 50;
        }
    }

    public static int CatchCustomAsBase(int which)
    {
        try
        {
            if (which == 0) throw new MissingOrderException(7);
            if (which == 1) throw new CustomRootException("x");
            return which;
        }
        catch (InvalidOperationException)
        {
            return -1;
        }
    }

    public static int WrapCaughtException(int which)
    {
        try
        {
            if (which == 0) throw new CustomRootException("inner");
            return which;
        }
        catch (CustomRootException ex)
        {
            throw WrapInner("outer", ex);
        }
    }

    public static int CatchWrappedCustomException(int which)
    {
        try
        {
            try
            {
                if (which == 0) throw new CustomRootException("inner");
                return which;
            }
            catch (CustomRootException ex)
            {
                throw WrapInner("outer", ex);
            }
        }
        catch (BaseOrderException)
        {
            return -9;
        }
    }

    public static int TernaryExceptions(bool first)
    {
        Exception ex = first ? new MissingOrderException(1) : new CustomRootException("other");
        throw ex;
    }

    public static int ExceptionLocalAcrossLoop(int count)
    {
        Exception ex = new CustomRootException("bad");
        int total = 0;
        for (int i = 0; i < count; i++) total += i;
        if (total < 0) throw ex;
        return total;
    }

    public static int ThrowFormattedSpan(int seconds)
    {
        if (seconds < 0) throw new FormattedSpanException(TimeSpan.FromSeconds(seconds));
        return seconds;
    }

    public static int ThrowFormattedInvariantDate(int year)
    {
        var date = new DateOnly(year, 1, 1);
        if (year < 2000) throw new FormattedInvariantDateException(date);
        return date.DayOfYear;
    }

    private static Exception MakeReturningOrThrowing(int x)
    {
        if (x < 0) return new MissingOrderException(x);
        int q = 10 / x;
        return q > 0 ? new CustomRootException("ok") : new CustomRootException("neg");
    }

    public static int CatchBranchingFactoryReturnAndThrow(int x)
    {
        int marker = 100;
        try
        {
            marker = 200;
            throw MakeReturningOrThrowing(x);
        }
        catch (MissingOrderException)
        {
            return marker + 1;
        }
        catch (DivideByZeroException)
        {
            return marker + 2;
        }
        catch (CustomRootException)
        {
            return marker + 3;
        }
    }

    // ---- claims for --propose ------------------------------------------------------------

    public static bool PositiveDoesNotThrow(int x) => x < 1 || ThrowOwnDirect(x) == x + 1;

    public static bool CatchHierarchyMatchesDerived(int which)
        => which != 0 || CatchCustomHierarchy(which) == 10;

    public static bool NullableFactoryNullReturns42() => ThrowIfFactoryReturnsException(0) == 42;

    /// <summary>Wrong: code 0 throws MissingOrderException, not returning normally.</summary>
    public static bool WrongMissingGuard(int x) => ThrowOwnDirect(x) > 0;

    /// <summary>Wrong: ThrowNullableDirectly(0) throws NullReferenceException.</summary>
    public static bool WrongNullFactoryThrow(int code) => ThrowNullableDirectly(code) == 0;

    // ---- refused neighbours --------------------------------------------------------------

    public static Exception RefusedReturnException(int x) => new MissingOrderException(x);

    public static void RefusedThrowingCtor(int x) => throw new ThrowingCtorException(x);

    public static void RefusedDividingCtor(int x) => throw new DividingCtorException(x);

    public static void RefusedMutatingCtor(int[] items) => throw new MutatingCtorException(items);

    public static void RefusedLoopingCtor(int n) => throw new LoopingCtorException(n);

    public static void RefusedVirtualCtor() => throw new VirtualCtorException();

    public static void RefusedStaticEffectCtor() => throw new StaticEffectException();

    public static void RefusedGenericCustomException(int x) => throw new GenericCustomException<int>(x);

    public static void RefusedBadFormatCtor(int x) => throw new BadFormatCtorException(x);

    public static void RefusedNonConstantFormatCtor(string format, int x) => throw new NonConstantFormatCtorException(format, x);

    public static void RefusedUntrackedObjectFormatCtor(object value) => throw new UntrackedObjectFormatCtorException(value);

    public static void RefusedNonInvariantDateFormatCtor(int year) => throw new NonInvariantDateCtorException(new DateOnly(year, 1, 1));

    public static void RefusedCurrentCultureFormatCtor(int x) => throw new CurrentCultureFormatCtorException(x);

    public static void RefusedThrowUnknownParameter(Exception ex) => throw ex;

    public static string? RefusedInspectFactoryException(int code) => MakeSingle(code).Message;

    private static MissingOrderException MutatingFactory(int[] items)
    {
        items[0] = 1;
        return new MissingOrderException(1);
    }

    public static void RefusedMutatingFactory(int[] items) => throw MutatingFactory(items);

    private static MissingOrderException LoopingFactory(int n)
    {
        int s = 0;
        for (int i = 0; i < n; i++) s += i;
        return new MissingOrderException(s);
    }

    public sealed class ExceptionWithMethod : Exception
    {
        private readonly int _code = 42;
        public int ConstantCode() => _code;
        public Exception MakeAnother() => new MissingOrderException(_code);
    }

    public static int RefusedMethodOnExceptionParameter(ExceptionWithMethod ex) => ex.ConstantCode();

    public static void RefusedFactoryMethodOnExceptionParameter(ExceptionWithMethod ex) => throw ex.MakeAnother();

    public static int RefusedMethodOnNewException() => new ExceptionWithMethod().ConstantCode();

    public static void RefusedLoopingFactory(int n) => throw LoopingFactory(n);
}

/// <summary>Tests for custom exception types and <c>throw Make(...)</c>: agreement with .NET, refused neighbours, and proof checks.</summary>
public class CustomExceptionTests
{
    private static readonly string Here = typeof(ProposedCustomExceptions).Assembly.Location;

    private static void CheckAgrees(string method, int[] inputs, int expectedThrows)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedCustomExceptions).FullName}.{method}");
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(ProposedCustomExceptions).GetMethod(method)!;
        int thrown = 0;
        foreach (int input in inputs)
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [input], static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({input}): model {ends}, dotnet {exception ?? "returns"}");
            if (exception is not null) thrown++;
        }
        Assert.Equal(expectedThrows, thrown);
    }

    [Theory]
    [InlineData(nameof(ProposedCustomExceptions.ThrowOwnDirect), new[] { -5, 0, 1, 7 }, 2)]
    [InlineData(nameof(ProposedCustomExceptions.ThrowNested), new[] { -1, 0, 1 }, 2)]
    [InlineData(nameof(ProposedCustomExceptions.ThrowFromSingleFactory), new[] { -2, -1, 0, 5 }, 2)]
    [InlineData(nameof(ProposedCustomExceptions.ThrowFromBranchingFactory), new[] { -3, 0, 1, 2, 3, 99 }, 5)]
    [InlineData(nameof(ProposedCustomExceptions.ThrowViaVoidHelper), new[] { -3, 0, 1, 2, 3 }, 4)]
    [InlineData(nameof(ProposedCustomExceptions.ThrowIfFactoryReturnsException), new[] { 0, 1, 2, -1 }, 3)]
    [InlineData(nameof(ProposedCustomExceptions.ThrowNullableDirectly), new[] { 0, 1, 2 }, 3)]
    [InlineData(nameof(ProposedCustomExceptions.ThrowFromThrowingFactory), new[] { -1, 0, 5, 11 }, 3)]
    [InlineData(nameof(ProposedCustomExceptions.CatchCustomHierarchy), new[] { 0, 1, 2, 3, 4, 5 }, 0)]
    [InlineData(nameof(ProposedCustomExceptions.CatchCustomAsBase), new[] { 0, 1, 2 }, 1)]
    [InlineData(nameof(ProposedCustomExceptions.WrapCaughtException), new[] { 0, 1 }, 1)]
    [InlineData(nameof(ProposedCustomExceptions.CatchWrappedCustomException), new[] { 0, 1 }, 0)]
    [InlineData(nameof(ProposedCustomExceptions.ExceptionLocalAcrossLoop), new[] { 0, 1, 4 }, 0)]
    [InlineData(nameof(ProposedCustomExceptions.CatchBranchingFactoryReturnAndThrow), new[] { -1, 0, 2 }, 0)]
    public void Custom_exceptions_and_factories_agree_with_dotnet(string method, int[] inputs, int expectedThrows)
        => CheckAgrees(method, inputs, expectedThrows);

    /// <summary>A division throws the exception of .NET. A model that knows both by one name would take the one for the other in a <c>catch</c>.</summary>
    [Theory]
    [InlineData("Written.DivideByZeroException", true)]
    [InlineData("System.DivideByZeroException", false)]
    public void An_exception_with_the_name_of_one_of_dotnet_is_refused(string name, bool hasModel)
        => InWrittenAssembly((module, user) =>
        {
            TypeBuilder own = module.DefineType(name, TypeAttributes.Public, typeof(ApplicationException));
            ILGenerator code = user.DefineMethod("Throw", MethodAttributes.Public | MethodAttributes.Static, typeof(void), []).GetILGenerator();
            code.Emit(OpCodes.Newobj, own.DefineDefaultConstructor(MethodAttributes.Public));
            code.Emit(OpCodes.Throw);
            own.CreateType();
        }, path =>
        {
            if (hasModel) Assert.Single(CompiledCodeTests.ModelsOf(path, "Written.User.Throw").Methods);
            else Assert.Equal("an exception with the name of another", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "Written.User.Throw")).Construct);
        });

    /// <summary>
    /// Some constructors throw an exception of their own, such as that of <c>AggregateException</c> for <c>null</c>. Every public one of the core library is given nothing at all here, and either the model says
    /// what .NET does, or there is none.
    /// </summary>
    [Fact]
    public void Each_exception_of_dotnet_is_thrown_as_its_model_says_or_refused()
    {
        ConstructorInfo[] all = [.. typeof(object).Assembly.GetExportedTypes().Where(static t => typeof(Exception).IsAssignableFrom(t) && !t.IsAbstract).SelectMany(static t => t.GetConstructors())
            .Where(static c => c.GetParameters().All(static p => p.ParameterType.Name != "SerializationInfo"))];
        InWrittenAssembly((_, user) =>
        {
            for (int i = 0; i < all.Length; i++)
            {
                ILGenerator code = user.DefineMethod($"Throw{i}", MethodAttributes.Public | MethodAttributes.Static, typeof(void), []).GetILGenerator();
                foreach (ParameterInfo parameter in all[i].GetParameters())
                {
                    if (!parameter.ParameterType.IsValueType) code.Emit(OpCodes.Ldnull);
                    else if (parameter.ParameterType == typeof(int)) code.Emit(OpCodes.Ldc_I4_1);
                    else code.Emit(OpCodes.Ldloc, code.DeclareLocal(parameter.ParameterType));
                }
                code.Emit(OpCodes.Newobj, all[i]);
                code.Emit(OpCodes.Throw);
            }
        }, path =>
        {
            var context = LoadedCopies.New("written");
            // From memory, since Windows does not delete the file of an assembly that is loaded.
            using var file = new MemoryStream(File.ReadAllBytes(path));
            Type user = context.LoadFromStream(file).GetType("Written.User")!;
            int modeled = 0, another = 0;
            for (int i = 0; i < all.Length; i++)
            {
                string thrown = Assert.Throws<TargetInvocationException>(() => user.GetMethod($"Throw{i}")!.Invoke(null, null)).InnerException!.GetType().FullName!;
                if (thrown != all[i].DeclaringType!.FullName) another++;
                MethodModel model;
                try
                {
                    model = Assert.Single(CompiledCodeTests.ModelsOf(path, $"Written.User.Throw{i}").Methods).Model;
                }
                catch (NotModeledException)
                {
                    continue;
                }
                modeled++;
                Assert.Equal(thrown, Assert.IsType<ThrowStep>(model.Root.Step).Exception);
            }
            Assert.True(modeled > 250 && another > 0, $"{modeled} of {all.Length} have a model, and {another} throw another exception");
        });
    }

    private static void InWrittenAssembly(Action<ModuleBuilder, TypeBuilder> write, Action<string> check)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-exceptions-").FullName;
        try
        {
            string path = Path.Combine(folder, "Written.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
            ModuleBuilder module = assembly.DefineDynamicModule("Written");
            TypeBuilder user = module.DefineType("Written.User", TypeAttributes.Public);
            write(module, user);
            user.CreateType();
            assembly.Save(path);
            check(path);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    [Fact]
    public void Ternary_custom_exceptions_agree_with_dotnet()
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedCustomExceptions).FullName}.{nameof(ProposedCustomExceptions.TernaryExceptions)}");
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == nameof(ProposedCustomExceptions.TernaryExceptions)).Model;
        MethodBase compiled = typeof(ProposedCustomExceptions).GetMethod(nameof(ProposedCustomExceptions.TernaryExceptions))!;
        foreach (bool flag in (bool[])[true, false])
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [flag], static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{flag}: model {ends}, dotnet {exception ?? "returns"}");
            Assert.NotNull(exception);
        }
    }

    [Fact]
    public void Sample_OwnException_now_models_and_agrees_with_dotnet()
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            CodeModels models = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.Refused.OwnException");
            var runner = new ModelRunner(models);
            var context = LoadedCopies.New("own-exception");
            MethodModel model = models.Methods.Single(m => m.Model.Method.Name == "OwnException").Model;
            MethodBase compiled = CompiledCodeSupport.Loaded(context.LoadFromAssemblyPath(path), model.Method);
            foreach (int x in (int[])[-1, 0, 1])
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [x], static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{optimized} {x}: model {ends}, dotnet {exception ?? "returns"}");
                Assert.Equal(x < 0 ? "Diesis.Samples.StrangeException" : null, exception);
            }
        }
    }

    [Theory]
    [InlineData(nameof(ProposedCustomExceptions.ThrowQuietSource))]
    [InlineData(nameof(ProposedCustomExceptions.ThrowFormattedSpan))]
    [InlineData(nameof(ProposedCustomExceptions.ThrowFormattedInvariantDate))]
    public void Custom_exceptions_with_harmless_string_format_in_ctor_agree_with_dotnet(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedCustomExceptions).FullName}.{method}");
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(ProposedCustomExceptions).GetMethod(method)!;
        int[] inputs = method == nameof(ProposedCustomExceptions.ThrowFormattedSpan)
            ? [-10, -1, 0, 1, 60]
            : [1, 1999, 2000, 2026];
        foreach (int x in inputs)
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [x], static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({x}): model {ends}, dotnet {exception ?? "returns"}");
        }
    }

    [Theory]
    [InlineData(nameof(ProposedCustomExceptions.RefusedReturnException), "an exception that is given back")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedThrowingCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedDividingCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedMutatingCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedLoopingCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedVirtualCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedStaticEffectCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedGenericCustomException), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedBadFormatCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedNonConstantFormatCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedUntrackedObjectFormatCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedNonInvariantDateFormatCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedCurrentCultureFormatCtor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedLoudSource), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedLoudBelow), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedLoudRow), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedDay), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedTwoDays), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedLoudField), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedFormattedRow), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedWrittenFor), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedJoinedObjects), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedTwoTexts), "an exception with a type of its own")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedThrowUnknownParameter), "an exception that was not made here")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedInspectFactoryException))]
    [InlineData(nameof(ProposedCustomExceptions.RefusedMutatingFactory), "an exception from a method that changes state")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedLoopingFactory), "an exception from a method with a loop")]
    [InlineData(nameof(ProposedCustomExceptions.RefusedMethodOnExceptionParameter))]
    [InlineData(nameof(ProposedCustomExceptions.RefusedFactoryMethodOnExceptionParameter))]
    [InlineData(nameof(ProposedCustomExceptions.RefusedMethodOnNewException))]
    public void Unsupported_custom_exception_shapes_are_refused(string method, string? expectedConstruct = null)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(ProposedCustomExceptions).FullName}.{method}"));
        NotModeledException problem = Assert.Throws<NotModeledException>(() => new CodeModels().Add(found));
        if (expectedConstruct is not null) Assert.Equal(expectedConstruct, problem.Construct);
    }

    /// <summary>
    /// In CIL, the constructor of an exception can do what C# has no word for. It uses a struct that it has not written, directly, out of a field or in the constructor of its base class: then .NET writes the text of whatever lies there. Or
    /// it names a field that is not one of its own object.
    /// </summary>
    [Theory]
    [InlineData("a struct that is written is boxed", true)]
    [InlineData("a struct that is not written is boxed", false)]
    [InlineData("a struct that is not written is kept", false)]
    [InlineData("a struct that is not written is handed on", false)]
    [InlineData("a struct that is written is handed on", true)]
    [InlineData("its own field is written", true)]
    [InlineData("a static field is written", false)]
    [InlineData("a static field is read", false)]
    [InlineData("a field of another class is written", false)]
    [InlineData("a method writes its own field", true)]
    [InlineData("a method writes a static field", false)]
    [InlineData("an object goes for a text", false)]
    [InlineData("a number goes for a longer one", false)]
    [InlineData("the constructor of another class is called", false)]
    [InlineData("a field of null is read", false)]
    [InlineData("a field of an argument is written", false)]
    [InlineData("the text of a number", true)]
    [InlineData("the text of a number that is not written", false)]
    [InlineData("the base class reads itself from a record", false)]
    public void The_constructor_of_an_exception_has_a_model_only_for_what_is_known_to_do_nothing_else(string what, bool isKnown)
        => KeptDelegateTests.Check(isKnown ? null : "an exception with a type of its own", "Use", module =>
        {
            const MethodAttributes Public = MethodAttributes.Public;
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), above = module.DefineType("Written.Above", TypeAttributes.Public, typeof(Exception)), own = module.DefineType("Written.Own", TypeAttributes.Public, above),
                other = module.DefineType("Written.Other", TypeAttributes.Public, typeof(Exception));
            FieldBuilder shared = own.DefineField("Shared", typeof(int), FieldAttributes.Public | FieldAttributes.Static), count = own.DefineField("Count", typeof(int), FieldAttributes.Public), ofOther = other.DefineField("Count", typeof(int), FieldAttributes.Public),
                day = own.DefineField("Day", typeof(DateOnly), FieldAttributes.Public), length = own.DefineField("Length", typeof(long), FieldAttributes.Public);
            ConstructorInfo root = typeof(Exception).GetConstructor([])!, rootOfText = typeof(Exception).GetConstructor([typeof(string)])!;
            MethodInfo invariant = typeof(CultureInfo).GetProperty("InvariantCulture")!.GetMethod!, format = typeof(string).GetMethod("Format", [typeof(IFormatProvider), typeof(string), typeof(object)])!, concat = typeof(string).GetMethod("Concat", [typeof(string), typeof(string)])!, written = typeof(int).GetMethod("ToString", [])!;
            ConstructorInfo ofRecord = typeof(Exception).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic, [typeof(SerializationInfo), typeof(StreamingContext)])!;
            ConstructorBuilder plain = above.DefineConstructor(Public, CallingConventions.HasThis, []), ofDay = above.DefineConstructor(Public, CallingConventions.HasThis, [typeof(DateOnly)]), made = own.DefineConstructor(Public, CallingConventions.HasThis, [typeof(int), own]),
                ofOtherClass = other.DefineConstructor(Public, CallingConventions.HasThis, []);
            foreach (ConstructorBuilder simple in (ConstructorBuilder[])[plain, ofOtherClass]) HandWrittenCodeTests.Write(simple.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Call, root), OpCodes.Ret]);
            HandWrittenCodeTests.Write(ofDay.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Call, invariant), (OpCodes.Ldstr, "{0}"), OpCodes.Ldarg_1, (OpCodes.Box, typeof(DateOnly)), (OpCodes.Call, format), (OpCodes.Call, rootOfText), OpCodes.Ret]);
            MethodBuilder keep = own.DefineMethod("Keep", Public, typeof(void), [typeof(int)]);
            HandWrittenCodeTests.Write(keep.GetILGenerator(), [OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, what == "a method writes a static field" ? shared : count), OpCodes.Ret]);

            made.InitLocals = false;
            ILGenerator code = made.GetILGenerator();
            LocalBuilder there = code.DeclareLocal(typeof(DateOnly)), text = code.DeclareLocal(typeof(string)), number = code.DeclareLocal(typeof(int)), context = code.DeclareLocal(typeof(StreamingContext));
            object[] begin = [OpCodes.Ldarg_0, (OpCodes.Call, plain)], clear = [(OpCodes.Ldloca, there), (OpCodes.Initobj, typeof(DateOnly))],
                write = [(OpCodes.Call, invariant), (OpCodes.Ldstr, "{0}"), (OpCodes.Ldloc, there), (OpCodes.Box, typeof(DateOnly)), (OpCodes.Call, format), (OpCodes.Stloc, text)];
            HandWrittenCodeTests.Write(code, what switch
            {
                "a struct that is written is boxed" => [.. begin, .. clear, .. write],
                "a struct that is not written is boxed" => [.. begin, .. write],
                "a struct that is not written is kept" => [.. begin, OpCodes.Ldarg_0, (OpCodes.Ldloc, there), (OpCodes.Stfld, day), (OpCodes.Call, invariant), (OpCodes.Ldstr, "{0}"), OpCodes.Ldarg_0, (OpCodes.Ldfld, day), (OpCodes.Box, typeof(DateOnly)), (OpCodes.Call, format), (OpCodes.Stloc, text)],
                "a struct that is not written is handed on" => [OpCodes.Ldarg_0, (OpCodes.Ldloc, there), (OpCodes.Call, ofDay)],
                "a struct that is written is handed on" => [.. clear, OpCodes.Ldarg_0, (OpCodes.Ldloc, there), (OpCodes.Call, ofDay)],
                "its own field is written" => [.. begin, OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, count)],
                "a static field is written" => [.. begin, OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, shared)],
                "a static field is read" => [.. begin, OpCodes.Ldarg_0, (OpCodes.Ldfld, shared), OpCodes.Pop],
                "a field of another class is written" => [.. begin, OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, ofOther)],
                "a field of null is read" => [.. begin, OpCodes.Ldnull, (OpCodes.Ldfld, count), OpCodes.Pop],
                "a field of an argument is written" => [.. begin, OpCodes.Ldarg_2, OpCodes.Ldarg_1, (OpCodes.Stfld, count)],
                "the text of a number" => [.. begin, OpCodes.Ldarg_1, (OpCodes.Stloc, number), (OpCodes.Ldloca, number), (OpCodes.Call, written), (OpCodes.Stloc, text)],
                "the text of a number that is not written" => [.. begin, (OpCodes.Ldloca, number), (OpCodes.Call, written), (OpCodes.Stloc, text)],
                "the base class reads itself from a record" => [(OpCodes.Ldloca, context), (OpCodes.Initobj, typeof(StreamingContext)), OpCodes.Ldarg_0, OpCodes.Ldnull, (OpCodes.Ldloc, context), (OpCodes.Call, ofRecord)],
                "an object goes for a text" => [.. begin, OpCodes.Ldarg_0, (OpCodes.Ldstr, "a"), (OpCodes.Call, concat), (OpCodes.Stloc, text)],
                "a number goes for a longer one" => [.. begin, OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, length)],
                "the constructor of another class is called" => [OpCodes.Ldarg_0, (OpCodes.Call, ofOtherClass)],
                _ => [.. begin, OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Call, keep)],
            });
            code.Emit(OpCodes.Ret);
            HandWrittenCodeTests.Write(KeptDelegateTests.Method(user, "Use", out _), [OpCodes.Ldarg_0, OpCodes.Ldnull, (OpCodes.Newobj, made), OpCodes.Throw]);
            return [above, other, own, user];
        });

    /// <summary>.NET has an exception that takes the text for its message as an argument, and then puts a number into it. Whoever makes it decides whether that works.</summary>
    [Fact]
    public void A_text_that_an_exception_of_dotnet_is_given_is_no_format_that_is_known()
    {
        string path = typeof(System.Threading.ReaderWriterLock).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        CilMethod makes = Assert.Single(CodeModels.Find(library.Open(path), "System.Threading.ReaderWriterLock.GetNotOwnerException"));
        Assert.Equal("an exception with a type of its own", Assert.Throws<NotModeledException>(() => new CodeModels().Add(makes)).Construct);
    }

    /// <summary>
    /// A <c>ret</c> in a <c>try</c> block is none: .NET does not run such a method. No compiler writes one, but the instructions alone look like those of any other constructor.
    /// </summary>
    [Fact]
    public void A_constructor_that_returns_out_of_a_try_block_has_no_model()
        => KeptDelegateTests.Check("an exception with a type of its own", "", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false), own = module.DefineType("Written.Own", TypeAttributes.Public, typeof(Exception));
            ConstructorBuilder made = own.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            ILGenerator code = made.GetILGenerator();
            code.BeginExceptionBlock();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, typeof(Exception).GetConstructor([])!);
            code.Emit(OpCodes.Ret);
            code.BeginCatchBlock(typeof(Exception));
            code.Emit(OpCodes.Pop);
            code.EndExceptionBlock();
            code.Emit(OpCodes.Ret);
            code = KeptDelegateTests.Method(user, "Use", out _);
            code.Emit(OpCodes.Newobj, made);
            code.Emit(OpCodes.Throw);
            return [own, user];
        });

    [Fact]
    public void True_claims_are_proved_and_wrong_claims_are_refused()
    {
        string host = typeof(ProposedCustomExceptions).FullName!;
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedCustomExceptions.PositiveDoesNotThrow)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedCustomExceptions.CatchHierarchyMatchesDerived)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedCustomExceptions.NullableFactoryNullReturns42)}").Exit);

        (int guardExit, string guardText) = ProposeTests.Propose($"{host}.{nameof(ProposedCustomExceptions.WrongMissingGuard)}");
        Assert.Equal(CheckExport.ExitRejected, guardExit);
        Assert.Contains("throws", guardText, StringComparison.Ordinal);

        (int nullExit, string nullText) = ProposeTests.Propose($"{host}.{nameof(ProposedCustomExceptions.WrongNullFactoryThrow)}");
        Assert.Equal(CheckExport.ExitRejected, nullExit);
        Assert.Contains("throws System.NullReferenceException", nullText, StringComparison.Ordinal);
    }
}
