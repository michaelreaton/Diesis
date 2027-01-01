// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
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
