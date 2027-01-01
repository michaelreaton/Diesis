// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods that read <c>readonly</c> static fields which a static constructor has written in one place.</summary>
internal static class OnceSetSamples
{
    public abstract class Voice
    {
        public abstract int Speak(int n);
    }

    public sealed class Loud(int by) : Voice
    {
        public override int Speak(int n) => n * by;
    }

    public class Pair
    {
        public object? First;
        public int Second;
        public Pair Copy() => (Pair)MemberwiseClone();
    }

    public sealed class Triple : Pair
    {
        public int Third;
    }

    public static class Row<T>
    {
        public static readonly T[] All = new T[3];
    }

    private static readonly object s_lock = new();
    private static readonly int[] s_table = new int[4];
    private static readonly int s_most = 12, s_least = -7;
    private static readonly long s_far = 5, s_below = -5;
    private static readonly byte s_small = 200;
    private static readonly double s_half = 0.5;
    private static readonly string s_name = "abc";
    private static readonly object s_asObject = "abcd";
    private static readonly Func<int, int> s_twice = static n => 2 * n;
    private static readonly Voice s_voice = new Loud(3);
    private static readonly int[] s_primes = [2, 3, 5, 7, 11];
    private static readonly string[] s_names = ["a", "b"];
    private static readonly ISet<int> s_set = new HashSet<int> { 3, 4 };
    private static readonly Pair s_filled = new Triple { First = "x", Second = 8, Third = 9 };
    private static readonly Pair s_changed = new();
    private static readonly object[] s_things = [new Loud(1), "x", new Triple { Second = 1 }];

    public static bool IsStillTheSame(Action f)
    {
        object before = s_lock;
        f();
        return ReferenceEquals(before, s_lock);
    }

    public static int LengthBesideACall(Action f)
    {
        f();
        return s_table.Length;
    }

    private static void AddToWhatChanges() => s_changed.Second++;

    /// <summary>A delegate that the model does not know, because no code makes one of this method. Each run begins with the same numbers.</summary>
    internal static object AddsToWhatChanges()
    {
        s_changed.Second = 5;
        return typeof(OnceSetSamples).GetMethod(nameof(AddToWhatChanges), BindingFlags.Static | BindingFlags.NonPublic)!.CreateDelegate<Action>();
    }

    public static int BeforeAndAfter(Action f)
    {
        Pair one = s_changed;
        int before = one.Second;
        f();
        return (3 * before) + one.Second;
    }

    public static bool StaysEmpty(Action f)
    {
        bool wasEmpty = NotOnceSetSamples.ByAChoice.Field is null;
        f();
        return wasEmpty == (NotOnceSetSamples.ByAChoice.Field is null);
    }

    public static int OfTables(int n) => s_primes.Length + s_primes[n & 3] + s_names.Length + (s_set is HashSet<int> ? 1 : 0) + s_filled.Second + s_things.Length;

    public static long Numbers(int n) => ((n * s_most) + s_least + s_small) * (s_far + (s_below * n)) * (s_half > 0 ? 1 : 2);

    public static int LengthOfAName(int n) => s_name.Length + ((string)s_asObject).Length + n;

    public static int CallsWhatItHas(int n) => s_twice(n) + 1;

    public static int AsksTheOneThereIs(int n) => s_voice.Speak(n);

    public static bool IsOfItsClass() => s_voice is Loud;

    public static int OfAGenericType(int n) => Row<string>.All.Length + Row<int>.All[n & 1];

    public static object? FormatOfNoCulture(int n) => CultureInfo.InvariantCulture.GetFormat(n > 2 ? typeof(string) : typeof(int));

    public static int CopiesAnObject(int n)
    {
        var one = new Triple { First = s_name, Second = n, Third = n + 1 };
        Pair copy = one.Copy();
        one.Second = -1;
        one.Third = -1;
        return copy is Triple { First: "abc" } other ? (other.Second * 10) + other.Third + (ReferenceEquals(copy, one) ? 1000 : 0) : -2;
    }

    public static int CopiesWhatItGets(Pair? one)
    {
        Pair copy = one!.Copy();
        copy.Second++;
        return ReferenceEquals(copy.First, one.First) && copy.GetType() == one.GetType() ? copy.Second - one.Second : -1;
    }
}

/// <summary>Fields that look the same, and of which the code does not say in one place what is in them, or not at all times.</summary>
internal static class NotOnceSetSamples
{
    private static readonly bool s_isHuge = Environment.ProcessorCount > 1_000_000;

    public static class ByAChoice
    {
        public static readonly object? Field = s_isHuge ? new object() : null;
    }

    public static class OnOneWay
    {
        public static readonly object? Field;

        static OnOneWay()
        {
            if (s_isHuge) Field = new object();
        }
    }

    public static class BesideACatch
    {
        public static readonly object? Field;

        static BesideACatch()
        {
            try
            {
                if (!s_isHuge) throw new InvalidOperationException();
                Field = new object();
            }
            catch (InvalidOperationException)
            {
            }
        }
    }

    public static class Twice
    {
        public static readonly object? Field = new();

        static Twice() => Field = s_isHuge ? Field : null;
    }

    public static class ByItsReferenceToo
    {
        public static readonly object? Field;

        static ByItsReferenceToo()
        {
            ref object? place = ref Field;
            Field = new();
            place = s_isHuge ? place : null;
        }
    }

    public static class ThroughAReference
    {
        public static readonly object? Field = new();

        public static void Empty() => Unsafe.AsRef(in Field) = null;
    }

    public static class OfEachThread
    {
        [ThreadStatic]
        public static readonly object? Field;

        static OfEachThread() => Field = new();
    }

    public static class NotReadOnly
    {
        public static object? Field = new();
    }

    public static class ByAMethod
    {
        public static readonly object? Field = Give();

        private static object? Give() => null;
    }
}

/// <summary>A method runs before the static constructor has written the field that it reads.</summary>
internal static class TooEarlySamples
{
    public static readonly bool WasThere = IsThere();
    private static readonly object s_one = new();

    public static bool IsThere() => s_one is not null;
}

/// <summary>What a model says of a <c>readonly</c> static field that the static constructor has written in one place: it is a constant, also for a call of which nobody knows what it does.</summary>
public sealed class OnceSetTests : IDisposable
{
    private readonly Assembly _loaded = typeof(OnceSetSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(OnceSetSamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. Methods().Select(static m => m.Name)];

    private static MethodInfo[] Methods() => typeof(OnceSetSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    /// <summary>The models of these methods read nothing of it from the memory, so the call that nobody knows is the only thing that they do not say.</summary>
    [Theory, MemberData(nameof(Names))]
    public void A_field_that_is_written_once_is_a_constant(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        MethodModel model = ModelOf(method);
        Type[] parameters = [.. method.GetParameters().Select(static p => p.ParameterType)];
        string[] unknown = [.. MethodTranslator.EveryPlace(model.Root).Select(static p => p.Step).OfType<MemoryCallStep>().Select(static c => c.Unknown).OfType<string>().Distinct()];
        Assert.Equal(parameters is [var only] && only == typeof(Action) ? ["virtual void System.Action.Invoke()"] : [], unknown);
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(method));
        Assert.DoesNotContain("staticsOf", models.Write(), StringComparison.Ordinal);
        var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true };
        foreach (Func<object?>[] input in Inputs(parameters))
        {
            (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(model, new RealCall(method), () => [.. input.Select(static make => make())]);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}: {outcome}, {about}");
        }
    }

    /// <summary>C# makes the object, writes into it, and only then puts it into the field.</summary>
    [Theory]
    [InlineData("s_primes", ILOpCode.Newarr)]
    [InlineData("s_names", ILOpCode.Newarr)]
    [InlineData("s_things", ILOpCode.Newarr)]
    [InlineData("s_set", ILOpCode.Newobj)]
    [InlineData("s_filled", ILOpCode.Newobj)]
    [InlineData("s_asObject", ILOpCode.Ldstr)]
    public void The_instruction_that_makes_the_object_is_found_behind_those_that_fill_it(string field, ILOpCode maker)
        => Assert.Equal(maker, Once(typeof(OnceSetSamples), field)!.Value!.Value.Operation);

    [Theory]
    [InlineData(typeof(NotOnceSetSamples.ByAChoice))]
    [InlineData(typeof(NotOnceSetSamples.OnOneWay))]
    [InlineData(typeof(NotOnceSetSamples.BesideACatch))]
    [InlineData(typeof(NotOnceSetSamples.Twice))]
    [InlineData(typeof(NotOnceSetSamples.ByItsReferenceToo))]
    [InlineData(typeof(NotOnceSetSamples.ByAMethod))]
    public void Of_a_field_that_can_be_empty_it_is_only_known_that_it_stays(Type type)
    {
        OnceSet known = Once(type, "Field")!;
        Assert.False(known.Value is { Operation: ILOpCode.Newobj or ILOpCode.Newarr or ILOpCode.Ldstr });
        Assert.False(known.IsAlone);
    }

    [Theory]
    [InlineData(typeof(NotOnceSetSamples.ThroughAReference))]
    [InlineData(typeof(NotOnceSetSamples.OfEachThread))]
    [InlineData(typeof(NotOnceSetSamples.NotReadOnly))]
    public void Nothing_is_said_of_a_field_that_can_be_written_later(Type type) => Assert.Null(Once(type, "Field"));

    /// <summary>The model says that the field has an object, and that holds only when the static constructor has come to its end. So the model asks for that.</summary>
    [Fact]
    public void A_method_that_can_come_too_early_asks_for_the_end_of_the_static_constructor()
    {
        Assert.False(TooEarlySamples.WasThere);
        Assert.True(TooEarlySamples.IsThere());
        MethodModel model = ModelOf(typeof(TooEarlySamples).GetMethod(nameof(TooEarlySamples.IsThere))!);
        Assert.Contains(model.Conditions(), static c => c.Kind == ConditionKind.StartedType);
        Assert.DoesNotContain(ModelOf(typeof(OnceSetSamples).GetMethod(nameof(OnceSetSamples.IsStillTheSame))!).Conditions(), static c => c.Kind == ConditionKind.StartedType);
    }

    /// <summary>While it runs, the field may still be empty.</summary>
    [Fact]
    public void The_static_constructor_itself_reads_the_field_from_the_memory()
    {
        CodeAssembly assembly = _library.Open(_loaded.Location);
        var models = new CodeModels();
        models.AddInMemory(CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(typeof(TooEarlySamples).MetadataToken), ".cctor").Single());
        Assert.DoesNotContain("onceSet", models.Write(), StringComparison.Ordinal);
    }

    private OnceSet? Once(Type type, string field)
    {
        CodeAssembly assembly = _library.Open(_loaded.Location);
        return _library.StaticFields.OnceIn(assembly, MetadataTokens.FieldDefinitionHandle(type.GetField(field, BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic)!.MetadataToken));
    }

    private MethodModel ModelOf(MethodInfo method)
    {
        CilMethod compiled = CompiledOf(method);
        CodeModels.InMemoryWithCallees(compiled);
        return CodeModels.InMemoryOf(compiled);
    }

    private CilMethod CompiledOf(MethodInfo method)
        => CilMethod.OfType(_library.Open(_loaded.Location), MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);

    private static IEnumerable<Func<object?>[]> Inputs(Type[] parameters) => parameters switch
    {
        [] => [[]],
        [var one] when one == typeof(int) => new[] { -3, 0, 1, 2, 3, 100 }.Select(static n => (Func<object?>[])[() => n]),
        [var one] when one == typeof(OnceSetSamples.Pair) =>
            [[() => null], [() => new OnceSetSamples.Pair { First = "x", Second = 3 }], [() => new OnceSetSamples.Triple { First = new int[2], Second = 4, Third = 5 }]],
        _ => [[static () => (Action)(static () => { })], [OnceSetSamples.AddsToWhatChanges], [static () => (Action)(static () => throw new InvalidOperationException())]],
    };
}
