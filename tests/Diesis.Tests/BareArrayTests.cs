// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.IO;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// What <see cref="Table.First"/> relies on: a field that is read without a null test always holds an
/// array, and the first element of an array lies where the program expects it.
/// </summary>
public sealed class BareArrayTests
{
    private const BindingFlags Own = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
    private static readonly Assembly Kernel = typeof(ExprArena).Assembly;

    [Fact]
    public void Arrays_start_where_the_program_expects_them() => Assert.True(ArrayStarts.AreAsExpected());

    // A type that stands for a type parameter, so that calls inside of the helpers are told apart.
    private struct Open;

    /// <summary>The types that a generic method of the kernel is called with anywhere in the kernel.</summary>
    private static HashSet<Type> CalledWith(params MethodInfo[] methods)
    {
        Module module = Kernel.ManifestModule;
        using var file = new PEReader(File.OpenRead(Kernel.Location));
        MetadataReader reader = file.GetMetadataReader();
        int count = reader.GetTableRowCount(TableIndex.MethodSpec);
        Type[] open = [.. Enumerable.Repeat(typeof(Open), 8)];
        var types = new HashSet<Type>();
        for (int row = 1; row <= count; row++)
        {
            // Only the calls asked for are looked at closer: Open does not satisfy what other methods demand of their type.
            MethodSpecificationHandle call = MetadataTokens.MethodSpecificationHandle(row);
            int called = MetadataTokens.GetToken(reader.GetMethodSpecification(call).Method);
            if (!methods.Any(method => method.MetadataToken == called)) continue;
            Type type = module.ResolveMethod(MetadataTokens.GetToken(call), open, open)!.GetGenericArguments()[0];
            if (type != typeof(Open)) types.Add(type);
        }
        return types;
    }

    private static MethodInfo Method(Type owner, string name)
        => owner.GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!;

    [Fact]
    public void Every_type_of_element_is_compared_at_the_start()
    {
        HashSet<Type> used = CalledWith(Method(typeof(Table), "First"), Method(typeof(Table), "Before"),
            Method(typeof(Table), "AtField"), Method(typeof(Table), "AtDoubledField"));
        HashSet<Type> compared = CalledWith(Method(typeof(ArrayStarts), "Is"));
        Assert.True(used.Count > 20, $"only {used.Count} types were found");
        Assert.Empty(used.Except(compared).Select(type => type.ToString()));
        Assert.Empty(compared.Except(used).Select(type => type.ToString()));
    }

    /// <summary>The fields with an array whose place is taken somewhere in the kernel. All that the helpers read are among them.</summary>
    private static HashSet<FieldInfo> FieldsRead()
    {
        const byte loadFieldPlace = 0x7C;
        Module module = Kernel.ManifestModule;
        var fields = new HashSet<FieldInfo>();
        foreach (Type type in Kernel.GetTypes())
        {
            if (type.FullName!.Split('+')[0] is not ("Diesis.ValueStore" or "Diesis.ValueChecker" or "Diesis.LevelArena" or "Diesis.ExprArena")) continue;
            foreach (MethodBase method in type.GetMethods(Own | BindingFlags.Static).Concat<MethodBase>(type.GetConstructors(Own)))
            {
                byte[] body = method.GetMethodBody()?.GetILAsByteArray() ?? [];
                for (int at = 0; at + 5 <= body.Length; at++)
                {
                    if (body[at] != loadFieldPlace) continue;
                    int token = BitConverter.ToInt32(body, at + 1);
                    if (token >>> 24 != 0x04 || (token & 0xFF_FFFF) is 0 || !Exists(token)) continue;
                    FieldInfo field = module.ResolveField(token, null, null)!;
                    if (field.FieldType.IsArray && !field.IsStatic) fields.Add(field);
                }
            }
        }
        return fields;
    }

    private static readonly int Fields = CountFields();

    private static int CountFields()
    {
        using var file = new PEReader(File.OpenRead(Kernel.Location));
        return file.GetMetadataReader().GetTableRowCount(TableIndex.Field);
    }

    private static bool Exists(int token) => (token & 0xFF_FFFF) <= Fields;

    private static readonly HashSet<FieldInfo> Read = FieldsRead();

    /// <summary>Goes through everything of the kernel that can be reached from here, and names each field without its array.</summary>
    private static List<string> Missing(HashSet<string>? seenFields, params object[] roots)
    {
        var missing = new List<string>();
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var waiting = new Stack<object>(roots);
        while (waiting.TryPop(out object? item))
        {
            if (!item.GetType().IsValueType && !seen.Add(item)) continue;
            if (item is IEnumerable items and not Array)
            {
                foreach (object? one in items) if (one is ValueStore or ValueChecker) waiting.Push(one);
                continue;
            }
            for (Type? type = item.GetType(); type is not null && type.Assembly == Kernel; type = type.BaseType)
            {
                foreach (FieldInfo field in type.GetFields(Own))
                {
                    object? value = field.GetValue(item);
                    if (Read.Contains(field))
                    {
                        seenFields?.Add(field.Name);
                        if (value is null) missing.Add($"{type.Name}.{field.Name}");
                    }
                    if (value is null or Array or string || field.FieldType.IsPrimitive || field.FieldType.IsEnum) continue;
                    if (value.GetType().Assembly == Kernel || value is Stack<ValueStore>) waiting.Push(value);
                }
            }
        }
        return missing;
    }

    [Fact]
    public void No_field_that_is_read_this_way_may_say_that_it_can_be_null()
    {
        var nullability = new NullabilityInfoContext();
        Assert.True(Read.Count > 40, $"only {Read.Count} fields were found");
        Assert.Empty(Read.Where(field => nullability.Create(field).ReadState == NullabilityState.Nullable).Select(field => field.Name));
    }

    [Theory]
    [InlineData(2_048, 0, 0, 0)]
    [InlineData(2_048, 1, 0, 0)]
    [InlineData(2_048, 3, 0, 0)]
    [InlineData(65_536, 0, 0, 0)]
    [InlineData(65_536, 0, 1 << 18, 1 << 19)]
    public void A_store_has_all_its_arrays_from_the_start_and_keeps_them(int capacity, int shift, int session, int room)
    {
        var store = new ValueStore(capacity, cacheShift: shift, sessionValues: session, valueRoom: room);
        Assert.Empty(Missing(null, store));
        for (int round = 0; round < 3; round++)
        {
            uint env = ValueStore.EmptyEnv, head = store.MkConstMono(new NameId(1));
            for (uint i = 0; i < 10_000; i++)
            {
                uint value = store.MkApp1(head, store.MkNatSmall(i + 100));
                env = store.EnvPush(i % 200 == 0 ? ValueStore.EmptyEnv : env, value);
                store.EnvFrame([value, head]);
                store.GetOrCreateCanonicalLocal(i, head);
                int closure = store.FindClosure(Nth(i), env, 0, out uint bucket);
                if (closure == 0) store.AddClosure(Nth(i), env, 0, bucket);
                if (i % 100 == 0) store.SyncFlatEnv(env);
            }
            Assert.Empty(Missing(null, store));
            if (round == 0) store.ResetSession(maxRetainedValues: 4_096);
            else store.ResetForCompaction();
            Assert.Empty(Missing(null, store));
        }
        store.Abandon();
        Assert.Empty(Missing(null, store));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public void A_checker_and_its_scratch_stores_have_all_their_arrays(int sessionBudget)
    {
        int looks = 0, rented = 0;
        var fields = new HashSet<string>();
        Assert.Null(ClosedScratchReductionTests.CheckCountDown(useValueChecker: true, unfoldFirst: true, count: 3_000, sessionBudget, checker =>
        {
            looks++;
            Assert.Empty(Missing(fields, checker));
            if (checker.ValueCheckerForTesting is not { } values) return;
            // The checker drops its scratch stores after each declaration. So they are taken and given back here, the way it does it.
            MethodInfo rent = typeof(ValueChecker).GetMethod("RentScratchStore", Own)!, giveBack = typeof(ValueChecker).GetMethod("ReturnScratchStore", Own)!;
            for (int depth = 0; depth < 2; depth++)
            {
                for (int time = 0; time < 2; time++)    // A new store, then one that was used before.
                {
                    var store = (ValueStore)rent.Invoke(values, null)!;
                    rented++;
                    Assert.Empty(Missing(fields, store));
                    store.MkApp1(store.MkConstMono(new NameId(1)), store.MkNatSmall(1_000));
                    Assert.Empty(Missing(fields, store));
                    giveBack.Invoke(values, [store]);
                    Assert.Empty(Missing(fields, checker));
                }
                typeof(ValueChecker).GetMethod("DropScratchStores", Own)!.Invoke(values, null);
                CheckerWays.EnterScratch(values, 1);
                Assert.Empty(Missing(fields, checker));
            }
            CheckerWays.EnterScratch(values, -2);
        }));
        Assert.Equal(2, looks);
        Assert.Equal(8, rented);
        // The walk came to every field that is read this way.
        Assert.Empty(Read.Select(field => field.Name).Except(fields));
    }

    [Fact]
    public void Levels_of_a_fork_and_of_its_copy_have_all_their_arrays()
    {
        var levels = new LevelArena();
        for (int i = 0; i < 200; i++) levels.Succ(levels.Param(new NameId(i + 1)));
        levels.Freeze();
        LevelArena fork = levels.Fork();
        for (int i = 0; i < 200; i++) fork.Normalize(fork.Succ(fork.Param(new NameId(i + 500))));
        Assert.Empty(Missing(null, levels, fork));
    }

    // The one instance of the fault that all this is against: the walk must see a field without its array.
    [Fact]
    public void The_walk_notices_a_field_without_its_array()
    {
        var store = new ValueStore();
        FieldInfo field = typeof(ValueStore).GetField("EnvPool", Own)!;
        Assert.Contains(field, Read);
        field.SetValue(store, null);
        Assert.Equal(["ValueStore.EnvPool"], Missing(null, store));
    }
}
