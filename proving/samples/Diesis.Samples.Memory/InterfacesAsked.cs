// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.InteropServices;

namespace Diesis.Samples.Memory;

internal interface IGives { int Get(); }

internal sealed class Gives(int number) : IGives { public int Get() => number; }

/// <summary>What an object of the next class runs, though its class does not name the interface.</summary>
[DynamicInterfaceCastableImplementation]
internal interface IGivesForAnother : IGives { int IGives.Get() => 42; }

/// <summary>.NET asks each object of it, and its class has nothing to say. So even two casts of one object can end in two ways.</summary>
internal sealed class SaysItself(bool isOne) : IDynamicInterfaceCastable
{
    public bool IsInterfaceImplemented(RuntimeTypeHandle interfaceType, bool throwIfNotImplemented) => isOne && interfaceType.Equals(typeof(IGives).TypeHandle);
    public RuntimeTypeHandle GetInterfaceImplementation(RuntimeTypeHandle interfaceType) => typeof(IGivesForAnother).TypeHandle;
}

internal static class InterfacesAsked
{
    public static bool OfItself(bool isOne) => (object)new SaysItself(isOne) is IGives;
    public static int CallOfItself(bool isOne) => (object)new SaysItself(isOne) is IGives one ? one.Get() : -1;
    public static bool InstanceOfItself(bool isOne) => typeof(IGives).IsInstanceOfType(new SaysItself(isOne));
    public static bool OfOneOfTwo(bool isOne, bool isOther) => (isOther ? new Gives(1) : (object)new SaysItself(isOne)) is IGives;
    public static bool OfItselfForItsClass(bool isOne) => (object)new SaysItself(isOne) is Gives;
    public static bool OfItselfForWhatItsClassSays(bool isOne) => (object)new SaysItself(isOne) is IDynamicInterfaceCastable;
    public static int OfItsClass(int number) => (object)new Gives(number) is IGives one ? one.Get() : -1;
    public static bool OfAnotherClass(int[] numbers) => (object)new Node { Number = numbers.Length } is IGives;

    public static bool OfAny(object? it) => it is IGives;
    public static bool InstanceOfAny(object? it) => typeof(IGives).IsInstanceOfType(it);
    public static bool OfAnyForAClass(object? it) => it is Exception;
    public static bool InstanceOfAnyForAClass(object? it) => typeof(Exception).IsInstanceOfType(it);
    public static void Put(object?[] all, object? it) => all[0] = it;
    public static int Kept(IGives? one) { var all = new IGives?[2]; all[1] = one; return all[1] is null ? 0 : all.Length; }
    public static void PutException(Exception?[] all, Exception? it) => all[0] = it;
}
