// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;

namespace Diesis.Samples.Memory;

/// <summary>A type that says itself which one it stands for and how it is called.</summary>
internal sealed class TypeOfOthers(Type of, bool isSilent) : TypeDelegator(of)
{
    public override string? FullName => isSilent ? throw new InvalidOperationException() : "another name";
    public override Type UnderlyingSystemType => isSilent ? typeof(string) : typeof(int);
}

/// <summary>Anybody can derive a class from <c>Type</c>, and then .NET asks it where it would know the answer of a type of its own.</summary>
internal static class OwnTypes
{
    private static Type One(int n) => (n & 7) switch { 0 => new TypeDelegator(typeof(int)), 1 => new TypeDelegator(typeof(string)), 2 => new TypeOfOthers(typeof(int), true), 3 => new TypeOfOthers(typeof(int), false), 4 => typeof(string), 5 => null!, _ => typeof(int) };

    public static bool IsSame(int n) => typeof(int).Equals(One(n));
    public static bool IsSameObject(int n) => typeof(int).Equals((object)One(n));
    public static int Disposed(bool isDisposed, int n) { ObjectDisposedException.ThrowIf(isDisposed, One(n)); return n; }
    public static bool AreSame(Type it, Type other) => it.Equals(other);
    public static bool AreSameObjects(Type it, object other) => it.Equals(other);
    public static int DisposedType(bool isDisposed, Type it) { ObjectDisposedException.ThrowIf(isDisposed, it); return 1; }
    public static int DisposedObject(bool isDisposed, int n) { ObjectDisposedException.ThrowIf(isDisposed, (object)One(n)); return n; }
}
