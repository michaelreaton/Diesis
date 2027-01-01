// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Text;

namespace Diesis.Samples.Calls;

/// <summary>Types as texts. Of a type that the code names a model says each character.</summary>
public static class TypeNameSamples
{
    public static string OfTypesInTheCode() => typeof(StringBuilder).Name + typeof(StringBuilder).FullName + typeof(Dictionary<int, string[]>) + typeof(Dictionary<int, string>.Enumerator).Name + typeof(int[]).FullName + typeof(List<>).FullName;

    public static string OfSpaces() => $"{typeof(MadeTextSamples).Namespace}|{typeof(EnumTextSamples.Paint).Namespace}|{typeof(EnumTextSamples.Paint[])}";

    public static string OfAnObject(object a) => a.GetType().Name + "|" + a.GetType().FullName + "|" + a.GetType().Namespace + "|" + a.GetType();

    public static string OfAnObjectOfAKnownClass(object a) => a is string text ? text.GetType().Name + a.GetType().FullName : "";

    public static bool IsTheNameOfAnObject(object a, string b) => a.GetType().Name == b;

    public static string WithTheLibrary() => typeof(List<int>).FullName + typeof(int).AssemblyQualifiedName + typeof(List<>);

    public static bool HasNoFullName(Type a) => a.FullName is null;

    public static string LongestOfTwo(Type a, string b) => a.Namespace is { } space && space.Length >= b.Length ? space : b;

    public static string OfAGivenType(Type a) => (a.FullName ?? "none") + a.Name + (a.Namespace is null);
}
