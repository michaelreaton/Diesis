// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.RegularExpressions;
using Diesis.Rules;
using Xunit;

namespace Diesis.Largo.Tests;

/// <summary>The theorem speaks of everything that can come of calls to the rules. Lean checks the proof about the calls that <c>Reached.lean</c> names, and these tests say that it names them all.</summary>
public class ReachedTests
{
    private static readonly string s_proof = File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Reached.lean"));

    private static readonly string[] s_onlyTell = Regex.Match(s_proof, @"These only tell something: ([\w, ]+)\.").Groups[1].Value.Split(", ");

    // What another class can call: the public methods, and the internal ones.
    private static MethodInfo[] Callable() =>
        [.. typeof(Rules.Rules).GetMethods(BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly).Where(method => !method.IsPrivate)];

    private static string NameOf(MethodInfo method) => method.IsSpecialName ? method.Name["get_".Length..] : method.Name;

    [Fact]
    public void TheProofNamesEveryMethodThatChangesTheRules()
    {
        string[] missing = [.. Callable().Where(method => !s_onlyTell.Contains(NameOf(method)) && !IsNamed(method)).Select(method => method.ToString()!)];
        Assert.Empty(missing);
        Assert.True(Callable().Length > 100);

        static bool IsNamed(MethodInfo method)
        {
            string arguments = string.Concat(Enumerable.Range(0, method.GetParameters().Length).Select(i => $" a{i}"));
            return Regex.IsMatch(s_proof, $@"^  \| \w+ .*Reachable j → .*j\.{method.Name}(_\w+)?{arguments} = \.value .* → Reachable k$", RegexOptions.Multiline);
        }
    }

    [Fact]
    public void EveryOtherMethodIsSaidToTellOnly()
    {
        string[] names = [.. Callable().Select(NameOf)];
        Assert.DoesNotContain(s_onlyTell, name => !names.Contains(name));
        Assert.DoesNotContain(typeof(Rules.Rules).GetProperties(), property => property.CanWrite);
        Assert.DoesNotContain(typeof(Rules.Rules).GetFields(), field => !field.IsLiteral);
        Assert.Single(typeof(Rules.Rules).GetConstructors(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic));
    }
}
