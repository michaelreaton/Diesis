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

/// <summary>The theorem speaks of everything that can come of calls to the rules. Lean checks the proof about the calls that <c>Reached.lean</c> names, and these tests say that it names them all.
/// A method that it does not name must change nothing. We do not take anybody's word for that: in the model of the compiled class, a method that changes the machine gives the machine back.</summary>
public class ReachedTests
{
    private static readonly string s_proof = File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Reached.lean"));

    private static readonly string[] s_onlyTell = Regex.Match(s_proof, @"These only tell something: ([\w, ]+)\.").Groups[1].Value.Split(", ");

    private static readonly string[] s_compiled = File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "Compiled.lean"));

    // What another class can call: the public methods, and the internal ones.
    private static MethodInfo[] Callable() =>
        [.. typeof(Rules.Rules).GetMethods(BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly).Where(method => !method.IsPrivate)];

    private static string NameOf(MethodInfo method) => method.IsSpecialName ? method.Name["get_".Length..] : method.Name;

    /// <summary>Whether the model of the method is there, and no machine is among what it gives. Of several methods with one name, all must be so.</summary>
    private static bool ChangesNothing(MethodInfo method)
    {
        var head = new Regex($@"^def Compiled\.Diesis\.Rules\.Rules\.{method.Name}(_\w+)? .* : Dotnet\.Outcome (?<result>[^:]+) :=$");
        string[] results = [.. s_compiled.Select(line => head.Match(line)).Where(match => match.Success).Select(match => match.Groups["result"].Value)];
        return results.Length > 0 && !results.Any(result => result.Contains(typeof(Rules.Rules).FullName!, StringComparison.Ordinal));
    }

    [Fact]
    public void TheProofNamesEveryMethodThatChangesTheRules()
    {
        string[] missing = [.. Callable().Where(method => !IsNamed(method) && !ChangesNothing(method)).Select(method => method.ToString()!)];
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
        Assert.All(Callable().Where(method => s_onlyTell.Contains(NameOf(method))), method => Assert.True(ChangesNothing(method), method.ToString()));
        Assert.False(ChangesNothing(typeof(Rules.Rules).GetMethod(nameof(Rules.Rules.Forget))!));
        Assert.DoesNotContain(typeof(Rules.Rules).GetProperties(), property => property.CanWrite);
        Assert.DoesNotContain(typeof(Rules.Rules).GetFields(), field => !field.IsLiteral);
        Assert.Single(typeof(Rules.Rules).GetConstructors(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic));
    }
}
