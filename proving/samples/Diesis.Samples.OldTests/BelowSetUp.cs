// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using NUnit.Framework;
using Xunit;

namespace NUnit.Framework
{
    /// <summary>The name is all that Diesis looks for. So the samples need no second test framework.</summary>
    [AttributeUsage(AttributeTargets.Class)]
    internal sealed class SetUpFixtureAttribute : Attribute;
}

namespace Diesis.Samples.OldTests.SetUpForAll
{
    /// <summary>NUnit calls this once, before the first test in this namespace, and not for the classes outside of it.</summary>
    [SetUpFixture]
    internal static class ForAll
    {
        [Trait("before", "all")]
        public static void Begin()
        {
        }
    }

    internal static class BelowSetUp
    {
        public static Action<string> Claim => static _ => OldTests.Sign();

        public static Action<string> Whole => static _ =>
        {
            ForAll.Begin();
            OldTests.Sign();
        };
    }
}
