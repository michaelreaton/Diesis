// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

// Marks with the names of xUnit v3. These tests run with an older one.
namespace Xunit.Runner.Common;

[AttributeUsage(AttributeTargets.Assembly)]
internal sealed class RegisterRunnerReporterAttribute(Type reporter) : Attribute
{
    public Type Reporter => reporter;
}

[AttributeUsage(AttributeTargets.Assembly)]
internal sealed class RegisterResultWriterAttribute(Type writer) : Attribute
{
    public Type Writer => writer;
}

[AttributeUsage(AttributeTargets.Assembly)]
internal sealed class RegisterConsoleResultWriterAttribute(Type writer) : Attribute
{
    public Type Writer => writer;
}
