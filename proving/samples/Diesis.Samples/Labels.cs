// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>An attribute whose constructor does something. .NET runs that when somebody asks for the attribute.</summary>
[AttributeUsage(AttributeTargets.Interface)]
internal sealed class LabelAttribute(string text) : Attribute
{
    public string Text { get; } = text.Trim();
}
