// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Cli.Project;

/// <summary>The Lean versions there is a kernel for. The tool <c>diesis</c> has all of them and picks one.</summary>
internal static class LeanTool
{
    public static readonly string[] Versions = ["4.33.1", "4.34.0", "4.34.1", "4.35.0", "4.36.0", "4.37.0", "4.37.1", "4.38.0-rc1"];
}
