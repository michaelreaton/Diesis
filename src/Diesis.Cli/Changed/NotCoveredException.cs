// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Cli.Changed;

/// <summary>
/// Something the comparison with a record does not cover: a line in another layout, a damaged
/// record, a name stated twice. It says nothing about the export, which is then checked in full.
/// </summary>
internal sealed class NotCoveredException(string reason) : Exception(reason);
