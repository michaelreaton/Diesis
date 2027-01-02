// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis;

/// <summary>Receives deterministic checks while a resource-bounded operation advances.</summary>
internal interface IResourceBudget
{
    /// <summary>Checks the current phase and monotonically increasing progress value.</summary>
    void Check(string phase, long progress);
}

/// <summary>Raised when an operation must stop because it reached a configured resource limit.</summary>
internal sealed class ResourceLimitException : Exception
{
    public ResourceLimitException(
        string phase,
        long progress,
        long currentBytes,
        long limitBytes,
        string reason)
        : base($"Resource limit reached during {phase} at {progress}: {reason}")
    {
        Phase = phase;
        Progress = progress;
        CurrentBytes = currentBytes;
        LimitBytes = limitBytes;
        Reason = reason;
    }

    public string Phase { get; }
    public long Progress { get; }
    public long CurrentBytes { get; }
    public long LimitBytes { get; }
    public string Reason { get; }
}
