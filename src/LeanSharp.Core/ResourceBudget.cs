using System;

namespace LeanSharp;

/// <summary>Receives deterministic checks while a resource-bounded operation advances.</summary>
public interface IResourceBudget
{
    /// <summary>Checks the current phase and monotonically increasing progress value.</summary>
    void Check(string phase, long progress);
}

/// <summary>Raised when an operation must stop before it consumes the host's memory reserve.</summary>
public sealed class ResourceLimitException : Exception
{
    public ResourceLimitException(
        string phase,
        long progress,
        long currentBytes,
        long limitBytes,
        long availableBytes,
        long reserveBytes,
        string reason)
        : base($"Resource limit reached during {phase} at {progress}: {reason}")
    {
        Phase = phase;
        Progress = progress;
        CurrentBytes = currentBytes;
        LimitBytes = limitBytes;
        AvailableBytes = availableBytes;
        ReserveBytes = reserveBytes;
        Reason = reason;
    }

    public string Phase { get; }
    public long Progress { get; }
    public long CurrentBytes { get; }
    public long LimitBytes { get; }
    public long AvailableBytes { get; }
    public long ReserveBytes { get; }
    public string Reason { get; }
}
