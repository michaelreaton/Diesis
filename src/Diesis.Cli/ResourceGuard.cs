// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Runtime.InteropServices;

namespace Diesis.Cli;

/// <summary>The memory ceiling requested for one CLI operation, if any.</summary>
/// <param name="LimitBytes">The requested ceiling, or zero when none was requested.</param>
public readonly record struct ResourcePlan(
    long LimitBytes,
    long CurrentBytes,
    bool Allowed,
    string Reason)
{
    public bool HasLimit => LimitBytes > 0;
}

/// <summary>Cooperative checks shared by the loader and the type checker.</summary>
internal sealed class ResourceGuardBudget(
    Func<long> readProcessBytes,
    long limitBytes) : IResourceBudget
{
    private const long PollInterval = 256;
    private long _lastLoadProgress = long.MinValue;
    private long _lastLoadBytesProgress = long.MinValue;
    private long _lastArenaProgress = long.MinValue;
    private long _lastTypeCheckProgress = long.MinValue;
    private string? _lastOtherPhase;
    private long _lastOtherProgress = long.MinValue;

    public void Check(string phase, long progress)
    {
        bool shouldSample = phase switch
        {
            "load" => ShouldSample(ref _lastLoadProgress, progress),
            "load-bytes" => ShouldSample(ref _lastLoadBytesProgress, progress),
            "arena" => ShouldSample(ref _lastArenaProgress, progress),
            "type-check" => ShouldSample(ref _lastTypeCheckProgress, progress),
            _ => ShouldSampleOther(phase, progress),
        };
        if (!shouldSample)
            return;

        long current = readProcessBytes();
        if (current >= limitBytes)
        {
            throw new ResourceLimitException(
                phase,
                progress,
                current,
                limitBytes,
                "the requested process memory ceiling was reached");
        }
    }

    private static bool ShouldSample(ref long last, long progress)
    {
        if (last != long.MinValue
            && progress >= last
            && progress - last < PollInterval)
            return false;

        last = progress;
        return true;
    }

    private bool ShouldSampleOther(string phase, long progress)
    {
        if (string.Equals(_lastOtherPhase, phase, StringComparison.Ordinal))
            return ShouldSample(ref _lastOtherProgress, progress);

        _lastOtherPhase = phase;
        _lastOtherProgress = long.MinValue;
        return ShouldSample(ref _lastOtherProgress, progress);
    }
}

/// <summary>Applies an optional, explicitly requested memory ceiling to a CLI operation.</summary>
/// <remarks>
/// The checker imposes no ceiling of its own: how much memory a corpus needs is a property of
/// the corpus, and the operating system, a container or a <c>ulimit</c> already bound the
/// process. Setting <see cref="MemoryLimitEnvironmentVariable"/> asks for a ceiling in bytes.
/// The run then stops with <see cref="ResourceLimitExitCode"/> and an explicit INCOMPLETE line
/// instead of a verdict when the process reaches it. The ceiling is enforced by a Job Object on
/// Windows, by RLIMIT_AS where the host allows it, and by sampling on every host.
/// </remarks>
public static class ResourceGuard
{
    /// <summary>
    /// The run stopped on memory, either the requested ceiling or the machine's own, and gave no
    /// verdict.
    /// </summary>
    /// <remarks>
    /// sysexits <c>EX_TEMPFAIL</c>: neither the input nor the checker is at fault, and the same
    /// run can finish with more memory. Until 10 December 2026 this was 70, which sysexits
    /// reserves for an internal software error; that status now means exactly that
    /// (<see cref="CheckExport.ExitInternalError"/>), so the two can be told apart.
    /// </remarks>
    public const int ResourceLimitExitCode = 75;
    public const string MemoryLimitEnvironmentVariable = "DIESIS_MEMORY_LIMIT_BYTES";

    private const uint JobObjectExtendedLimitInformationClass = 9;
    private const uint JobObjectLimitProcessMemory = 0x100;
    private const uint JobObjectLimitKillOnJobClose = 0x2000;
    private const int PosixAddressSpaceResource = 9; // RLIMIT_AS on Linux
    private const ulong PosixResourceLimitInfinity = ulong.MaxValue;

    private static readonly object JobLock = new();
    private static IntPtr _jobHandle;

    internal static bool TryParseBytes(string text, out long bytes) =>
        long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out bytes) && bytes > 0;

    /// <summary>Interprets the requested ceiling without reading or changing machine state.</summary>
    /// <param name="requestedText">The raw value of the environment variable, or null.</param>
    /// <param name="currentBytes">Memory the process already uses.</param>
    public static ResourcePlan CalculatePlan(string? requestedText, long currentBytes)
        => CalculatePlan(requestedText, currentBytes, null);

    internal static ResourcePlan CalculatePlan(string? requestedText, long currentBytes, long? commandLimit)
    {
        // A command line can tighten a configured limit, never relax or mask it.
        long requested = 0;
        if (!string.IsNullOrWhiteSpace(requestedText) && !TryParseBytes(requestedText, out requested))
            return new ResourcePlan(0, currentBytes, false,
                $"{MemoryLimitEnvironmentVariable} must be a positive byte count");

        string source = MemoryLimitEnvironmentVariable;
        if (commandLimit is long bytes && (requested == 0 || bytes < requested))
        {
            requested = bytes;
            source = "--memory-limit";
        }

        if (requested == 0)
            return new ResourcePlan(0, currentBytes, true, "no memory ceiling was requested");
        if (requested <= currentBytes)
            return new ResourcePlan(requested, currentBytes, false, $"{source} is below current process memory");

        return new ResourcePlan(requested, currentBytes, true, "the requested memory ceiling is in force");
    }

    /// <summary>
    /// Returns the budget for one export operation: null when no ceiling was requested, and a
    /// sampling budget, after installing whatever hard boundary the host offers, when one was.
    /// </summary>
    internal static bool TryEnter(TextWriter error, out IResourceBudget? budget, long? commandLimit = null)
    {
        ArgumentNullException.ThrowIfNull(error);
        budget = null;

        string? requested = Environment.GetEnvironmentVariable(MemoryLimitEnvironmentVariable);
        if (string.IsNullOrWhiteSpace(requested) && commandLimit is null)
            return true;

        Func<long> readProcessBytes = CreateProcessMemorySampler();
        ResourcePlan plan = CalculatePlan(requested, readProcessBytes(), commandLimit);
        if (!plan.Allowed)
        {
            error.WriteLine(
                $"RESOURCE-GUARD rejected reason={plan.Reason} limitBytes={plan.LimitBytes} " +
                $"observedBytes={plan.CurrentBytes}");
            error.Flush();
            return false;
        }

        string mode = ApplyHostLimit(plan);
        error.WriteLine($"RESOURCE-GUARD mode={mode} limitBytes={plan.LimitBytes}");
        error.Flush();
        budget = new ResourceGuardBudget(readProcessBytes, plan.LimitBytes);
        return true;
    }

    /// <summary>Writes a stable, machine-readable resource-limit diagnostic.</summary>
    public static void Report(ResourceLimitException exception, TextWriter error)
    {
        ArgumentNullException.ThrowIfNull(exception);
        ArgumentNullException.ThrowIfNull(error);
        error.WriteLine(
            $"RESOURCE-LIMIT phase={exception.Phase} progress={exception.Progress} " +
            $"currentBytes={exception.CurrentBytes} limitBytes={exception.LimitBytes} " +
            $"reason={exception.Reason}");
        error.WriteLine("INCOMPLETE: no logical verdict was produced for the resource-limited run");
        error.Flush();
    }

    /// <summary>Reports that the runtime could not allocate, in the same form as a ceiling stop.</summary>
    public static void ReportOutOfMemory(OutOfMemoryException exception, TextWriter error)
    {
        ArgumentNullException.ThrowIfNull(exception);
        ArgumentNullException.ThrowIfNull(error);
        error.WriteLine(
            $"RESOURCE-LIMIT phase=allocation progress=0 currentBytes={System.Environment.WorkingSet} " +
            $"limitBytes=0 reason=out-of-memory: {exception.Message}");
        error.WriteLine("INCOMPLETE: no logical verdict was produced for the resource-limited run");
        error.Flush();
    }

    /// <summary>
    /// A sampler of the memory this process holds now. Each call reads a fresh value: a cached
    /// <see cref="Process"/> keeps the figures of its first read until it is refreshed.
    /// </summary>
    /// <remarks>
    /// Windows reports private commit through a native counter, Linux reports resident pages
    /// from <c>/proc/self/statm</c>, and other hosts report the refreshed working set. All three
    /// are cheap enough to read at every sampling point.
    /// </remarks>
    internal static Func<long> CreateProcessMemorySampler()
    {
        if (OperatingSystem.IsWindows())
        {
            return () => TryReadWindowsProcessMemory(GetCurrentProcess(), out long privateBytes)
                ? privateBytes
                : Environment.WorkingSet;
        }

        if (OperatingSystem.IsLinux())
        {
            long pageSize = Environment.SystemPageSize;
            return () => TryReadLinuxResidentPages(out long pages)
                ? pages * pageSize
                : Environment.WorkingSet;
        }

        return () => Environment.WorkingSet;
    }

    /// <summary>Parses the resident-page field of a <c>/proc/[pid]/statm</c> line.</summary>
    internal static bool TryParseStatmResidentPages(ReadOnlySpan<char> statm, out long pages)
    {
        pages = 0;
        int firstSpace = statm.IndexOf(' ');
        if (firstSpace < 0) return false;
        ReadOnlySpan<char> rest = statm[(firstSpace + 1)..];
        int secondSpace = rest.IndexOf(' ');
        ReadOnlySpan<char> field = secondSpace < 0 ? rest.Trim() : rest[..secondSpace];
        return long.TryParse(field, NumberStyles.None, CultureInfo.InvariantCulture, out pages);
    }

    private static bool TryReadLinuxResidentPages(out long pages)
    {
        try
        {
            return TryParseStatmResidentPages(File.ReadAllText("/proc/self/statm"), out pages);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            pages = 0;
            return false;
        }
    }

#if DIESIS_V5
    /// <summary>Reads what Linux can still give to processes without swapping. False on other systems.</summary>
    internal static bool TryReadMachineAvailableBytes(out long bytes)
    {
        bytes = 0;
        if (!OperatingSystem.IsLinux()) return false;
        try
        {
            return TryParseMemAvailable(File.ReadAllText("/proc/meminfo"), out bytes);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            return false;
        }
    }

    /// <summary>Parses the <c>MemAvailable</c> line of <c>/proc/meminfo</c>, which counts in units of 1024 bytes.</summary>
    internal static bool TryParseMemAvailable(ReadOnlySpan<char> meminfo, out long bytes)
    {
        const string Name = "\nMemAvailable:", Unit = " kB";
        bytes = 0;
        int at = meminfo.IndexOf(Name, StringComparison.Ordinal);
        if (at < 0) return false;
        ReadOnlySpan<char> rest = meminfo[(at + Name.Length)..];
        int unit = rest.IndexOf(Unit, StringComparison.Ordinal);
        if (unit < 0 || !long.TryParse(rest[..unit], NumberStyles.AllowLeadingWhite, CultureInfo.InvariantCulture, out long units)
            || units > long.MaxValue / 1024)
            return false;
        bytes = units * 1024;
        return true;
    }
#endif

    /// <summary>
    /// Computes the POSIX address-space ceiling from the current virtual footprint and the
    /// remaining private-memory budget. The result is deliberately pure so overflow and
    /// under-limit cases can be tested without changing the test runner's process limits.
    /// </summary>
    internal static bool TryCalculateAddressSpaceLimit(
        long virtualBytes,
        long currentBytes,
        long limitBytes,
        out long addressSpaceLimit)
    {
        addressSpaceLimit = 0;
        if (virtualBytes <= 0 || currentBytes < 0 || limitBytes <= currentBytes)
            return false;

        long additionalBytes = limitBytes - currentBytes;
        if (virtualBytes > long.MaxValue - additionalBytes)
            return false;

        addressSpaceLimit = virtualBytes + additionalBytes;
        return true;
    }

    /// <summary>Never raises an existing hard limit when selecting the effective ceiling.</summary>
    internal static long ClampAddressSpaceLimit(long requested, ulong existingHardLimit)
    {
        return requested > 0
            && existingHardLimit != PosixResourceLimitInfinity
            && existingHardLimit <= (ulong)requested
            ? (long)existingHardLimit
            : requested;
    }

    /// <summary>
    /// Installs the hard boundary the host offers and names the resulting enforcement mode.
    /// Sampling is always in force, so a host without a hard boundary is still bounded
    /// cooperatively.
    /// </summary>
    private static string ApplyHostLimit(ResourcePlan plan)
    {
        if (OperatingSystem.IsWindows())
            return TryApplyWindowsLimit(plan.LimitBytes, out _) ? "windows-job" : "sampling";

        if (OperatingSystem.IsLinux())
            return TryApplyPosixAddressSpaceLimit(plan) ? "sampling+rlimit-as" : "sampling";

        return "sampling";
    }

    private static bool TryApplyPosixAddressSpaceLimit(ResourcePlan plan)
    {
        long virtualBytes;
        using (Process process = Process.GetCurrentProcess())
            virtualBytes = process.VirtualMemorySize64;

        if (!TryCalculateAddressSpaceLimit(
                virtualBytes,
                plan.CurrentBytes,
                plan.LimitBytes,
                out long addressSpaceLimit))
            return false;

        if (!TryGetPosixAddressSpaceLimit(out PosixResourceLimit current))
            return false;

        long effectiveLimit = ClampAddressSpaceLimit(addressSpaceLimit, current.Maximum);
        if (effectiveLimit != addressSpaceLimit)
            return true; // An existing, tighter hard limit already bounds the process.

        var requested = new PosixResourceLimit
        {
            Current = (ulong)effectiveLimit,
            Maximum = (ulong)effectiveLimit,
        };
        return TrySetPosixAddressSpaceLimit(ref requested);
    }

    private static bool TryReadWindowsProcessMemory(IntPtr process, out long privateBytes)
    {
        var counters = new ProcessMemoryCountersEx
        {
            Size = (uint)Marshal.SizeOf<ProcessMemoryCountersEx>(),
        };

        if (!GetProcessMemoryInfo(process, out counters, counters.Size)
            || counters.PrivateUsage.ToUInt64() > long.MaxValue)
        {
            privateBytes = 0;
            return false;
        }

        privateBytes = (long)counters.PrivateUsage.ToUInt64();
        return true;
    }

    private static bool TryApplyWindowsLimit(long limitBytes, out string failure)
    {
        lock (JobLock)
        {
            if (_jobHandle != IntPtr.Zero)
            {
                failure = "a process memory job is already attached to this process";
                return false;
            }

            IntPtr job = CreateJobObject(IntPtr.Zero, null);
            if (job == IntPtr.Zero)
            {
                failure = $"CreateJobObject failed with Win32 error {Marshal.GetLastWin32Error()}";
                return false;
            }

            var limits = new JobObjectExtendedLimitInformation
            {
                BasicLimitInformation = new JobObjectBasicLimitInformation
                {
                    LimitFlags = JobObjectLimitProcessMemory | JobObjectLimitKillOnJobClose
                },
                ProcessMemoryLimit = new UIntPtr((ulong)limitBytes)
            };

            bool configured = SetInformationJobObject(
                job,
                JobObjectExtendedLimitInformationClass,
                ref limits,
                (uint)Marshal.SizeOf<JobObjectExtendedLimitInformation>());
            if (!configured)
            {
                int win32Error = Marshal.GetLastWin32Error();
                CloseHandle(job);
                failure = $"SetInformationJobObject failed with Win32 error {win32Error}";
                return false;
            }

            if (!AssignProcessToJobObject(job, GetCurrentProcess()))
            {
                int win32Error = Marshal.GetLastWin32Error();
                CloseHandle(job);
                failure = $"AssignProcessToJobObject failed with Win32 error {win32Error}";
                return false;
            }

            // Keep the handle open until process exit. Closing a job configured with
            // JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE terminates the process tree by design.
            _jobHandle = job;
            failure = "";
            return true;
        }
    }

    [StructLayout(LayoutKind.Sequential)]
    private struct ProcessMemoryCountersEx
    {
        public uint Size;
        public uint PageFaultCount;
        public UIntPtr PeakWorkingSetSize;
        public UIntPtr WorkingSetSize;
        public UIntPtr QuotaPeakPagedPoolUsage;
        public UIntPtr QuotaPagedPoolUsage;
        public UIntPtr QuotaPeakNonPagedPoolUsage;
        public UIntPtr QuotaNonPagedPoolUsage;
        public UIntPtr PagefileUsage;
        public UIntPtr PeakPagefileUsage;
        public UIntPtr PrivateUsage;
    }

    [StructLayout(LayoutKind.Sequential)]
    private struct PosixResourceLimit
    {
        public ulong Current;
        public ulong Maximum;
    }

    [StructLayout(LayoutKind.Sequential)]
    private struct JobObjectBasicLimitInformation
    {
        public long PerProcessUserTimeLimit;
        public long PerJobUserTimeLimit;
        public uint LimitFlags;
        public UIntPtr MinimumWorkingSetSize;
        public UIntPtr MaximumWorkingSetSize;
        public uint ActiveProcessLimit;
        public UIntPtr Affinity;
        public uint PriorityClass;
        public uint SchedulingClass;
    }

    [StructLayout(LayoutKind.Sequential)]
    private struct IoCounters
    {
        public ulong ReadOperationCount;
        public ulong WriteOperationCount;
        public ulong OtherOperationCount;
        public ulong ReadTransferCount;
        public ulong WriteTransferCount;
        public ulong OtherTransferCount;
    }

    [StructLayout(LayoutKind.Sequential)]
    private struct JobObjectExtendedLimitInformation
    {
        public JobObjectBasicLimitInformation BasicLimitInformation;
        public IoCounters IoInfo;
        public UIntPtr ProcessMemoryLimit;
        public UIntPtr JobMemoryLimit;
        public UIntPtr PeakProcessMemoryUsed;
        public UIntPtr PeakJobMemoryUsed;
    }

    [DllImport("kernel32.dll", CharSet = CharSet.Unicode, SetLastError = true)]
    private static extern IntPtr CreateJobObject(IntPtr attributes, string? name);

    [DllImport("kernel32.dll", SetLastError = true)]
    private static extern bool SetInformationJobObject(
        IntPtr job,
        uint informationClass,
        ref JobObjectExtendedLimitInformation information,
        uint informationLength);

    [DllImport("kernel32.dll", SetLastError = true)]
    private static extern bool AssignProcessToJobObject(IntPtr job, IntPtr process);

    [DllImport("kernel32.dll", SetLastError = true)]
    private static extern bool CloseHandle(IntPtr handle);

    [DllImport("kernel32.dll", SetLastError = true)]
    private static extern IntPtr GetCurrentProcess();

    [DllImport("psapi.dll", SetLastError = true)]
    private static extern bool GetProcessMemoryInfo(
        IntPtr process,
        out ProcessMemoryCountersEx counters,
        uint size);

    [DllImport("libc", EntryPoint = "getrlimit", SetLastError = true)]
    private static extern int GetPosixResourceLimit(
        int resource,
        out PosixResourceLimit limit);

    [DllImport("libc", EntryPoint = "setrlimit", SetLastError = true)]
    private static extern int SetPosixResourceLimit(
        int resource,
        ref PosixResourceLimit limit);

    private static bool TryGetPosixAddressSpaceLimit(out PosixResourceLimit limit)
    {
        limit = default;
        try
        {
            return GetPosixResourceLimit(PosixAddressSpaceResource, out limit) == 0;
        }
        catch (Exception ex) when (ex is DllNotFoundException or EntryPointNotFoundException or BadImageFormatException)
        {
            return false;
        }
    }

    private static bool TrySetPosixAddressSpaceLimit(ref PosixResourceLimit limit)
    {
        try
        {
            return SetPosixResourceLimit(PosixAddressSpaceResource, ref limit) == 0;
        }
        catch (Exception ex) when (ex is DllNotFoundException or EntryPointNotFoundException or BadImageFormatException)
        {
            return false;
        }
    }
}
