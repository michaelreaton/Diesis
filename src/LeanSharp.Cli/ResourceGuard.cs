using System;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Runtime.InteropServices;
using System.Text;
using LeanSharp;

namespace LeanSharp.Cli;

/// <summary>The bounded memory policy chosen for one CLI operation.</summary>
public readonly record struct ResourcePlan(
    long TotalBytes,
    long AvailableBytes,
    long ReserveBytes,
    long LimitBytes,
    long InputLimitBytes,
    long CurrentBytes,
    bool Allowed,
    string Reason);

/// <summary>Samples the process and host while a load or check advances.</summary>
internal readonly record struct ResourceSnapshot(
    long TotalBytes,
    long AvailableBytes,
    long ProcessBytes,
    long VirtualBytes);

/// <summary>Cooperative checks shared by the loader and the type checker.</summary>
internal sealed class ResourceGuardBudget(
    Func<ResourceSnapshot> snapshot,
    ResourcePlan plan) : IResourceBudget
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

        ResourceSnapshot current = snapshot();
        if (current.ProcessBytes >= plan.LimitBytes)
        {
            throw new ResourceLimitException(
                phase,
                progress,
                current.ProcessBytes,
                plan.LimitBytes,
                current.AvailableBytes,
                plan.ReserveBytes,
                "the process memory ceiling was reached");
        }

        if (current.AvailableBytes <= plan.ReserveBytes)
        {
            throw new ResourceLimitException(
                phase,
                progress,
                current.ProcessBytes,
                plan.LimitBytes,
                current.AvailableBytes,
                plan.ReserveBytes,
                "the host available-memory reserve was reached");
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

/// <summary>Admits CLI workloads only when memory remains bounded and observable.</summary>
public static class ResourceGuard
{
    public const int ResourceLimitExitCode = 70;
    public const string MemoryLimitEnvironmentVariable = "LEANSHARP_MEMORY_LIMIT_BYTES";

    private const long BytesPerMiB = 1024L * 1024L;
    private const long BytesPerGiB = 1024L * BytesPerMiB;
    private const long MinimumReserveBytes = 2L * BytesPerGiB;
    private const long MinimumProcessLimitBytes = 512L * BytesPerMiB;
    public const long DefaultProcessLimitBytes = 8L * BytesPerGiB;
    public const int InputExpansionMultiplier = 3;
    private const uint JobObjectExtendedLimitInformationClass = 9;
    private const uint JobObjectLimitProcessMemory = 0x100;
    private const uint JobObjectLimitKillOnJobClose = 0x2000;
    private const int PosixAddressSpaceResource = 9; // RLIMIT_AS on Linux
    private const ulong PosixResourceLimitInfinity = ulong.MaxValue;

    private static readonly object JobLock = new();
    private static IntPtr _jobHandle;

    /// <summary>Calculates the conservative policy without reading or changing machine state.</summary>
    public static ResourcePlan CalculatePlan(long totalBytes, long availableBytes, long currentBytes)
    {
        if (totalBytes <= 0 || availableBytes < 0 || currentBytes < 0)
        {
            return new ResourcePlan(
                totalBytes,
                availableBytes,
                0,
                0,
                0,
                currentBytes,
                false,
                "the host memory snapshot is invalid");
        }

        long reserveBytes = Math.Max(MinimumReserveBytes, totalBytes / 4);
        long processCeiling = Math.Min(totalBytes / 4, DefaultProcessLimitBytes);
        long inputHeadroom = availableBytes > reserveBytes
            ? availableBytes - reserveBytes
            : 0;
        long limitBytes = Math.Min(processCeiling, inputHeadroom);
        long inputLimitBytes = inputHeadroom / InputExpansionMultiplier;

        bool allowed = limitBytes >= MinimumProcessLimitBytes
            && currentBytes < limitBytes
            && inputHeadroom >= MinimumProcessLimitBytes;
        string reason = allowed
            ? "memory reserve and process ceiling are available"
            : limitBytes < MinimumProcessLimitBytes
                ? "available memory cannot provide the minimum bounded process limit"
                : "the current process is already at the bounded process limit";

        return new ResourcePlan(
            totalBytes,
            availableBytes,
            reserveBytes,
            limitBytes,
            inputLimitBytes,
            currentBytes,
            allowed,
            reason);
    }

    /// <summary>
    /// Creates a budget for one export operation and installs an enforceable host boundary before
    /// the input is read. Hosts without a recognized boundary fail closed.
    /// </summary>
    internal static bool TryEnter(
        string path,
        TextWriter error,
        out ResourceGuardBudget? budget,
        out ResourcePlan plan)
    {
        ArgumentNullException.ThrowIfNull(path);
        ArgumentNullException.ThrowIfNull(error);

        Func<ResourceSnapshot> snapshot = CreateSnapshotSampler();
        ResourceSnapshot initial;
        try
        {
            initial = snapshot();
        }
        catch (Exception ex) when (ex is IOException or InvalidOperationException)
        {
            budget = null;
            plan = new ResourcePlan(0, 0, 0, 0, 0, 0, false, ex.Message);
            WriteFailure(error, plan.Reason);
            return false;
        }

        plan = CalculatePlan(initial.TotalBytes, initial.AvailableBytes, initial.ProcessBytes);
        if (!plan.Allowed)
        {
            budget = null;
            WriteFailure(error, plan.Reason, plan);
            return false;
        }

        if (!TryApplyRequestedLimit(error, ref plan))
        {
            budget = null;
            return false;
        }

        try
        {
            long inputBytes = new FileInfo(path).Length;
            if (inputBytes > plan.InputLimitBytes)
            {
                budget = null;
                WriteFailure(error, "the input file is larger than the available headroom", plan, inputBytes);
                return false;
            }
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or ArgumentException)
        {
            budget = null;
            WriteFailure(error, ex.Message, plan);
            return false;
        }

        if (!TryApplyHostLimit(initial, plan, out string mode, out string failure))
        {
            budget = null;
            WriteFailure(error, failure, plan);
            return false;
        }

        error.WriteLine(
            $"RESOURCE-GUARD mode={mode} totalBytes={plan.TotalBytes} availableBytes={plan.AvailableBytes} " +
            $"reserveBytes={plan.ReserveBytes} limitBytes={plan.LimitBytes} inputLimitBytes={plan.InputLimitBytes}");
        error.Flush();
        budget = new ResourceGuardBudget(snapshot, plan);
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
            $"availableBytes={exception.AvailableBytes} reserveBytes={exception.ReserveBytes} " +
            $"reason={exception.Reason}");
        error.WriteLine("INCOMPLETE: no logical verdict was produced for the resource-limited run");
        error.Flush();
    }

    private static bool TryApplyRequestedLimit(TextWriter error, ref ResourcePlan plan)
    {
        string? text = Environment.GetEnvironmentVariable(MemoryLimitEnvironmentVariable);
        if (string.IsNullOrWhiteSpace(text)) return true;

        if (!long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out long requested)
            || requested <= 0)
        {
            WriteFailure(error, $"{MemoryLimitEnvironmentVariable} must be a positive byte count", plan);
            return false;
        }

        if (requested > plan.LimitBytes)
        {
            WriteFailure(error, $"{MemoryLimitEnvironmentVariable} cannot raise the computed safe limit", plan, requested);
            return false;
        }

        if (requested <= plan.CurrentBytes)
        {
            WriteFailure(error, $"{MemoryLimitEnvironmentVariable} is below current process memory", plan, requested);
            return false;
        }

        plan = plan with
        {
            LimitBytes = requested,
            InputLimitBytes = Math.Min(
                plan.InputLimitBytes,
                requested / InputExpansionMultiplier)
        };
        return true;
    }

    private static void WriteFailure(
        TextWriter error,
        string reason,
        ResourcePlan? plan = null,
        long? observedBytes = null)
    {
        if (plan is ResourcePlan p)
        {
            error.WriteLine(
                $"RESOURCE-GUARD rejected reason={reason} totalBytes={p.TotalBytes} " +
                $"availableBytes={p.AvailableBytes} reserveBytes={p.ReserveBytes} " +
                $"limitBytes={p.LimitBytes} observedBytes={observedBytes ?? p.CurrentBytes}");
        }
        else
        {
            error.WriteLine($"RESOURCE-GUARD rejected reason={reason}");
        }

        error.Flush();
    }

    private static ResourceSnapshot ReadSnapshot()
    {
        using Process process = Process.GetCurrentProcess();
        return ReadSnapshot(process);
    }

    private static Func<ResourceSnapshot> CreateSnapshotSampler()
    {
        Process process = Process.GetCurrentProcess();
        return () => ReadSnapshot(process);
    }

    private static ResourceSnapshot ReadSnapshot(Process process)
    {
        (long processBytes, long virtualBytes) = ReadCurrentProcessMemory(process);
        if (OperatingSystem.IsWindows() && TryReadWindowsMemory(out long total, out long available))
            return new ResourceSnapshot(total, available, processBytes, virtualBytes);

        GCMemoryInfo info = GC.GetGCMemoryInfo();
        total = info.TotalAvailableMemoryBytes > 0
            ? info.TotalAvailableMemoryBytes
            : Math.Max(processBytes * 2, MinimumReserveBytes * 2);
        long loaded = info.MemoryLoadBytes;
        available = loaded > 0 && loaded < total
            ? total - loaded
            : Math.Max(total - processBytes, 0);
        ApplyCgroupLimit(ref total, ref available);
        return new ResourceSnapshot(total, available, processBytes, virtualBytes);
    }

    /// <summary>
    /// Reads fresh process memory without allocating a <see cref="Process"/> or relying on a
    /// cached <see cref="Process"/> snapshot. <see cref="Process.PrivateMemorySize64"/> is
    /// populated lazily and remains stale until <see cref="Process.Refresh"/>; refreshing on
    /// every 256-step budget sample made the safety check itself a hot path. Windows' native
    /// counter is both current and allocation-free. Other hosts retain the refreshed managed
    /// fallback for admission and cooperative diagnostics; the host boundary is installed before
    /// the operation proceeds.
    /// </summary>
    private static (long ProcessBytes, long VirtualBytes) ReadCurrentProcessMemory(Process process)
    {
        if (OperatingSystem.IsWindows()
            && TryReadWindowsProcessMemory(GetCurrentProcess(), out long privateBytes))
        {
            // The native counter is current and allocation-free. Virtual size is only needed
            // for the initial POSIX boundary calculation, never for Windows polling.
            return (privateBytes, 0);
        }

        process.Refresh();
        return (process.PrivateMemorySize64, process.VirtualMemorySize64);
    }

    /// <summary>Test-only access to the same sampler used by the running guard.</summary>
    internal static Func<ResourceSnapshot> CreateSnapshotSamplerForTest()
        => CreateSnapshotSampler();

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

    private static bool TryApplyHostLimit(
        ResourceSnapshot initial,
        ResourcePlan plan,
        out string mode,
        out string failure)
    {
        if (OperatingSystem.IsWindows())
        {
            if (TryApplyWindowsLimit(plan.LimitBytes, out failure))
            {
                mode = "windows-job";
                return true;
            }

            mode = "windows-job";
            return false;
        }

        if (OperatingSystem.IsLinux())
        {
            // A finite cgroup ceiling is the Linux physical-memory boundary. RLIMIT_AS is only
            // defense in depth because it limits virtual address space, not resident memory.
            bool hasCgroupLimit = TryReadFiniteCgroupLimit(out _, out _);
            bool hasAddressSpaceLimit = hasCgroupLimit
                && TryApplyPosixAddressSpaceLimit(initial, plan, out _, out _);
            return ResolveLinuxBoundary(hasCgroupLimit, hasAddressSpaceLimit, out mode, out failure);
        }

        mode = OperatingSystem.IsMacOS() ? "macos" : "unsupported";
        failure = "no enforceable process-memory boundary is available on this host; refusing to start";
        return false;
    }

    /// <summary>Resolves the Linux admission policy without reading host state.</summary>
    internal static bool ResolveLinuxBoundary(
        bool hasCgroupLimit,
        bool hasAddressSpaceLimit,
        out string mode,
        out string failure)
    {
        if (!hasCgroupLimit)
        {
            mode = "linux-cgroup";
            failure = "no finite Linux cgroup memory boundary is available; refusing to start";
            return false;
        }

        mode = hasAddressSpaceLimit ? "linux-cgroup+rlimit-as" : "linux-cgroup";
        failure = "";
        return true;
    }

    private static bool TryApplyPosixAddressSpaceLimit(
        ResourceSnapshot initial,
        ResourcePlan plan,
        out string mode,
        out string failure)
    {
        mode = "linux-rlimit-as";
        failure = "";

        if (!TryCalculateAddressSpaceLimit(
                initial.VirtualBytes,
                initial.ProcessBytes,
                plan.LimitBytes,
                out long addressSpaceLimit))
        {
            failure = "the process virtual-memory footprint cannot be bounded safely";
            return false;
        }

        if (!TryGetPosixAddressSpaceLimit(out PosixResourceLimit current))
        {
            failure = $"the host does not expose POSIX RLIMIT_AS ({Marshal.GetLastWin32Error()})";
            return false;
        }

        ulong target = (ulong)addressSpaceLimit;
        long effectiveLimit = ClampAddressSpaceLimit(addressSpaceLimit, current.Maximum);
        if ((ulong)effectiveLimit != target)
        {
            mode = "linux-rlimit-as-existing";
            return true;
        }

        var requested = new PosixResourceLimit
        {
            Current = (ulong)effectiveLimit,
            Maximum = (ulong)effectiveLimit,
        };
        if (!TrySetPosixAddressSpaceLimit(ref requested))
        {
            failure = $"setrlimit(RLIMIT_AS) failed ({Marshal.GetLastWin32Error()})";
            return false;
        }

        return true;
    }

    private static void ApplyCgroupLimit(ref long total, ref long available)
    {
        if (!TryReadFiniteCgroupLimit(out long maximum, out long usage)) return;
        if (maximum <= 0 || maximum >= total) return;
        total = maximum;
        if (usage > 0)
            available = Math.Min(available, Math.Max(maximum - usage, 0));
    }

    private static bool TryReadFiniteCgroupLimit(out long maximum, out long usage)
    {
        maximum = ReadNumericFile("/sys/fs/cgroup/memory.max");
        usage = ReadNumericFile("/sys/fs/cgroup/memory.current");
        if (maximum <= 0)
        {
            maximum = ReadNumericFile("/sys/fs/cgroup/memory/memory.limit_in_bytes");
            usage = ReadNumericFile("/sys/fs/cgroup/memory/memory.usage_in_bytes");
        }

        return maximum > 0;
    }

    private static long ReadNumericFile(string path)
    {
        try
        {
            string text = File.ReadAllText(path, Encoding.UTF8).Trim();
            return long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out long value)
                && value > 0
                ? value
                : 0;
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            return 0;
        }
    }

    private static bool TryReadWindowsMemory(out long total, out long available)
    {
        var status = new MemoryStatusEx { Length = (uint)Marshal.SizeOf<MemoryStatusEx>() };
        if (!GlobalMemoryStatusEx(ref status)
            || status.TotalPhysicalMemory > long.MaxValue
            || status.AvailablePhysicalMemory > long.MaxValue)
        {
            total = 0;
            available = 0;
            return false;
        }

        total = (long)status.TotalPhysicalMemory;
        available = (long)status.AvailablePhysicalMemory;
        return total > 0;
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
    private struct MemoryStatusEx
    {
        public uint Length;
        public uint MemoryLoad;
        public ulong TotalPhysicalMemory;
        public ulong AvailablePhysicalMemory;
        public ulong TotalPageFile;
        public ulong AvailablePageFile;
        public ulong TotalVirtual;
        public ulong AvailableVirtual;
        public UIntPtr AvailableExtendedVirtual;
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

    [DllImport("kernel32.dll", SetLastError = true)]
    private static extern bool GlobalMemoryStatusEx(ref MemoryStatusEx status);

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
