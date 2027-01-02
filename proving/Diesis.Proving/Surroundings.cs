// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Frozen;
using System.Collections.Generic;

namespace Diesis.Proving;

/// <summary>What .NET asks outside of all code that can be read: the system, the runtime, other threads, the collector.</summary>
/// <remarks>
/// A model cannot say what comes back. It is an input of the method, as its parameters are, and the model says what the method does for each answer. So every entry here has one line that says what is asked. A method of .NET with code that only
/// has no model yet does not belong here.
/// </remarks>
internal static partial class Surroundings
{
    /// <summary>What a method does of which a model follows no code.</summary>
    public enum Effect
    {
        /// <summary>It changes nothing that the code of a program could see, and gives nothing back.</summary>
        Nothing,

        /// <summary>It gives a number, and changes nothing either.</summary>
        Number,

        /// <summary>It gives a text, and changes nothing either.</summary>
        Text,

        /// <summary>The same, or null.</summary>
        TextOrNull,

        /// <summary>It writes a text into the span that it is given last, and gives back the part with the text.</summary>
        Characters,

        /// <summary>It never comes back.</summary>
        Ends,

        /// <summary>It hands what it is given to another thread, which begins with it when the method has ended, and gives nothing back.</summary>
        HandsOver,

        /// <summary>It gives whatever it gives, or throws, and can change all that it can reach, or lets others do so.</summary>
        Anything,
    }

    /// <param name="Effect">What the method does.</param>
    /// <param name="Asks">What it asks, or what it is for.</param>
    /// <param name="Pointers">What it does at each address that it is given, one word for each in their order.</param>
    public sealed record Entry(Effect Effect, string Asks, string Pointers = "");

    /// <summary>Functions of the runtime and of the library that .NET has for the system, by their names. An <c>extern</c> method without such a name has that of its type with it.</summary>
    private static readonly FrozenDictionary<string, Entry> s_functions = new Dictionary<string, Entry>
    {
        // ---- the end --------------------------------------------------------------------------
        ["Environment_FailFast"] = new(Effect.Ends, "the program ends at once"),
        ["Environment_Exit"] = new(Effect.Ends, "the program ends"),

        // ---- the process and the processor ----------------------------------------------------
        ["SystemNative_GetPid"] = new(Effect.Number, "the number of the process"),
        ["SystemNative_GetSid"] = new(Effect.Number, "the number of the session of a process"),
        ["SystemNative_GetEUid"] = new(Effect.Number, "the number of the user"),
        ["SystemNative_GetEGid"] = new(Effect.Number, "the number of the group of the user"),
        ["SystemNative_SchedGetCpu"] = new(Effect.Number, "which processor runs the thread"),
        ["SystemNative_GetOSArchitecture"] = new(Effect.Number, "what kind of processor the system is for"),
        ["SystemNative_SysConf"] = new(Effect.Number, "a setting of the system"),
        ["SystemNative_GetLowResolutionTimestamp"] = new(Effect.Number, "the time in milliseconds"),
        ["Environment_GetProcessorCount"] = new(Effect.Number, "how many processors there are"),
        ["System.Environment.get_ExitCode"] = new(Effect.Number, "the number with which the program will end"),
        ["System.Environment.set_ExitCode"] = new(Effect.Nothing, "the number with which the program will end"),

        ["SystemNative_GetCryptographicallySecureRandomBytes"] = new(Effect.Number, Random, "into:1"),
        ["SystemNative_GetNonCryptographicallySecureRandomBytes"] = new(Effect.Nothing, Random, "into:1"),

        // ---- the last error -------------------------------------------------------------------
        ["SystemNative_GetErrNo"] = new(Effect.Number, "the last error of the system"),
        ["SystemNative_SetErrNo"] = new(Effect.Nothing, "the last error of the system"),
        ["SystemNative_ConvertErrorPlatformToPal"] = new(Effect.Number, "which error a number of the system stands for"),
        ["SystemNative_ConvertErrorPalToPlatform"] = new(Effect.Number, "which number the system has for an error"),
        ["System.Runtime.InteropServices.Marshal.GetLastPInvokeError"] = new(Effect.Number, "the last error of a function outside of .NET"),
        ["System.Runtime.InteropServices.Marshal.SetLastPInvokeError"] = new(Effect.Nothing, "the last error of a function outside of .NET"),

        // ---- threads --------------------------------------------------------------------------
        ["ThreadNative_GetCurrentOSThreadId"] = new(Effect.Number, "the number that the system has for the thread"),
        ["ThreadNative_GetIsBackground"] = new(Effect.Number, "whether the program ends without waiting for a thread"),
        ["ThreadNative_SetWaitSleepJoinState"] = new(Effect.Nothing, "what a debugger sees of a thread"),
        ["ThreadNative_ClearWaitSleepJoinState"] = new(Effect.Nothing, "what a debugger sees of a thread"),
        ["ThreadNative_PollGC"] = new(Effect.Nothing, "the collector may run now"),
        ["Interlocked_MemoryBarrierProcessWide"] = new(Effect.Nothing, "in which order other threads see what was written"),
        ["SystemNative_TryGetUInt32OSThreadId"] = new(Effect.Number, "the number that the system has for the thread"),
        ["SystemNative_LowLevelMonitor_Create"] = new(Effect.Number, "where the system has a new lock"),
        ["SystemNative_LowLevelMonitor_Destroy"] = new(Effect.Nothing, LockOfSystem),
        ["SystemNative_LowLevelMonitor_Acquire"] = new(Effect.Nothing, LockOfSystem),
        ["SystemNative_LowLevelMonitor_Release"] = new(Effect.Nothing, LockOfSystem),
        ["SystemNative_LowLevelMonitor_Signal_Release"] = new(Effect.Nothing, LockOfSystem),
        ["CreateEventExW"] = new(Effect.Number, "where the system has a new event", "reads"),
        ["CreateSemaphoreExW"] = new(Effect.Number, "where the system has a new counter of signals", "reads"),
        ["ReleaseSemaphore"] = new(Effect.Number, "whether the system takes a signal", "one"),
        ["DebugDebugger_CustomNotification"] = new(Effect.Anything, Debugger),
        ["DebugDebugger_Break"] = new(Effect.Anything, Debugger),
        ["SetEvent"] = new(Effect.Number, "whether the system takes a signal"),
        ["ResetEvent"] = new(Effect.Number, "whether the system takes a signal back"),
        ["CloseHandle"] = new(Effect.Number, "whether the system takes a handle back"),
        ["ReleaseMutex"] = new(Effect.Number, "whether the system takes a lock back"),
        ["SystemNative_LowLevelFutex_WakeByAddressSingle"] = new(Effect.Nothing, "another thread that waits goes on", "reads"),

        // ---- exceptions -----------------------------------------------------------------------
        ["System.Exception.PrepareForForeignExceptionRaise"] = new(Effect.Nothing, "which calls stand in the trace of the next exception"),

        // ---- the collector --------------------------------------------------------------------
        ["GCInterface_AddMemoryPressure"] = new(Effect.Nothing, "when the collector runs"),
        ["GCInterface_RemoveMemoryPressure"] = new(Effect.Nothing, "when the collector runs"),
        ["GCInterface_GetTotalAllocatedBytesPrecise"] = new(Effect.Number, "how many bytes were allocated so far"),
        ["System.GC.GetTotalAllocatedBytesApproximate"] = new(Effect.Number, "how many bytes were allocated so far"),
        ["System.GC._CollectionCount"] = new(Effect.Number, "how often the collector has run"),
        ["System.GC.GetGenerationInternal"] = new(Effect.Number, "how many collections an object has been through"),
        ["System.GC.GetGenerationSize"] = new(Effect.Number, "how many bytes the collector has in a generation"),
        ["System.GC.GetLastGCPercentTimeInGC"] = new(Effect.Number, "how long the collector ran"),
        ["System.GC.GetSegmentSize"] = new(Effect.Number, "how large the blocks of the collector are"),
        ["System.GC._GetTotalPauseDuration"] = new(Effect.Number, "how long the collector ran"),
        ["GCInterface_GetGenerationBudget"] = new(Effect.Number, "when the collector runs"),
        ["System.Runtime.GCSettings.GetGCLatencyMode"] = new(Effect.Number, "how the collector is set"),
        ["System.Runtime.GCSettings.SetGCLatencyMode"] = new(Effect.Number, "how the collector is set"),
        ["System.Runtime.GCSettings.GetLOHCompactionMode"] = new(Effect.Number, "how the collector is set"),
        ["System.Runtime.GCSettings.get_IsServerGC"] = new(Effect.Number, "how the collector is set"),

        // ---- whoever watches the program ------------------------------------------------------
        ["DebugDebugger_IsLoggingHelper"] = new(Effect.Number, "whether a debugger wants messages"),
        ["IsEventSourceLoggingEnabled"] = new(Effect.Number, "whether the runtime writes events down"),
        ["NativeRuntimeEventSource_LogContentionLockCreated"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogContentionStart"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogContentionStop"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolIODequeue"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolIOEnqueue"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolIOPack"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolMinMaxThreads"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolWorkerThreadAdjustmentAdjustment"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolWorkerThreadAdjustmentSample"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolWorkerThreadAdjustmentStats"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolWorkerThreadStart"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolWorkerThreadStop"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolWorkerThreadWait"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogThreadPoolWorkingThreadCount"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogWaitHandleWaitStart"] = new(Effect.Nothing, Events),
        ["NativeRuntimeEventSource_LogWaitHandleWaitStop"] = new(Effect.Nothing, Events),
    }.ToFrozenDictionary(StringComparer.Ordinal);

    private const string LockOfSystem = "a lock that only the code of the runtime has for a moment", Random = "random bytes", Events = "the runtime tells whoever listens what it does";

    /// <summary>The names of all these functions.</summary>
    public static IEnumerable<string> Functions => [.. s_functions.Keys, .. s_system.Keys, .. s_cultures.Keys];

    /// <summary>Methods of .NET with code of which a model says only what they ask, by type and name.</summary>
    private static readonly FrozenDictionary<string, Entry> s_methods = new Dictionary<string, Entry>
    {
        // ---- the clock ------------------------------------------------------------------------
        ["System.TimeZoneInfo.GetLocalTimeZone"] = new(Effect.Anything, "the time zone that the system is set to, with all its rules"),

        ["System.TimeZoneInfo.PopulateDisplayName"] = new(Effect.Text, NameOfZone),
        ["System.TimeZoneInfo.PopulateStandardDisplayName"] = new(Effect.Text, NameOfZone),
        ["System.TimeZoneInfo.PopulateDaylightDisplayName"] = new(Effect.Text, NameOfZone),

        // ---- cultures -------------------------------------------------------------------------
        ["System.Globalization.CalendarData.EnumCalendarInfo"] = new(Effect.Anything, OfCalendar),
        ["System.Globalization.CultureData.GetCultureData"] = new(Effect.Anything, OfCulture),
        ["System.Globalization.CultureInfo.InitializeUserDefaultCulture"] = new(Effect.Anything, "the culture of the user"),

        // ---- settings -------------------------------------------------------------------------
        ["System.AppContextConfigHelper.GetBooleanConfig"] = new(Effect.Number, Setting),
        ["System.AppContextConfigHelper.GetBooleanComPlusOrDotNetConfig"] = new(Effect.Number, Setting),
        ["System.AppContextConfigHelper.GetInt16Config"] = new(Effect.Number, Setting),
        ["System.AppContextConfigHelper.GetInt16ComPlusOrDotNetConfig"] = new(Effect.Number, Setting),
        ["System.AppContextConfigHelper.GetInt32Config"] = new(Effect.Number, Setting),
        ["System.AppContextConfigHelper.GetInt32ComPlusOrDotNetConfig"] = new(Effect.Number, Setting),

        // ---- texts of the system --------------------------------------------------------------
        ["System.Environment.GetEnvironmentVariables"] = new(Effect.Anything, "all variables in the surroundings of the program"),
        ["System.Environment.GetEnvironmentVariableCore"] = new(Effect.TextOrNull, Variable),
        ["System.Environment.GetEnvironmentVariableCore_NoArrayPool"] = new(Effect.TextOrNull, Variable),
        // The system gives the address of a text that it has made.
        ["Interop.Sys.GetProcessPath"] = new(Effect.TextOrNull, "file of the program that is known"),
        ["Interop.Sys.GetUnixRelease"] = new(Effect.TextOrNull, "number of the system that is known"),
        ["Interop.Sys.RealPath"] = new(Effect.TextOrNull, "file with this name"),
        ["Interop.Sys.GetGroupName"] = new(Effect.TextOrNull, "group with this number"),
        ["Interop.Sys.TryGetUserNameFromPasswd"] = new(Effect.Anything, OfUser),
        ["System.IO.PersistedFiles.TryGetHomeDirectoryFromPasswd"] = new(Effect.Anything, OfUser),
        ["Interop.Sys.DirectoryEntry.GetName"] = new(Effect.Characters, "the name of a file in a directory"),
        ["Interop.Kernel32.GetMessage"] = new(Effect.Text, WordsForError),
        ["Interop.Sys.StrError"] = new(Effect.Text, WordsForError),
        ["System.Exception.GetMessageFromNativeResources"] = new(Effect.Text, WordsForError),
        ["System.Diagnostics.StackTrace..ctor"] = new(Effect.Anything, Calls),
        ["System.Diagnostics.StackFrame..ctor"] = new(Effect.Anything, Calls),
        ["System.Diagnostics.StackTrace.ToString"] = new(Effect.Text, Calls),
        ["System.Diagnostics.StackFrame.ToString"] = new(Effect.Text, Calls),

        // ---- other threads --------------------------------------------------------------------
        ["System.Threading.ThreadPoolWorkQueue.Enqueue"] = new(Effect.HandsOver, Pool),
        ["System.Threading.ThreadPoolWorkQueue.EnqueueAtHighPriority"] = new(Effect.HandsOver, Pool),
        ["System.Threading.ThreadPool.TryPopCustomWorkItem"] = new(Effect.Number, "whether no thread of the pool has begun with something yet"),
        ["System.Threading.TimerQueue.SetTimer"] = new(Effect.Number, "whether another thread will wake at a time"),
        ["System.Threading.Tasks.Task.SpinThenBlockingWait"] = new(Effect.Anything, "whether another thread ends a task in time"),
        ["System.Threading.Monitor.Wait"] = new(Effect.Anything, Signal),
        ["System.Threading.LowLevelLock.WaitAndAcquire"] = new(Effect.Anything, Signal),
        ["System.Threading.LowLevelLock.SpinAndAcquire"] = new(Effect.Anything, Signal),
        ["System.Threading.LowLevelLock.SignalWaiter"] = new(Effect.Anything, Signal),
        ["System.Threading.SemaphoreSlim.WaitUntilCountOrTimeoutAsync"] = new(Effect.Anything, Signal),
        ["System.Threading.WaitHandle.WaitOneCore"] = new(Effect.Anything, Signal),
        ["System.Threading.WaitHandle.WaitMultipleIgnoringSyncContext"] = new(Effect.Anything, Signal),
        ["System.Threading.WaitHandle.SignalAndWaitCore"] = new(Effect.Anything, Signal),

        // ---- whoever watches the program ------------------------------------------------------
        ["System.Diagnostics.Debugger.Log"] = new(Effect.Anything, Debugger),
        ["System.Diagnostics.Tracing.EventSource.WriteEventCore"] = new(Effect.Anything, Listeners),
        ["System.Diagnostics.Tracing.EventSource.WriteEventWithRelatedActivityIdCore"] = new(Effect.Anything, Listeners),
        ["System.Diagnostics.Tracing.EventSource.WriteEventVarargs"] = new(Effect.Anything, Listeners),
        ["System.Diagnostics.Tracing.EventSource.WriteEventString"] = new(Effect.Anything, Listeners),
    }.ToFrozenDictionary(StringComparer.Ordinal);

    private const string Setting = "a setting that was made before the program began", NameOfZone = "the name of a time zone in the language of the user", Variable = "variable with a name in the surroundings of the program", WordsForError = "the words for an error", Calls = "the calls through which the program came here";
    private const string Pool = "a thread of the pool runs it", Signal = "a signal of another thread", Listeners = "listeners to the events of the program", Debugger = "what a debugger does", OfUser = "what the system knows of a user";

    /// <summary>The names of all these methods.</summary>
    public static IEnumerable<string> Methods => s_methods.Keys;

    /// <summary>Methods of .NET that call code at an address, which another library has given to them.</summary>
    private static readonly FrozenDictionary<string, Entry> s_addresses = new Dictionary<string, Entry>
    {
        ["System.ComAwareWeakReference.PossiblyComWrappersObject"] = new(Effect.Number, "whether an object stands for one of COM"),
        ["System.ComAwareWeakReference.ComWrappersObjectToComWeakRef"] = new(Effect.Anything, OfCom),
        ["System.ComAwareWeakReference.ComWeakRefToComWrappersObject"] = new(Effect.Anything, OfCom),
        ["System.Runtime.InteropServices.Marshal.Release"] = new(Effect.Anything, OfCom),
    }.ToFrozenDictionary(StringComparer.Ordinal);

    private const string OfCom = "an object of COM";

    /// <summary>The names of all these methods.</summary>
    public static IEnumerable<string> CallersByAddress => s_addresses.Keys;

    /// <summary>What a method asks when it calls code at an address. Null when that is not known.</summary>
    public static Entry? BehindAddressIn(CilMethod caller) => caller.Assembly.IsPartOfDotnet ? s_addresses.GetValueOrDefault($"{caller.TypeName}.{caller.Name}") : null;

    /// <summary>The libraries that belong to .NET itself. Of what they do, only what stands in the lists above is known to be an answer from outside: the runtime does other things as well.</summary>
    private static readonly string[] s_ofDotnet = ["QCall", "libSystem.Native", "libSystem.Globalization.Native"];

    /// <summary>What a function asks for that is in a library of its own, such as OpenSSL. What it writes goes through addresses, and some of these stand in structs, so that it counts as a call that can change all that it can reach.</summary>
    private static Entry? InAnotherLibrary(CilMethod called)
        => called.Outside is { } function && !s_ofDotnet.Contains(function.Library) ? new Entry(Effect.Anything, $"what the function {function.Function} of {function.Library} does, which is not written for .NET") : null;

    /// <summary>
    /// What an unknown call asks for that runs code outside of all files that are there: a function of a library that is not written for .NET, or a method of a library whose file is missing. Null for any other method.
    /// </summary>
    public static string? AskedOutside(CilMethod called)
        => called.Assembly.IsMissing ? $"what {called.Assembly.Name} does, whose file is not there" : (Of(called) ?? InAnotherLibrary(called))?.Asks;

    /// <summary>What there is to say of a function without code by its name.</summary>
    public static Entry? OfFunction(string name) => s_functions.GetValueOrDefault(name) ?? s_system.GetValueOrDefault(name) ?? s_cultures.GetValueOrDefault(name);

    /// <summary>What there is to say of a method when it is one of these.</summary>
    public static Entry? Of(CilMethod called)
    {
        if (!called.Assembly.IsPartOfDotnet) return null;
        string name = $"{called.TypeName}.{called.Name}";
        return MemoryCode.HasNoCode(called) ? OfFunction(called.Foreign is { } foreign ? foreign.Function : name) ?? InAnotherLibrary(called) : s_methods.GetValueOrDefault(name);
    }
}
