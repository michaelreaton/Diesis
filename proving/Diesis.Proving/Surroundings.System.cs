// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Frozen;
using System.Collections.Generic;

namespace Diesis.Proving;

/// <summary>The functions of the system behind files, directories, the console, processes and the network.</summary>
/// <remarks>
/// .NET has them in a library of its own, which is not written in C#, and only the code of .NET calls them. What they answer stands on the disk, comes from the one who sits before the screen, or from another computer. Beside each stands what
/// it does at every address that it is given, in the order of its parameters:
/// <list type="bullet">
/// <item><c>reads</c>: it only reads there. What it reads was put there by the code of .NET around it, and where an address leads nowhere, the system says so by an error.</item>
/// <item><c>one</c>: it writes one value there, of the type that stands in the code, when the address is not null.</item>
/// <item><c>two</c>: two of them.</item>
/// <item><c>into:3</c>: it writes there as many as its parameter with that number says, or fewer. When it gives an address back, then it is this one or null, and what it has written ends with a zero.</item>
/// <item><c>calls</c>: there is a method that the system calls, later and in another thread.</item>
/// </list>
/// One that does something else, as writing to an address that stands in a struct, counts as a call that can change all that it can reach, and nothing stands beside it.
/// </remarks>
internal static partial class Surroundings
{
    private static readonly FrozenDictionary<string, Entry> s_system = new Dictionary<string, Entry>
    {
        // ---- files ----------------------------------------------------------------------------
        ["SystemNative_Access"] = new(Effect.Number, "whether a file may be used", "reads"),
        ["SystemNative_ChMod"] = new(Effect.Number, "whether the system changes who may use a file", "reads"),
        ["SystemNative_Close"] = new(Effect.Number, "whether the system closes a file"),
        ["SystemNative_CopyFile"] = new(Effect.Number, "whether the system copies a file"),
        ["SystemNative_Dup"] = new(Effect.Number, "a second number for an open file"),
        ["SystemNative_FAllocate"] = new(Effect.Number, "whether the disk has room for a file"),
        ["SystemNative_FChMod"] = new(Effect.Number, "whether the system changes who may use a file"),
        ["SystemNative_FChflags"] = new(Effect.Number, "whether the system changes the marks of a file"),
        ["SystemNative_FLock"] = new(Effect.Number, "whether another program uses a file"),
        ["SystemNative_FStat"] = new(Effect.Number, WhatIsInFile, "one"),
        ["SystemNative_FSync"] = new(Effect.Number, "whether the disk has all of a file"),
        ["SystemNative_FTruncate"] = new(Effect.Number, "whether the system gives a file another length"),
        ["SystemNative_FUTimens"] = new(Effect.Number, "whether the system changes the times of a file", "reads"),
        ["SystemNative_FcntlGetFD"] = new(Effect.Number, HowFileIsOpen),
        ["SystemNative_FcntlSetFD"] = new(Effect.Number, HowFileIsOpen),
        ["SystemNative_FcntlGetIsNonBlocking"] = new(Effect.Number, HowFileIsOpen, "one"),
        ["SystemNative_FcntlSetIsNonBlocking"] = new(Effect.Number, HowFileIsOpen),
        ["SystemNative_FileSystemSupportsLocking"] = new(Effect.Number, "whether files can be locked on a disk"),
        ["SystemNative_GetFileSystemType"] = new(Effect.Number, "what kind of disk a file is on"),
        ["SystemNative_CanGetHiddenFlag"] = new(Effect.Number, "whether files of the system can be hidden"),
        ["SystemNative_LChflags"] = new(Effect.Number, "whether the system changes the marks of a file", "reads"),
        ["SystemNative_LChflagsCanSetHiddenFlag"] = new(Effect.Number, "whether files of the system can be hidden"),
        ["SystemNative_LSeek"] = new(Effect.Number, "where the system reads next in a file"),
        ["SystemNative_LStat"] = new(Effect.Number, WhatIsInFile, "reads one"),
        ["SystemNative_Link"] = new(Effect.Number, NewFile, "reads reads"),
        ["SystemNative_LockFileRegion"] = new(Effect.Number, "whether another program uses a part of a file"),
        ["SystemNative_MkFifo"] = new(Effect.Number, NewFile, "reads"),
        ["SystemNative_MkNod"] = new(Effect.Number, NewFile, "reads"),
        // It writes into the name that it is given.
        ["SystemNative_MksTemps"] = new(Effect.Anything, NewFile),
        ["SystemNative_Open"] = new(Effect.Number, "whether the system opens a file", "reads"),
        ["SystemNative_OpenAt"] = new(Effect.Number, "whether the system opens a file", "reads"),
        ["SystemNative_PRead"] = new(Effect.Number, ContentsOfFile, "into:2"),
        // The addresses to which it writes stand in the structs.
        ["SystemNative_PReadV"] = new(Effect.Anything, ContentsOfFile),
        ["SystemNative_PWrite"] = new(Effect.Number, TakesBytes, "reads"),
        ["SystemNative_PWriteV"] = new(Effect.Number, TakesBytes, "reads"),
        ["SystemNative_PosixFAdvise"] = new(Effect.Number, "how the system reads a file ahead"),
        ["SystemNative_Read"] = new(Effect.Number, ContentsOfFile, "into:2"),
        ["SystemNative_ReadFromNonblocking"] = new(Effect.Number, ContentsOfFile, "into:2"),
        ["SystemNative_ReadLink"] = new(Effect.Number, "which file a link leads to", "reads into:2"),
        ["SystemNative_ReadV"] = new(Effect.Anything, ContentsOfFile),
        ["SystemNative_Rename"] = new(Effect.Number, "whether the system gives a file another name", "reads reads"),
        ["SystemNative_Stat"] = new(Effect.Number, WhatIsInFile, "reads one"),
        ["SystemNative_SymLink"] = new(Effect.Number, NewFile, "reads reads"),
        ["SystemNative_UTimensat"] = new(Effect.Number, "whether the system changes the times of a file", "reads reads"),
        ["SystemNative_Unlink"] = new(Effect.Number, "whether the system deletes a file", "reads"),
        ["SystemNative_UnlinkAt"] = new(Effect.Number, "whether the system deletes a file", "reads"),
        ["SystemNative_Write"] = new(Effect.Number, TakesBytes, "reads"),
        ["SystemNative_WriteToNonblocking"] = new(Effect.Number, TakesBytes, "reads"),
        ["SystemNative_WriteV"] = new(Effect.Number, TakesBytes, "reads"),
        ["SystemNative_GetDeviceIdentifiers"] = new(Effect.Nothing, "what number a device has", "one one"),

        // ---- directories and disks ------------------------------------------------------------
        ["SystemNative_ChDir"] = new(Effect.Number, "whether the program goes to another directory", "reads"),
        ["SystemNative_CloseDir"] = new(Effect.Number, "whether the system closes a directory"),
        ["SystemNative_GetCwd"] = new(Effect.Number, "the directory in which the program runs", "into:1"),
        ["SystemNative_MkDir"] = new(Effect.Number, "whether the system makes a directory", "reads"),
        ["SystemNative_MkDirAt"] = new(Effect.Number, "whether the system makes a directory", "reads"),
        ["SystemNative_MkdTemp"] = new(Effect.Anything, "whether the system makes a directory"),
        ["SystemNative_OpenDir"] = new(Effect.Number, "whether the system opens a directory", "reads"),
        ["SystemNative_ReadDir"] = new(Effect.Number, "the next file of a directory", "one"),
        ["SystemNative_RmDir"] = new(Effect.Number, "whether the system deletes a directory", "reads"),
        ["SystemNative_GetAllMountPoints"] = new(Effect.Anything, "which disks there are"),
        ["SystemNative_GetFileSystemTypeNameForMountPoint"] = new(Effect.Number, "what kind of disk it is", "reads into:2 one"),
        ["SystemNative_GetSpaceInfoForMountPoint"] = new(Effect.Number, "how much room a disk has", "reads one"),
        ["SystemNative_INotifyInit"] = new(Effect.Number, WatchedFiles),
        ["SystemNative_INotifyAddWatch"] = new(Effect.Number, WatchedFiles, "reads"),
        ["SystemNative_INotifyRemoveWatch"] = new(Effect.Number, WatchedFiles),

        // ---- pipes, and files as memory -------------------------------------------------------
        ["SystemNative_Pipe"] = new(Effect.Number, "whether the system has a new pipe", "two"),
        ["SystemNative_FcntlCanGetSetPipeSz"] = new(Effect.Number, "how much a pipe holds"),
        ["SystemNative_FcntlGetPipeSz"] = new(Effect.Number, "how much a pipe holds"),
        ["SystemNative_FcntlSetPipeSz"] = new(Effect.Number, "how much a pipe holds"),
        ["SystemNative_GetPeerID"] = new(Effect.Number, "which user is at the other end of a pipe", "one"),
        ["SystemNative_SetEUid"] = new(Effect.Number, "whether the program goes on as another user"),
        ["SystemNative_IsMemfdSupported"] = new(Effect.Number, "whether the system has files without a name"),
        ["SystemNative_MemfdCreate"] = new(Effect.Number, NewFile, "reads"),
        ["SystemNative_ShmOpen"] = new(Effect.Number, NewFile, "reads"),
        ["SystemNative_ShmUnlink"] = new(Effect.Number, "whether the system deletes a file", "reads"),
        ["SystemNative_MMap"] = new(Effect.Anything, FileAsMemory),
        ["SystemNative_MUnmap"] = new(Effect.Anything, FileAsMemory),
        ["SystemNative_MSync"] = new(Effect.Anything, FileAsMemory),
        ["SystemNative_MAdvise"] = new(Effect.Anything, FileAsMemory),

        // ---- the console ----------------------------------------------------------------------
        ["SystemNative_GetControlCharacters"] = new(Effect.Nothing, KeysOfConsole, "reads into:2 one"),
        ["SystemNative_GetSignalForBreak"] = new(Effect.Number, KeysOfConsole),
        ["SystemNative_SetSignalForBreak"] = new(Effect.Number, KeysOfConsole),
        ["SystemNative_GetWindowSize"] = new(Effect.Number, "how large the window of the console is", "one"),
        ["SystemNative_InitializeConsoleBeforeRead"] = new(Effect.Nothing, KeysOfConsole),
        ["SystemNative_UninitializeConsoleAfterRead"] = new(Effect.Nothing, KeysOfConsole),
        ["SystemNative_InitializeTerminalAndSignalHandling"] = new(Effect.Number, "whether the console can be used"),
        ["SystemNative_UninitializeTerminal"] = new(Effect.Nothing, KeysOfConsole),
        ["SystemNative_IsATty"] = new(Effect.Number, "whether somebody sits before the console"),
        ["SystemNative_ReadStdin"] = new(Effect.Number, "what was typed", "into:1"),
        ["SystemNative_StdinReady"] = new(Effect.Number, "whether something was typed"),
        ["SystemNative_SetKeypadXmit"] = new(Effect.Nothing, KeysOfConsole, "reads"),
        ["SystemNative_SetTerminalInvalidationHandler"] = new(Effect.Nothing, "what is done when the window of the console changes", "calls"),
        ["SystemNative_SNPrintF_1I"] = new(Effect.Number, "a command for the console", "into:1 reads"),
        ["SystemNative_SNPrintF_1S"] = new(Effect.Number, "a command for the console", "into:1 reads reads"),
        ["SystemNative_Log"] = new(Effect.Nothing, LastWords, "reads"),
        ["SystemNative_LogError"] = new(Effect.Nothing, LastWords, "reads"),
        ["SystemNative_SysLog"] = new(Effect.Nothing, LastWords, "reads reads"),

        // ---- programs and users ---------------------------------------------------------------
        ["SystemNative_ForkAndExecProcess"] = new(Effect.Anything, "another program begins"),
        // It writes as many bytes as stand at another address, and how many it has written there.
        ["SystemNative_GetUnixVersion"] = new(Effect.Anything, "which system it is"),
        ["SystemNative_IsAtomicNonInheritablePipeCreationSupported"] = new(Effect.Number, "whether another program could get a file by chance"),
        ["SystemNative_ConfigureTerminalForChildProcess"] = new(Effect.Nothing, "who has the console"),
        ["SystemNative_RegisterForSigChld"] = new(Effect.Nothing, EndOfProgram, "calls"),
        ["SystemNative_SetDelayedSigChildConsoleConfigurationHandler"] = new(Effect.Nothing, EndOfProgram, "calls"),
        ["SystemNative_WaitIdAnyExitedNoHangNoWait"] = new(Effect.Number, EndOfProgram),
        ["SystemNative_WaitPidExitedNoHang"] = new(Effect.Number, EndOfProgram, "one one"),
        ["SystemNative_Kill"] = new(Effect.Number, "whether the system ends a program"),
        ["SystemNative_GetPriority"] = new(Effect.Number, "how much time the system gives to a program"),
        ["SystemNative_SetPriority"] = new(Effect.Number, "how much time the system gives to a program"),
        ["SystemNative_SchedGetAffinity"] = new(Effect.Number, "which processors a program may use", "one"),
        ["SystemNative_SchedSetAffinity"] = new(Effect.Number, "which processors a program may use", "reads"),
        ["SystemNative_GetBootTimeTicks"] = new(Effect.Number, "when the computer was started"),
        ["SystemNative_GetCpuUtilization"] = new(Effect.Number, "how busy the processor is", "one"),
        ["SystemNative_GetPlatformSIGSTOP"] = new(Effect.Number, NumberOfSignal),
        ["SystemNative_GetPlatformSignalNumber"] = new(Effect.Number, NumberOfSignal),
        ["SystemNative_EnablePosixSignalHandling"] = new(Effect.Number, Signals),
        ["SystemNative_DisablePosixSignalHandling"] = new(Effect.Nothing, Signals),
        ["SystemNative_HandleNonCanceledPosixSignal"] = new(Effect.Anything, Signals),
        ["SystemNative_SetPosixSignalHandler"] = new(Effect.Nothing, Signals, "calls"),
        ["SystemNative_GetGroups"] = new(Effect.Number, GroupsOfUser, "into:0"),
        ["SystemNative_GetGroupList"] = new(Effect.Anything, GroupsOfUser),

        // ---- other libraries ------------------------------------------------------------------
        // A library can do something as soon as it is there.
        ["SystemNative_LoadLibrary"] = new(Effect.Anything, OtherLibrary),
        ["SystemNative_FreeLibrary"] = new(Effect.Anything, OtherLibrary),
        ["SystemNative_GetProcAddress"] = new(Effect.Number, OtherLibrary, "reads"),
        ["SystemNative_GetDefaultSearchOrderPseudoHandle"] = new(Effect.Number, OtherLibrary),

        // ---- locks that programs share, and waiting -------------------------------------------
        ["SystemNative_LowLevelCrossProcessMutex_Acquire"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_Destroy"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_GetOwnerProcessAndThreadId"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_Init"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_IsAbandoned"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_Release"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_SetAbandoned"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_SetOwnerProcessAndThreadId"] = new(Effect.Anything, LockOfPrograms),
        ["SystemNative_LowLevelCrossProcessMutex_Size"] = new(Effect.Number, "how large such a lock is"),
        ["SystemNative_LowLevelFutex_WaitOnAddress"] = new(Effect.Anything, Signal),
        ["SystemNative_LowLevelFutex_WaitOnAddressTimeout"] = new(Effect.Anything, Signal),
        ["SystemNative_LowLevelMonitor_Wait"] = new(Effect.Anything, Signal),
        ["SystemNative_LowLevelMonitor_TimedWait"] = new(Effect.Anything, Signal),

        // ---- the network ----------------------------------------------------------------------
        // Where the length of what it writes stands at an address, too, it counts as one that can change all that it can reach.
        ["SystemNative_Accept"] = new(Effect.Anything, OtherComputer),
        ["SystemNative_Bind"] = new(Effect.Number, WhetherSocket, "reads"),
        ["SystemNative_CloseSocketEventPort"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_Connect"] = new(Effect.Number, OtherComputer, "reads"),
        ["SystemNative_Connectx"] = new(Effect.Number, OtherComputer, "reads reads one"),
        ["SystemNative_CreateNetworkChangeListenerSocket"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_CreateSocketEventBuffer"] = new(Effect.Anything, WhetherSocket),
        ["SystemNative_CreateSocketEventPort"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_Disconnect"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_EnumerateInterfaceAddresses"] = new(Effect.Anything, AddressesHere),
        ["SystemNative_FreeHostEntry"] = new(Effect.Anything, AddressOfName),
        ["SystemNative_FreeSocketEventBuffer"] = new(Effect.Anything, WhetherSocket),
        ["SystemNative_GetAddressFamily"] = new(Effect.Number, WrittenAddress, "reads one"),
        ["SystemNative_GetAtOutOfBandMark"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_GetBytesAvailable"] = new(Effect.Number, "how much has come over the network", "one"),
        ["SystemNative_GetControlMessageBufferSize"] = new(Effect.Number, "how large a message of the system is"),
        ["SystemNative_GetDomainName"] = new(Effect.Number, NameHere, "into:1"),
        ["SystemNative_GetDomainSocketSizes"] = new(Effect.Nothing, WrittenAddress, "one one one"),
        ["SystemNative_GetHostEntryForName"] = new(Effect.Anything, AddressOfName),
        ["SystemNative_GetHostName"] = new(Effect.Number, NameHere, "into:1"),
        ["SystemNative_GetIPv4Address"] = new(Effect.Number, WrittenAddress, "reads one"),
        ["SystemNative_GetIPv4MulticastOption"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_GetIPv6Address"] = new(Effect.Number, WrittenAddress, "reads into:3 one"),
        ["SystemNative_GetIPv6MulticastOption"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_GetLingerOption"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_GetMaximumAddressSize"] = new(Effect.Number, WrittenAddress),
        ["SystemNative_GetNameInfo"] = new(Effect.Number, AddressOfName, "reads into:4 into:6"),
        ["SystemNative_GetNetworkInterfaces"] = new(Effect.Anything, AddressesHere),
        ["SystemNative_GetPeerName"] = new(Effect.Anything, OtherComputer),
        ["SystemNative_GetPort"] = new(Effect.Number, WrittenAddress, "reads one"),
        ["SystemNative_GetRawSockOpt"] = new(Effect.Anything, WhetherSocket),
        ["SystemNative_GetSockName"] = new(Effect.Anything, AddressesHere),
        ["SystemNative_GetSockOpt"] = new(Effect.Anything, WhetherSocket),
        ["SystemNative_GetSocketAddressSizes"] = new(Effect.Number, WrittenAddress, "one one one one"),
        ["SystemNative_GetSocketErrorOption"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_GetSocketType"] = new(Effect.Number, WhetherSocket, "one one one one"),
        ["SystemNative_InterfaceNameToIndex"] = new(Effect.Number, AddressesHere, "reads"),
        ["SystemNative_Listen"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_MapTcpState"] = new(Effect.Number, "what a number of the system says of a connection"),
        ["SystemNative_PlatformSupportsDualModeIPv4PacketInfo"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_Poll"] = new(Effect.Number, "whether something has come", "into:1 one"),
        ["SystemNative_ReadEvents"] = new(Effect.Anything, AddressesHere),
        ["SystemNative_Receive"] = new(Effect.Number, OtherComputer, "into:2 one"),
        ["SystemNative_ReceiveMessage"] = new(Effect.Anything, OtherComputer),
        ["SystemNative_ReceiveSocketError"] = new(Effect.Anything, OtherComputer),
        ["SystemNative_Select"] = new(Effect.Number, "whether something has come", "into:1 into:3 into:5 one"),
        ["SystemNative_Send"] = new(Effect.Number, WhetherSocket, "reads one"),
        ["SystemNative_SendFile"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_SendMessage"] = new(Effect.Number, WhetherSocket, "reads one"),
        ["SystemNative_SetAddressFamily"] = new(Effect.Number, WrittenAddress, "into:1"),
        ["SystemNative_SetIPv4Address"] = new(Effect.Number, WrittenAddress, "into:1"),
        ["SystemNative_SetIPv4MulticastOption"] = new(Effect.Number, WhetherSocket, "reads"),
        ["SystemNative_SetIPv6Address"] = new(Effect.Number, WrittenAddress, "into:1 reads"),
        ["SystemNative_SetIPv6MulticastOption"] = new(Effect.Number, WhetherSocket, "reads"),
        ["SystemNative_SetLingerOption"] = new(Effect.Number, WhetherSocket, "reads"),
        ["SystemNative_SetPort"] = new(Effect.Number, WrittenAddress, "into:1"),
        ["SystemNative_SetRawSockOpt"] = new(Effect.Number, WhetherSocket, "reads"),
        ["SystemNative_SetReceiveTimeout"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_SetSendTimeout"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_SetSockOpt"] = new(Effect.Number, WhetherSocket, "reads"),
        ["SystemNative_Shutdown"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_Socket"] = new(Effect.Number, WhetherSocket, "one"),
        ["SystemNative_TryChangeSocketEventRegistration"] = new(Effect.Number, WhetherSocket),
        ["SystemNative_TryGetIPPacketInformation"] = new(Effect.Number, OtherComputer, "reads one"),
        ["SystemNative_WaitForSocketEvents"] = new(Effect.Anything, "whether something has come"),
    }.ToFrozenDictionary(StringComparer.Ordinal);

    private const string WhatIsInFile = "what the system knows of a file", ContentsOfFile = "what is in a file", TakesBytes = "whether the system takes bytes", NewFile = "whether the system makes a file", HowFileIsOpen = "how a file is open";
    private const string WatchedFiles = "which files change", FileAsMemory = "a file as memory", KeysOfConsole = "how the console treats keys", LastWords = "what the program says before it ends", EndOfProgram = "whether another program has ended";
    private const string NumberOfSignal = "which number the system has for a signal", Signals = "what is done at a signal of the system", GroupsOfUser = "the groups of a user", OtherLibrary = "a library that is not written for .NET";
    private const string LockOfPrograms = "a lock that programs share", OtherComputer = "what another computer does", WhetherSocket = "what the system does for the network", AddressesHere = "which addresses this computer has";
    private const string AddressOfName = "which address a computer has", WrittenAddress = "how the system writes an address of the network", NameHere = "the name of this computer";
}
