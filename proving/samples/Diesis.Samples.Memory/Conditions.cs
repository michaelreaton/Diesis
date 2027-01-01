// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Threading;

namespace Diesis.Samples.Memory;

/// <summary>Conditions of a <c>catch</c>. .NET asks them before the <c>finally</c> blocks run that lie between the <c>throw</c> and the <c>catch</c>.</summary>
internal static class Conditions
{
    public static int BeforeAFinally(int[] all, int at) { try { try { all[0] = 1; return all[at]; } finally { all[0] = 2; } } catch (IndexOutOfRangeException) when (all[0] == 1) { return 10 + all[0]; } }
    public static int NotAfterIt(int[] all, int at) { try { try { try { all[0] = 1; return all[at]; } finally { all[0] = 2; } } catch (IndexOutOfRangeException) when (all[0] == 2) { return 20; } } catch (IndexOutOfRangeException) { return 30 + all[0]; } }
    public static int TakenBefore(int[] all, int at) { try { try { try { return all[at]; } finally { all[0]++; } } catch (IndexOutOfRangeException) { return 1; } } catch (Exception) when (Counts(all)) { return 2; } }
    public static int OfTwo(int[] all, int at) { try { try { return all[at]; } finally { all[1]++; } } catch (IndexOutOfRangeException) when (Counts(all)) { return all[0]; } catch (Exception) when (Counts(all)) { return -all[0]; } }
    public static int ThroughTwo(int[] all, int at) { int log = 1; try { try { try { return all[at]; } finally { log *= 10; all[0] += log; } } finally { log += 5; all[0] += log; } } catch (Exception) when (log + all[0] < 9) { return log; } }
    public static int OfAnother(int[] all, int at) { try { try { return all[at]; } finally { if (all[0]++ > 2) Refuse(all[0]); } } catch (IndexOutOfRangeException) when (Counts(all)) { return 7; } catch (RefusedException it) when (it.Code > all[0]) { return 8; } catch (RefusedException it) { return it.Code; } }
    public static int InAFinally(int[] all, int at) { int n = 0; try { n = all[at]; } finally { try { n += all[at - 1]; } catch (IndexOutOfRangeException) when (all[0] > n) { n = -1; } all[0] = n; } return n; }
    public static int ThatThrows(int[] all, int[] other, int at) { try { return all[at]; } catch (Exception) when (other[at] > 0) { return 5; } catch (IndexOutOfRangeException) { return 6; } }
    public static int WithRounds(int[] all, int at) { try { return all[at]; } catch (IndexOutOfRangeException) when (Sum(all) > 4 && at < 9) { return Sum(all); } }
    public static int InRounds(int[] all) { int n = 0; for (int i = 0; i < 4; i++) try { try { n += all[i]; } finally { n++; } } catch (IndexOutOfRangeException it) when (n > i && it.InnerException is null) { n += 100; } return n; }
    public static int Kept(int[] all, int n) { try { try { if (n > 0) Refuse(n); all[0]++; } finally { all[0] += n; } } catch (RefusedException it) when (it.Code > all[0]) { return it.Code; } return all[0]; }
    public static int OfACall(int[] all, int at) { try { return Read(all, at); } catch (IndexOutOfRangeException) when (all[0] > 0) { return -1; } catch (IndexOutOfRangeException) { return -2; } }
    public static int OfALateOne(int[] all, int at) { try { return ReadAndCount(all, at); } catch (IndexOutOfRangeException) when (all[0] > 0) { return -1; } }
    public static int OfALateChange(int[] all, int at) { try { return ReadAndCount(all, at); } catch (IndexOutOfRangeException) when (Counts(all)) { return -1; } }
    public static int OnlyOfIt(int[] all, int at) { try { return ReadAndCount(all, at); } catch (Exception it) when (it is IndexOutOfRangeException or ArgumentException && at > 0) { return all[0]; } }
    public static int Again(int[] all, int at) { try { try { return ReadAndCount(all, at); } catch (IndexOutOfRangeException) { all[1] = 3; throw; } } catch (Exception) when (all[1] == 3) { return all[0]; } }

    [MethodImpl(MethodImplOptions.NoInlining)] private static int Read(int[] all, int at) => all.Length > 2 ? all[at] + all[0] + all[1] : throw new IndexOutOfRangeException();
    [MethodImpl(MethodImplOptions.NoInlining)] private static int ReadAndCount(int[] all, int at) { try { return all[at]; } finally { all[0]++; } }
    private static bool Counts(int[] all) => ++all[0] > 2;
    private static int Sum(int[] all) { int sum = 0; foreach (int one in all) sum += one; return sum; }
    private static void Refuse(int code) => throw new RefusedException(code);
}

/// <summary>Methods that take the lock of their object before the first instruction, and leave it at the end.</summary>
internal sealed class Locked
{
    public int Count;

    [MethodImpl(MethodImplOptions.Synchronized)] public int Add(int n) { if (n < 0) throw new ArgumentOutOfRangeException(nameof(n)); Count += n; return Monitor.IsEntered(this) ? Count : -1; }
    [MethodImpl(MethodImplOptions.Synchronized)] public static bool OfType(object other) => Monitor.IsEntered(typeof(Locked)) && !Monitor.IsEntered(other);
    [MethodImpl(MethodImplOptions.Synchronized)] public int LeavesIt(int n) { Monitor.Exit(this); return n > 5 ? throw new RefusedException(n) : n; }
    [MethodImpl(MethodImplOptions.Synchronized)] public int LeavesAndTakes(int n) { Monitor.Exit(this); try { Count = 100 / n; } finally { Monitor.Enter(this); } return Count; }
    public bool After(int n) { try { Add(n); } catch (ArgumentOutOfRangeException) { Count = -1; } return Monitor.IsEntered(this); }
    public int OfALock(int n) { lock (this) { try { return LeavesIt(n); } catch (SynchronizationLockException) when (Monitor.IsEntered(this)) { return -n; } } }
}
