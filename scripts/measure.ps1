<#
.SYNOPSIS
  Runs a command and reports wall clock, CPU time and peak working set, optionally pinned to a
  single core.

.DESCRIPTION
  Quoting one kernel's wall clock against another's is only fair when both use the same number of
  cores. This kernel runs .NET server GC, which on a 32-core machine collects on 32 threads, so
  its wall clock benefits from parallelism its mutator does not have while its CPU time counts
  every one of those threads. Lean's kernel is single-threaded but `leanchecker` is Lean code and
  may not be.

  `-Pin` sets processor affinity to one core, which makes the comparison unambiguous: wall clock
  and CPU time converge, and neither side can borrow a second core.

  Affinity is set after the process has started and can fail: macOS does not support it, and a
  process that has already exited refuses it. The report says `pinned=True` only when it was set
  on every run; otherwise it says how many runs were pinned and the figures are not a pinned
  measurement.

  On Windows the CPU time and peak working set are the operating system's final figures. Linux and
  macOS discard them when the process exits, so there they are the last sample taken while it ran,
  at most 100 ms before it ended: accurate for a run of minutes, not for one of a second.

  The report shows each run's exit status. Figures from a run that did not end in a verdict are
  not a measurement of a check, so when any run exits with a status other than 0, 1 or 2
  (accepted, rejected, declined) the script still prints the report and then exits with that
  status.

.EXAMPLE
  ./scripts/measure.ps1 -Pin -Runs 3 -Exe leanchecker -Arguments '--fresh','Init'
#>
param(
    [Parameter(Mandatory = $true)][string]$Exe,
    [string[]]$Arguments = @(),
    [int]$Runs = 3,
    [switch]$Pin,
    [string]$Label = ''
)

$ErrorActionPreference = 'Stop'
if (-not $Label) { $Label = Split-Path -Leaf $Exe }

$wall = @(); $cpu = @(); $ws = @(); $statuses = @()
$pinnedRuns = 0

for ($i = 1; $i -le $Runs; $i++) {
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $Exe
    foreach ($a in $Arguments) { [void]$psi.ArgumentList.Add($a) }
    $psi.UseShellExecute = $false
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true

    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $p = [System.Diagnostics.Process]::Start($psi)

    # Affinity must be set after start, and is best-effort: a process that has already exited
    # throws, a very short run legitimately can, and macOS does not support it at all. A run
    # that was not pinned is counted as such rather than reported as pinned.
    if ($Pin) {
        try { $p.ProcessorAffinity = [IntPtr]1; $pinnedRuns++ }
        catch { Write-Warning ("run {0}: processor affinity was not set: {1}" -f $i, $_.Exception.Message) }
    }

    $null = $p.StandardOutput.ReadToEndAsync()
    $null = $p.StandardError.ReadToEndAsync()

    # Windows keeps a process's counters readable after it exits; Linux and macOS do not. So the
    # counters are sampled while the process runs, and the exact figures replace the last sample
    # only where the platform still has them.
    $cpuSeconds = 0.0; $peakBytes = 0L
    while (-not $p.WaitForExit(100)) {
        try {
            $p.Refresh()
            $cpuSeconds = $p.TotalProcessorTime.TotalSeconds
            $peakBytes = [math]::Max($peakBytes, [math]::Max($p.PeakWorkingSet64, $p.WorkingSet64))
        } catch { }
    }
    $p.WaitForExit()
    $sw.Stop()
    try {
        $exact = $p.TotalProcessorTime
        if ($null -ne $exact) { $cpuSeconds = $exact.TotalSeconds }
        $exactPeak = $p.PeakWorkingSet64
        if ($null -ne $exactPeak -and $exactPeak -gt 0) { $peakBytes = $exactPeak }
    } catch { }

    $statuses += $p.ExitCode
    $wall += $sw.Elapsed.TotalSeconds
    $cpu  += $cpuSeconds
    $ws   += [math]::Round($peakBytes / 1MB)
}

function Med($xs) { $s = @($xs | Sort-Object); $s[[int]([math]::Floor($s.Count / 2))] }

$pinned = if (-not $Pin) { 'False' } elseif ($pinnedRuns -eq $Runs) { 'True' } else { "$pinnedRuns/$Runs" }

"{0,-22} pinned={1,-5} wall {2,7:N1}s  CPU {3,7:N1}s  peak {4,6:N0} MB   (runs: {5}; exit {6})" -f `
    $Label, $pinned, (Med $wall), (Med $cpu), (Med $ws), (($wall | ForEach-Object { '{0:N0}' -f $_ }) -join '/'), `
    ($statuses -join '/')

$failed = @($statuses | Where-Object { $_ -notin 0, 1, 2 })
if ($failed.Count -gt 0) {
    [Console]::Error.WriteLine(("{0}: {1} of {2} run(s) ended with a status that is not a verdict (exit {3}); the figures above are not a measurement of a check" -f `
        $Label, $failed.Count, $Runs, $failed[0]))
    exit $failed[0]
}
