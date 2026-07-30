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

.EXAMPLE
  ./scripts/measure.ps1 -Pin -Runs 3 -Exe leanchecker.exe -Arguments '--fresh','Init'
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

$wall = @(); $cpu = @(); $ws = @()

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
    # throws, and a very short run legitimately can.
    if ($Pin) { try { $p.ProcessorAffinity = [IntPtr]1 } catch { } }

    $null = $p.StandardOutput.ReadToEndAsync()
    $null = $p.StandardError.ReadToEndAsync()
    $p.WaitForExit()
    $sw.Stop()

    $wall += $sw.Elapsed.TotalSeconds
    $cpu  += $p.TotalProcessorTime.TotalSeconds
    $ws   += [math]::Round($p.PeakWorkingSet64 / 1MB)
}

function Med($xs) { $s = $xs | Sort-Object; $s[[int]([math]::Floor($s.Count / 2))] }

"{0,-22} pinned={1,-5} wall {2,7:N1}s  CPU {3,7:N1}s  peak {4,6:N0} MB   (runs: {5})" -f `
    $Label, $Pin.IsPresent, (Med $wall), (Med $cpu), (Med $ws), (($wall | ForEach-Object { '{0:N0}' -f $_ }) -join '/')
