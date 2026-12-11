<#
.SYNOPSIS
  Checks exports with the JIT and with the NativeAOT build, and compares the verdicts.

.DESCRIPTION
  A kernel whose answers depend on which code generator compiled it has a bug in one of them, and
  the two differ in ways that can reach a kernel: different inlining, different floating-point and
  integer codegen, no tiered recompilation, a different GC configuration and a different startup
  path.

  Only the verdict lines are compared. Wall clock and working set legitimately differ and are
  reported side by side rather than diffed.

  The checker exits 0 when it accepts the export, 1 when it rejects it and 2 when it declines to
  give a verdict. All three are answers, and all three are compared. Any other exit code (64
  usage, 66 unreadable input, 70 internal error, 75 out of memory), or a run stopped by
  -TimeoutSeconds, means a run did not finish, and nothing is compared for that export.

  Both builds are made from the working tree on every invocation, so the two always come from the
  same source: the JIT build into artifacts/jit, the NativeAOT build into artifacts/aot/<rid>.
  The NativeAOT build needs the platform's native toolchain: the Visual Studio C++ build tools on
  Windows, Xcode on macOS, and on Linux clang or, when clang is absent, gcc (the ILCompiler package
  falls back to gcc by itself).

  This script exits 1 when the two builds differ on any export, otherwise 2 when a run did not
  finish on any export, otherwise 0.

.PARAMETER Export
  Paths to .ndjson exports produced by lean4export. Every argument that is not a named
  parameter is taken as one.

.PARAMETER TimeoutSeconds
  Stops a run that has not finished after this many seconds and counts it as not finished. Zero,
  the default, waits for every run to end.

.EXAMPLE
  ./scripts/aot-differential.ps1 -Export ./init.ndjson

.EXAMPLE
  pwsh -File ./scripts/aot-differential.ps1 -TimeoutSeconds 180 tests/good/*.ndjson tests/bad/*.ndjson
#>
param(
    [int]$TimeoutSeconds = 0,
    [Parameter(Mandatory = $true, Position = 0, ValueFromRemainingArguments = $true)][string[]]$Export
)

$ErrorActionPreference = 'Stop'
$repo = Split-Path -Parent $PSScriptRoot

# $IsWindows and $IsMacOS do not exist before PowerShell 6, which only ran on Windows.
$onWindows = ($PSVersionTable.PSVersion.Major -lt 6) -or $IsWindows
$onMacOS = ($PSVersionTable.PSVersion.Major -ge 6) -and $IsMacOS
$os = if ($onWindows) { 'win' } elseif ($onMacOS) { 'osx' } else { 'linux' }
$arch = [System.Runtime.InteropServices.RuntimeInformation]::ProcessArchitecture.ToString().ToLowerInvariant()
$rid = "$os-$arch"

$binary = if ($onWindows) { 'diesis.exe' } else { 'diesis' }
$project = Join-Path $repo 'src/Diesis.Cli'
$jitDir = Join-Path $repo 'artifacts/jit'
$jit = Join-Path $jitDir 'diesis.dll'
$aotDir = Join-Path $repo "artifacts/aot/$rid"
$aot = Join-Path $aotDir $binary

foreach ($e in $Export) { if (-not (Test-Path $e)) { throw "Export not found: $e" } }

Write-Host 'Building the JIT build...'
dotnet build $project -c Release -o $jitDir
if ($LASTEXITCODE -ne 0) { throw 'JIT build failed.' }

Write-Host "Publishing the NativeAOT build for $rid..."
if ($onWindows) {
    # vswhere must be reachable or ILC's link step builds its command line out of the error
    # text and fails with a syntactically invalid link.rsp invocation.
    $installer = 'C:\Program Files (x86)\Microsoft Visual Studio\Installer'
    if (Test-Path $installer) { $env:PATH = "$installer;$env:PATH" }
}
dotnet publish $project -c Release -r $rid -p:PublishAot=true -o $aotDir
if ($LASTEXITCODE -ne 0) { throw 'AOT publish failed.' }

# The lines that are a verdict about the library, as opposed to a measurement of this machine.
$verdict = '^(VERDICT|REJECTED|DECLINED|Checked|Assumed|Failed|Budget|Depth|Arena|Inductives|Recursor|K flag|Eta flag|Structures)'

# 0 accepted, 1 rejected, 2 declined. Anything else is a run that did not finish.
$answers = @(0, 1, 2)
function Describe($code) {
    switch ($code) {
        0 { 'accepted' }
        1 { 'rejected' }
        2 { 'declined' }
        $null { 'did not finish (timed out)' }
        default { "did not finish (exit $code)" }
    }
}

# Runs one build on one export. Returns the output lines and the exit code, which is $null when
# the run was stopped by the timeout.
function Invoke-Checker([string]$exe, [string[]]$arguments) {
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $exe
    foreach ($a in $arguments) { [void]$psi.ArgumentList.Add($a) }
    $psi.UseShellExecute = $false
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $p = [System.Diagnostics.Process]::Start($psi)
    $out = $p.StandardOutput.ReadToEndAsync()
    $err = $p.StandardError.ReadToEndAsync()
    $code = $null
    if ($TimeoutSeconds -gt 0 -and -not $p.WaitForExit($TimeoutSeconds * 1000)) {
        $p.Kill($true)
        $p.WaitForExit()
    } else {
        $p.WaitForExit()
        $code = $p.ExitCode
    }
    $lines = @(($out.Result + $err.Result) -split "`r?`n")
    return @{ Lines = $lines; Exit = $code }
}

$differ = 0; $unfinished = 0; $agree = 0

foreach ($e in $Export) {
    $path = (Resolve-Path $e).Path
    Write-Host ''
    Write-Host "=== $path"

    $j = Invoke-Checker 'dotnet' @($jit, '--check-export', $path)
    $n = Invoke-Checker $aot @('--check-export', $path)

    if (($answers -notcontains $j.Exit) -or ($answers -notcontains $n.Exit)) {
        Write-Host ("STOP - a run did not finish, so there is nothing to compare (JIT: {0}; NativeAOT: {1})." -f `
            (Describe $j.Exit), (Describe $n.Exit)) -ForegroundColor Yellow
        $j.Lines | Select-String -Pattern '^(RESOURCE-GUARD|RESOURCE-LIMIT|INCOMPLETE)' | ForEach-Object { $_.Line }
        $n.Lines | Select-String -Pattern '^(RESOURCE-GUARD|RESOURCE-LIMIT|INCOMPLETE)' | ForEach-Object { $_.Line }
        $unfinished++
        continue
    }

    $jitVerdict = @($j.Lines | Select-String -Pattern $verdict | ForEach-Object { $_.Line })
    $aotVerdict = @($n.Lines | Select-String -Pattern $verdict | ForEach-Object { $_.Line })
    $diff = Compare-Object $jitVerdict $aotVerdict

    Write-Host ("--- JIT ({0})" -f (Describe $j.Exit))
    $j.Lines | Select-String -Pattern '^(VERDICT|Checked|Failed|Budget|Total|Memory)' | ForEach-Object { $_.Line }
    Write-Host ("--- NativeAOT ({0})" -f (Describe $n.Exit))
    $n.Lines | Select-String -Pattern '^(VERDICT|Checked|Failed|Budget|Total|Memory)' | ForEach-Object { $_.Line }

    if ($j.Exit -ne $n.Exit) {
        Write-Host ("DIFFER - the two code generators give different answers (JIT: {0}; NativeAOT: {1})." -f `
            (Describe $j.Exit), (Describe $n.Exit)) -ForegroundColor Red
        if ($diff) { $diff | Format-Table -AutoSize | Out-String | Write-Host }
        $differ++
        continue
    }

    if ($diff) {
        Write-Host 'DIFFER - the two code generators do not agree:' -ForegroundColor Red
        $diff | Format-Table -AutoSize | Out-String | Write-Host
        $differ++
        continue
    }

    Write-Host ("AGREE - both {0}, and every verdict line is identical." -f (Describe $j.Exit)) -ForegroundColor Green
    $agree++
}

Write-Host ''
Write-Host ("SUMMARY - {0} agree, {1} differ, {2} did not finish, of {3} exports." -f `
    $agree, $differ, $unfinished, $Export.Count)
if ($differ -gt 0) { exit 1 }
if ($unfinished -gt 0) { exit 2 }
exit 0
