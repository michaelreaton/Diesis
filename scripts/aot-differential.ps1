<#
.SYNOPSIS
  Checks one export with the JIT and with the NativeAOT build, and compares the verdicts.

.DESCRIPTION
  M3 asks that "JIT and NativeAOT builds agree". A kernel whose answers depend on which code
  generator compiled it has a bug in one of them, and the two differ in ways that can reach a
  kernel: different inlining, different floating-point and integer codegen, no tiered
  recompilation, a different GC configuration and a different startup path.

  Only the verdict lines are compared. Wall clock and working set legitimately differ and are
  reported side by side rather than diffed.

.PARAMETER Export
  Path to a .ndjson export produced by lean4export.

.EXAMPLE
  ./scripts/aot-differential.ps1 -Export C:\tmp\init.ndjson
#>
param(
    [Parameter(Mandatory = $true)][string]$Export
)

$ErrorActionPreference = 'Stop'
$repo = Split-Path -Parent $PSScriptRoot
$aot = Join-Path $repo 'artifacts/aot/leansharp.exe'

if (-not (Test-Path $Export)) { throw "Export not found: $Export" }

if (-not (Test-Path $aot)) {
    Write-Host 'Publishing the NativeAOT build...'
    # vswhere must be reachable or ILC's link step builds its command line out of the error
    # text and fails with a syntactically invalid link.rsp invocation.
    $installer = 'C:\Program Files (x86)\Microsoft Visual Studio\Installer'
    if (Test-Path $installer) { $env:PATH = "$installer;$env:PATH" }
    dotnet publish (Join-Path $repo 'src/LeanSharp.Cli') -c Release -r win-x64 `
        -p:PublishAot=true -o (Join-Path $repo 'artifacts/aot')
    if ($LASTEXITCODE -ne 0) { throw 'AOT publish failed.' }
}

# The lines that are a verdict about the library, as opposed to a measurement of this machine.
$verdict = '^(Checked|Assumed|Failed|Budget|Depth|Arena|Unary|Inductives|Recursors|K flag)'

Write-Host 'Running JIT...'
$jit = & dotnet run -c Release --project (Join-Path $repo 'src/LeanSharp.Cli') -- --check-export $Export 2>&1
$jitExit = $LASTEXITCODE

Write-Host 'Running NativeAOT...'
$native = & $aot --check-export $Export 2>&1
$nativeExit = $LASTEXITCODE

if ($jitExit -ne 0 -or $nativeExit -ne 0) {
    Write-Host ("STOP — bounded checker run did not produce a conformance verdict (JIT exit {0}, NativeAOT exit {1})." -f $jitExit, $nativeExit) -ForegroundColor Yellow
    $jit | Select-String -Pattern '^(RESOURCE-GUARD|RESOURCE-LIMIT)' | ForEach-Object { $_.Line }
    $native | Select-String -Pattern '^(RESOURCE-GUARD|RESOURCE-LIMIT)' | ForEach-Object { $_.Line }
    exit 1
}

$jitVerdict = $jit | Select-String -Pattern $verdict | ForEach-Object { $_.Line }
$aotVerdict = $native | Select-String -Pattern $verdict | ForEach-Object { $_.Line }

$diff = Compare-Object $jitVerdict $aotVerdict

Write-Host ''
Write-Host '--- JIT'
$jit | Select-String -Pattern '^(Checked|Failed|Budget|Total|Memory)' | ForEach-Object { $_.Line }
Write-Host '--- NativeAOT'
$native | Select-String -Pattern '^(Checked|Failed|Budget|Total|Memory)' | ForEach-Object { $_.Line }
Write-Host ''

if ($diff) {
    Write-Host 'DIFFER — the two code generators do not agree:' -ForegroundColor Red
    $diff | Format-Table -AutoSize
    exit 1
}

Write-Host 'AGREE — every verdict line identical.' -ForegroundColor Green
exit 0
