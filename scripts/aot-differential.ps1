<#
.SYNOPSIS
  Checks one export with the JIT and with the NativeAOT build, and compares the verdicts.

.DESCRIPTION
  A kernel whose answers depend on which code generator compiled it has a bug in one of them, and
  the two differ in ways that can reach a kernel: different inlining, different floating-point and
  integer codegen, no tiered recompilation, a different GC configuration and a different startup
  path.

  Only the verdict lines are compared. Wall clock and working set legitimately differ and are
  reported side by side rather than diffed.

  The checker exits 0 when it accepts the export, 1 when it rejects it and 2 when it declines to
  give a verdict. All three are answers, and all three are compared. Any other exit code (64
  usage, 66 unreadable input, 70 internal error, 75 out of memory) means a run did not finish, and
  nothing is compared.

  The NativeAOT build is published for the machine the script runs on. It needs the platform's
  native toolchain: the Visual Studio C++ build tools on Windows, clang on Linux, Xcode on macOS.

  This script exits 0 when the two builds agree, 1 when they differ and 2 when a run did not
  finish.

.PARAMETER Export
  Path to a .ndjson export produced by lean4export.

.EXAMPLE
  ./scripts/aot-differential.ps1 -Export ./init.ndjson
#>
param(
    [Parameter(Mandatory = $true)][string]$Export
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
$aotDir = Join-Path $repo "artifacts/aot/$rid"
$aot = Join-Path $aotDir $binary

if (-not (Test-Path $Export)) { throw "Export not found: $Export" }

if (-not (Test-Path $aot)) {
    Write-Host "Publishing the NativeAOT build for $rid..."
    if ($onWindows) {
        # vswhere must be reachable or ILC's link step builds its command line out of the error
        # text and fails with a syntactically invalid link.rsp invocation.
        $installer = 'C:\Program Files (x86)\Microsoft Visual Studio\Installer'
        if (Test-Path $installer) { $env:PATH = "$installer;$env:PATH" }
    }
    dotnet publish (Join-Path $repo 'src/Diesis.Cli') -c Release -r $rid `
        -p:PublishAot=true -o $aotDir
    if ($LASTEXITCODE -ne 0) { throw 'AOT publish failed.' }
}

# The lines that are a verdict about the library, as opposed to a measurement of this machine.
$verdict = '^(VERDICT|Checked|Assumed|Failed|Budget|Depth|Arena|Unary|Inductives|Recursors|K flag)'

# 0 accepted, 1 rejected, 2 declined. Anything else is a run that did not finish.
$answers = @(0, 1, 2)
function Describe($code) {
    switch ($code) {
        0 { 'accepted' }
        1 { 'rejected' }
        2 { 'declined' }
        default { "did not finish (exit $code)" }
    }
}

Write-Host 'Running JIT...'
$jit = & dotnet run -c Release --project (Join-Path $repo 'src/Diesis.Cli') -- --check-export $Export 2>&1
$jitExit = $LASTEXITCODE

Write-Host 'Running NativeAOT...'
$native = & $aot --check-export $Export 2>&1
$nativeExit = $LASTEXITCODE

if (($answers -notcontains $jitExit) -or ($answers -notcontains $nativeExit)) {
    Write-Host ("STOP - a run did not finish, so there is nothing to compare (JIT: {0}; NativeAOT: {1})." -f `
        (Describe $jitExit), (Describe $nativeExit)) -ForegroundColor Yellow
    $jit | Select-String -Pattern '^(RESOURCE-GUARD|RESOURCE-LIMIT|INCOMPLETE)' | ForEach-Object { $_.Line }
    $native | Select-String -Pattern '^(RESOURCE-GUARD|RESOURCE-LIMIT|INCOMPLETE)' | ForEach-Object { $_.Line }
    exit 2
}

$jitVerdict = @($jit | Select-String -Pattern $verdict | ForEach-Object { $_.Line })
$aotVerdict = @($native | Select-String -Pattern $verdict | ForEach-Object { $_.Line })

$diff = Compare-Object $jitVerdict $aotVerdict

Write-Host ''
Write-Host ("--- JIT ({0})" -f (Describe $jitExit))
$jit | Select-String -Pattern '^(VERDICT|Checked|Failed|Budget|Total|Memory)' | ForEach-Object { $_.Line }
Write-Host ("--- NativeAOT ({0})" -f (Describe $nativeExit))
$native | Select-String -Pattern '^(VERDICT|Checked|Failed|Budget|Total|Memory)' | ForEach-Object { $_.Line }
Write-Host ''

if ($jitExit -ne $nativeExit) {
    Write-Host ("DIFFER - the two code generators give different answers (JIT: {0}; NativeAOT: {1})." -f `
        (Describe $jitExit), (Describe $nativeExit)) -ForegroundColor Red
    if ($diff) { $diff | Format-Table -AutoSize }
    exit 1
}

if ($diff) {
    Write-Host 'DIFFER - the two code generators do not agree:' -ForegroundColor Red
    $diff | Format-Table -AutoSize
    exit 1
}

Write-Host ("AGREE - both {0}, and every verdict line is identical." -f (Describe $jitExit)) -ForegroundColor Green
exit 0
