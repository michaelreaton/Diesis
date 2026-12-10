<#
.SYNOPSIS
  Fails if any warning suppression has been added to the repository.

.DESCRIPTION
  Half of the repository's analyzer rule is "no warnings"; the other half is "no suppressed
  warnings", and only the first half is enforced by the compiler. A suppression is worse than a
  warning because it is invisible: the build is green and the question the analyzer asked has been
  answered by nobody.

  This is the enforcement for the second half. It looks for the four mechanisms that silence a
  finding about specific code:

    #pragma warning disable    - silences a region of a file
    [SuppressMessage]          - silences a member
    <NoWarn>                   - silences a project
    <WarningsNotAsErrors>      - demotes an error back to a warning nobody reads

  It deliberately does NOT flag .editorconfig severity settings. Those choose which rule SET
  applies to which kind of project, which is a policy decision made in the open with a stated
  reason — see .editorconfig, where the one such decision in this repository is justified.

.EXAMPLE
  ./scripts/check-no-suppressions.ps1
#>

$ErrorActionPreference = 'Stop'
$repo = Split-Path -Parent $PSScriptRoot

$patterns = @(
    @{ Name = '#pragma warning disable'; Regex = '#pragma\s+warning\s+disable'; Glob = '*.cs' }
    @{ Name = '[SuppressMessage]';       Regex = 'SuppressMessage';             Glob = '*.cs' }
    @{ Name = '<NoWarn>';                Regex = '<NoWarn>';                    Glob = '*.*proj' }
    @{ Name = '<WarningsNotAsErrors>';   Regex = '<WarningsNotAsErrors>';       Glob = '*.*proj' }
    @{ Name = '<NoWarn> in props';       Regex = '<NoWarn>';                    Glob = '*.props' }
)

$found = @()

foreach ($p in $patterns) {
    $files = Get-ChildItem -Path $repo -Recurse -File -Filter $p.Glob -ErrorAction SilentlyContinue |
        Where-Object { $_.FullName -notmatch '[\\/](bin|obj|artifacts|\.git)[\\/]' }

    foreach ($f in $files) {
        $hits = Select-String -Path $f.FullName -Pattern $p.Regex -ErrorAction SilentlyContinue
        foreach ($h in $hits) {
            $found += [pscustomobject]@{
                Kind = $p.Name
                File = $f.FullName.Substring($repo.Length + 1)
                Line = $h.LineNumber
                Text = $h.Line.Trim()
            }
        }
    }
}

if ($found.Count -gt 0) {
    Write-Host 'Warning suppressions are not allowed in this repository.' -ForegroundColor Red
    Write-Host ''
    $found | Format-Table -AutoSize Kind, File, Line, Text
    Write-Host 'Fix the warning, or state in .editorconfig why the rule does not apply to this'
    Write-Host 'kind of project. Do not silence it for one piece of code.'
    exit 1
}

Write-Host 'No warning suppressions found.' -ForegroundColor Green
exit 0
