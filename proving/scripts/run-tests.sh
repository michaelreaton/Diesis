#!/usr/bin/env bash
# Runs one part of the tests of the framework, so that two machines can share them.
#
#   dotnet build proving/Diesis.Proving.slnx -c Release [-p:LeanVersion=VERSION] [-p:NetVersion=VERSION]
#   bash proving/scripts/run-tests.sh PART [LeanVersion] [NetVersion]
#
# PART is one of
#   models   models with one memory, run beside the compiled methods, the methods of .NET that are known by name, which classes come to a call, and who decides
#            one that nobody knows
#   rest     everything that the other part does not name, so a new or a renamed test always runs
#
# The first one uses nothing of Lean, so it is run for one Lean version only. The script fails when a class that it names has no test, and when a test of its
# part is listed and has not run and passed. `dotnet test proving/Diesis.Proving.Tests -c Release --no-build` runs both parts in one process.
#
# Works with the Bash 3.2 of macOS and with Git Bash.
set -euo pipefail
part="${1:-}"
if (( $# < 1 || $# > 3 )) || [[ ! "$part" =~ ^(models|rest)$ ]]; then sed -n '2,13p' "${BASH_SOURCE[0]}" >&2; exit 64; fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
version="${2:-4.36.0}"
net="${3:-11.0}"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
results="$tmp"
# dotnet on Windows needs a Windows path, which Git Bash does not derive inside an argument.
if command -v cygpath >/dev/null; then results="$(cygpath -m "$tmp")"; fi

models=(MemoryRunTests KnownByNameTests ClassesGivenTests CloserModelsTests WhoDecidesTests)

suite() {
    dotnet test proving/Diesis.Proving.Tests -c Release -p:LeanVersion="$version" -p:NetVersion="$net" --no-build --nologo "$@"
}
# What is left of a name when a console and a file write the other characters in different ways. Each name stays one line, so they can still be counted.
plain() { LC_ALL=C tr -cd 'A-Za-z0-9_.(),:\n-' | LC_ALL=C sort; }

if ! suite --list-tests > "$tmp/list.log" 2>&1; then cat "$tmp/list.log"; echo "the tests could not be listed" >&2; exit 1; fi
sed -n 's/^ *\(Diesis\.Proving\.Tests\..*\)$/\1/p' "$tmp/list.log" > "$tmp/all.txt"

filter_models=""
filter_rest=""
: > "$tmp/names.txt"
for class in "${models[@]}"; do
    name="Diesis.Proving.Tests.$class."
    if ! grep -qF -- "$name" "$tmp/all.txt"; then echo "no test belongs to $class, which this script names" >&2; exit 1; fi
    echo "$name" >> "$tmp/names.txt"
    filter_models="$filter_models|FullyQualifiedName~$name"
    filter_rest="$filter_rest&FullyQualifiedName!~$name"
done
if [[ "$part" == models ]]; then
    filter="${filter_models#|}"
    grep -F -f "$tmp/names.txt" "$tmp/all.txt" > "$tmp/part.txt"
else
    filter="${filter_rest#&}"
    grep -vF -f "$tmp/names.txt" "$tmp/all.txt" > "$tmp/part.txt"
fi

status=0
suite --filter "$filter" --logger 'console;verbosity=minimal' --logger "trx;LogFileName=$part.trx" --results-directory "$results" || status=$?
if [[ ! -f "$tmp/$part.trx" ]]; then echo "the run has left no results" >&2; exit 1; fi

# A result stands in one element, with the name of the test and what became of it. In the file some characters of a name are written as `&quot;` or the like.
grep -o '<UnitTestResult [^>]*>' "$tmp/$part.trx" | grep ' outcome="Passed"' | sed -e 's/.* testName="\([^"]*\)".*/\1/' -e 's/&[#a-zA-Z0-9]*;//g' > "$tmp/passed.txt" || true
plain < "$tmp/part.txt" > "$tmp/listed"
plain < "$tmp/passed.txt" > "$tmp/ran"
sed 's/(.*//' "$tmp/ran" | LC_ALL=C sort -u > "$tmp/methods"
LC_ALL=C comm -23 "$tmp/listed" "$tmp/ran" > "$tmp/open"
# The rows of some tests are known only when they run. The list has the method alone for these, and the results have each row.
{ grep -F '(' "$tmp/open" || true; { grep -vF '(' "$tmp/open" || true; } | LC_ALL=C comm -23 - "$tmp/methods"; } > "$tmp/missing"

count() { wc -l < "$1" | tr -d ' '; }
echo "Lean $version, .NET $net, $part: $(count "$tmp/ran") tests passed. Of the $(count "$tmp/listed") listed ones, $(count "$tmp/missing") did not run and pass."
if [[ -s "$tmp/missing" ]]; then echo "Listed, and not passed:" >&2; head -n 40 "$tmp/missing" >&2; fi
if (( status != 0 )); then exit "$status"; fi
if [[ -s "$tmp/missing" || ! -s "$tmp/listed" ]]; then exit 1; fi
