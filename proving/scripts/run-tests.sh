#!/usr/bin/env bash
# Runs one part of the tests of the framework, so that several machines can share them.
#
#   dotnet build proving/Diesis.Proving.slnx -c Release [-p:LeanVersion=VERSION] [-p:NetVersion=VERSION]
#   bash proving/scripts/run-tests.sh PART [LeanVersion] [NetVersion]
#
# PART is one of
#   tasks    models with one memory of methods with tasks and threads, run beside the compiled methods
#   memory   all other runs of models with one memory
#   classes  the methods of .NET that are known by name, which classes come to a call, and who decides one that nobody knows
#   rest     everything that the parts above do not name, so a new or a renamed test always runs
#
# The first three use nothing of Lean, so they are run for one Lean version only. The script fails when something that it names has no test, and when not
# exactly the tests of its part ran and passed. `dotnet test proving/Diesis.Proving.Tests -c Release --no-build` runs all parts in one process.
#
# Works with the Bash 3.2 of macOS and with Git Bash.
set -euo pipefail
part="${1:-}"
if (( $# < 1 || $# > 3 )) || [[ ! "$part" =~ ^(tasks|memory|classes|rest)$ ]]; then sed -n '2,12p' "${BASH_SOURCE[0]}" >&2; exit 64; fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
version="${2:-4.36.0}"
net="${3:-11.0}"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
results="$tmp"
# dotnet on Windows needs a Windows path, which Git Bash does not derive inside an argument.
if command -v cygpath >/dev/null; then results="$(cygpath -m "$tmp")"; fi

runs=MemoryRunTests
long=(Tasks Threads)
classes=(KnownByNameTests ClassesGivenTests CloserModelsTests WhoDecidesTests)

suite() {
    dotnet test proving/Diesis.Proving.Tests -c Release -p:LeanVersion="$version" -p:NetVersion="$net" --no-build --nologo "$@"
}
# How many of the listed tests have this in their name.
count() { grep -cF -- "$1" "$tmp/tests.txt" || true; }

if ! suite --list-tests > "$tmp/list.log" 2>&1; then cat "$tmp/list.log"; echo "the tests could not be listed" >&2; exit 1; fi
grep '^ *Diesis\.Proving\.Tests\.' "$tmp/list.log" > "$tmp/tests.txt" || true
all="$(count "")"
in_runs="$(count "Diesis.Proving.Tests.$runs.")"
in_long=0
in_classes=0
missing=0
named() { if (( $2 == 0 )); then echo "no test belongs to $1, which this script names" >&2; missing=1; fi; }
named "$runs" "$in_runs"

filter_long=""
filter_not_long=""
for type in "${long[@]}"; do
    name="\"Diesis.Samples.Memory.$type\""
    n="$(count "$name")"
    named "$name" "$n"
    in_long=$((in_long + n))
    filter_long="$filter_long|DisplayName~Diesis.Samples.Memory.$type"
    filter_not_long="$filter_not_long&DisplayName!~Diesis.Samples.Memory.$type"
done
filter_classes=""
filter_rest="FullyQualifiedName!~Diesis.Proving.Tests.$runs."
for class in "${classes[@]}"; do
    n="$(count "Diesis.Proving.Tests.$class.")"
    named "$class" "$n"
    in_classes=$((in_classes + n))
    filter_classes="$filter_classes|FullyQualifiedName~Diesis.Proving.Tests.$class."
    filter_rest="$filter_rest&FullyQualifiedName!~Diesis.Proving.Tests.$class."
done
if (( missing )); then exit 1; fi

case "$part" in
    tasks) filter="FullyQualifiedName~Diesis.Proving.Tests.$runs.&(${filter_long#|})"; expected="$in_long" ;;
    memory) filter="FullyQualifiedName~Diesis.Proving.Tests.$runs.$filter_not_long"; expected=$((in_runs - in_long)) ;;
    classes) filter="${filter_classes#|}"; expected="$in_classes" ;;
    rest) filter="$filter_rest"; expected=$((all - in_runs - in_classes)) ;;
esac

status=0
suite --filter "$filter" --logger 'console;verbosity=minimal' --logger "trx;LogFileName=$part.trx" --results-directory "$results" || status=$?
passed=""
if [[ -f "$tmp/$part.trx" ]]; then passed="$(sed -n 's/.*<Counters .* passed="\([0-9]*\)".*/\1/p' "$tmp/$part.trx")"; fi
echo "Lean $version, .NET $net, $part: ${passed:-no} of $expected listed tests ran and passed, of $all in all parts."
if (( status != 0 )); then exit "$status"; fi
if (( expected == 0 )) || [[ "$passed" != "$expected" ]]; then exit 1; fi
