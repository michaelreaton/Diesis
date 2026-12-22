#!/usr/bin/env bash
# Runs the whole unit suite of one built Lean profile, as three processes at the same time.
#
#   dotnet build Diesis.slnx -c Release [-p:LeanVersion=VERSION]
#   bash scripts/run-tests.sh [VERSION]
#
# The tests of one process stay serial (see tests/Diesis.Tests/AssemblyInfo.cs). Separate
# processes share no counter, console or environment variable, so they can overlap.
#
# The last part is everything the other parts do not name, so a new or renamed class always runs.
# Name whole classes only: ValueKernelClassGuard judges a class by all of its tests. The script
# also lists the suite without a filter and fails unless exactly that many tests ran and passed.
#
# Works with the Bash 3.2 of macOS and with Git Bash.
set -euo pipefail
if (( $# > 1 )); then echo "usage: $0 [LeanVersion]" >&2; exit 64; fi
cd "$(dirname "${BASH_SOURCE[0]}")/.."
version="${1:-4.36.0}"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
results="$tmp"
# dotnet on Windows needs a Windows path, which Git Bash does not derive inside an argument.
if command -v cygpath >/dev/null; then results="$(cygpath -m "$tmp")"; fi

# The classes that take longest, measured in December 2026.
levels='Diesis.Tests.Round30Slot230LevelTests.'
runs='Diesis.Tests.Round31Slot236ReaderTests.'
lines='Diesis.Tests.ReaderRunTests.'
names=(levels readers rest)
filters=(
    "FullyQualifiedName~$levels"
    "FullyQualifiedName~$runs|FullyQualifiedName~$lines"
    "FullyQualifiedName!~$levels&FullyQualifiedName!~$runs&FullyQualifiedName!~$lines"
)

suite() {
    dotnet test tests/Diesis.Tests/Diesis.Tests.csproj -c Release -p:LeanVersion="$version" --no-build "$@"
}

pids=()
for i in 0 1 2; do
    suite --filter "${filters[$i]}" --logger 'console;verbosity=minimal' \
        --logger "trx;LogFileName=${names[$i]}.trx" --results-directory "$results" \
        > "$tmp/${names[$i]}.log" 2>&1 &
    pids+=("$!")
done
listed=0
suite --list-tests > "$tmp/list.log" 2>&1 || listed=$?

failed=0
ran=0
for i in 0 1 2; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== Lean $version, tests: ${names[$i]} (exit $status)"
    cat "$tmp/${names[$i]}.log"
    if (( status != 0 )); then failed=1; fi
    passed=
    if [[ -f "$tmp/${names[$i]}.trx" ]]; then
        passed="$(sed -n 's/.*<Counters .* passed="\([0-9]*\)".*/\1/p' "$tmp/${names[$i]}.trx")"
    fi
    if [[ ! "$passed" =~ ^[0-9]+$ ]]; then
        echo "no result count from the ${names[$i]} tests" >&2
        failed=1
        passed=0
    fi
    ran=$((ran + passed))
done

if (( listed != 0 )); then
    cat "$tmp/list.log"
    echo "listing the tests returned $listed" >&2
    exit 1
fi
expected="$(grep -c '^    Diesis\.Tests\.' "$tmp/list.log" || true)"
echo "Lean $version: $ran of $expected listed tests ran and passed."
if (( expected == 0 || ran != expected )); then failed=1; fi
exit "$failed"
