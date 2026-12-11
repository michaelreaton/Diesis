#!/usr/bin/env bash
# Smoke-tests the built CLI: its optional memory ceiling (DIESIS_MEMORY_LIMIT_BYTES) and the exit
# statuses that are not verdicts.
#
# Needs a Release build first:
#   dotnet build Diesis.slnx -c Release
#   bash scripts/smoke-memory-ceiling.sh
#
# Runs the same five cases on Linux, macOS and Windows (Git Bash); CI runs it on each.
#
# Every exit status is inspected explicitly, and four cases expect a non-zero one, so errexit is
# turned off even if the caller ran this with `bash -e` (as a GitHub `shell: bash` step does).
set -uo pipefail
set +e

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cli="${1:-$repo/src/Diesis.Cli/bin/Release/net11.0/diesis.dll}"
fixture="$repo/tests/fixtures/resource-safe-header.ndjson"

[[ -f "$cli" ]] || { echo "no CLI at $cli; build Release first" >&2; exit 1; }

# With no ceiling requested the checker runs on every host and imposes none.
output="$(dotnet "$cli" --check-export "$fixture" 2>&1)"
status=$?
printf '%s\n' "$output"
[[ "$status" -eq 0 ]] || { echo "unlimited run returned $status" >&2; exit 1; }
if grep -q 'RESOURCE-GUARD' <<< "$output"; then
  echo "an unlimited run reported a resource guard" >&2; exit 1
fi

# A ceiling below what the process already uses is refused before anything is read.
output="$(DIESIS_MEMORY_LIMIT_BYTES=1 dotnet "$cli" --check-export "$fixture" 2>&1)"
status=$?
printf '%s\n' "$output"
[[ "$status" -eq 75 ]] || { echo "one-byte ceiling returned $status" >&2; exit 1; }
grep -F 'RESOURCE-GUARD rejected' <<< "$output" || { echo "one-byte ceiling was not reported" >&2; exit 1; }

# A generous ceiling is accepted, reported, and does not change the verdict.
output="$(DIESIS_MEMORY_LIMIT_BYTES=4000000000 dotnet "$cli" --check-export "$fixture" 2>&1)"
status=$?
printf '%s\n' "$output"
[[ "$status" -eq 0 ]] || { echo "generous ceiling returned $status" >&2; exit 1; }
grep -E 'RESOURCE-GUARD mode=' <<< "$output" || { echo "generous ceiling was not reported" >&2; exit 1; }

# Outcomes that are not verdicts never use 0, 1 or 2: a usage error is 64, an unreadable input 66.
dotnet "$cli" > /dev/null 2>&1
status=$?
[[ "$status" -eq 64 ]] || { echo "a usage error returned $status" >&2; exit 1; }
dotnet "$cli" --check-export "$repo/tests/fixtures/no-such-file.ndjson" > /dev/null 2>&1
status=$?
[[ "$status" -eq 66 ]] || { echo "a missing input returned $status" >&2; exit 1; }

echo "Smoke test passed."
