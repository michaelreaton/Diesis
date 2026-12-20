#!/usr/bin/env bash
# The Arena still includes libraries exported in format 3.1. Each checker
# validates its own header before admitting anything. No fallback on failure.
set -euo pipefail
bin=${DIESIS_ARENA_BIN:-arena-bin}
file=${1:-${IN:?pass an export path or set IN}}
# Read only a bounded prefix. Irregular spacing or property order still
# goes through the full JSON reader and cannot select a weaker parser.
header=
IFS= read -r -n 4096 header < "$file" || true
legacy='"format"[[:space:]]*:[[:space:]]*\{[[:space:]]*"version"[[:space:]]*:[[:space:]]*"3\.1\.0"'
profile=4.38.0-rc1
if [[ $header =~ $legacy ]]; then profile=4.36.0; fi
status=0
dotnet "$bin/$profile/diesis.dll" --arena-export "$file" --jobs 8 || status=$?
if [[ $status == 75 ]]; then exit 2; fi
exit "$status"
