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
if [[ $header == *3.1.0* && $header =~ $legacy ]]; then
    # Lean 4.36 and 4.37 share format 3.1. Converted 3.2 files can still
    # name Lean 4.37, so only use this hint inside the 3.1 branch.
    profile=4.36.0
    lean437='"lean"[[:space:]]*:[[:space:]]*\{[^{}]*"version"[[:space:]]*:[[:space:]]*"(4\.37\.[01])"'
    if [[ $header =~ $lean437 ]]; then profile=${BASH_REMATCH[1]}; fi
fi
case ${DIESIS_ARENA_LATENCY:-0} in
    1)
        # Explicit latency mode also changes the worker budget.
        export DIESIS_FORK_RUN_TERMS=${DIESIS_FORK_RUN_TERMS-262144}
        set -- "$bin/$profile/diesis"
        ;;
    auto)
        if "$bin/arena-small" "$file"; then
            set -- "$bin/$profile/native/diesis"
        else
            set -- dotnet "$bin/$profile/diesis.dll"
        fi
        ;;
    *) set -- dotnet "$bin/$profile/diesis.dll" ;;
esac
# Only one checker runs, including on failure.
"$@" --arena-export "$file" --jobs 8 && exit 0
status=$?
if [[ $status == 75 ]]; then exit 2; fi
exit "$status"
