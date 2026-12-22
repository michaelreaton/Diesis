#!/usr/bin/env bash
# The Arena still includes libraries exported in format 3.1. Each checker
# validates its own header before admitting anything. No fallback on failure.
set -euo pipefail
# The Arena reads exit code 1 as a rejection. Only the checker may say that.
trap 'exit 70' ERR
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
    native)
        # The native build is compiled for x86-64-v3. Look before starting it:
        # a CPU without these instructions, or one that cannot be read, gets
        # the managed build of the same source. A missing or failing native
        # checker is an error, never a reason to try the other one.
        cpu=
        cpuinfo=${DIESIS_ARENA_CPUINFO:-/proc/cpuinfo}
        if [[ -r $cpuinfo ]]; then
            while IFS= read -r line; do
                if [[ $line == flags* ]]; then cpu="$line "; break; fi
            done < "$cpuinfo"
        fi
        set -- "$bin/$profile/native/diesis"
        for flag in avx2 bmi1 bmi2 fma movbe abm; do
            if [[ $cpu != *" $flag "* ]]; then
                set -- dotnet "$bin/$profile/diesis.dll"
                break
            fi
        done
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
# The managed build compiles a method again, optimized, once it has been called
# often enough. A small file ends before that repays, so ask for more calls first
# (hexadecimal, 28,672 against the 4,096 of the build). A long computation in a
# small file reaches them within moments. Changes how code is compiled, not
# what is checked.
if [[ $1 == dotnet && -z ${DOTNET_TC_CallCountThreshold-} ]]; then
    size=$(stat -L -c %s -- "$file" 2>/dev/null) || size=
    if [[ $size =~ ^[0-9]+$ ]] && ((size < 16 * 1024 * 1024)); then
        export DOTNET_TC_CallCountThreshold=7000
    fi
fi
# Only one checker runs, including on failure.
"$@" --arena-export "$file" --jobs 8 && exit 0
status=$?
if [[ $status == 75 ]]; then exit 2; fi
exit "$status"
