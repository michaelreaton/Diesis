#!/usr/bin/env bash
# What the Arena runs for each test. Every file goes the same way: one program, one kernel, one command.
# The script never looks at how long a file is. Two things choose between builds of the same source:
# the first line of the file says by which Lean version's rules it has to be checked, and the processor
# says whether the native code can run on it.
set -euo pipefail
# The Arena reads exit code 1 as a rejection. Only the checker may say that.
trap 'exit 70' ERR
bin=${DIESIS_ARENA_BIN:-arena-bin}
file=${1:-${IN:?pass an export path or set IN}}
# Read only a bounded prefix. A header written in another way gets the newest rules, and the checker,
# which reads the whole header itself, declines a file that is not for the rules it was built with.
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
# The native build is compiled for x86-64-v3. Look before starting it: a processor without these
# instructions, or one that cannot be read, gets the managed build of the same source. A missing
# or failing native checker is an error, never a reason to try the other one.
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
# One kernel decides every file: the second one would only have the time for small ones.
# Only one checker runs, including on failure.
"$@" --arena-export "$file" --jobs 8 --second off && exit 0
status=$?
if [[ $status == 75 ]]; then exit 2; fi
exit "$status"
