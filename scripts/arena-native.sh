#!/usr/bin/env bash
# Publish the native executables alongside the Arena DLLs. Build both from
# the same checkout before setting DIESIS_ARENA_LATENCY=native (every input,
# compiled for x86-64-v3) or auto (small exports, portable). The argument
# names the instruction set and has to be x86-64-v3 for the native mode.
set -euo pipefail
isa=${1:-}
bin=${DIESIS_ARENA_BIN:-arena-bin}
mkdir -p "$bin"
"${CC:-cc}" -O2 scripts/arena-small.c -o "$bin/arena-small"
for profile in 4.36.0 4.37.0 4.37.1 4.38.0-rc1; do
    dotnet publish src/Diesis.Cli --disable-build-servers -c Release -p:DiesisV5=true \
        -p:LeanVersion="$profile" -r linux-x64 -p:PackAsTool=false \
        -p:PublishAot=true -p:OptimizationPreference=Speed \
        ${isa:+-p:IlcInstructionSet="$isa"} \
        --artifacts-path "artifacts/arena-native-$profile" -o "$bin/$profile/native"
done
