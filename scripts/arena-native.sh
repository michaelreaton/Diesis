#!/usr/bin/env bash
# Publish the native executables alongside the Arena DLLs. Build both from
# the same checkout before setting DIESIS_ARENA_LATENCY=native (every input,
# compiled for x86-64-v3) or auto (small exports, portable). The argument
# names the instruction set and has to be x86-64-v3 for the native mode.
# A compiler profile of other source can cost more than it gains. It changes no answer, so the
# build says it and goes on; before a release `scripts/arena-profile.sh --check` has to pass.
set -euo pipefail
bash scripts/arena-profile.sh --check || true
isa=${1:-}
bin=${DIESIS_ARENA_BIN:-arena-bin}
mkdir -p "$bin"
"${CC:-cc}" -O2 scripts/arena-small.c -o "$bin/arena-small"
for profile in 4.36.0 4.37.0 4.37.1 4.38.0-rc1; do
    dotnet publish src/Diesis.Cli --disable-build-servers -c Release \
        -p:LeanVersion="$profile" -r linux-x64 -p:PackAsTool=false \
        -p:PublishAot=true -p:OptimizationPreference=Speed \
        ${isa:+-p:IlcInstructionSet="$isa"} \
        --artifacts-path "artifacts/arena-native-$profile" -o "$bin/$profile/native"
    bash scripts/arena-profile.sh --built "artifacts/arena-native-$profile/obj/Diesis.Cli/release_linux-x64/native"
done
