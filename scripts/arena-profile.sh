#!/usr/bin/env bash
# Rewrite src/Diesis.Cli/Native/diesis.mibc, the counts the native compiler reads
# (Diesis.Cli.csproj). Each EXPORT is checked once by the managed build, unoptimised and
# with a counter on every branch; that takes about 25 times as long as the native build.
# Run it when hot code has changed: counts that no longer fit a method mislead the compiler.
set -euo pipefail
if (( $# == 0 )); then echo "usage: $0 EXPORT..." >&2; exit 64; fi
version=4.38.0-rc1
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
dotnet publish src/Diesis.Cli --disable-build-servers -c Release -p:DiesisV5=true \
    -p:LeanVersion="$version" -r linux-x64 -p:PackAsTool=false \
    -p:PublishAot=true -p:OptimizationPreference=Speed -p:DiesisNativeProfile=false \
    --artifacts-path "$tmp/build" -o "$tmp/native"
dotnet build scripts/NativeProfile -c Release --disable-build-servers --artifacts-path "$tmp/tool"
runs=() jobs=()
for export in "$@"; do
    run="$tmp/run${#runs[@]}"
    runs+=("$run")
    # The exports side by side, one worker each: several would lose counts. Nothing is compiled twice, so no count is cut off.
    env DOTNET_TieredPGO=1 DOTNET_TieredPGO_InstrumentOnlyHotCode=0 DOTNET_TC_CallCounting=0 \
        DOTNET_TC_OnStackReplacement_InitialCounter=7FFFFFFF DOTNET_ReadyToRun=0 \
        DOTNET_JitCollect64BitCounts=1 DOTNET_JitScalableProfiling=0 DOTNET_WritePGOData=1 \
        DOTNET_PGODataPath="$run.txt" DOTNET_JitDisasmSummary=1 DOTNET_JitStdOutFile="$run.jit" \
        dotnet "$tmp/build/bin/Diesis.Cli/release_linux-x64/diesis.dll" --arena-export "$export" --jobs 1 &
    jobs+=("$!")
done
for job in "${jobs[@]}"; do wait "$job"; done
mkdir -p src/Diesis.Cli/Native
dotnet "$tmp/tool/bin/NativeProfile/release/NativeProfile.dll" src/Diesis.Cli/Native/diesis.mibc \
    "$tmp/build/obj/Diesis.Cli/release_linux-x64/native/diesis.ilc.rsp" "${runs[@]}"
