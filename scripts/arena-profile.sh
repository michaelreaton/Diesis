#!/usr/bin/env bash
# Rewrite src/Diesis.Cli/Native/diesis.mibc, the counts the native compiler reads
# (Diesis.Cli.csproj). Each EXPORT is checked once by the managed build, unoptimised and
# with a counter on every branch; that takes about 25 times as long as the native build.
# Run it when hot code has changed: counts that no longer fit a method mislead the compiler.
# The present file is from the first 100,000 declarations of Mathlib, Init and init-prelude.
# That takes four minutes on a busy machine, six processors and 1.5 GB of memory.
#
# diesis.mibc.source names the source the counts were taken from, by its hash. --check fails
# if that is not the source that is here; arena-native.sh says so and goes on. --built FOLDER
# fails if the native code in that folder was not compiled with the present diesis.mibc.
set -euo pipefail
if (( $# == 0 )); then echo "usage: $0 EXPORT... | --check | --built FOLDER" >&2; exit 64; fi
source_hash() {
    find src/Diesis.{Core,Load,Cli,Ref,Second} \( -name bin -o -name obj \) -prune -o -name '*.cs' -print0 |
        LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d ' ' -f 1
}
recorded=src/Diesis.Cli/Native/diesis.mibc.source
hash=$(source_hash)
if [[ $1 == --check ]]; then
    if [[ -r $recorded && $(< "$recorded") == "$hash" ]]; then exit 0; fi
    echo "src/Diesis.Cli/Native/diesis.mibc was recorded from other source. Run scripts/arena-profile.sh EXPORT..." >&2
    exit 1
fi
if [[ $1 == --built ]]; then
    profile=$(sha256sum < src/Diesis.Cli/Native/diesis.mibc | cut -d ' ' -f 1)
    asked=$2/diesis.ilc.rsp made=$2/diesis.o
    if [[ ! $asked -nt $made ]] && grep -q -i -x "#profile:$profile" "$asked"; then exit 0; fi
    echo "The native code in $2 was not compiled with the present src/Diesis.Cli/Native/diesis.mibc." >&2
    exit 1
fi
version=4.38.0-rc1
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
dotnet publish src/Diesis.Cli --disable-build-servers -c Release \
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
echo "$hash" > "$recorded"
