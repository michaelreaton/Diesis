#!/usr/bin/env bash
# Run after the default Release build and suite. Every profile uses the same sources.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

versions=(4.36.0 4.37.0 4.37.1)
if dotnet build src/Diesis.Core -c Release --no-restore -p:LeanVersion=unknown > "$tmp/unknown.log" 2>&1; then
    echo 'Unknown Lean version built successfully' >&2
    exit 1
fi
grep -Fq "Unsupported LeanVersion 'unknown'" "$tmp/unknown.log"

declare -A cli
cli[4.36.0]=src/Diesis.Cli/bin/Release/net11.0/diesis.dll
for v in "${versions[@]:1}"; do
    dotnet build Diesis.slnx -c Release -p:LeanVersion="$v" -warnaserror
    dotnet test tests/Diesis.Tests -c Release -p:LeanVersion="$v" --no-build
    cli[$v]="artifacts/lean-$v/bin/Diesis.Cli/release/diesis.dll"
    bash scripts/smoke-memory-ceiling.sh "${cli[$v]}" "$v"
done

# GateFixture has identical bodies on the three toolchains. Check the actual build
# identity, then try to admit those very same declarations across profile boundaries.
for v in "${versions[@]}"; do
    cat "tests/fixtures/profiles/$v.json" > "$tmp/$v.ndjson"
    tail -n +2 tests/fixtures/gate/gate-a.ndjson >> "$tmp/$v.ndjson"
    dotnet "${cli[$v]}" --check-export "$tmp/$v.ndjson" --write-manifest "$tmp/$v.json"
    grep -Fq " lean $v build sha256:" "$tmp/$v.json"
done
for v in "${versions[@]}"; do
    for other in "${versions[@]}"; do
        if [[ "$v" == "$other" ]]; then continue; fi
        sha="$(sha256sum "$tmp/$other.json" | cut -d' ' -f1)"
        status=0
        dotnet "${cli[$v]}" --check-export "$tmp/$v.ndjson" --target t_none \
            --manifest "$tmp/$other.json" --manifest-sha256 "$sha" --json "$tmp/$v-from-$other.json" || status=$?
        [[ $status == 3 ]]
        grep -Fq '"reason": "manifest-refused"' "$tmp/$v-from-$other.json"
    done
done
