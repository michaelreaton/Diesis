#!/usr/bin/env bash
# Compare two clean Release builds of the committed tree and exchange a manifest.
set -euo pipefail
repo="$(git rev-parse --show-toplevel)"
revision="$(git rev-parse HEAD)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export DOTNET_SKIP_WORKLOAD_INTEGRITY_CHECK=1 DOTNET_CLI_TELEMETRY_OPTOUT=1
for folder in first second-checkout; do
    git clone --quiet --local --no-hardlinks --no-checkout "$repo" "$tmp/$folder"
    git -C "$tmp/$folder" checkout --quiet --detach "$revision"
    (cd "$tmp/$folder" && dotnet build src/Diesis.Cli -c Release --disable-build-servers)
done
bin=src/Diesis.Cli/bin/Release/net11.0
for dll in Diesis.Core.dll Diesis.Load.dll diesis.dll; do
    cmp "$tmp/first/$bin/$dll" "$tmp/second-checkout/$bin/$dll"
done
fixture="$tmp/first/tests/fixtures/gate/gate-a.ndjson"
manifest="$tmp/base.json"
dotnet "$tmp/first/$bin/diesis.dll" --check-export "$fixture" --write-manifest "$manifest"
sha="$(sha256sum "$manifest" | cut -d' ' -f1)"
dotnet "$tmp/second-checkout/$bin/diesis.dll" --check-export "$fixture" \
    --manifest "$manifest" --manifest-sha256 "$sha" --target t_none
