#!/usr/bin/env bash
# Compare two clean Release builds of the committed tree and exchange a manifest.
set -euo pipefail
if (( $# > 2 )); then echo "usage: $0 [LeanVersion [fresh-directory]]" >&2; exit 64; fi
repo="$(git rev-parse --show-toplevel)"
version="${1-4.36.0}"
case "$version" in
    4.36.0|4.37.0|4.37.1) ;;
    *) echo "Unsupported Lean version: $version" >&2; exit 64 ;;
esac
revision="$(git rev-parse HEAD)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export DOTNET_SKIP_WORKLOAD_INTEGRITY_CHECK=1 DOTNET_CLI_TELEMETRY_OPTOUT=1
for folder in first second-checkout; do
    git clone --quiet --local --no-hardlinks --no-checkout "$repo" "$tmp/$folder"
    git -C "$tmp/$folder" checkout --quiet --detach "$revision"
    (cd "$tmp/$folder" && dotnet publish src/Diesis.Cli -c Release --disable-build-servers \
        -warnaserror -p:LeanVersion="$version" -p:UseAppHost=false -o "$tmp/$folder/release")
    tar -C "$tmp/$folder/release" --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner \
        --mode='u=rwX,go=rX' -cf - . | gzip -n > "$tmp/$folder.tar.gz"
done
cmp "$tmp/first.tar.gz" "$tmp/second-checkout.tar.gz"
bin=release
fixture="$tmp/gate.ndjson"
cat "$tmp/first/tests/fixtures/profiles/$version.json" > "$fixture"
tail -n +2 "$tmp/first/tests/fixtures/gate/gate-a.ndjson" >> "$fixture"
manifest="$tmp/base.json"
dotnet "$tmp/first/$bin/diesis.dll" --check-export "$fixture" --write-manifest "$manifest"
sha="$(sha256sum "$manifest" | cut -d' ' -f1)"
dotnet "$tmp/second-checkout/$bin/diesis.dll" --check-export "$fixture" \
    --manifest "$manifest" --manifest-sha256 "$sha" --target t_none
grep -Fq " lean $version build sha256:" "$manifest"

# Optionally retain the verified bytes in a fresh local directory. No remote writes.
if [[ $# == 2 ]]; then
    destination="$2"
    archive="diesis-lean-$version-$revision.tar.gz"
    mkdir -- "$destination"
    cp "$tmp/first.tar.gz" "$destination/$archive"
    (cd "$destination" && sha256sum "$archive" | tee SHA256SUMS)
fi
