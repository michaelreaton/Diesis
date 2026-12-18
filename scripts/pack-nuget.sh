#!/usr/bin/env bash
# Pack from source and exercise the installed tools before handing off the packages.
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
    echo "usage: $0 fresh-directory [all|LeanVersion]" >&2
    exit 64
fi
case "${2-all}" in
    all) versions=(4.36.0 4.37.0 4.37.1) ;;
    4.36.0|4.37.0|4.37.1) versions=("$2") ;;
    *) echo "Unsupported Lean version: $2" >&2; exit 64 ;;
esac
mkdir -- "$1"
feed="$(cd -- "$1" && pwd)"
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

for v in "${versions[@]}"; do
    id="Diesis.Lean.$v"
    command="diesis-$v"
    if [[ "$v" == 4.36.0 ]]; then
        id=Diesis
        command=diesis
    fi
    dotnet pack src/Diesis.Cli -c Release -p:LeanVersion="$v" -warnaserror -o "$feed"
    # Only the freshly packed feed can satisfy this install, even for a version
    # previously installed by the user. All variants share one tool directory.
    NUGET_PACKAGES="$tmp/packages" dotnet tool install "$id" --source "$feed" \
        --tool-path "$tmp/bin" --no-http-cache
    cat "tests/fixtures/profiles/$v.json" > "$tmp/$v.ndjson"
    tail -n +2 tests/fixtures/gate/gate-a.ndjson >> "$tmp/$v.ndjson"
    "$tmp/bin/$command" --check-export "$tmp/$v.ndjson" --expect-kind t_none=theorem \
        --allow-axioms propext --json "$tmp/$v.json"
    grep -Fq " lean $v build sha256:" "$tmp/$v.json"
done
