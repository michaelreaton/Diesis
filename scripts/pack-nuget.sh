#!/usr/bin/env bash
# Pack from source and exercise the installed tools before handing off the packages.
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
    echo "usage: $0 fresh-directory [all|LeanVersion]" >&2
    exit 64
fi
case "${2-all}" in
    all) versions=(4.36.0 4.37.0 4.37.1 4.38.0-rc1) ;;
    4.36.0|4.37.0|4.37.1|4.38.0-rc1) versions=("$2") ;;
    *) echo "Unsupported Lean version: $2" >&2; exit 64 ;;
esac
mkdir -- "$1"
feed="$(cd -- "$1" && pwd)"
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

# Match the kernel used in the Arena, including the V5 value store and reader. Each profile has its
# own output and intermediate directories, so they can be packed together.
pids=()
for v in "${versions[@]}"; do
    dotnet pack src/Diesis.Cli -c Release -p:LeanVersion="$v" -p:DiesisV5=true -warnaserror -o "$feed" \
        > "$tmp/$v.log" 2>&1 &
    pids+=("$!")
done
failed=0
for i in "${!versions[@]}"; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== pack of Lean ${versions[$i]} (exit $status)"
    cat "$tmp/${versions[$i]}.log"
    if (( status != 0 )); then failed=1; fi
done
if (( failed )); then exit 1; fi

for v in "${versions[@]}"; do
    id="Diesis.Lean.$v"
    command="diesis-$v"
    if [[ "$v" == 4.36.0 ]]; then
        id=Diesis
        command=diesis
    fi
    # Only the freshly packed feed can satisfy this install, even for a version
    # previously installed by the user. All variants share one tool directory.
    NUGET_PACKAGES="$tmp/packages" dotnet tool install "$id" --source "$feed" \
        --tool-path "$tmp/bin" --no-http-cache
    if [[ $v == 4.38.0-rc1 ]]; then
        gzip -dc tests/fixtures/profiles/438-gate-a.ndjson.gz > "$tmp/$v.ndjson"
    else
        cat "tests/fixtures/profiles/$v.json" > "$tmp/$v.ndjson"
        tail -n +2 tests/fixtures/gate/gate-a.ndjson >> "$tmp/$v.ndjson"
    fi
    "$tmp/bin/$command" --check-export "$tmp/$v.ndjson" --expect-kind t_none=theorem \
        --allow-axioms propext --json "$tmp/$v.json"
    grep -Fq " lean $v build sha256:" "$tmp/$v.json"
done
