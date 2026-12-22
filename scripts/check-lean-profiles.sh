#!/usr/bin/env bash
# Checks the Lean profiles. Every profile uses the same sources.
#
#   bash scripts/check-lean-profiles.sh             after the default Release build and suite: build,
#                                                   test and smoke the other profiles, then the
#                                                   same as `manifests`
#   bash scripts/check-lean-profiles.sh manifests   build only the four command lines, then check that
#                                                   each refuses the others' manifests and that an
#                                                   unknown profile does not build
#   bash scripts/check-lean-profiles.sh list        print the profiles as JSON; CI starts one job each
set -euo pipefail
mode="${1-all}"
case "$mode" in
    all|manifests|list) ;;
    *) echo "usage: $0 [manifests|list]" >&2; exit 64 ;;
esac
versions=(4.36.0 4.37.0 4.37.1 4.38.0-rc1)
if [[ "$mode" == list ]]; then
    printf -v json '"%s",' "${versions[@]}"
    echo "[${json%,}]"
    exit 0
fi
cd "$(git rev-parse --show-toplevel)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

if [[ "$mode" == manifests ]]; then
    dotnet restore src/Diesis.Cli -warnaserror
fi
if dotnet build src/Diesis.Core -c Release --no-restore -p:LeanVersion=unknown > "$tmp/unknown.log" 2>&1; then
    echo 'Unknown Lean version built successfully' >&2
    exit 1
fi
grep -Fq "Unsupported LeanVersion 'unknown'" "$tmp/unknown.log"

# macOS ships Bash 3.2 and shasum. Git Bash and Linux provide sha256sum.
profile_cli() {
    if [[ "$1" == "${versions[0]}" ]]; then
        echo src/Diesis.Cli/bin/Release/net11.0/diesis.dll
    else
        echo "artifacts/lean-$1/bin/Diesis.Cli/release/diesis.dll"
    fi
}
digest=(sha256sum)
if ! command -v sha256sum >/dev/null; then digest=(shasum -a 256); fi

if [[ "$mode" == manifests ]]; then
    # Each profile has its own output and intermediate directories, so they can build together.
    pids=()
    for v in "${versions[@]}"; do
        dotnet build src/Diesis.Cli -c Release -p:LeanVersion="$v" -warnaserror > "$tmp/$v.log" 2>&1 &
        pids+=("$!")
    done
    failed=0
    for i in "${!versions[@]}"; do
        status=0
        wait "${pids[$i]}" || status=$?
        echo "== build of Lean ${versions[$i]} (exit $status)"
        cat "$tmp/${versions[$i]}.log"
        if (( status != 0 )); then failed=1; fi
    done
    if (( failed )); then exit 1; fi
else
    for v in "${versions[@]:1}"; do
        dotnet build Diesis.slnx -c Release -p:LeanVersion="$v" -warnaserror
        bash scripts/run-tests.sh "$v"
        bash scripts/smoke-memory-ceiling.sh "$(profile_cli "$v")" "$v"
    done
fi

# Use the same theorem across all profiles. The 3.2 export has new inductive records.
for v in "${versions[@]}"; do
    if [[ $v == 4.38.0-rc1 ]]; then
        gzip -dc tests/fixtures/profiles/438-gate-a.ndjson.gz > "$tmp/$v.ndjson"
    else
        cat "tests/fixtures/profiles/$v.json" > "$tmp/$v.ndjson"
        tail -n +2 tests/fixtures/gate/gate-a.ndjson >> "$tmp/$v.ndjson"
    fi
    dotnet "$(profile_cli "$v")" --check-export "$tmp/$v.ndjson" --write-manifest "$tmp/$v.json"
    grep -Fq " lean $v build sha256:" "$tmp/$v.json"
done
for v in "${versions[@]}"; do
    for other in "${versions[@]}"; do
        if [[ "$v" == "$other" ]]; then continue; fi
        sha="$("${digest[@]}" "$tmp/$other.json" | cut -d' ' -f1)"
        status=0
        dotnet "$(profile_cli "$v")" --check-export "$tmp/$v.ndjson" --target t_none \
            --manifest "$tmp/$other.json" --manifest-sha256 "$sha" --json "$tmp/$v-from-$other.json" || status=$?
        [[ $status == 3 ]]
        grep -Fq '"reason": "manifest-refused"' "$tmp/$v-from-$other.json"
    done
done
