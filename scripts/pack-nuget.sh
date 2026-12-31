#!/usr/bin/env bash
# Pack from source and exercise the installed tools before handing off the packages.
#
# Diesis is the tool for all Lean versions. It holds the kernel of each one, as built here, and a program that
# picks one of them. Diesis.Lean.VERSION is the tool with one kernel. Lean 4.36.0 has none of its own, so
# this version as the second argument means the tool for all.
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
    echo "usage: $0 fresh-directory [all|LeanVersion]" >&2
    exit 64
fi
kernels=(4.36.0 4.37.0 4.37.1 4.38.0-rc1)
# Versions without a kernel of their own. That of 4.36.0 checks them.
covered=(4.33.1 4.34.0 4.34.1 4.35.0)
case "${2-all}" in
    all) builds=("${kernels[@]}"); single=(4.37.0 4.37.1 4.38.0-rc1); joint=1 ;;
    4.36.0) builds=("${kernels[@]}"); single=(); joint=1 ;;
    4.37.0|4.37.1|4.38.0-rc1) builds=("$2"); single=("$2"); joint=0 ;;
    *) echo "Unsupported Lean version: $2" >&2; exit 64 ;;
esac
repository="$(cd "$(dirname "$0")/.." && pwd)"
version_of() { sed -n 's:.*<Version>\(.*\)</Version>.*:\1:p' "$repository/src/$1/$1.csproj"; }
if [[ "$(version_of Diesis.Tool)" != "$(version_of Diesis.Cli)" ]]; then
    echo "Diesis.Tool and Diesis.Cli have different versions" >&2
    exit 1
fi
mkdir -- "$1"
feed="$(cd -- "$1" && pwd)"
cd "$repository"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

# Match the kernel used in the Arena, including the V5 value store and reader. Each profile has its
# own output and intermediate directories, so they can be built together.
pids=()
for v in "${builds[@]}"; do
    dotnet build src/Diesis.Cli -c Release -p:LeanVersion="$v" -warnaserror \
        > "$tmp/$v.log" 2>&1 &
    pids+=("$!")
done
failed=0
for i in "${!builds[@]}"; do
    status=0
    wait "${pids[$i]}" || status=$?
    echo "== build for Lean ${builds[$i]} (exit $status)"
    cat "$tmp/${builds[$i]}.log"
    if (( status != 0 )); then failed=1; fi
done
if (( failed )); then exit 1; fi

for v in "${single[@]}"; do
    dotnet pack src/Diesis.Cli -c Release --no-build -p:LeanVersion="$v" -warnaserror -o "$feed"
done
if (( joint )); then
    for v in "${kernels[@]}"; do
        output="artifacts/lean-$v/bin/Diesis.Cli/release"
        if [[ $v == 4.36.0 ]]; then output=src/Diesis.Cli/bin/Release/net11.0; fi
        mkdir -p "$tmp/kernels/$v"
        cp "$output"/diesis.{dll,pdb} "$output"/Diesis.*.{dll,pdb} "$tmp/kernels/$v/"
    done
    dotnet pack src/Diesis.Tool -c Release -p:KernelsFolder="$tmp/kernels" -warnaserror -o "$feed"
fi

# Only the freshly packed feed can satisfy these installs, even for a version
# previously installed by the user. All variants share one tool directory.
install() {
    NUGET_PACKAGES="$tmp/packages" dotnet tool install "$1" --source "$feed" --tool-path "$tmp/bin" --no-http-cache
}
example() {
    if [[ $1 == 4.38.0-rc1 ]]; then
        gzip -dc tests/fixtures/profiles/438-gate-a.ndjson.gz > "$tmp/$1.ndjson"
    else
        cat "tests/fixtures/profiles/$1.json" > "$tmp/$1.ndjson"
        tail -n +2 tests/fixtures/gate/gate-a.ndjson >> "$tmp/$1.ndjson"
    fi
}
# check COMMAND KERNEL EXPORT [OPTION...]: the command accepts the export, and the report names this kernel
check() {
    "$tmp/bin/$1" --check-export "$3" --expect-kind t_none=theorem --allow-axioms propext --json "$tmp/report.json" "${@:4}"
    grep -Fq " lean $2 build sha256:" "$tmp/report.json"
}
# twice COMMAND EXPORT: the command asks the second kernel too, so every assembly of the kernel is there
twice() {
    "$tmp/bin/$1" --check-export "$2" --second all > "$tmp/output.txt"
    grep -q '^SECOND    accepted too' "$tmp/output.txt" || { cat "$tmp/output.txt"; return 1; }
}
# expect STATUS COMMAND...: the command ends with this status
expect() {
    local status=0
    "${@:2}" > "$tmp/output.txt" 2>&1 || status=$?
    if (( status != $1 )); then
        cat "$tmp/output.txt"
        echo "${*:2} ended with $status in place of $1" >&2
        exit 1
    fi
}

for v in "${single[@]}"; do
    install "Diesis.Lean.$v"
    example "$v"
    check "diesis-$v" "$v" "$tmp/$v.ndjson"
    twice "diesis-$v" "$tmp/$v.ndjson"
done
if (( joint )); then
    install Diesis
    for v in "${kernels[@]}"; do
        example "$v"
        check diesis "$v" "$tmp/$v.ndjson"
        check diesis "$v" "$tmp/$v.ndjson" --lean "$v"
        twice diesis "$tmp/$v.ndjson"
        # An export does not choose its kernel when the caller did.
        other=4.37.1; if [[ $v == 4.37.1 ]]; then other=4.36.0; fi
        expect 2 "$tmp/bin/diesis" --check-export "$tmp/$v.ndjson" --lean "$other"
    done
    for v in "${covered[@]}"; do
        example "$v"
        check diesis 4.36.0 "$tmp/$v.ndjson"
        check diesis 4.36.0 "$tmp/$v.ndjson" --lean "$v"
        expect 2 "$tmp/bin/diesis" --check-export "$tmp/$v.ndjson" --lean 4.37.1
        # The same kernel reads both files, and still takes only the version that was asked for.
        expect 2 "$tmp/bin/diesis" --check-export "$tmp/$v.ndjson" --lean 4.36.0
        expect 2 "$tmp/bin/diesis" --check-export "$tmp/4.36.0.ndjson" --lean "$v"
        # A record of a run without --lean does not vouch for the version either.
        cp "$tmp/4.36.0.ndjson" "$tmp/again-$v.ndjson"
        expect 0 "$tmp/bin/diesis" --changed "$tmp/again-$v.ndjson"
        expect 0 "$tmp/bin/diesis" --changed "$tmp/again-$v.ndjson" --lean 4.36.0
        expect 2 "$tmp/bin/diesis" --changed "$tmp/again-$v.ndjson" --lean "$v"
    done
    # A kernel in the joint tool is the one of the tool for one version, byte for byte.
    for v in "${single[@]}"; do
        "$tmp/bin/diesis-$v" --check-export "$tmp/$v.ndjson" --target t_none --json "$tmp/one.json" > "$tmp/output.txt"
        "$tmp/bin/diesis" --check-export "$tmp/$v.ndjson" --target t_none --json "$tmp/all.json" > "$tmp/output.txt"
        cmp <(grep -o " lean $v build sha256:[0-9a-f]*" "$tmp/one.json") <(grep -o " lean $v build sha256:[0-9a-f]*" "$tmp/all.json")
    done
    said="$("$tmp/bin/diesis" --version)"
    wanted="diesis $(sed -n 's:.*<Version>\(.*\)</Version>.*:\1:p' src/Diesis.Tool/Diesis.Tool.csproj), for Lean $(printf '%s, ' "${covered[@]}")$(printf ', %s' "${kernels[@]}" | cut -c3-)"
    [[ "$said" == "$wanted" ]] || { echo "diesis --version said: $said" >&2; exit 1; }
    expect 64 "$tmp/bin/diesis" --check-export "$tmp/4.36.0.ndjson" --lean 4.12.0
    expect 64 "$tmp/bin/diesis" --check-export "$tmp/4.36.0.ndjson" --lean
    (cd "$tmp" && expect 64 "$tmp/bin/diesis")
fi
ls -l "$feed"
