#!/usr/bin/env bash
# Exercise the dispatch and exit-code contract without publishing the checkers.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export DIESIS_ARENA_BIN="$tmp/checkers" PATH="$tmp:$PATH" DIESIS_ARENA_CPUINFO="$tmp/cpuinfo"
export IN="$tmp/test with spaces"
# Stands for every checker: says which one it is and what the script added to the environment.
cat > "$tmp/dotnet" <<'DRIVER'
#!/usr/bin/env bash
set -euo pipefail
program=$0
if [[ $0 == */dotnet ]]; then program=$1; shift; fi
[[ $# == 6 && $1 == --arena-export && $2 == "$IN" && $3 == --jobs && $4 == 8 && $5 == --second && $6 == off ]]
echo "${program#"$DIESIS_ARENA_BIN"/}$(env | sed -n 's/=.*//p' | grep -E '^(DIESIS|DOTNET|COMPlus)_' | sort | diff "$KNOWN" - || true)"
exit "$CODE"
DRIVER
chmod +x "$tmp/dotnet"
export KNOWN="$tmp/known" CODE=0
env | sed -n 's/=.*//p' | grep -E '^(DIESIS|DOTNET|COMPlus)_' | sort > "$KNOWN"
for version in 4.36.0 4.37.0 4.37.1 4.38.0-rc1; do
    mkdir -p "$DIESIS_ARENA_BIN/$version/native"
    for path in diesis native/diesis; do
        ln -s "$tmp/dotnet" "$DIESIS_ARENA_BIN/$version/$path"
    done
done
check() {
    local status=0
    export CODE=$1
    bash scripts/arena-check.sh "$IN" > "$tmp/actual" || status=$?
    [[ $status == "$2" ]]
    printf '%s\n' "$3" | diff -u - "$tmp/actual"
}
flags="fpu sse4_2 fma movbe avx bmi1 avx2 bmi2 abm"
fast() { printf 'processor\t: 0\nflags\t\t: %s\nflags\t\t: none\n' "$flags" > "$DIESIS_ARENA_CPUINFO"; }
slow() { echo 'processor : 0' > "$DIESIS_ARENA_CPUINFO"; }

# However long a file is, it goes the same way, with nothing added to the environment.
header='{"format":{"version":"3.2.0"}}'
for size in 31 1048575 1048576 16777215 16777216 3000000000; do
    for length in "$size" "+$size"; do
        echo "$header" > "$IN"
        truncate -s "$length" "$IN"
        fast
        check 0 0 "4.38.0-rc1/native/diesis"
        check 1 1 "4.38.0-rc1/native/diesis"
        slow
        check 1 1 "4.38.0-rc1/diesis.dll"
    done
done
# The same with what earlier versions of the script took for an order to go another way.
echo "$header" > "$IN"
fast
for old in 0 1 auto native; do
    # All of it is read: one that stops at the first line can end the script early.
    said=$(CODE=0 DIESIS_ARENA_LATENCY=$old bash scripts/arena-check.sh "$IN")
    [[ $said == 4.38.0-rc1/native/diesis* ]]
done

# Only the checker says what becomes of a file.
check 75 2 "4.38.0-rc1/native/diesis"
check 42 42 "4.38.0-rc1/native/diesis"
check 134 134 "4.38.0-rc1/native/diesis"

# The header says which rules. con-leche uses the same format as 4.36, with different kernel rules.
for version in 4.37.0 4.37.1; do
    cat "tests/fixtures/profiles/$version.json" > "$IN"
    fast
    check 0 0 "$version/native/diesis"
    slow
    check 75 2 "$version/diesis.dll"
done
fast
echo '{"meta":{"lean": {"version" : "4.37.0", "githash":"unknown"}, "format": {"version": "3.1.0"}}}' > "$IN"
check 75 2 "4.37.0/native/diesis"
# Converted examples keep older exporter and Lean metadata but use the 3.2 format.
sed 's/"format":{"version":"3.1.0"/"format":{"version":"3.2.0"/' tests/fixtures/profiles/4.37.0.json > "$IN"
check 1 1 "4.38.0-rc1/native/diesis"
# The header is JSON: what stands before the versions, and how far away they are, does not matter.
header() { printf '%s\n{"in":1}\n' "$1" > "$IN"; check 0 0 "$2/native/diesis"; }
header '{"meta":{"format":{"note":"old","version":"3.1.0"},"lean":{"githash":"x","of":{"version":"4.36.0"},"version":"4.37.1"}}}' 4.37.1
header '{"meta":{"lean":{"from":["{","4.37.0",{"version":"4.37.0"}],"version":"4.36.0"},"format":{"version":"3.1.0"}}}' 4.36.0
header "{\"meta\":{\"exporter\":{\"name\":\"$(printf '%5000s' '')\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.37.0\"}}}" 4.37.0
# A text that looks like a header is a text, and a version somewhere else is not the one of the format.
header '{"meta":{"note":"\"format\":{\"version\":\"3.1.0\"}","format":{"version":"3.2.0"},"lean":{"version":"4.38.0-rc1"}}}' 4.38.0-rc1
header '{"meta":{"note\":{":"\\","format":{"version":"3.1.0"}}}' 4.36.0
header '{"meta":{"note":"\\\"","files":"* /*","format":{"version":"3.1.0"}}}' 4.36.0
header '{"meta":{"exporter":{"format":{"version":"3.1.0"}},"format":{"version":"3.2.0"},"lean":{"version":"4.37.0"}}}' 4.38.0-rc1
header '{"meta":{"a/b":{"format":{"version":"3.1.0"}},"format":{"version":"3.2.0"}}}' 4.38.0-rc1
header '{"meta":{"format":"3.1.0","version":"3.1.0"}}' 4.38.0-rc1
# A text can be written with escapes, and is the same text.
header '{"met\u0061":{"\u0066ormat":{"v\u0065rsion":"\u0033.1\u002E0"},"lean":{"version":"4.37.\u0031"}}}' 4.37.1
header '{"\u006D\u0065\u0074\u0061":{"\u0066\u006f\u0072\u006d\u0061\u0074":{"\u0076\u0065\u0072\u0073\u0069\u006f\u006e":"\u0033\u002e\u0031\u002e\u0030"}}}' 4.36.0
# These are other texts.
for other in 'met/a' 'met\/a' 'met\\u0061' 'meta\u0000' 'meta\n' 'meta\\' 'met\u00e1' 'met\u0161' 'met\u0041' 'met\a' 'meta\"'; do
    header "{\"$other\":{\"format\":{\"version\":\"3.1.0\"}}}" 4.38.0-rc1
done
for other in '4.37.1\u0000' '4.37.\u00301' '4.37.1\\' '4.37\/1' '4.37.\\u0031'; do
    header "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"$other\"}}}" 4.36.0
done
# What is no JSON gets the newest rules and the answer of the checker.
for odd in '' '{' '}' ']]' '"format' '\' '{"meta":*}'; do header "$odd" 4.38.0-rc1; done
# A line that was cut off behind the version still says it. The checker refuses it then.
header '{"meta":{"format":{"version":"3.1.0' 4.36.0
echo '{"format": {"version": "3.1.0"}}' > "$IN"
check 1 1 "4.36.0/native/diesis"

# The managed build of the same rules runs if the processor lacks a required instruction.
for flag in fma movbe bmi1 avx2 bmi2 abm; do
    kept=" $flags "
    printf 'flags\t\t: %s\n' "${kept/ $flag / }" > "$DIESIS_ARENA_CPUINFO"
    check 1 1 "4.36.0/diesis.dll"
done
slow
check 75 2 "4.36.0/diesis.dll"
# So it does on a machine that hides its processor. Failing here would read as a rejection.
rm "$DIESIS_ARENA_CPUINFO"
check 0 0 "4.36.0/diesis.dll"
# A native checker that is not there is an error, never a managed run.
fast
rm "$DIESIS_ARENA_BIN/4.36.0/native/diesis"
status=0
bash scripts/arena-check.sh "$IN" > "$tmp/actual" 2> /dev/null || status=$?
[[ $status == 127 && ! -s $tmp/actual ]]
# The native build says when its profile was recorded from other source.
(
    here=$PWD
    mkdir -p "$tmp/tree/src/Diesis.Cli/Native" "$tmp/tree/src"/Diesis.{Core,Load,Ref,Second}
    cd "$tmp/tree"
    ln -s "$here/scripts" scripts
    echo one > src/Diesis.Core/A.cs
    known() { bash scripts/arena-profile.sh --check 2> /dev/null; }
    other() { if known; then return 1; fi; }
    other
    # There is nothing to build here, so the build itself fails.
    if DIESIS_ARENA_BIN=built bash scripts/arena-native.sh x86-64-v3 > said 2>&1; then exit 1; fi
    grep -q 'was recorded from other source' said
    sed -n '/^source_hash()/,/^}/p' scripts/arena-profile.sh > hash
    . ./hash
    source_hash > src/Diesis.Cli/Native/diesis.mibc.source
    known
    mkdir src/Diesis.Core/obj && echo new > src/Diesis.Core/obj/B.cs && known
    echo two > src/Diesis.Core/A.cs && other
    echo one > src/Diesis.Core/A.cs && known
    echo new > src/Diesis.Load/B.cs && other
    # So does native code of another profile, and code older than what was asked for.
    built() { bash scripts/arena-profile.sh --built native 2> /dev/null; }
    other() { if built; then return 1; fi; }
    echo counts > src/Diesis.Cli/Native/diesis.mibc
    mkdir native
    other
    printf '%s\n' -O "#profile:$(sha256sum < src/Diesis.Cli/Native/diesis.mibc | cut -d ' ' -f 1 | tr a-f A-F)" > native/diesis.ilc.rsp
    other
    touch native/diesis.o && built
    touch -d '1 hour ago' native/diesis.o && other
    touch native/diesis.o && built
    touch -r src/Diesis.Cli/Native/diesis.mibc when
    echo more > src/Diesis.Cli/Native/diesis.mibc && touch -r when src/Diesis.Cli/Native/diesis.mibc && other
)
# If the launcher itself fails, here for want of file descriptors, the exit
# code is an error's, not the 1 of a rejection.
status=0
(ulimit -n 5; exec bash scripts/arena-check.sh "$IN") > /dev/null 2>&1 || status=$?
[[ $status == 70 ]]
# Nor is it 1 if nobody says which file, or if a variable is missing.
status=0
env -u IN bash scripts/arena-check.sh > /dev/null 2>&1 || status=$?
[[ $status == 70 ]]
