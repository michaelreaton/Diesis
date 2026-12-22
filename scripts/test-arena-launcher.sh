#!/usr/bin/env bash
# Exercise the dispatch and exit-code contract without publishing the checkers.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export DIESIS_ARENA_BIN="$tmp/checkers" PATH="$tmp:$PATH"
unset DIESIS_FORK_RUN_TERMS DIESIS_ARENA_LATENCY
export IN="$tmp/test with spaces"
cat > "$tmp/dotnet" <<'DRIVER'
#!/usr/bin/env bash
set -euo pipefail
program=$0
if [[ $0 == */dotnet ]]; then program=$1; shift; fi
[[ $# == 4 && $1 == --arena-export && $2 == "$IN" && $3 == --jobs && $4 == 8 ]]
echo "${program#"$DIESIS_ARENA_BIN"/} ${DIESIS_FORK_RUN_TERMS-unset}"
exit "$CODE"
DRIVER
chmod +x "$tmp/dotnet"
for version in 4.36.0 4.37.0 4.37.1 4.38.0-rc1; do
    mkdir -p "$DIESIS_ARENA_BIN/$version/native"
    for path in diesis native/diesis; do
        ln -s "$tmp/dotnet" "$DIESIS_ARENA_BIN/$version/$path"
    done
done
"${CC:-cc}" -O2 scripts/arena-small.c -o "$DIESIS_ARENA_BIN/arena-small"
check() {
    local status=0
    export CODE=$1
    bash scripts/arena-check.sh "$IN" > "$tmp/actual" || status=$?
    [[ $status == "$2" ]]
    printf '%s\n' "$3" | diff -u - "$tmp/actual"
}
echo '{"format":{"version":"3.2.0"}}' > "$IN"
check 0 0 "4.38.0-rc1/diesis.dll unset"
export DIESIS_ARENA_LATENCY=1
check 75 2 "4.38.0-rc1/diesis 262144"
export DIESIS_FORK_RUN_TERMS=0
check 1 1 "4.38.0-rc1/diesis 0"
export DIESIS_ARENA_LATENCY=auto
truncate -s $((1024 * 1024 - 1)) "$IN"
check 1 1 "4.38.0-rc1/diesis.dll 0"
truncate -s 1M "$IN"
check 1 1 "4.38.0-rc1/native/diesis 0"
unset DIESIS_FORK_RUN_TERMS
echo '{"format": {"version": "3.1.0"}}' > "$IN"
truncate -s 1M "$IN"
check 75 2 "4.36.0/native/diesis unset"
truncate -s $((16 * 1024 * 1024 - 1)) "$IN"
check 42 42 "4.36.0/native/diesis unset"
truncate -s 16M "$IN"
check 0 0 "4.36.0/diesis.dll unset"

# con-leche uses the same format as 4.36, with different kernel rules.
for version in 4.37.0 4.37.1; do
    cat "tests/fixtures/profiles/$version.json" > "$IN"
    check 0 0 "$version/diesis.dll unset"
    truncate -s 1M "$IN"
    check 75 2 "$version/native/diesis unset"
done
unset DIESIS_ARENA_LATENCY
echo '{"meta":{"lean": {"version" : "4.37.0", "githash":"unknown"}, "format": {"version": "3.1.0"}}}' > "$IN"
check 75 2 "4.37.0/diesis.dll unset"
# Converted examples keep older exporter and Lean metadata but use the 3.2 format.
sed 's/"format":{"version":"3.1.0"/"format":{"version":"3.2.0"/' tests/fixtures/profiles/4.37.0.json > "$IN"
check 1 1 "4.38.0-rc1/diesis.dll unset"

# Native mode covers every size and picks the managed build of the same
# profile before starting anything if the CPU lacks a required instruction.
export DIESIS_ARENA_LATENCY=native DIESIS_ARENA_CPUINFO="$tmp/cpuinfo"
flags="fpu sse4_2 fma movbe avx bmi1 avx2 bmi2 abm"
printf 'processor\t: 0\nflags\t\t: %s\nflags\t\t: none\n' "$flags" > "$DIESIS_ARENA_CPUINFO"
check 0 0 "4.38.0-rc1/native/diesis unset"
truncate -s 16M "$IN"
check 1 1 "4.38.0-rc1/native/diesis unset"
check 75 2 "4.38.0-rc1/native/diesis unset"
check 134 134 "4.38.0-rc1/native/diesis unset"
for version in 4.37.0 4.37.1; do
    cat "tests/fixtures/profiles/$version.json" > "$IN"
    check 0 0 "$version/native/diesis unset"
done
echo '{"format":{"version":"3.1.0"}}' > "$IN"
check 1 1 "4.36.0/native/diesis unset"
for flag in fma movbe bmi1 avx2 bmi2 abm; do
    kept=" $flags "
    printf 'flags\t\t: %s\n' "${kept/ $flag / }" > "$DIESIS_ARENA_CPUINFO"
    check 1 1 "4.36.0/diesis.dll unset"
done
echo 'processor : 0' > "$DIESIS_ARENA_CPUINFO"
check 75 2 "4.36.0/diesis.dll unset"
# So does a machine that hides its CPU. Failing here would read as a rejection.
rm "$DIESIS_ARENA_CPUINFO"
check 0 0 "4.36.0/diesis.dll unset"
# A native checker that is not there is an error, never a managed run.
printf 'flags\t\t: %s\n' "$flags" > "$DIESIS_ARENA_CPUINFO"
rm "$DIESIS_ARENA_BIN/4.36.0/native/diesis"
status=0
bash scripts/arena-check.sh "$IN" > "$tmp/actual" 2> /dev/null || status=$?
[[ $status == 127 && ! -s $tmp/actual ]]
# If the launcher itself fails, here for want of file descriptors, the exit
# code is an error's, not the 1 of a rejection.
status=0
(ulimit -n 5; exec bash scripts/arena-check.sh "$IN") > /dev/null 2>&1 || status=$?
[[ $status == 70 ]]
