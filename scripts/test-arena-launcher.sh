#!/usr/bin/env bash
# Exercise the dispatch and exit-code contract without publishing either checker.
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
for version in 4.36.0 4.38.0-rc1; do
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
