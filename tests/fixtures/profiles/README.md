# Profile fixtures

The JSON files are the first line of the bundled `leanexport` output from each
pinned release. Both [gate exports](../gate/README.md) and the three Arena
examples below have identical bodies on all three releases. The tests store
each body once, then prepend the respective header. The older compressed
built-in samples are synthetic replays on 4.37. Full `Init` checks use each
toolchain's actual export.

To regenerate the small replays, use the 4.37.1 binaries and the sources from
[Lean Kernel Arena at 83450d67](https://github.com/leanprover/lean-kernel-arena/tree/83450d67a0c9dfe19ee0a91dd9913bded3784af1/tests).
Set `L` to the toolchain root, `ARENA` to that checkout and `FIXTURES` to this
directory. Work in an empty temporary directory.

```bash
export LEAN_PATH="$PWD:$L/lib/lean"
replay() {
    cp "$1" "$2.lean"
    "$L/bin/lean" -o "$2.olean" "$2.lean"
    "$L/bin/leanexport" "$2" -- "$3" > "$4.ndjson"
    gzip -n -c "$4.ndjson" > "$4.ndjson.gz"
}
replay "$FIXTURES/Partial.lean" Partial partialEta partial
replay "$ARENA/tests/corner-cases/eta-ctor.lean" Test etaCtor etaCtor
replay "$ARENA/tests/bugs/eta-ctor-alias.lean" Test etaCtorAlias etaCtorAlias
replay "$ARENA/tests/bugs/const-level-arity.lean" ExtraLevel tooManyLevels extra
```

Run each toolchain's `leanchecker --from-export FILE.ndjson`. Lean 4.36.0
rejects all four. Both 4.37 patches accept only `partialEta` and `etaCtor`.
The [local source](Partial.lean) fails to elaborate on 4.36, so the 4.36
regression deliberately tests the declaration from 4.37 under the old rules.
The Arena sources intentionally bypass admission to produce inputs for replay.
