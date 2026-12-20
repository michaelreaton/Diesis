# Profile fixtures

The JSON files are the first line of the bundled `leanexport` output from each
pinned release. Both [gate exports](../gate/README.md) and the three Arena
examples below have identical bodies on all three format 3.1 releases. The tests store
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

## 4.38.0-rc1

Regenerate `438-gate-a` and `438-gate-b` with the [gate commands](../gate/README.md)
and Lean 4.38.0-rc1. Compress each NDJSON with a zero gzip timestamp.
The four small `438-` eta and universe replays are synthetic ports of the
4.37.1 records. Replace the header, remove `isReflexive`, copy `isK` from the
recursor's `k`, set large elimination true and impredicativity false, and
enable projections for single-constructor types without indices. Enable eta
for those with projections and no recursion.

For `438-all`, compile `Tail.lean` containing
`theorem fixtureTail (n : Nat) : n = n := rfl` to `Tail.olean`. The final
theorem keeps a declaration outside the built-in dependencies for the
parallel driver tests. With the same `LEAN_PATH` as above, run

```bash
"$L/bin/leanexport" Tail -- Nat Bool Nat.pred Nat.add Nat.sub Nat.mul Nat.pow \
    Nat.ble Nat.beq Nat.mod Nat.div Nat.gcd Nat.bitwise Nat.land Nat.lor Nat.xor \
    Nat.shiftLeft Nat.shiftRight Char.ofNat String.ofList optParam autoParam \
    outParam semiOutParam Quot.ind Quot.lift fixtureTail > all.ndjson
```

Move the declaration rows (`def`, `axiom`, `thm`, `opaque`, `inductive`, `quot`)
after the term tables, retaining order within both groups. This lets mutation
tests refer to existing terms. Compress as `438-all.ndjson.gz`.
