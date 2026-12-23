# Comparison test fixtures

`before.lean` and `after.lean` are two versions of one small sorting library, for the tests and
the documentation of `diesis --compare`. The second does what a careless or dishonest prover
might hand back: one theorem reads the same over a weakened definition, one proof is an
unfinished one, one theorem has another name. It also does two things that are fine: a definition
written another way, and a proof where there was none.

The `.ndjson.gz` files are Lean 4.36.0 exports of the theorems in each file and what they rest
on, made in an empty directory with the toolchain's `lean4export` 3.1.0:

```bash
L=~/.elan/toolchains/leanprover--lean4---v4.36.0
for f in before after; do
    "$L/bin/lean" -o $f.olean $f.lean
    names=$(grep -oE '^theorem [a-z_]+' $f.lean | cut -d' ' -f2)
    LEAN_PATH="$L/lib/lean:$PWD" "$L/bin/leanexport" $f -- $names > $f.ndjson
    gzip -n -9 -c $f.ndjson > $f.ndjson.gz
done
```

The unfinished proofs are written `sorryAx _ false` and not `sorry`, which would put the place in
the source file, and with it strings and bytes, into the export. The tests put the header of the
build under test on these files. For Lean 4.38.0-rc1 they also state the rules of each inductive
type that format 3.2 asks for (`CompareFixtures.cs`).
