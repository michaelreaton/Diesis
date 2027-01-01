# Exports for which Lean may run compiled code

Up to 4.34.1 Lean's kernel takes `Lean.reduceBool c` and `Lean.reduceNat c` for what the compiled code of `c` returns. [Native.lean](Native.lean)
has a theorem for each of the two and for each of the axioms `Lean.ofReduceBool` and `Lean.ofReduceNat`. Lean 4.33.1, 4.34.0 and 4.34.1 accept the file
when they compile it. Their `leanchecker` does not: it has no code of `isSo` and stops with "(interpreter) unknown declaration".

The other files are exports of one theorem each, and `own` of the two axioms, as Lean's library declares them. They come from Lean 4.33.1. The other two versions
write the same after the first line, which the tests replace.

To make them again, take [lean4export](https://github.com/leanprover/lean4export) at `v4.33.0`, build it with Lean 4.33.1 (these versions of Lean do not
bring it along), and in an empty folder with `Native.lean`:

```bash
lean -o Native.olean Native.lean
export LEAN_PATH=$PWD:$(lean --print-libdir)
for t in bool_by_code nat_by_code bool_by_axiom nat_by_axiom; do lean4export Native -- $t | gzip -9 -n > $t.ndjson.gz; done
lean4export Native -- Lean.ofReduceBool Lean.ofReduceNat | gzip -9 -n > own.ndjson.gz
```
