# Fixture for `--why`

`compiler.lean` is a small unfinished project, for the tests and the documentation of
`diesis --why`: a compiler for sums and products with five unfinished declarations. Which of them is worth
the most is not what one would guess. `size_pos` comes first in the file among the theorems and five
theorems name it. `run_append` is named by one, and more of the project hangs on it.

What finishing each one alone does was found with Lean itself: the proof was written, the project
compiled and exported again, and the theorems that rest on `sorryAx` counted by the gate
(`--check-export --all-theorems`). Before, 15 theorems rest on it.

| Finished | Still resting on `sorryAx` | Freed |
|---|---|---|
| `run_append` | 9 | 6 |
| `size_pos` | 11 | 4 |
| `simplify` (as the identity) | 14 | 1 |
| `size_two` | 15 | 0 |

`simplify_eval` cannot be finished alone, because nothing is known of `simplify`.

`compiler.ndjson.gz` is the Lean 4.36.0 export of the theorems in the file and what they rest on, made in
an empty directory with the toolchain's `lean4export` 3.1.0:

```bash
L=~/.elan/toolchains/leanprover--lean4---v4.36.0
"$L/bin/lean" -o compiler.olean compiler.lean
names=$(grep -oE '^theorem [a-z_]+' compiler.lean | cut -d' ' -f2)
LEAN_PATH="$L/lib/lean:$PWD" "$L/bin/leanexport" compiler -- $names > compiler.ndjson
gzip -n -9 -c compiler.ndjson > compiler.ndjson.gz
```

The unfinished proofs are written `sorryAx _ false` and not `sorry` for the reason given in
[the comparison fixtures](../compare/README.md), and the tests prepare the file for the Lean version of
the build in the same way (`CompareFixtures.cs`).
