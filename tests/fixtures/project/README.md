# Fixture for `diesis` in a project folder

A small Lake project as each supported version of Lean compiled it, one zip for each version. The
modules begin with `prelude` and bring the few definitions they need, so that they stay small and no
Lean is needed to test with them.

| Library | What is in it |
|---|---|
| `Small` | Theorems that hold: a nested inductive type, big numbers, a private theorem, words in comments that only look like a theorem. |
| `Parts` | The same with Lean's module system, where each module is stored in three files. |
| `Cases` | One module for each thing that must be refused or named: an unfinished proof, an axiom, an axiom with the name of one of Lean's own, code that runs in place of a definition, one name with two meanings, no theorem at all, hypotheses that contradict each other. |

`Small.ndjson` and its like are what Lean's `leanexport` wrote for the names in `Small.names`, in this
order. The reader of compiled modules has to write the same bytes.

To make one again: unpack a zip, delete `.lake`, run `lake build` with the Lean version, then
`LEAN_PATH=.lake/build/lib/lean xargs -d '\n' leanexport Small -- < Small.names > Small.ndjson`. In
the `.trace` files the folders of the machine were replaced by `/home/lean`. Of the build only
the `.olean`, `.ir` and `.trace` files are kept.

Lean 4.33.1, 4.34.0 and 4.34.1 have no `leanexport`. Their exports come from [lean4export](https://github.com/leanprover/lean4export), `v4.33.0` for the first
and `v4.34.0` for the others, built with the version itself. Their zips have one module more, `Cases.Native`: a theorem that these versions accept because they run
compiled code, and that Diesis has to decline.
