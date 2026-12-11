# The gate on a .NET method's certificate

`run.sh WORK` fetches LeanCIL at a pinned commit, extracts `Arithmetic::Add(ulong,ulong)` from its
example assembly, checks LeanCIL's proof about it with Lean 4.35, exports the certificate with
`leanexport`, and runs Diesis's gate on it and on seven tampered copies. It ends with status 0
only if every step had the outcome written beside it. What this shows, what it does not, and the
numbers from one run are in [docs/dotnet-gate.md](../../docs/dotnet-gate.md).

| File | What it is |
|---|---|
| `run.sh` | The demonstration. Needs git, the .NET 11 SDK, Lean 4.35.0 through elan and python3 |
| `tamper.py` | Writes an altered copy of an export: a theorem turned into an axiom, a proof swapped, a numeral changed |
| `variants/*.lean` | Three replacements for LeanCIL's `Examples/Proofs/Add.lean` that Lean accepts and the gate must refuse |

Nothing large is committed: the exports (63 MB and 1.1 GB) are regenerated in `WORK`. The
variants are derived from LeanCIL's `Add.lean`, which is licensed Apache-2.0 OR MIT.
