# Diesis

Diesis independently checks Lean proof exports. Install the .NET 11 SDK and choose
the tool for the Lean version that produced your file. Each tool has a distinct
command so you can install them side by side.

| Lean | Install | Check a file |
|---|---|---|
| 4.36.0 | `dotnet tool install --global Diesis` | `diesis --check-export proof.ndjson` |
| 4.37.0 | `dotnet tool install --global Diesis.Lean.4.37.0` | `diesis-4.37.0 --check-export proof.ndjson` |
| 4.37.1 | `dotnet tool install --global Diesis.Lean.4.37.1` | `diesis-4.37.1 --check-export proof.ndjson` |

Use the matching Lean installation's `leanexport` to generate an NDJSON file.
For example, in a Lean project using Lean 4.37.1, run

```sh
lake env leanexport Init > init.ndjson
diesis-4.37.1 --check-export init.ndjson --jobs 8
```

A plain check exits 0 for acceptance, 1 for a rejection or malformed export, and
2 when the checker declines to decide. To verify a specific claim, name the theorem
with `--target` and supply the expected statement and axiom policy. Only exit 0
indicates success. Use externally enforced resource limits for untrusted inputs.

For reproducible checks, record the exact tool version and the kernel identity
from the JSON report. A different build requires a new manifest.

See the [checker documentation](https://github.com/michaelreaton/Diesis#readme)
for supported formats, gate options, exit codes and known differences from Lean.
