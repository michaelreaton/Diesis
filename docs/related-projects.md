# Relation to other checkers and projects

- **Lean's kernel** is the reference. Diesis follows its rules, and where the two differ the
  difference is listed in [docs/design.md](design.md) as a difference, not as a correction.
- **`lean4checker`** re-runs Lean's own kernel on compiled files. It guards against tampering
  with those files and is not a second implementation.
- **`nanoda`, `lean4lean`, `con-ron`, `con-leche`** are independent checkers that ship with the Lean
  4.36 toolchain. See the [historical results](results.md#historical-results-on-lean-4360).
- **[Tenet](https://github.com/keithadler/tenet)** is another independent C# kernel
  in the [Lean 4.36 comparison](results.md#historical-results-on-lean-4360). It can also check compiled
  `.olean` files directly. The kernels share no code.
- **[Rattle](https://github.com/anthropics/rattle)** by Anthropic is a programming language with a proof assistant of its own, AnTT, published as a research
  preview that is not maintained. It comes with proofs in Lean 4.33.1 too, which anybody can check with Diesis: at commit `3237c14`, `lake build` and then
  `diesis` in `x86-model/x86-demo` checks the 426 theorems around a verified compiler.

## Other C# projects for Lean

[LeanSharp](https://github.com/aoa141/leansharp) ports Lean's elaborator, kernel and
Lake to .NET 10. Use it to build a project from Lean source in a managed environment.
Use Diesis to independently recheck the exported declarations and audit a theorem's
axioms. LeanSharp's [published timing](https://github.com/aoa141/leansharp/blob/cdded90b5321118af9ba09d2c991414d30cab81a/README.md#quick-start)
covers building the standard library. The [Arena results](arena.md) of 26 December 2026 have no full Mathlib
result for LeanSharp, so we can't report a speed ratio.

| Project | What it does |
| --- | --- |
| [LeanInterpreter](https://github.com/aoa141/leaninterpreter) | Runs Lean's elaborator from compiled Lean libraries using a managed interpreter. |
| [necloX/LeanSharp](https://github.com/necloX/LeanSharp) | A separate parser that exposes Lean export data as C# objects. |
| [Lean Studio](https://github.com/keithadler/leanstudio) | A desktop IDE with Tenet rechecking and an MCP server for proof assistants. |
| [tenet-zfc](https://github.com/keithadler/tenet-zfc) | Translates Lean proofs into ZFC proofs for independent Metamath checkers. |
| [Morphic Symplexis](https://github.com/Morphic-Symplexis/morphic-symplexis) | A systems verification framework spanning Lean, Rocq, C# and F#. |
| [Lean to .NET](https://github.com/keithadler/lean-to-dot-net) | Compiles Lean functions to .NET IL so C# programs can call them. |
| [ANcpLua Lean Proof](https://github.com/ANcpLua/ancplua-lean-proof) | Models C# state machines in Lean and turns counterexamples into regression tests. |
