/-
Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
SPDX-License-Identifier: Apache-2.0

Writes the export that action/diesis_action.py checks. The format comes from the `LeanExport`
library of the same Lean toolchain; this file only chooses what is written.

  export MODULES THEOREMS DECLARATIONS > export.ndjson

MODULES names modules, one on each line. A name stands for the module and for those below it that it
imports, as `Foo` does for `Foo.Bar`. THEOREMS names the theorems asked for, or is empty. Without
theorems, every declaration of the modules is written, private and generated ones too, with all that
they rest on. With theorems, only those and all that they rest on.

`unsafe` and `partial` code is left out: Lean does not let a proof use it, and it is no part of the
export format's checks. DECLARATIONS receives one line of JSON for each declaration of the project,
with its place in the source. It is used for messages, and for nothing that decides the verdict.
-/
import Lean
import LeanExport.Basic

open Lean

def linesOf (path : String) : IO (Array String) := do
  let lines ← IO.FS.lines path
  return lines.filter (!·.isEmpty)

def parseName (text : String) : IO Name :=
  match Syntax.decodeNameLit ("`" ++ text) with
  | some n => pure n
  | none => throw <| IO.userError s!"'{text}' is not a name"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The axioms that a declaration names itself, not through another declaration. -/
def axiomsNamedBy (env : Environment) (info : ConstantInfo) : Array Name :=
  let value := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
  let used := info.type.getUsedConstants ++ value
  used.toList.eraseDups.toArray.filter fun c => env.find? c matches some (.axiomInfo _)

/-- Whether `own` has the module or one above it. -/
partial def covers (own : NameSet) (module : Name) : Bool :=
  own.contains module || (!module.isAnonymous && covers own module.getPrefix)

def main (args : List String) : IO UInt32 := do
  let [modulesFile, theoremsFile, declarationsFile] := args
    | IO.eprintln "usage: export MODULES THEOREMS DECLARATIONS"; return 64
  initSearchPath (← findSysroot)
  let modules ← (← linesOf modulesFile).mapM parseName
  let theorems ← (← linesOf theoremsFile).mapM parseName
  let env ← importModules (modules.map fun m => { module := m }) {}
  let own : NameSet := modules.foldl (·.insert ·) {}
  let mut found : Array (Nat × Name × ConstantInfo) := #[]
  let mut leftOut := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some module := env.header.moduleNames[idx.toNat]? | continue
    unless covers own module do continue
    if info.isUnsafe || info.isPartial then leftOut := leftOut + 1
    else found := found.push (idx.toNat, name, info)
  -- One order for one environment, so that equal projects give equal exports.
  let sorted := found.qsort fun (i, a, _) (j, b, _) => i < j || (i == j && a.quickLt b)
  let out ← IO.FS.Handle.mk declarationsFile .write
  out.putStrLn (Json.mkObj [("declarations", sorted.size), ("leftOut", leftOut)]).compress
  for (idx, name, info) in sorted do
    let range? := declRangeExt.find? (level := .server) env name
    let line : Json := match range? with
      | some r => r.selectionRange.pos.line
      | none => Json.null
    out.putStrLn <| (Json.mkObj [
      ("name", name.toString),
      ("module", (env.header.moduleNames[idx]!).toString),
      ("kind", kindOf info),
      ("line", line),
      ("axioms", toJson ((axiomsNamedBy env info).map (·.toString)))]).compress
  out.flush
  let wanted := if theorems.isEmpty then sorted.map (·.2.1)
    else theorems.filter env.contains
  LeanExport.dumpEnv env (some wanted.toList) []
  return 0
