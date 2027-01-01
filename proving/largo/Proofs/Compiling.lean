-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Program

/-!
# The program as the numbers that the machine runs

This writes `CheckedProgram.cs`. Nothing is proved here, and nothing needs it: later the kernel compares the numbers in the compiled assembly with the program, function by function (`Matching.lean`).
The numbers are those that `Instruction.cs` describes. A value of the frame has a place, from 0 on. A constant has a place below zero, and those are written as numbers from 2^31 on.
-/
open Lean Meta
namespace Machine.Compiling

/-! ### Which functions are remembered -/

/-- The functions whose answers are remembered. They were chosen by counting, on `Init.Prelude` and on a part of Mathlib, which functions are asked often for the same values. Another choice changes only the time. -/
def remembered : List Name := [
  `Machine.decList, `Machine.dec_ConLeche_Expr, `Machine.dec_ConLeche_Name, `Machine.dec_ConLeche_Level, `ConLeche.declStoresString, `ConLeche.natOpNames, `ConLeche.byteOpNames, `ConLeche.reduceOpNames, `ConLeche.reservedBasisNames,
  `ConLeche.iffIntroName, `ConLeche.iffRecName, `ConLeche.nonemptyIntroName, `ConLeche.nonemptyRecName, `ConLeche.natAddName, `ConLeche.natSubName, `ConLeche.natMulName, `ConLeche.natPowName, `ConLeche.natBeqName,
  `ConLeche.natBleName, `ConLeche.natDivModNames, `ConLeche.boolTrueName, `ConLeche.boolFalseName, `ConLeche.byteArraySizeName, `ConLeche.byteArrayGetAsNatName, `ConLeche.uint8OfNatName, `ConLeche.inferTypeCore,
  `Machine.smaller, `ConLeche.Expr.hasFvar, `ConLeche.Expr.allLevelParamsDefined, `ConLeche.Expr.constsResolve, `ConLeche.strLitStored, `ConLeche.isDefEqCore, `Machine.distinct, `ConLeche.BlockShape.allCtors,
  `ConLeche.BlockShape.memberNames, `ConLeche.blockRecs, `ConLeche.eqReflName, `ConLeche.natZeroName, `ConLeche.natSuccName, `ConLeche.natDivName, `ConLeche.natModName, `ConLeche.listUtf8EncodeName,
  `ConLeche.byteArrayIsValidUTF8Name, `ConLeche.quotPinOf, `ConLeche.quotLifted, `ConLeche.BasisDSL.uN, `ConLeche.BasisDSL.u, `ConLeche.natGcdName, `ConLeche.natLandName, `ConLeche.natLorName, `ConLeche.natXorName,
  `ConLeche.natShiftLeftName, `ConLeche.natShiftRightName, `ConLeche.ofListGateNames, `ConLeche.Expr.substConst0, `ConLeche.Level.listLe, `Machine.levelPieces, `ConLeche.Level.allParamsDefined,
  `ConLeche.stringOfByteArrayName, `ConLeche.blockSplit, `ConLeche.Expr.stripPis, `ConLeche.Env.findProj?, `Machine.dec_ConLeche_RecRuleFire, `ConLeche.byteArrayMkName, `ConLeche.arrayMkName, `ConLeche.listNilName,
  `ConLeche.listConsName, `ConLeche.Name.nodup, `ConLeche.ofListBytesEq, `ConLeche.byteArrayOfList, `ConLeche.whnf, `List.range.loop, `ConLeche.recTargetOf, `ConLeche.blockIsRec, `ConLeche.recFire,
  `ConLeche.BasisDSL.u1N, `ConLeche.eqRecMotive, `ConLeche.natT, `ConLeche.natRecMotive, `ConLeche.natRecSucc, `ConLeche.quotRel, `ConLeche.BasisDSL.vN, `ConLeche.BasisDSL.v, `ConLeche.quotLiftF, `ConLeche.quotLiftH,
  `ConLeche.quotIndMotive, `ConLeche.quotIndMk, `ConLeche.strCertStmts, `ConLeche.quotSortOf, `ConLeche.divModDeclPin, `ConLeche.divModTypePins, `ConLeche.divModCertStmts, `ConLeche.divModCertProofs,
  `ConLeche.listCharTy, `ConLeche.Level.subst, `Machine.under, `Machine.condition, `ConLeche.whnfCore, `ConLeche.Expr.piBinders, `Machine.nestContextParts, `ConLeche.consBlockCtors, `ConLeche.BlockShape.ctorGroups,
  `ConLeche.consBlockRecsBare, `ConLeche.BlockShape.k, `ConLeche.pinLinkOk, `ConLeche.strCertGuard, `ConLeche.typePinStored, `ConLeche.divModCertGuard, `ConLeche.Expr.substConstAll, `ConLeche.ofListCertStmtsAt,
  `ConLeche.ofListProofsAt, `ConLeche.ofListTypePinsOf, `ConLeche.formerResSort, `ConLeche.Level.subst.go, `ConLeche.inferTypeIO, `ConLeche.Level.zeroWhereZero, `ConLeche.Level.pieceLe, `Machine.joined,
  `ConLeche.ctorMember?, `ConLeche.BlockShape.withSort, `ConLeche.BlockShape.lps, `ConLeche.BlockShape.formers, `ConLeche.BlockShape.memberCtors, `ConLeche.nestInstType, `ConLeche.NestCtx.hiAt,
  `ConLeche.Level.isNeverZero, `ConLeche.BlockShape.numCtors, `ConLeche.RecRuleFire.atLps, `ConLeche.teleCertGuard, `ConLeche.proofPW, `ConLeche.reduceProjCore, `ConLeche.rawNatLit?, `ConLeche.natNameResultRefused,
  `ConLeche.tryUnfoldProjApp, `ConLeche.blockCapsAt, `ConLeche.familyTelescope, `ConLeche.instPisWith, `ConLeche.BlockShape.flagsAt, `ConLeche.iotaFrame, `ConLeche.minorsOf, `ConLeche.Expr.piTele,
  `ConLeche.Expr.bvarBound, `ConLeche.unitLikeLoop, `ConLeche.Expr.nestOcc, `ConLeche.Expr.fvarRange, `ConLeche.Expr.depth, `ConLeche.unitLikeStruct, `ConLeche.classOfMotiveVar, `ConLeche.nestCanonCrest,
  `ConLeche.targetClassMatch, `ConLeche.Expr.fvarLeaves, `ConLeche.unitLikeShape, `ConLeche.targetPiDomsWith, `ConLeche.targetCanonParams, `ConLeche.nestCtorEntry, `ConLeche.targetAbs, `ConLeche.Expr.constsResolveF,
  `ConLeche.residualPW, `ConLeche.ClassRead.motiveSlot]
/-- The function of the check that function `i` of the program gives the answers of. -/
def headOf (i : Nat) : MetaM Name := do
  forallTelescope (← getConstInfo (Compile.nm "ok" i)).type fun _ t => do
    let e := t.getAppArgs.back!
    return ((e.app3? ``Enc.enc).elim e (·.2.2)).getAppFn.constName?.getD .anonymous
/-! ### Reading the program -/

/-- A program. The nodes that can give trees have a number, so that something can be noted of them. -/
inductive Term where
  | var (i : Nat)
  | quote (id : Nat) (v : Val)
  | con (id tag : Nat) (args : Array Term)
  | case (id : Nat) (c : Term) (alts : Array Term)
  | natCase (id : Nat) (c z s : Term)
  | lete (c b : Term)
  | call (f : Nat) (args : Array Term)
  | prim (id p : Nat) (args : Array Term)
  | stuck (id : Nat)
  deriving Inhabited

unsafe def valueOf (e : Expr) : MetaM Val := evalExpr Val (mkConst ``Val) e

partial def listOf (e : Expr) : MetaM (Array Expr) := go e #[] where
  go (e : Expr) (all : Array Expr) : MetaM (Array Expr) := do
    match e.getAppFnArgs with
    | (``List.nil, _) => return all
    | (``List.cons, #[_, a, l]) => go l (all.push a)
    | _ => throwError "no list: {e}"
def natOf (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | _ => match ← whnf e with
    | .lit (.natVal n) => return n
    | _ => throwError "no number: {e}"

structure Reading where
  next : Nat := 0
  values : Std.HashMap Expr Val := {}
abbrev ReadM := StateRefT Reading MetaM
def newId : ReadM Nat := modifyGet fun s => (s.next, { s with next := s.next + 2 })

unsafe def termOf (e : Expr) : ReadM Term := do
  let many (l : Expr) : ReadM (Array Term) := do (← listOf l).mapM termOf
  match e.getAppFnArgs with
  | (``Code.var, #[i]) => return .var (← natOf i)
  | (``Code.quote, #[v]) =>
    let value ← match (← get).values[v]? with
      | some t => pure t
      | none => do let t ← valueOf v; modify (fun s => { s with values := s.values.insert v t }); pure t
    return .quote (← newId) value
  | (``Code.con, #[t, cs]) => return .con (← newId) (← natOf t) (← many cs)
  | (``Code.case, #[c, cs]) => return .case (← newId) (← termOf c) (← many cs)
  | (``Code.natCase, #[c, z, s]) => return .natCase (← newId) (← termOf c) (← termOf z) (← termOf s)
  | (``Code.lete, #[c, b]) => return .lete (← termOf c) (← termOf b)
  | (``Code.call, #[f, cs]) => return .call (← natOf f) (← many cs)
  | (``Code.prim, #[p, cs]) =>
    let .const n _ := p | throwError "{p}"
    let .ctorInfo k ← getConstInfo n | throwError "{p}"
    return .prim (← newId) k.cidx (← many cs)
  | (``Code.stuck, _) => return .stuck (← newId)
  | _ => throwError "no program: {e}"

/-- How often a run of this part can call function `f`, at most. -/
partial def callsIn (f : Nat) : Term → Nat
  | .var _ | .quote .. | .stuck _ => 0
  | .con _ _ cs | .prim _ _ cs => cs.foldl (fun n c => n + callsIn f c) 0
  | .call g cs => cs.foldl (fun n c => n + callsIn f c) (if g == f then 1 else 0)
  | .lete c b => callsIn f c + callsIn f b
  | .natCase _ c z s => callsIn f c + max (callsIn f z) (callsIn f s)
  | .case _ c alts => callsIn f c + alts.foldl (fun n a => max n (callsIn f a)) 0
/-- 1 if the answers of the function are remembered, 2 if only for a while, and that the machine does for functions of three values. A function that calls itself more than once goes through a tree. Terms share their parts, so without memory it could take twice as long for each level. -/
def kindOf (i : Nat) (t : Term) (values : Nat) : MetaM Nat := do
  let f ← headOf i
  return if remembered.contains f then 1 else if callsIn i t ≤ 1 && f != `ConLeche.nestPos then 0 else if values == 3 then 2 else 1

/-!
### How many branches a tree has

A choice in the program goes on by the tag of a tree. The machine also wants to know how many branches the tree has. That is found from the Lean types of what the functions take and give, and by following the values through the program.
-/

structure Shapes where
  /-- Shapes that have turned out to be the same stand for each other. -/
  up : Array Nat := #[]
  /-- For each tag that is known: the shapes of the branches. -/
  trees : Array (List (Nat × Array Nat)) := #[]
  ofType : Std.HashMap Expr Nat := {}
  ofNode : Std.HashMap Nat Nat := {}
  changed : Bool := false
  clashes : Nat := 0
abbrev ShapeM := StateRefT Shapes MetaM

def newShape : ShapeM Nat := modifyGet fun s => (s.up.size, { s with up := s.up.push s.up.size, trees := s.trees.push [] })
partial def root (a : Nat) : ShapeM Nat := do
  let b := (← get).up[a]!
  if b == a then return a
  let r ← root b
  if r != b then modify fun s => { s with up := s.up.set! a r }
  return r
partial def join (a b : Nat) : ShapeM Unit := do
  let a ← root a
  let b ← root b
  if a == b then return
  let old := (← get).trees[b]!
  modify fun s => { s with up := s.up.set! b a, trees := s.trees.set! b [], changed := true }
  for (tag, parts) in old do
    let a ← root a
    match (← get).trees[a]!.lookup tag with
    | none => modify fun s => { s with trees := s.trees.modify a ((tag, parts) :: ·) }
    | some others =>
      if others.size != parts.size then modify fun s => { s with clashes := s.clashes + 1 }
      else for x in others, y in parts do join x y
/-- The shapes of the branches of a tree with this tag and so many branches. -/
def branches (a tag many : Nat) : ShapeM (Array Nat) := do
  let a ← root a
  match (← get).trees[a]!.lookup tag with
  | some parts =>
    if parts.size == many then return parts
    modify fun s => { s with clashes := s.clashes + 1 }
    (Array.range many).mapM fun _ => newShape
  | none =>
    let parts ← (Array.range many).mapM fun _ => newShape
    modify fun s => { s with trees := s.trees.modify a ((tag, parts) :: ·), changed := true }
    return parts

/-- The shape of the trees for the values of a type: one tag for each constructor, and one branch for each field that is no proof. Trees.lean makes them so. -/
partial def shapeOfType (t : Expr) : ShapeM Nat := do
  let t ← whnf t
  let t ← if t.isConstOf ``String then whnf (← mkAppM ``List #[mkConst ``Char]) else pure t
  if t.isConstOf ``Val || t.isConstOf ``Nat then return ← newShape
  if let some s := (← get).ofType[t]? then return s
  let s ← newShape
  let .const n us := t.getAppFn | return s
  let some (.inductInfo info) := (← getEnv).find? n | return s
  modify fun x => { x with ofType := x.ofType.insert t s }
  for (c, tag) in info.ctors.zipIdx do
    let type ← instantiateForall ((← getConstInfo c).instantiateTypeLevelParams us) (t.getAppArgs.extract 0 info.numParams)
    let fields ← forallTelescope type fun xs _ => xs.filterMapM fun x => do
      let f ← inferType x
      if ← isProp f then return none else return some f
    -- Of an error only the kind is kept.
    let fields := if n == ``ConLeche.CheckError then #[] else fields
    let parts ← branches s tag fields.size
    for p in parts, f in fields do if !f.hasFVar then join p (← shapeOfType f)
  return s

/-- The number of what a choice looks at. Nodes have even numbers. -/
def subject (id : Nat) : Nat := id + 1
def shapeOfNode (id : Nat) : ShapeM Nat := do
  if let some s := (← get).ofNode[id]? then return s
  let s ← newShape
  modify fun x => { x with ofNode := x.ofNode.insert id s }
  return s
partial def shapeOfValue (s : Nat) : Val → ShapeM Unit
  | .num _ => return
  | .con t vs => do for x in ← branches s t vs.length, v in vs do shapeOfValue x v

/-- The shape of what a function takes and gives. -/
structure Function where
  takes : Array Nat
  gives : Nat
  deriving Inhabited

/-- The shape of what a part of the program gives. -/
partial def shapeOf (functions : Array Function) (env : List Nat) : Term → ShapeM Nat
  | .var i => match env[i]? with
    | some s => return s
    | none => newShape
  | .quote id v => do
    if let some s := (← get).ofNode[id]? then return s
    let s ← shapeOfNode id
    shapeOfValue s v
    return s
  | .con id tag cs => do
    let s ← shapeOfNode id
    for x in ← branches s tag cs.size, c in cs do join x (← shapeOf functions env c)
    return s
  | .call f cs => do
    for x in functions[f]!.takes, c in cs do join x (← shapeOf functions env c)
    return functions[f]!.gives
  | .lete c b => do shapeOf functions ((← shapeOf functions env c) :: env) b
  | .natCase id c z d => do
    discard <| shapeOf functions env c
    let s ← shapeOfNode id
    join s (← shapeOf functions env z)
    join s (← shapeOf functions ((← shapeOfNode (subject id)) :: env) d)
    return s
  | .case id c alts => do
    let from' ← shapeOf functions env c
    join (← shapeOfNode (subject id)) from'
    let s ← shapeOfNode id
    for a in alts, tag in [0:alts.size] do
      if a matches .stuck _ then continue
      let some parts := (← get).trees[← root from']!.lookup tag | continue
      join s (← shapeOf functions (parts.toList ++ env) a)
    return s
  | .prim id p cs => do
    let xs ← cs.mapM (shapeOf functions env)
    let s ← shapeOfNode id
    match primAt' p, cs, xs with
    | some .eq, _, #[a, b] => join a b; truth s
    | some .lt, _, _ | some .le, _, _ => truth s
    | some .find, _, #[l, _] =>
      discard <| branches s 0 0
      join (← branches s 1 1)[0]! (← branches l 1 2)[0]!
    | some .part, #[_, .quote _ (.num i)], #[a, _] =>
      -- Only if there is one kind of tree.
      if let [(_, parts)] := (← get).trees[← root a]! then if let some x := parts[i]? then join s x
    | _, _, _ => pure ()
    return s
  | .stuck id => shapeOfNode id
where
  truth (s : Nat) : ShapeM Unit := do discard <| branches s 0 0; discard <| branches s 1 0
  primAt' (n : Nat) : Option Prim := [Prim.eq, .add, .sub, .mul, .div, .mod, .lt, .le, .max, .min, .pow, .gcd, .land, .lor, .xor, .shl, .shr, .log, .tag, .part, .asNumber, .find, .loose, .free, .param][n]?

/-- What stands in the statement about a function: the types of its values and of its answer. -/
def functionAt (i : Nat) : ShapeM Function := do
  let read ← forallTelescope (← getConstInfo (Compile.nm "ok" i)).type fun _ t => do
    let (``Den, #[_, _, _, values, _, answer]) := t.getAppFnArgs | throwError "no statement: {t}"
    let type (e : Expr) : MetaM Expr := do
      let some (t, _, _) := e.app3? ``Enc.enc | throwError "no tree of a value: {e}"
      instantiateMVars t
    let mut types := #[]
    for v in ← listOf values do types := types.push (← type v)
    return (types, ← type answer)
  return { takes := ← read.1.mapM shapeOfType, gives := ← shapeOfType read.2 }

/-! ### Writing the numbers -/

structure Out where
  code : Array Nat := #[]
  /-- The steps that make the constants, four numbers each, and where each one stands. -/
  steps : Array (Array Nat) := #[]
  known : Std.HashMap (Array Nat) Nat := {}
  /-- The constants by the step that makes them. -/
  constants : Std.HashMap Nat Nat := {}
  /-- Where the parts of a function end that put a value into the frame. -/
  hints : Array Nat := #[]
  /-- Choices without a known number of branches. -/
  unknown : Nat := 0
abbrev WriteM := StateRefT Out ShapeM

def put (xs : List Nat) : WriteM Unit := modify fun s => { s with code := s.code ++ xs.toArray }
def here : WriteM Nat := return (← get).code.size
def fill (at' value : Nat) : WriteM Unit := modify fun s => { s with code := s.code.set! at' value }

def step (x : Array Nat) : WriteM Nat := do
  if let some i := (← get).known[x]? then return i
  modifyGet fun s => (s.steps.size, { s with steps := s.steps.push x, known := s.known.insert x s.steps.size })
partial def stepOf : Val → WriteM Nat
  | .num n => do
    if n < 2 ^ 30 then step #[0, n, 0, 0]
    else step #[1, ← stepOf (.num (n / 2 ^ 30)), n % 2 ^ 30, 0]
  | .con t vs => do
    let xs ← vs.mapM stepOf
    match xs with
    | [] => step #[2, t, 0, 0]
    | [a] => step #[3, t, a, 0]
    | [a, b] => step #[4, t, a, b]
    | _ => throwError "a constant with a tree of more than two branches"
/-- The place of a constant. -/
def constant (v : Val) : WriteM Nat := do
  let i ← stepOf v
  let k ← match (← get).constants[i]? with
    | some k => pure k
    | none => modifyGet fun s => (s.constants.size, { s with constants := s.constants.insert i s.constants.size, steps := s.steps.push #[5, i, 0, 0] })
  return 2 ^ 32 - 1 - k

mutual
/-- Writes what gives the value of this part. Says where the value is then, and how long the frame. -/
partial def value (env : List Nat) (top : Nat) (t : Term) : WriteM (Nat × Nat) := do
  let made (head : List Nat) (cs : Array Term) : WriteM (Nat × Nat) := do
    let (xs, top) ← values env top cs
    put (head ++ [xs.length] ++ xs)
    return (top, top + 1)
  match t with
  | .var i => return (env[i]!, top)
  | .quote _ v => return (← constant v, top)
  | .con _ tag cs => made [0, tag] cs
  | .call f cs => made [1, f] cs
  | .prim _ p cs => made [8, p] cs
  | .lete c b => do
    let (x, top) ← value env top c
    value (x :: env) top b
  | .stuck _ => put [13]; return (top, top + 1)
  | t => do
    let hint := (← get).hints.size
    modify fun s => { s with hints := s.hints.push 0 }
    let holes ← into (some top) env top t
    let next ← here
    for h in holes do fill h next
    modify fun s => { s with hints := s.hints.set! hint next }
    return (top, top + 1)
partial def values (env : List Nat) (top : Nat) (cs : Array Term) : WriteM (List Nat × Nat) := do
  let mut xs := []
  let mut top := top
  for c in cs do
    let (x, next) ← value env top c
    xs := x :: xs; top := next
  return (xs.reverse, top)
/-- Writes a part whose value is the one of the function, or goes to this place of the frame. Then it goes on after the part, and the numbers for that are filled in later: here are their places. -/
partial def into (target : Option Nat) (env : List Nat) (top : Nat) (t : Term) (last : Bool := false) : WriteM (List Nat) := do
  match t with
  | .lete c b => do
    let (x, top) ← value env top c
    into target (x :: env) top b last
  | .stuck _ => put [13]; return []
  | .natCase _ c z d => do
    let (x, top) ← value env top c
    put [6, x, 0]
    let hole := (← here) - 1
    let holes ← into target env top z last
    fill hole (← here)
    put [7, x]
    return holes ++ (← into target (top :: env) (top + 1) d last)
  | .case id c alts => do
    if let (.prim _ p cs, #[no, yes]) := (c, alts) then
      if p == 0 || p == 6 then
        let (xs, top) ← values env top cs
        put ((if p == 0 then 10 else 11) :: xs ++ [0])
        let hole := (← here) - 1
        let holes ← into target env top yes last
        fill hole (← here)
        return holes ++ (← into target env top no last)
    let (x, top) ← value env top c
    put [4, x, alts.size]
    let table ← here
    for _ in alts do put [0, 0]
    let mut holes := []
    for a in alts, tag in [0:alts.size] do
      if a matches .stuck _ then continue
      let some parts := (← getThe Shapes).trees[← root (← shapeOfNode (subject id))]!.lookup tag | do modify (fun s => { s with unknown := s.unknown + 1 }); continue
      fill (table + 2 * tag) (← here)
      fill (table + 2 * tag + 1) parts.size
      holes := holes ++ (← into target (((List.range parts.size).map (top + ·)) ++ env) (top + parts.size) a last)
    return holes
  | t => do
    if let (none, true, .call f cs) := (target, last, t) then
      let (xs, _) ← values env top cs
      put ([2, f, xs.length] ++ xs)
      return []
    let (x, _) ← value env top t
    match target with
    | none => put [3, x]; return []
    | some h => put [9, h, x, 0]; return [(← here) - 1]
end

/-! ### The C# source -/

/-- No table of the source is longer. -/
def tableSize : Nat := 1024
/-- How many tables one method adds. -/
def tablesOfMethod : Nat := 16
def pieces (numbers : Array Nat) : Array (Array Nat) :=
  (Array.range ((numbers.size + tableSize - 1) / tableSize)).map fun i => numbers.extract (i * tableSize) ((i + 1) * tableSize)
/-- As many whole functions as go into one table, and a longer one in tables of its own. -/
def group (functions : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let mut tables := #[]
  let mut table := #[]
  for f in functions do
    if !table.isEmpty && table.size + f.size > tableSize then tables := tables.push table; table := #[]
    if f.size > tableSize then tables := tables ++ pieces f else table := table ++ f
  if !table.isEmpty then tables := tables.push table
  return tables

def threeDigits (n : Nat) : String := let s := toString n; "".pushn '0' (3 - s.length) ++ s
def signed (n : Nat) : String := toString (if n < 2 ^ 31 then (n : Int) else (n : Int) - 2 ^ 32)

/-- The source with these methods, each with its tables. -/
def programSource (methods : List (String × Array (Array Nat))) : String := Id.run do
  let mut s := "// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis\n// SPDX-License-Identifier: Apache-2.0\n\nusing System.Collections.Generic;\n\nnamespace Diesis.Largo;\n\n"
  s := s ++ "/// <summary>The program that the machine runs: con-leche's check of a declaration, as numbers. ../Proofs/Compiling.lean writes this file, and ../Proofs/Assembled.lean lets Lean's kernel compare the compiled tables with the check.</summary>\ninternal static class CheckedProgram\n{\n"
  let mut adds := ""
  let mut tables := ""
  let mut first := 0
  for (name, parts) in methods do
    s := s ++ s!"    public static int[] {name}()\n    \{\n        List<int> all = [];\n"
    for m in [0:(parts.size + tablesOfMethod - 1) / tablesOfMethod] do
      let from' := first + m * tablesOfMethod
      s := s ++ s!"        AddFrom{threeDigits from'}(all);\n"
      adds := adds ++ s!"\n    private static void AddFrom{threeDigits from'}(List<int> all)\n    \{\n"
      for t in [from':min (first + parts.size) (from' + tablesOfMethod)] do adds := adds ++ s!"        Add(all, s_table{threeDigits t});\n"
      adds := adds ++ "    }\n"
    s := s ++ "        return all.ToArray();\n    }\n\n"
    for numbers in parts, i in [0:parts.size] do
      tables := tables ++ s!"\n    private static readonly int[] s_table{threeDigits (first + i)} =\n    [\n"
      for line in [0:(numbers.size + 39) / 40] do
        tables := tables ++ "        " ++ ", ".intercalate ((numbers.extract (line * 40) ((line + 1) * 40)).toList.map signed) ++ ",\n"
      tables := tables ++ "    ];\n"
    first := first + parts.size
  return s ++ "    private static void Add(List<int> all, int[] table)\n    {\n        for (int i = 0; i < table.Length; i++) all.Add(table[i]);\n    }\n" ++ adds ++ tables ++ "}\n"

/-- Writes the source, and adds the hints of each function: `hints_…`. -/
unsafe def compile (file : String) : MetaM Unit := do
  let mut many : Nat := 0
  while (← getEnv).contains (Compile.nm "code" many) do many := many + 1
  let terms ← (show ReadM _ from (Array.range many).mapM fun i => do
    let some v := (← getConstInfo (Compile.nm "code" i)).value? | throwError "no value"
    termOf v).run' {}
  let work : WriteM Unit := do
    let functions ← (Array.range many).mapM fun i => functionAt i
    let kinds ← terms.mapIdxM fun i t => kindOf i t functions[i]!.takes.size
    let mut rounds : Nat := 0
    repeat
      modifyThe Shapes fun s => { s with changed := false }
      for f in functions, t in terms do join f.gives (← shapeOf functions f.takes.toList t)
      rounds := rounds + 1
      if !(← getThe Shapes).changed || rounds ≥ 50 then break
    put [13]
    let mut code := #[]
    let mut starts := #[]
    let mut last := 0
    let mut hints := #[]
    for f in functions, t in terms, i in [0:many] do
      let start ← here
      code := code.push ((← get).code.extract last start); last := start
      starts := starts.push start
      modify fun s => { s with hints := #[] }
      discard <| into none (List.range f.takes.size) f.takes.size t (last := kinds[i]! == 0)
      hints := hints.push (← get).hints
    let out ← get
    code := code.push (out.code.extract last out.code.size)
    IO.FS.writeFile file (programSource [("Code", group code), ("Starts", pieces starts), ("Counts", pieces (functions.map (·.takes.size))), ("Remembered", pieces kinds), ("Constants", pieces out.steps.flatten)])
    let nat := mkConst ``Nat
    for h in hints, i in [0:many] do
      match (← getEnv).addDeclCore 0 0 (.defnDecl { name := Compile.nm "hints" i, levelParams := [], type := mkApp (.const ``List [.zero]) nat, value := ← mkListLit nat (h.toList.map mkRawNatLit), hints := .abbrev, safety := .safe }) none with
      | .ok env => setEnv env
      | .error e => throwError (e.toMessageData {})
    let s ← getThe Shapes
    logInfo m!"{many} functions, {out.code.size} numbers, {out.constants.size} constants, {out.unknown} branches that are never taken, {rounds} rounds, {s.clashes} clashes"
  (work.run' {}).run' {}
end Machine.Compiling
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval Machine.Compiling.compile "../Diesis.Largo.Machine/CheckedProgram.cs"
