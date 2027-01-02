-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetNumbers

/-!
The tactic `by_its_walk`. It goes through a method in the order in which it runs. Every number gets a name and limits, every question is answered from the facts where they decide it, and both ways are gone where they do not. A loop is followed round by round, or proved by an induction with what stays true in it, which examples suggest and the walk checks.
-/

open Lean Meta Elab Tactic Omega
namespace Dotnet.Walk
/-- What is left of the work that a question may cost. -/
abbrev Purse := IO.Ref Nat
def spend (purse : Purse) (n : Nat) : OmegaM Unit := do
  let have_ ← purse.get
  if have_ < n then purse.set 0; throwError "too much work"
  purse.set (have_ - n)
partial def eliminate (purse : Purse) (p : Problem) : OmegaM Problem := do
  if !p.possible then return p
  let p ← p.solveEqualities
  if !p.possible || p.isEmpty then return p
  spend purse (1 + p.constraints.size)
  let q ← p.fourierMotzkin
  spend purse q.constraints.size
  eliminate purse q
/-- A proof of `False` from the facts without a split. -/
def straight (purse : Purse) (m : MetaProblem) : OmegaM (Option Expr) := do
  let p ← if m.problem.possible then eliminate purse m.problem else pure m.problem
  if p.possible then return none
  match p.proveFalse? with
  | some prf => return some (← instantiateMVars (← prf))
  | none => return none
/-- `omega` with a limit on its work. Of an `or` it first looks for a side that cannot be; only when there is none it goes both ways. -/
partial def search (purse : Purse) (m : MetaProblem) : OmegaM Expr := do
  let (m, _) ← m.processFacts
  if let some h ← straight purse m then return h
  -- An `or` of which one side is ruled out.
  for d in m.disjunctions do
    let t ← whnfD (← inferType d)
    let_expr Or A B := t | continue
    for (thm, S) in #[(``Or.resolve_left, A), (``Or.resolve_right, B)] do
      let no ← withoutModifyingState do withLocalDeclD `h S fun h => do
        let (m', n) ← ({ m with facts := [h], disjunctions := [] } : MetaProblem).processFacts
        if n == 0 && m'.disjunctions.isEmpty then return none
        match ← straight purse m' with
        | some no => return some (← mkLambdaFVars #[h] no)
        | none => return none
      if let some no := no then
        return ← search purse { m with facts := [← mkAppM thm #[d, no]], disjunctions := m.disjunctions.erase d }
  let d :: rest := m.disjunctions | throwError "not from these facts"
  let t ← whnfD (← inferType d)
  let_expr Or A B := t | throwError "no `or`"
  let side (S : Expr) : OmegaM Expr := withoutModifyingState do withLocalDeclD `h S fun h => do
    mkLambdaFVars #[h] (← search purse { m with facts := [h], disjunctions := rest })
  let a ← side A; let b ← side B
  return mkApp6 (mkConst ``Or.elim) A B (mkConst ``False) d a b
/-- Closes the goal `False` from these facts. -/
def contradiction (facts : List Expr) (g : MVarId) (purse : Purse) : MetaM Unit := g.withContext do
  g.assign (← OmegaM.run (search purse { facts }) {})
end Dotnet.Walk

open Lean Meta

namespace Dotnet.Runs
/-! ### Every input, one after the other

A claim about a byte, or about what is left of a number after a division by a small one, is about few values. The kernel can run the method for each of them. -/

/-- `p` holds for all numbers below `n`. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => (p n).and (allBelow p n)

theorem allBelow_holds {p : Nat → Bool} {n : Nat} (h : allBelow p n = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i small; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i small
    by_cases e : i = n
    · subst e; exact h.1
    · exact ih h.2 i (by omega)

theorem all_values {w : Nat} {p : BitVec w → Bool} {n : Nat} (h : allBelow (fun i => p (.ofNat w i)) n = true) (x : BitVec w) (small : x.toNat < n) : p x = true := by
  simpa using allBelow_holds h x.toNat small

theorem both_values {p : Bool → Bool} (h : (p false).and (p true) = true) (x : Bool) : p x = true := by
  simp only [Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2

theorem small_width {w n : Nat} (x : BitVec w) (h : 2 ^ w = n) : x.toNat < n := h ▸ x.isLt

theorem small_umod {w : Nat} (x c : BitVec w) {n : Nat} (h : c.toNat = n) (some : 0 < n) : (x % c).toNat < n := by
  rw [BitVec.toNat_umod, h]; exact Nat.mod_lt _ some

/-- The rest with a sign, of a number that was made wider without one. -/
theorem small_srem {v w : Nat} (x : BitVec v) (c : BitVec w) {n : Nat} (h : c.toNat = n) (some : 0 < n) (wider : v < w) (positive : 2 * n < 2 ^ w) :
    ((x.setWidth w).srem c).toNat < n := by
  have small : x.toNat < 2 ^ v := x.isLt
  have pow : 2 * 2 ^ v ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show v + 1 ≤ w from wider)
    rw [Nat.pow_succ] at this; omega
  have same : (x.setWidth w).toNat = x.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have a : (x.setWidth w).msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt, same]; omega
  have b : c.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt, h]; omega
  rw [BitVec.srem_eq, a, b]
  simp only [BitVec.toNat_umod, h]
  exact Nat.mod_lt _ some

/-- Works a value out before it is used. The kernel puts a term that is not worked out into every place where the value is asked for, and in a loop these terms get longer with each round. -/
class Force (α : Type) where
  first {β : Type} : α → (α → β) → β
  same {β : Type} (x : α) (k : α → β) : first x k = k x

instance (priority := low) {α : Type} : Force α := ⟨fun x k => k x, fun _ _ => rfl⟩

instance {w : Nat} : Force (BitVec w) where
  first x k := Nat.casesOn x.toNat (k (.ofNat w 0)) fun n => k (.ofNat w (n + 1))
  same x k := by
    have e : BitVec.ofNat w x.toNat = x := by simp
    generalize x.toNat = n at e
    cases n with
    | zero => exact congrArg k e
    | succ n => exact congrArg k e

instance : Force Bool where
  first x k := Bool.casesOn x (k false) (k true)
  same x k := by cases x <;> rfl

instance {α β : Type} [a : Force α] [b : Force β] : Force (α × β) where
  first x k := a.first x.1 fun u => b.first x.2 fun v => k (u, v)
  same x k := by rw [a.same, b.same]

/-- Between two limits. The value is worked out once and then used. -/
theorem between {w : Nat} {p : BitVec w → Bool} {n : Nat} {low : Int} (h : allBelow (fun i => Force.first (BitVec.ofInt w (low + i)) p) n = true) (x : BitVec w)
    (limits : low ≤ x.toInt ∧ x.toInt < low + n) : p x = true := by
  have := allBelow_holds h (x.toInt - low).toNat (by omega)
  rw [Force.same, show low + ((x.toInt - low).toNat : Int) = x.toInt by omega, BitVec.ofInt_toInt] at this
  exact this

theorem between' {w : Nat} {p : BitVec w → Bool} {n low : Nat} (h : allBelow (fun i => Force.first (BitVec.ofNat w (low + i)) p) n = true) (x : BitVec w)
    (limits : low ≤ x.toNat ∧ x.toNat < low + n) : p x = true := by
  have := allBelow_holds h (x.toNat - low) (by omega)
  rw [Force.same, show low + (x.toNat - low) = x.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact this

/-- Only asked for where the limits hold. -/
def where_ (limit : Prop) [Decidable limit] (b : Bool) : Bool := if limit then b else true
theorem where_holds {limit : Prop} [Decidable limit] {b : Bool} (h : where_ limit b = true) (k : limit) : b = true := by simpa [where_, k] using h

/-- Whether the claim came out. -/
def isTrue : Outcome Bool → Bool
  | .value b => b
  | _ => false

/-- The first did not come to an end, or both come to the same. -/
def Below {α : Type} (a b : Outcome α) : Prop := a = .unfinished ∨ a = b

theorem of_below {a b : Outcome Bool} (h : Below a b) (t : isTrue a = true) : b = .value true := by
  rcases h with h | h
  · rw [h] at t; exact absurd t (by simp [isTrue])
  · subst h; cases a <;> simp_all [isTrue]

theorem below_refl {α : Type} (a : Outcome α) : Below a a := .inr rfl

theorem below_bind {α β : Type} {a b : Outcome α} {f g : α → Outcome β} (h : Below a b) (k : ∀ x, Below (f x) (g x)) : Below (a.bind f) (b.bind g) := by
  rcases h with h | h
  · subst h; exact .inl rfl
  · subst h
    cases a with
    | value x => exact k x
    | throws e => exact .inr rfl
    | unfinished => exact .inl rfl

theorem below_ite {α : Type} {p : Prop} [d : Decidable p] {a b a' b' : Outcome α} (h : Below a b) (k : Below a' b') : Below (if p then a else a') (if p then b else b') := by
  split
  · exact h
  · exact k

theorem below_rounds {σ α : Type} {r s : σ → Outcome (Step σ α)} (h : ∀ x, Below (r x) (s x)) (n : Nat) (x : σ) : Below (rounds n r x) (rounds n s x) := by
  induction n generalizing x with
  | zero => exact .inl rfl
  | succ n ih =>
    simp only [rounds]
    refine below_bind (h x) fun step => ?_
    cases step with
    | next s => exact ih s
    | done a => exact .inr rfl

theorem below_loop {σ α : Type} {r s : σ → Outcome (Step σ α)} (h : ∀ x, Below (r x) (s x)) (n : Nat) (x : σ) : Below (rounds n r x) (loop s x) := by
  rcases below_rounds h n x with e | e
  · exact .inl e
  · by_cases k : (rounds n s x).ended
    · rw [loop_of_rounds n k]; exact .inr e
    · refine .inl (e.trans ?_)
      cases o : rounds n s x <;> simp_all [Outcome.ended]

theorem below_first {α β : Type} [i : Force α] {f g : α → Outcome β} (h : ∀ x, Below (f x) (g x)) (x : α) : Below (i.first x f) (g x) := by
  rw [i.same]; exact h x

structure State where
  /-- For each method whether there is a loop in it or in what it calls. -/
  looped : NameMap Bool := {}
  /-- For each method the copy that works out one value after the other and ends after so many rounds, and the proof that it is below. -/
  copies : NameMap (Expr × Expr) := {}

abbrev R := StateRefT State MetaM

partial def loops (c : Name) : R Bool := do
  if c == ``Dotnet.loop then return true
  if !(`Compiled).isPrefixOf c then return false
  if let some b := (← get).looped.find? c then return b
  modify fun s => { s with looped := s.looped.insert c false }
  let some (.defnInfo d) := (← getEnv).find? c | return false
  let b ← d.value.getUsedConstants.anyM loops
  modify fun s => { s with looped := s.looped.insert c b }
  return b

/-- Rounds of a loop that are run at most. -/
def most : Nat := 100000

mutual
/-- What ends after so many rounds in the place of `e`, and the proof that it is below. -/
partial def ending (e : Expr) : R (Expr × Expr) := do
  let e := e.consumeMData.headBeta
  match e with
  | .letE n t v b _ =>
    let (f, h) ← each (.lam n t b .default)
    return (← mkAppM ``Force.first #[v, f], ← mkAppOptM ``below_first #[none, none, none, none, some (.lam n t b .default), h, v])
  | _ =>
  if e.isAppOfArity ``Outcome.bind 4 then
    let (a, h) ← ending (e.getArg! 2)
    let (f, k) ← each (e.getArg! 3)
    return (mkApp2 (e.stripArgsN 2) a f, ← mkAppM ``below_bind #[h, k])
  if e.isAppOfArity ``ite 5 then
    let (a, h) ← ending (e.getArg! 3)
    let (b, k) ← ending (e.getArg! 4)
    return (mkApp2 (e.stripArgsN 2) a b, ← mkAppOptM ``below_ite #[none, e.getArg! 1, e.getArg! 2, none, none, none, none, h, k])
  if e.isAppOfArity ``Dotnet.loop 4 then
    let (r, h) ← each (e.getArg! 2)
    return (← mkAppM ``rounds #[mkNatLit most, r, e.getArg! 3], ← mkAppM ``below_loop #[h, mkNatLit most, e.getArg! 3])
  if let .const c _ := e.getAppFn then if (`Compiled).isPrefixOf c && ((← getConstInfo c).type.getForallBody.isAppOfArity ``Outcome 1) then
    let (copy, h) ← method c
    return (mkAppN copy e.getAppArgs, mkAppN h e.getAppArgs)
  if !(← e.getUsedConstants.anyM loops) then return (e, ← mkAppM ``below_refl #[e])
  throwError "no copy of{indentExpr e}"
/-- The same for every value of a variable, which is worked out first. -/
partial def each (f : Expr) : R (Expr × Expr) := do
  let .forallE n t _ _ ← whnf (← inferType f) | throwError "not a function{indentExpr f}"
  withLocalDeclD n t fun x => do
    let (b, h) ← ending (f.beta #[x])
    let (b, h) := (← mkLambdaFVars #[x] b, ← mkLambdaFVars #[x] h)
    return (← mkLambdaFVars #[x] (← mkAppM ``Force.first #[x, b]), ← mkLambdaFVars #[x] (← mkAppOptM ``below_first #[none, none, none, none, f, h, x]))
partial def method (c : Name) : R (Expr × Expr) := do
  if let some r := (← get).copies.find? c then return r
  let some (.defnInfo d) := (← getEnv).find? c | throwError "no code of {c}"
  let r ← lambdaTelescope d.value fun xs b => do
    let (b', h) ← ending b
    let copy ← mkAuxDefinition (← mkAuxDeclName `_runs) (← inferType d.value) (← mkLambdaFVars xs b') (compile := false)
    let claim ← mkForallFVars xs (← mkAppM ``Below #[mkAppN copy xs, mkAppN (.const c []) xs])
    return (copy, ← mkAuxTheorem claim (← mkLambdaFVars xs h))
  modify fun s => { s with copies := s.copies.insert c r }
  return r
end

/-- A value that the claim is about, how many it can be, and why. -/
structure Few where
  value : Expr
  count : Nat
  proof : Expr
  /-- The first one, and whether it is read with a sign, when limits are given. -/
  low : Option (Int × Bool) := none

/-- The value with this number. -/
def Few.nth (f : Few) (w i : Expr) : MetaM Expr := match f.low with
  | none => mkAppM ``BitVec.ofNat #[w, i]
  | some (low, false) => do mkAppM ``BitVec.ofNat #[w, ← mkAppM ``HAdd.hAdd #[mkNatLit low.toNat, i]]
  | some (low, true) => do mkAppM ``BitVec.ofInt #[w, ← mkAppM ``HAdd.hAdd #[toExpr low, ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, i]]]

def literal? (e : Expr) : MetaM (Option Nat) := do return (← getBitVecValue? e).map (·.2.toNat)

/-- The values between the limits that are given for `x`. -/
def limited (known : Array Expr) (x : Expr) (limit : Nat) : MetaM (Option Few) := do
  let .app (.const ``BitVec _) w ← whnfR (← inferType x) | return none
  let some w' ← getNatValue? w | return none
  if w' == 0 then return none
  let mut sign := false
  let mut (low, high) : Option Int × Option Int := (none, none)
  for h in known do
    let some (a, b, strict) := comparison? (← instantiateMVars (← inferType h)) | continue
    let d : Int := if strict then 1 else 0
    if let (some n, some s) := (← number? a, reading? x b) then sign := s; low := some (max (n + d) (low.getD (n + d)))
    if let (some s, some n) := (reading? x a, ← number? b) then sign := s; high := some (min (n - d) (high.getD (n - d)))
  if low.isNone && high.isNone then return none
  let (least, most) : Int × Int := if sign then (-2 ^ (w' - 1), 2 ^ (w' - 1) - 1) else (0, 2 ^ w' - 1)
  let start := max least (low.getD least); let count := (min most (high.getD most) - start + 1).toNat
  if count > limit then return none
  let (y, first) ← if sign then pure (← mkAppM ``BitVec.toInt #[x], toExpr start) else pure (← mkAppM ``BitVec.toNat #[x], mkNatLit start.toNat)
  let n ← if sign then mkAppOptM ``Nat.cast #[mkConst ``Int, none, mkNatLit count] else pure (mkNatLit count)
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkAnd (← mkLE first y) (← mkLt y (← mkAppM ``HAdd.hAdd #[first, n])))
  let range ← if sign then pure [← mkAppOptM ``BitVec.le_toInt #[none, x], ← mkAppOptM ``BitVec.toInt_lt #[none, x]] else pure [← mkAppM ``BitVec.isLt #[x]]
  for g in ← goal.mvarId!.apply (mkConst ``And.intro) do
    let some g ← g.falseOrByContra | continue
    g.withContext do Lean.Elab.Tactic.Omega.omega (range ++ (← getLocalHyps).toList) g
  return some { value := x, count, proof := ← instantiateMVars goal, low := some (start, sign) }
where
  comparison? (t : Expr) : Option (Expr × Expr × Bool) :=
    if t.isAppOfArity ``LE.le 4 then some (t.getArg! 2, t.getArg! 3, false) else if t.isAppOfArity ``LT.lt 4 then some (t.getArg! 2, t.getArg! 3, true)
    else if t.isAppOfArity ``GE.ge 4 then some (t.getArg! 3, t.getArg! 2, false) else if t.isAppOfArity ``GT.gt 4 then some (t.getArg! 3, t.getArg! 2, true) else none
  number? (e : Expr) : MetaM (Option Int) := do
    if let some n ← getIntValue? e then return some n
    return (← getNatValue? e).map Int.ofNat
  reading? (x e : Expr) : Option Bool :=
    let e := if e.isAppOfArity ``Nat.cast 3 then e.appArg! else e
    if e.isAppOfArity ``BitVec.toInt 2 && e.appArg! == x then some true else if e.isAppOfArity ``BitVec.toNat 2 && e.appArg! == x then some false else none

/-- The rest of `x` after a division by a small number, where the claim asks for nothing else of `x`. -/
def few (claim x : Expr) (limit : Nat) : MetaM (Option Few) := do
  let mut found : Option Few := none
  for t in ← rests claim x do
    let some n ← literal? t.appArg! | continue
    if n == 0 || n > limit then continue
    let n' := mkNatLit n
    let same ← mkEqRefl n'
    let some_ ← mkDecideProof (← mkLt (mkNatLit 0) n')
    let left := t.appFn!.appArg!
    let proof ←
      if t.isAppOf ``HMod.hMod then mkAppOptM ``small_umod #[none, left, t.appArg!, n', same, some_]
      else
        if !left.isAppOfArity ``BitVec.setWidth 3 then continue
        let (v, w) := (left.getArg! 0, left.getArg! 1)
        let some v' ← getNatValue? v | continue
        let some w' ← getNatValue? w | continue
        if v' ≥ w' || 2 * n ≥ 2 ^ w' then continue
        let pow ← mkAppM ``HPow.hPow #[mkNatLit 2, w]
        mkAppOptM ``small_srem #[none, none, left.appArg!, t.appArg!, n', same, some_, ← mkDecideProof (← mkLt v w), ← mkDecideProof (← mkLt (← mkAppM ``HMul.hMul #[mkNatLit 2, n']) pow)]
    if (claim.replace fun e => if e == t then some (mkConst ``True) else none).containsFVar x.fvarId! then continue
    if found.all (n < ·.count) then found := some { value := t, count := n, proof }
  if found.isSome then return found
  let .app (.const ``BitVec _) w ← whnfR (← inferType x) | return none
  let some w' ← getNatValue? w | return none
  if w' > 16 || 2 ^ w' > limit then return none
  let n := mkNatLit (2 ^ w')
  return some { value := x, count := 2 ^ w', proof := ← mkAppOptM ``small_width #[w, n, x, ← mkEqRefl n] }
where
  rests (claim x : Expr) : MetaM (Array Expr) := do
    let out ← IO.mkRef #[]
    claim.forEach' fun t => do
      if !t.containsFVar x.fvarId! then return false
      if (t.isAppOfArity ``BitVec.srem 3 || t.isAppOfArity ``HMod.hMod 6) && !t.hasLooseBVars then out.modify fun out => if out.contains t then out else out.push t
      return true
    out.get

/-- `p` for all values from the one with this number on, with the ones before it as they are. -/
partial def ofAll (values : Array (Expr × Option Few)) (p : Expr) (i : Nat) (args : Array Expr) : MetaM Expr := do
  let some (x, f) := values[i]? | return p.beta args
  match f with
  | none => mkAppM ``Bool.and #[← ofAll values p (i + 1) (args.push (mkConst ``false)), ← ofAll values p (i + 1) (args.push (mkConst ``true))]
  | some f =>
    let w := (← inferType x).appArg!
    let q ← withLocalDeclD `x (← inferType x) fun y => do mkLambdaFVars #[y] (← ofAll values p (i + 1) (args.push y))
    let q ← if f.low.isNone then withLocalDeclD `i (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (q.beta #[← f.nth w n])
      else withLocalDeclD `i (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (← mkAppM ``Force.first #[← f.nth w n, q])
    return mkApp2 (mkConst ``allBelow) q (mkNatLit f.count)

/-- Runs the method for every input when there are at most so many, and the first runs say that all of them take at most so much work. -/
def allInputs (type : Expr) (known : Array Expr) (limit work : Nat) : MetaM Expr := do
  let some (_, left, right) := type.eq? | throwError "not an equation"
  if !right.isAppOfArity ``Outcome.value 2 || !right.appArg!.isConstOf ``true then throwError "not a claim that something is true"
  let .const c _ := left.getAppFn | throwError "not a method"
  let some (.defnInfo d) := (← getEnv).find? c | throwError "no code of {c}"
  let claim := (d.value.beta left.getAppArgs).headBeta
  -- What the claim is about.
  let mut values : Array (Expr × Option Few) := #[]
  let mut count := 1
  for x in (← getLCtx).getFVars do
    if !claim.containsFVar x.fvarId! then continue
    if (← inferType x).isConstOf ``Bool then values := values.push (x, none); count := 2 * count; continue
    let f ← match ← limited known x (limit / count), ← few claim x (limit / count) with
      | some f, some g => pure (if g.count < f.count then g else f)
      | some f, none | none, some f => pure f
      | none, none => throwError "too many values of {x}"
    values := values.push (f.value, some f); count := count * f.count
  if count > limit then throwError "{count} inputs"
  let ((copy, below), _) ← (ending claim).run {}
  let copy := mkApp (mkConst ``isTrue) copy
  let types ← values.mapM fun (x, _) => inferType x
  let decls := (types.mapIdx fun i t => (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => pure t))
  withLocalDeclsD decls fun xs => do
    let over (e : Expr) : Expr := e.replace fun t => (values.findIdx? (·.1 == t)).map (xs[·]!)
    let mut asked := over copy
    let mut conditions := #[]
    for h in known do
      let t := over (← instantiateMVars (← inferType h))
      if (← isProp t) && !(← mkLambdaFVars xs t).hasFVar then if (← synthInstance? (mkApp (mkConst ``Decidable) t)).isSome then
        asked ← mkAppM ``where_ #[t, asked]; conditions := conditions.push h
    let p ← mkLambdaFVars xs asked
    if p.hasFVar then throwError "not about these values alone"
    -- A few of them first, and then more, which says what one more costs.
    let some_ (from_ to : Nat) : MetaM Nat := do
      let start ← IO.getNumHeartbeats
      let mut all := mkConst ``true
      for k in [from_:to] do
        let mut n := k * (count / 64) + k % 7; let mut args := #[]
        for (x, f) in values do
          match f with
          | none => args := args.push (mkConst (if n % 2 == 0 then ``false else ``true)); n := n / 2
          | some f => args := args.push (← f.nth (← inferType x).appArg! (mkNatLit (n % f.count))); n := n / f.count
        all := mkApp2 (mkConst ``and) (p.beta args) all
      match Kernel.whnf (← getEnv) {} all with
      | .ok r => if !r.isConstOf ``true then throwError "one of the runs gives {r}"
      | .error _ => throwError "one of the runs went wrong"
      return (← IO.getNumHeartbeats) - start
    let one ← some_ 0 1
    let ten ← some_ 1 11
    let each := (ten - one) / 9
    if each / 1000 * count > work then throwError "{count} runs are too much work, each is {each / 1000}"
    let all ← mkEq (← ofAll values p 0 #[]) (mkConst ``true)
    let mut proof ← mkAuxTheorem all (← mkEqRefl (mkConst ``true))
    -- Back to the values of the claim, one after the other.
    let mut args := #[]
    for (x, f) in values, i in [0:values.size] do
      let q ← withLocalDeclD `x (← inferType x) fun y => do mkLambdaFVars #[y] (← ofAll values p (i + 1) (args.push y))
      proof ← match f with
        | none => mkAppOptM ``both_values #[q, proof, x]
        | some f => match f.low with
          | none => mkAppOptM ``all_values #[none, q, mkNatLit f.count, proof, x, f.proof]
          | some (low, true) => mkAppOptM ``between #[none, q, mkNatLit f.count, toExpr low, proof, x, f.proof]
          | some (low, false) => mkAppOptM ``between' #[none, q, mkNatLit f.count, mkNatLit low.toNat, proof, x, f.proof]
      args := args.push x
    for h in conditions.reverse do proof ← mkAppM ``where_holds #[proof, h]
    mkExpectedTypeHint (← mkAppM ``of_below #[below, proof]) type
end Dotnet.Runs

open Lean Meta Elab Tactic
namespace Dotnet.Walk
register_option Dotnet.walk.rounds : Bool := { defValue := false, descr := "prove loops by induction at once, without following them round by round first" }
register_option Dotnet.walk.limit : Nat := { defValue := 900000, descr := "how many steps, in thousands, one way through a method may take" }
register_option Dotnet.walk.show : Bool := { defValue := false, descr := "print every question of `by_its_walk` with its time" }

/-- A name for a value. As a theorem, because Lean puts the value back in its place when a function is applied to it directly, and the proof grows with every name. -/
theorem name_on {α : Sort u} {G : Prop} (v : α) (rest : ∀ s, s = v → G) : G := rest v rfl
/-- A proof that is used more than once. -/
theorem keep_on {P G : Prop} (h : P) (rest : P → G) : G := rest h
theorem split_on {c G : Prop} (yes : c → G) (no : ¬c → G) : G := (Classical.em c).elim yes no
theorem cond_yes {α : Sort _} {b : Bool} {x y : α} (h : b = true) : _root_.cond b x y = x := by rw [h]; rfl
theorem cond_no {α : Sort _} {b : Bool} {x y : α} (h : ¬b = true) : _root_.cond b x y = y := by rw [Bool.not_eq_true] at h; rw [h]; rfl
theorem and_is {a b : Bool} {P Q : Prop} (h : (a = true) ↔ P) (k : (b = true) ↔ Q) : ((a && b) = true) ↔ P ∧ Q := by rw [Bool.and_eq_true, h, k]
theorem or_is {a b : Bool} {P Q : Prop} (h : (a = true) ↔ P) (k : (b = true) ↔ Q) : ((a || b) = true) ↔ P ∨ Q := by rw [Bool.or_eq_true, h, k]
theorem not_is {a : Bool} {P : Prop} (h : (a = true) ↔ P) : ((!a) = true) ↔ ¬P := by rw [← h]; cases a <;> simp
theorem decide_is {p P : Prop} [Decidable p] (h : p ↔ P) : (decide p = true) ↔ P := by rw [decide_eq_true_eq, h]
theorem xor_is {a b : Bool} {P Q : Prop} (h : (a = true) ↔ P) (k : (b = true) ↔ Q) : ((a ^^ b) = true) ↔ ¬(P ↔ Q) := by rw [← h, ← k]; cases a <;> cases b <;> simp
theorem same_is {a b : Bool} {P Q : Prop} (h : (a = true) ↔ P) (k : (b = true) ↔ Q) : (a = b) ↔ (P ↔ Q) := by rw [← h, ← k]; cases a <;> cases b <;> simp
theorem beq_is {a b : Bool} {P Q : Prop} (h : (a = true) ↔ P) (k : (b = true) ↔ Q) : ((a == b) = true) ↔ (P ↔ Q) := by rw [← h, ← k]; cases a <;> cases b <;> simp
theorem false_is {a : Bool} {P : Prop} (h : (a = true) ↔ P) : (a = false) ↔ ¬P := by rw [← h]; cases a <;> simp
theorem yes_is {p : Prop} (h : p) : p ↔ True := ⟨fun _ => trivial, fun _ => h⟩
theorem no_is {p : Prop} (h : ¬p) : p ↔ False := ⟨h, False.elim⟩
theorem not_prop {p P : Prop} (h : p ↔ P) : ¬p ↔ ¬P := not_congr h
theorem ends {x : Outcome Bool} {b : Bool} {P : Prop} (e : x = .value b) (h : (b = true) ↔ P) (p : P) : x = .value true := by rw [e, h.mpr p]
theorem ends_if {α : Type} {x : Outcome α} {a : α} {c : α → Prop} (e : x = .value a) (h : c a) : x.ifReturns c := by rw [e]; exact h
theorem ends_in {α : Type} {x : Outcome α} {a : α} {c : α → Prop} (e : x = .value a) (h : c a) : x.returns c := by rw [e]; exact h
theorem throws_if {α : Type} {x : Outcome α} {t : Exn} {c : α → Prop} (e : x = .throws t) : x.ifReturns c := by rw [e]; exact trivial
theorem unfinished_if {α : Type} {x : Outcome α} {c : α → Prop} (e : x = .unfinished) : x.ifReturns c := by rw [e]; exact trivial
theorem ends_as {α : Type} {x y : Outcome α} {a b : α} (e : x = .value a) (k : y = .value b) (h : a = b) : x = y := by rw [e, k, h]
theorem throws_as {α : Type} {x y : Outcome α} {t u : Exn} (e : x = .throws t) (k : y = .throws u) (h : t = u) : x = y := by rw [e, k, h]
/-- An answer that nothing is known of: a value, an exception, or no end. -/
theorem each_answer {α : Type} (x : Outcome α) {G : Prop} (v : ∀ a, x = .value a → G) (t : ∀ e, x = .throws e → G) (u : x = .unfinished → G) : G := by
  cases x with | value a => exact v a rfl | throws e => exact t e rfl | unfinished => exact u rfl
theorem holds {c P : Prop} (h : c ↔ P) (p : P) : c := h.mpr p
theorem via {α : Sort _} {x y z : α} (h : x = y) (k : y = z) : x = z := h.trans k
theorem bind_value {α β : Type} (v : α) (f : α → Outcome β) : (Outcome.value v).bind f = f v := rfl
theorem bind_throws {α β : Type} (e : Exn) (f : α → Outcome β) : (Outcome.throws e : Outcome α).bind f = .throws e := rfl
theorem bind_unfinished {α β : Type} (f : α → Outcome β) : (Outcome.unfinished : Outcome α).bind f = .unfinished := rfl
theorem bind_same {α β : Type} {x y : Outcome α} (h : x = y) (f : α → Outcome β) : x.bind f = y.bind f := by rw [h]
theorem s_same {w : Nat} {x y : BitVec w} {a : Int} (h : x = y) (k : y.toInt = a) : x.toInt = a := by rw [h, k]
theorem u_same {w : Nat} {x y : BitVec w} {a : Int} (h : x = y) (k : (y.toNat : Int) = a) : (x.toNat : Int) = a := by rw [h, k]
theorem not_true_is {p : Prop} (h : p ↔ ¬True) : p ↔ False := h.trans (by simp)
theorem not_false_is {p : Prop} (h : p ↔ ¬False) : p ↔ True := h.trans (by simp)
theorem not_not_is {p P : Prop} (h : p ↔ ¬¬P) : p ↔ P := h.trans Classical.not_not
theorem true_and_is {p Q : Prop} (h : p ↔ True ∧ Q) : p ↔ Q := h.trans (by simp)
theorem and_true_is {p P : Prop} (h : p ↔ P ∧ True) : p ↔ P := h.trans (by simp)
theorem false_and_is {p Q : Prop} (h : p ↔ False ∧ Q) : p ↔ False := h.trans (by simp)
theorem and_false_is {p P : Prop} (h : p ↔ P ∧ False) : p ↔ False := h.trans (by simp)
theorem true_or_is {p Q : Prop} (h : p ↔ True ∨ Q) : p ↔ True := h.trans (by simp)
theorem or_true_is {p P : Prop} (h : p ↔ P ∨ True) : p ↔ True := h.trans (by simp)
theorem false_or_is {p Q : Prop} (h : p ↔ False ∨ Q) : p ↔ Q := h.trans (by simp)
theorem or_false_is {p P : Prop} (h : p ↔ P ∨ False) : p ↔ P := h.trans (by simp)
theorem true_iff_is {p Q : Prop} (h : p ↔ (True ↔ Q)) : p ↔ Q := h.trans (by simp)
theorem iff_true_is {p P : Prop} (h : p ↔ (P ↔ True)) : p ↔ P := h.trans (by simp)
theorem false_iff_is {p Q : Prop} (h : p ↔ (False ↔ Q)) : p ↔ ¬Q := h.trans (by simp)
theorem iff_false_is {p P : Prop} (h : p ↔ (P ↔ False)) : p ↔ ¬P := h.trans (by simp)
/-- How far `r` has come on the way from `a` to `b`. -/
def clip (a b r : Int) : Int := if r ≤ a then 0 else if r ≤ b then r - a else b - a
theorem clip_is {a b r s : Int} (h : s = clip a b r) (_ : a ≤ b) : r ≤ a ∧ s = 0 ∨ (a + 1 ≤ r ∧ r ≤ b) ∧ s = r - a ∨ b + 1 ≤ r ∧ s = b - a := by
  unfold clip at h; split at h <;> (try split at h) <;> omega
theorem clip_from {a b r s : Int} (h : s = clip a b r) (_ : a ≤ b) (_ : a ≤ r) : r ≤ b ∧ s = r - a ∨ b + 1 ≤ r ∧ s = b - a := by
  unfold clip at h; split at h <;> (try split at h) <;> omega
theorem clip_low {a b r s : Int} (h : s = clip a b r) (_ : a ≤ b) : 0 ≤ s := by unfold clip at h; split at h <;> (try split at h) <;> omega
theorem clip_high {a b r s : Int} (h : s = clip a b r) (_ : a ≤ b) : s ≤ b - a := by unfold clip at h; split at h <;> (try split at h) <;> omega
theorem loop_next {σ α : Type} {round : σ → Outcome (Step σ α)} {s t : σ} (h : round s = .value (.next t)) : loop round s = loop round t := by rw [loop_eq, h]; rfl
theorem loop_done {σ α : Type} {round : σ → Outcome (Step σ α)} {s : σ} {a : α} (h : round s = .value (.done a)) : loop round s = .value a := by rw [loop_eq, h]; rfl
theorem loop_throws {σ α : Type} {round : σ → Outcome (Step σ α)} {s : σ} {e : Exn} (h : round s = .throws e) : loop round s = .throws e := by rw [loop_eq, h]; rfl
theorem looked_up {α : Type} {t : Array α} {i k : Nat} {d v : α} (h : (i : Int) = (k : Int)) (hv : t.getD k d = v) : t.getD i d = v := by rw [Int.ofNat.inj h, hv]
theorem size_replicated {α : Type} {t : Array α} {n : Nat} {v : α} {a : Int} (h : t = Array.replicate n v) (k : (n : Int) = a) : (t.size : Int) = a := by rw [h, Array.size_replicate, k]
theorem size_table {α : Type u} {A B : Array α} {n : Nat} (h : A = B) (k : B.size = n) : (A.size : Int) = n := by rw [h, k]
theorem size_written {α : Type} {t u : Array α} {i : Nat} {v : α} {a : Int} (h : t = u.setIfInBounds i v) (k : (u.size : Int) = a) : (t.size : Int) = a := by rw [h, Array.size_setIfInBounds, k]
theorem size_copied {α : Type} {t source into : Array α} {start place count : Nat} {s p n x y : Int} (h : t = copy source start into place count) (hs : (start : Int) = s) (hp : (place : Int) = p) (hn : (count : Int) = n)
    (hx : (source.size : Int) = x) (hy : (into.size : Int) = y) (from_ : s + n ≤ x) (to : p + n ≤ y) : (t.size : Int) = y := by rw [h, size_copy _ _ _ _ _ (by omega) (by omega), hy]
theorem read_written {α : Type} {t u : Array α} {i j : Nat} {v d : α} {a b c : Int} (h : t = u.setIfInBounds j v) (hi : (i : Int) = a) (hj : (j : Int) = b) (hc : (u.size : Int) = c) (same : a = b) (inside : b < c) : t.getD i d = v := by
  have e : i = j := by omega
  have l : j < u.size := by omega
  subst e; simp [h, Array.getD_eq_getD_getElem?, l]
theorem read_beside {α : Type} {t u : Array α} {i j : Nat} {v d : α} {a b : Int} (h : t = u.setIfInBounds j v) (hi : (i : Int) = a) (hj : (j : Int) = b) (other : ¬a = b) : t.getD i d = u.getD i d := by
  have e : j ≠ i := by omega
  simp [h, Array.getD_eq_getD_getElem?, e]
theorem read_copied {α : Type} {t source into : Array α} {start place count i : Nat} {d : α} {s p n x y a : Int} (h : t = copy source start into place count) (hs : (start : Int) = s) (hp : (place : Int) = p) (hn : (count : Int) = n)
    (hx : (source.size : Int) = x) (hy : (into.size : Int) = y) (from_ : s + n ≤ x) (to : p + n ≤ y) (hi : (i : Int) = a) (low : p ≤ a) (high : a < p + n) : t.getD i d = source.getD (start + (i - place)) d := by
  rw [h]; exact getD_copy_inside _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem read_not_copied {α : Type} {t source into : Array α} {start place count i : Nat} {d : α} {s p n x y a : Int} (h : t = copy source start into place count) (hs : (start : Int) = s) (hp : (place : Int) = p) (hn : (count : Int) = n)
    (hx : (source.size : Int) = x) (hy : (into.size : Int) = y) (from_ : s + n ≤ x) (to : p + n ≤ y) (hi : (i : Int) = a) (outside : a < p ∨ p + n ≤ a) : t.getD i d = into.getD i d := by
  rw [h]; exact getD_copy_outside _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
theorem read_replicated {α : Type} {t : Array α} {n i : Nat} {v d : α} {a b : Int} (h : t = Array.replicate n v) (hi : (i : Int) = a) (hn : (n : Int) = b) (inside : a < b) : t.getD i d = v := by
  have l : i < n := by omega
  simp [h, Array.getD_eq_getD_getElem?, l]
theorem read_pushed {α : Type} {t u : Array α} {i : Nat} {v d : α} {a b : Int} (h : t = u.push v) (hi : (i : Int) = a) (hc : (u.size : Int) = b) (last : a = b) : t.getD i d = v := by
  have e : i = u.size := by omega
  simp [h, Array.getD_eq_getD_getElem?, e]
theorem read_not_pushed {α : Type} {t u : Array α} {i : Nat} {v d : α} {a b : Int} (h : t = u.push v) (hi : (i : Int) = a) (hc : (u.size : Int) = b) (other : ¬a = b) : t.getD i d = u.getD i d := by
  have e : i ≠ u.size := by omega
  simp [h, Array.getD_eq_getD_getElem?, Array.getElem?_push, e]
theorem nat_add_is {m n : Nat} {a b : Int} (h : (m : Int) = a) (k : (n : Int) = b) : ((m + n : Nat) : Int) = a + b := by omega
theorem nat_sub_is {m n : Nat} {a b : Int} (h : (m : Int) = a) (k : (n : Int) = b) (l : b ≤ a) : ((m - n : Nat) : Int) = a - b := by omega
theorem size_least {α : Type} {t : Array α} {s : Int} (h : s = (t.size : Int)) : 0 ≤ s := by rw [h]; exact Int.natCast_nonneg _
theorem size_most {α : Type} {t : Array α} {s : Int} {k : Nat} (h : s = (t.size : Int)) (l : t.size < k) : s < (k : Int) := by rw [h]; exact Int.ofNat_lt.mpr l
theorem size_same {α : Type} {t u : Array α} {s : Int} (h : t = u) (k : s = (u.size : Int)) : (t.size : Int) = s := by rw [h, k]
theorem size_pushed {α : Type} {t u : Array α} {v : α} {a : Int} (h : t = u.push v) (k : (u.size : Int) = a) : (t.size : Int) = a + 1 := by rw [h, Array.size_push, Int.natCast_add, k]; rfl
theorem u_ofNat {w M n : Nat} {a : Int} (hM : 2 ^ w = 2 * M) (h : (n : Int) = a) (k : a < 2 * (M : Int)) : ((BitVec.ofNat w n).toNat : Int) = a := by
  rw [BitVec.toNat_ofNat, hM, Nat.mod_eq_of_lt (by omega), h]
theorem nat_lt_is {m n : Nat} {a b : Int} (h : (m : Int) = a) (k : (n : Int) = b) : m < n ↔ a < b := by omega
theorem nat_le_is {m n : Nat} {a b : Int} (h : (m : Int) = a) (k : (n : Int) = b) : m ≤ n ↔ a ≤ b := by omega
theorem nat_eq_is {m n : Nat} {a b : Int} (h : (m : Int) = a) (k : (n : Int) = b) : m = n ↔ a = b := by omega
def sOf (w : Nat) (a : Int) : Int := (BitVec.ofInt w a).toInt
def uOf (w : Nat) (a : Int) : Int := ((BitVec.ofInt w a).toNat : Int)
def andZ (a b : Int) : Int := ((a.toNat &&& b.toNat : Nat) : Int)
def orZ (a b : Int) : Int := ((a.toNat ||| b.toNat : Nat) : Int)
def xorZ (a b : Int) : Int := ((a.toNat ^^^ b.toNat : Nat) : Int)
theorem is_sOf {w : Nat} {x : BitVec w} {a : Int} (h : (x.toNat : Int) = a) : x.toInt = sOf w a := by rw [sOf, ← h, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem is_uOf {w : Nat} {x : BitVec w} {a : Int} (h : x.toInt = a) : (x.toNat : Int) = uOf w a := by rw [uOf, ← h, BitVec.ofInt_toInt]
theorem is_andZ {w : Nat} {x y : BitVec w} {a b : Int} (h : (x.toNat : Int) = a) (k : (y.toNat : Int) = b) : ((x &&& y).toNat : Int) = andZ a b := by rw [andZ, ← h, ← k, BitVec.toNat_and, Int.toNat_natCast, Int.toNat_natCast]
theorem is_orZ {w : Nat} {x y : BitVec w} {a b : Int} (h : (x.toNat : Int) = a) (k : (y.toNat : Int) = b) : ((x ||| y).toNat : Int) = orZ a b := by rw [orZ, ← h, ← k, BitVec.toNat_or, Int.toNat_natCast, Int.toNat_natCast]
theorem is_xorZ {w : Nat} {x y : BitVec w} {a b : Int} (h : (x.toNat : Int) = a) (k : (y.toNat : Int) = b) : ((x ^^^ y).toNat : Int) = xorZ a b := by rw [xorZ, ← h, ← k, BitVec.toNat_xor, Int.toNat_natCast, Int.toNat_natCast]
theorem of_no {P c : Prop} (h : c ↔ P) (k : ¬P) : ¬c := fun x => k (h.mp x)

/-- A number of fixed size as a plain one: `val` is a variable or a literal, and `is` proves that it is the value. -/
structure Num where
  val : Expr
  is : Expr
  /-- Nothing is known of how it came about. -/
  atom : Bool := false
  /-- More could be said if more were known: a calculation that may have wrapped around. -/
  loose : Bool := false
  deriving Inhabited
structure Limits where
  lo : Int
  hi : Int
  low : Expr
  high : Expr
  deriving Inhabited
/-- How many examples run along. -/
def many : Nat := 1200
/-- An induction on the rounds of a loop. -/
structure Cut where
  /-- One round, as a function of the variables. -/
  round : Expr
  /-- What is claimed of what the loop gives, with everything that comes after it. -/
  claim : Expr
  /-- What holds before every round: how it is called, and as a function of the variables. -/
  holds : Array (String × Expr)
  /-- What gets smaller, as a function of the variables. -/
  measure : Expr
  /-- The variables that the round began with. -/
  here : Expr
  /-- That the claim is true after a later round. -/
  later : Expr
  /-- How often the loop went on without getting smaller. -/
  turns : Nat := 0
  /-- Whether something else may get smaller instead. -/
  others : Bool := false
  deriving Inhabited
structure State where
  goal : MVarId
  /-- Whether loops are proved by induction where the number of their rounds is not known. -/
  byRounds : Bool := false
  cuts : Array Cut := #[]
  /-- Loops that go on for one more round, and those that are followed to their end. -/
  rolled : Array Expr := #[]
  followed : Std.HashSet Expr := {}
  /-- What did not hold after a round: of which induction, and how it is called. -/
  weak : Option (Nat × Array String) := none
  signed : Std.HashMap Expr Num := {}
  unsigned : Std.HashMap Expr Num := {}
  limits : Std.HashMap Expr Limits := {}
  known : Std.HashMap Expr (Bool × Expr) := {}
  facts : Array Expr := #[]
  /-- The variables in each fact. -/
  about : Std.HashMap Expr (Array FVarId) := {}
  /-- A number that is described together with this one: the rest of a division. -/
  beside : Std.HashMap FVarId FVarId := {}
  quotients : Std.HashMap (Bool × Expr × Expr) (Expr × Expr × Expr × Expr) := {}
  products : Std.HashMap (Expr × Expr) (Expr × Expr) := {}
  sums : Std.HashMap Expr (Bool × Expr × Expr × Expr) := {}
  want : Option Expr := none
  /-- Which product a name stands for. -/
  parts : Std.HashMap Expr (Expr × Expr × Expr) := {}
  /-- Of what a name is the quotient, by which number, and the proof. -/
  halves : Std.HashMap Expr (Expr × Int × Expr) := {}
  /-- Quotients of quotients that are being looked for. -/
  dividing : Array (Expr × Int) := #[]
  /-- The sum that a name stands for, and the proof. -/
  sums' : Std.HashMap Expr (Expr × Expr) := {}
  /-- Quotient and rest by a plain number, rounded down, and `v = d * q + r`. -/
  whole : Std.HashMap (Expr × Int) (Expr × Expr × Expr × Expr × Expr) := {}
  asked : Nat := 0
  names : Std.HashMap Expr (Expr × Expr) := {}
  /-- Names that stand for another one, or for a plain number: the name, what it is equal to, and the proof. -/
  equal : Std.HashMap Expr (Expr × Expr) := {}
  /-- The facts by what they say. -/
  said : Std.HashMap Expr Expr := {}
  loose : Nat := 0
  rounds : Nat := 0
  /-- How many rounds of loops are followed. -/
  most : Nat := 300
  /-- Year, month and day of which the method made a date. -/
  composed : Array (Expr × Expr × Expr) := #[]
  /-- Days whose date is being looked for. -/
  busy : Array Expr := #[]
  /-- What was learned from questions, oldest first. -/
  learned : Array Expr := #[]
  /-- What is assumed on the way: the conditions of the method and of the claim. -/
  path : Array Expr := #[]
  /-- Calls that nothing says anything about, with what they gave on this way. -/
  answers : Std.HashMap Expr (Expr × Expr) := {}
  /-- Short names for values of the method: the value, its name, and `name = value`. -/
  shorts : Std.HashMap Expr (Expr × Expr) := {}
  /-- What a short name stands for, and the proof. -/
  longs : Std.HashMap Expr (Expr × Expr) := {}
  /-- Example values: for each name what it is in each example. -/
  values : Std.HashMap FVarId (Array Int) := {}
  /-- The names with example values and what they stand for, oldest first. -/
  made : Array (FVarId × Expr) := #[]
  /-- Examples for values of fixed size that come from outside. -/
  given : Std.HashMap Expr (Array Nat) := {}
  /-- The same for the values that the claim is about, with their widths. -/
  inputs : Std.HashMap Expr (Nat × Array Nat) := {}
  /-- Whether some value in the examples is a guess and not calculated. -/
  vague : Bool := false
  /-- The examples in which everything known so far is true. -/
  alive : Array Nat := Array.range many
  /-- The last examples that lived: where none is left they still say which answer is the likely one. -/
  near : Array Nat := Array.range many
  random : StdGen := mkStdGen 7
  /-- Days with their dates: the day, and year, month and day each with its proof. -/
  dates : Array (Expr × Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  /-- Points in time of which the day has been looked at. -/
  timed : Array Expr := #[]
  /-- Quotients towards zero of which the sign of the number was taken into account: number and divisor. -/
  rounded : Array (Expr × Expr) := #[]
  /-- Questions without an answer, each with the facts it was asked from and how far the search went. -/
  failed : Std.HashMap Expr (Array Expr × Nat × Nat) := {}
  /-- Days before a month: leap year or not, the month, the name and its proof. -/
  months : Array (Bool × Expr × Expr × Expr) := #[]
  /-- Years of dates: the year, what comes from it (`y a b e r4 r16 r25`), and the proofs. -/
  years : Array (Expr × Array Expr × Array Expr) := #[]
  /-- Months of which the relation is noted. -/
  paired : Array (Expr × Expr) := #[]
  /-- Common divisors: the name, the two numbers, and `name = gcdZ x y`. -/
  commons : Array (Expr × Expr × Expr × Expr) := #[]
  /-- What is left of a number when it is divided by the common divisor with another one: the name, that divisor, the number and `x = g * p`, and the same for the other one. -/
  shares : Array (Expr × Expr × (Expr × Expr) × (Expr × Expr × Expr)) := #[]
  work : Nat := 1500
  heads : Std.HashMap Expr (Expr × Option Expr) := {}
  /-- Methods with loops that end after some rounds, to run examples: the environment that has them, and their names. Nothing of it gets into a proof. -/
  runner : Option (Environment × NameMap Name) := none
abbrev W := StateRefT State MetaM

def inGoal {α : Type} (x : W α) : W α := do (← get).goal.withContext x
def int : Expr := mkConst ``Int
def lit (n : Int) : Expr := toExpr n
def natLit (n : Nat) : Expr := toExpr n
def refl (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (natLit n)
/-- `2 ^ w = 2 * M` by calculation. -/
def half (w : Nat) : MetaM (Expr × Int) := do
  let M := 2 ^ (w - 1)
  let claim ← mkEq (← mkAppM ``HPow.hPow #[natLit 2, natLit w]) (← mkAppM ``HMul.hMul #[natLit 2, natLit M])
  return (← mkExpectedTypeHint (refl (2 * M)) claim, (M : Nat))
def power (k : Nat) : MetaM Expr := do
  mkExpectedTypeHint (refl (2 ^ k)) (← mkEq (← mkAppM ``HPow.hPow #[natLit 2, natLit k]) (natLit (2 ^ k)))

def show_ (text : Unit → MetaM MessageData) : MetaM Unit := do if Dotnet.walk.show.get (← getOptions) then
  let line ← (← addMessageContext (← text ())).toString
  IO.eprintln s!"{(← IO.monoMsNow) % 1000000} {line}"
/-- A claim without variables, by calculation. -/
def decided (claim : Expr) : MetaM (Option (Option Expr)) := do
  let some i ← synthInstance? (mkApp (mkConst ``Decidable) claim) | return none
  let r ← withAtLeastTransparency .default (whnf (mkApp2 (mkConst ``Decidable.decide) claim i))
  if r.isConstOf ``Bool.true then return some (some (← mkDecideProof claim))
  if r.isConstOf ``Bool.false then return some none
  return none
def varsOf (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds
/-! Examples. The method runs along for some fixed numbers. What is wrong in an example that agrees with everything known cannot be proved, so nobody has to be asked. An example is never a reason to believe something. -/

/-- Examples for a value of `w` bits: the ends, small ones, and ones from the whole range. -/
def examples (w : Nat) : W (Array Nat) := do
  let mut r := (← get).random; let mut a : Array Nat := #[]
  for i in [0:many] do
    let (k, r') := randNat r 0 (2 ^ 62); let (m, r'') := randNat r' 0 (2 ^ 62); r := r''
    let n := match i % 6 with | 0 => k % 13 | 1 => 2 ^ w - 1 - k % 13 | 2 => k % 1000 | _ => k + m * 2 ^ 62
    a := a.push (n % 2 ^ w)
  modify fun s => { s with random := r }
  return a
/-- The width of a value of fixed size, and its bits in the example `i`, by calculation from the values that the claim is about. -/
partial def bitsIn (s : State) (i : Nat) (e : Expr) : Option (Nat × Nat) := do
  if e.isFVar then
    if let some (v, _) := s.longs[e]? then return ← bitsIn s i v
    let (w, a) ← s.inputs[e]?; return (w, ← a[i]?)
  let .const f _ := e.getAppFn | none
  let a := e.getAppArgs
  let as (w : Nat) (n : Nat) : Option (Nat × Nat) := some (w, n % 2 ^ w)
  let two (g : {w : Nat} → BitVec w → BitVec w → BitVec w) (x y : Expr) : Option (Nat × Nat) := do
    let (w, n) ← bitsIn s i x; let (_, m) ← bitsIn s i y; return (w, (g (BitVec.ofNat w n) (BitVec.ofNat w m)).toNat)
  let amount (y : Expr) : Option Nat := match y.nat? with | some n => some n | none => (bitsIn s i y).map (·.2)
  match f, a.size with
  | ``BitVec.ofNat, 2 => as (← a[0]!.nat?) (← a[1]!.nat?)
  | ``OfNat.ofNat, 3 => if a[0]!.isAppOfArity ``BitVec 1 then as (← a[0]!.appArg!.nat?) (← a[1]!.rawNatLit?) else none
  | ``HAdd.hAdd, 6 => two (· + ·) a[4]! a[5]!
  | ``HSub.hSub, 6 => two (· - ·) a[4]! a[5]!
  | ``HMul.hMul, 6 => two (· * ·) a[4]! a[5]!
  | ``HDiv.hDiv, 6 => two (· / ·) a[4]! a[5]!
  | ``HMod.hMod, 6 => two (· % ·) a[4]! a[5]!
  | ``HAnd.hAnd, 6 => two (· &&& ·) a[4]! a[5]!
  | ``HOr.hOr, 6 => two (· ||| ·) a[4]! a[5]!
  | ``HXor.hXor, 6 => two (· ^^^ ·) a[4]! a[5]!
  | ``BitVec.sdiv, 3 => two BitVec.sdiv a[1]! a[2]!
  | ``BitVec.srem, 3 => two BitVec.srem a[1]! a[2]!
  | ``Neg.neg, 3 => do let (w, n) ← bitsIn s i a[2]!; as w (2 ^ w - n)
  | ``Complement.complement, 3 => do let (w, n) ← bitsIn s i a[2]!; as w (2 ^ w - 1 - n)
  | ``HShiftLeft.hShiftLeft, 6 => do let (w, n) ← bitsIn s i a[4]!; let k ← amount a[5]!; if k ≥ w then as w 0 else as w (n <<< k)
  | ``HShiftRight.hShiftRight, 6 => do let (w, n) ← bitsIn s i a[4]!; let k ← amount a[5]!; if k ≥ w then as w 0 else as w (n >>> k)
  | ``BitVec.sshiftRight', 4 => do let (w, n) ← bitsIn s i a[2]!; let k ← amount a[3]!; as w ((BitVec.ofNat w n).sshiftRight (min k w)).toNat
  | ``BitVec.setWidth, 3 => do let (_, n) ← bitsIn s i a[2]!; as (← a[1]!.nat?) n
  | ``BitVec.signExtend, 3 => do let (w, n) ← bitsIn s i a[2]!; let v ← a[1]!.nat?; return (v, ((BitVec.ofNat w n).signExtend v).toNat)
  | _, _ => none
/-- The number `e` in the example `i`. -/
partial def inExample (s : State) (i : Nat) (e : Expr) : Option Int := do
  if let .fvar v := e then return ← (← s.values[v]?)[i]?
  let .const f _ := e.getAppFn | none
  let a := e.getAppArgs
  let two (g : Int → Int → Int) (x y : Expr) : Option Int := do return g (← inExample s i x) (← inExample s i y)
  match f, a.size with
  | ``OfNat.ofNat, 3 => a[1]!.rawNatLit?.map Int.ofNat
  | ``Nat.cast, 3 => match a[2]!.nat? with
    | some n => some n
    | none => if a[2]!.isAppOfArity ``BitVec.toNat 2 then do return Int.ofNat (← (← s.given[a[2]!.appArg!]?)[i]?) else none
  | ``BitVec.toInt, 2 => do
    let w ← a[0]!.nat?; let n ← (← s.given[a[1]!]?)[i]?
    return if 2 * n < 2 ^ w then n else n - 2 ^ w
  | ``HAdd.hAdd, 6 => two (· + ·) a[4]! a[5]!
  | ``HSub.hSub, 6 => two (· - ·) a[4]! a[5]!
  | ``HMul.hMul, 6 => two (· * ·) a[4]! a[5]!
  | ``HDiv.hDiv, 6 => two (· / ·) a[4]! a[5]!
  | ``HMod.hMod, 6 => two (· % ·) a[4]! a[5]!
  | ``Neg.neg, 3 => return -(← inExample s i a[2]!)
  | ``Int.tdiv, 2 => two Int.tdiv a[0]! a[1]!
  | ``Int.tmod, 2 => two Int.tmod a[0]! a[1]!
  | ``andZ, 2 => two andZ a[0]! a[1]!
  | ``orZ, 2 => two orZ a[0]! a[1]!
  | ``xorZ, 2 => two xorZ a[0]! a[1]!
  | ``gcdZ, 2 => two gcdZ a[0]! a[1]!
  | ``sOf, 2 => return sOf (← a[0]!.nat?) (← inExample s i a[1]!)
  | ``uOf, 2 => return uOf (← a[0]!.nat?) (← inExample s i a[1]!)
  | ``clip, 3 => return clip (← inExample s i a[0]!) (← inExample s i a[1]!) (← inExample s i a[2]!)
  | ``Calendar.yearZ, 1 => return Calendar.yearZ (← inExample s i a[0]!)
  | ``Calendar.monthZ, 1 => return Calendar.monthZ (← inExample s i a[0]!)
  | ``Calendar.dayZ, 1 => return Calendar.dayZ (← inExample s i a[0]!)
  | ``Calendar.cumZ, 2 => return Calendar.cumZ (a[0]!.isConstOf ``Bool.true) (← inExample s i a[1]!)
  | _, _ => none
/-- Whether a claim is true in the example `i`. -/
partial def trueIn (s : State) (i : Nat) (e : Expr) : Option Bool :=
  let num (g : Int → Int → Bool) (x y : Expr) : Option Bool := do return g (← inExample s i x) (← inExample s i y)
  match_expr e with
  | True => some true
  | False => some false
  | Not p => (trueIn s i p).map (!·)
  | And p q => match trueIn s i p, trueIn s i q with | some false, _ => some false | _, some false => some false | some true, some true => some true | _, _ => none
  | Or p q => match trueIn s i p, trueIn s i q with | some true, _ => some true | _, some true => some true | some false, some false => some false | _, _ => none
  | Iff p q => do return (← trueIn s i p) == (← trueIn s i q)
  | Eq _ x y => num (· == ·) x y
  | Ne _ x y => num (· != ·) x y
  | LE.le _ _ x y => num (decide <| · ≤ ·) x y
  | LT.lt _ _ x y => num (decide <| · < ·) x y
  | _ => if e.isForall && !e.bindingBody!.hasLooseBVars then match trueIn s i e.bindingDomain!, trueIn s i e.bindingBody! with | some false, _ => some true | _, some true => some true | some true, some false => some false | _, _ => none else none
/-- Whether an example that agrees with everything known speaks against the claim. -/
def refuted (claim : Expr) : W Bool := do
  let s ← get
  return s.alive.any fun i => trueIn s i claim == some false
/-- Makes the examples of a value that nothing is calculated from here: calculated where that can be done, and any numbers where not. -/
def give (e : Expr) (w : Nat) : W Unit := do
  if (← get).given.contains e then return
  let input (v : Expr) (w : Nat) : W Unit := do
    unless (← get).inputs.contains v do
      let a ← examples w
      modify fun s => { s with inputs := s.inputs.insert v (w, a) }
  let mut todo := varsOf e
  repeat
    let some v := todo.back? | break
    todo := todo.pop
    if let some (long, _) := (← get).longs[mkFVar v]? then todo := todo ++ varsOf long
    else if let some k ← inGoal (do
        let t ← whnfR (← inferType (mkFVar v)); if t.isAppOfArity ``BitVec 1 then getNatValue? t.appArg! else return none) then input (mkFVar v) k
  let s ← get
  let mut a := Array.replicate many 0
  for i in s.near do
    let some (_, n) := bitsIn s i e | do
      let any ← examples w
      modify fun s => { s with given := s.given.insert e any, vague := true }
      return
    a := a.set! i n
  modify fun s => { s with given := s.given.insert e a }
/-- An example that agrees with everything known and speaks against the claim, for a message. -/
def against (claim : Expr) : W MessageData := do
  let s ← get
  if s.vague then return m!""
  let some i := s.alive.find? fun i => trueIn s i claim == some false | return m!""
  let some_ := s.inputs.toArray.filterMap fun (e, w, a) => a[i]?.map fun n => m!"{e} = {n}#{w}"
  if some_.isEmpty then return m!"" else return m!"\nnot so with {MessageData.joinSep some_.toList ", "}"
/-- Whether an example shows that the claim is false, and not only that it does not follow from what is known. -/
def false? (claim : Expr) : W Bool := return !(← get).vague && (← refuted claim)
/-- What a new name is in the examples. -/
def follow (s v : Expr) : W Unit := do
  let st ← get
  let mut values := Array.replicate many 0
  for i in st.near do
    let some n := inExample st i v | return
    values := values.set! i n
  modify fun st => { st with values := st.values.insert s.fvarId! values, made := st.made.push (s.fvarId!, v) }
/-- Few examples take a rare way. New ones are made from those that came closest: their inputs are changed a little, or by a multiple of what the method divides by, and the ones that meet the most conditions are changed again. -/
def refresh : W Unit := do
  let s ← get
  if s.vague || !s.cuts.isEmpty || s.inputs.isEmpty || s.near.isEmpty || s.learned.isEmpty || s.alive.size ≥ 8 then return
  let conditions ← s.learned.mapM fun h => inGoal (do instantiateMVars (← inferType h))
  -- Only what the conditions are made of is calculated for every try.
  let mut needed : Std.HashSet FVarId := conditions.foldl (fun a c => a.insertMany (varsOf c)) {}
  let mut some_ := #[]
  for (v, e) in s.made.reverse do if needed.contains v then needed := needed.insertMany (varsOf e); some_ := some_.push (v, e)
  let inputs := s.inputs.toArray
  let steps := s.whole.fold (fun a (_, d) _ => if d > 1 && !a.contains d.toNat then a.push d.toNat else a) #[1]
  let run (rows : Array (Array Nat)) (made : Array (FVarId × Expr)) : State × Array Bool := Id.run do
    let mut t : State := { s with values := {}, given := {}, inputs := {} }
    for (v, w, _) in inputs, k in [0:inputs.size] do t := { t with inputs := t.inputs.insert v (w, rows.map (·[k]!)) }
    let mut good := Array.replicate rows.size true
    for (e, _) in s.given do
      let a := (Array.range rows.size).map fun i => (bitsIn t i e).map (·.2)
      good := (good.zip a).map fun (g, x) => g && x.isSome
      t := { t with given := t.given.insert e (a.map (·.getD 0)) }
    for (v, e) in made do
      let a := (Array.range rows.size).map fun i => inExample t i e
      good := (good.zip a).map fun (g, x) => g && x.isSome
      t := { t with values := t.values.insert v (a.map (·.getD 0)) }
    return (t, good)
  let mut r := s.random
  let mut seeds := (s.near.extract 0 100).map fun i => inputs.map fun (_, _, a) => a[i]!
  let mut hits : Array (Array Nat) := #[]
  for _ in [0:4] do
    let mut rows := #[]
    for _ in [0:300] do
      let (k, r1) := randNat r 0 (seeds.size - 1); let (which, r2) := randNat r1 0 (inputs.size - 1); r := r2
      let mut row := seeds[k]!
      for (_, w, _) in inputs, j in [0:inputs.size] do
        let (coin, r1) := randNat r 0 3; let (size, r2) := randNat r1 0 (min w 12); let (n, r3) := randNat r2 0 (2 ^ size); let (d, r4) := randNat r3 0 (steps.size - 1); r := r4
        if j != which && coin != 0 then continue
        let step := n * steps[d]!
        row := row.set! j ((if coin % 2 == 0 then row[j]! + step else row[j]! + 2 ^ w - step % 2 ^ w) % 2 ^ w)
      rows := rows.push row
    let (t, good) := run rows some_.reverse
    let marks := (Array.range rows.size).map fun i => (if good[i]! then (conditions.takeWhile fun c => trueIn t i c == some true).size else 0, i)
    let order := marks.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2 < b.2
    hits := hits ++ (order.takeWhile (·.1 == conditions.size)).map fun (_, i) => rows[i]!
    if hits.size ≥ 16 then break
    seeds := (order.extract 0 30).map fun (_, i) => rows[i]!
  modify fun s => { s with random := r }
  let places := (Array.range many).filter fun i => !s.alive.contains i
  hits := hits.extract 0 24
  inGoal (do show_ fun _ => return m!"new examples: {hits.size} beside {s.alive.size}")
  if hits.isEmpty then return
  let (t, good) := run hits s.made
  let facts ← s.facts.mapM fun h => inGoal (do instantiateMVars (← inferType h))
  let fit := (Array.range hits.size).filter fun i => good[i]! && facts.all fun c => trueIn t i c != some false
  let into {α : Type} (old new : Array α) : Array α := fit.foldl (fun a i => match new[i]? with | some x => a.set! places[i]! x | none => a) old
  let alive := s.alive ++ fit.map (places[·]!)
  modify fun s => { s with
    inputs := s.inputs.fold (fun m v (w, a) => m.insert v (w, into a (t.inputs[v]?.map (·.2) |>.getD #[]))) s.inputs
    given := s.given.fold (fun m v a => m.insert v (into a (t.given[v]?.getD #[]))) s.given
    values := s.values.fold (fun m v a => m.insert v (into a (t.values[v]?.getD #[]))) s.values
    alive, near := if alive.isEmpty then s.near else alive }
/-- What the examples make of a claim that they cannot decide. -/
def likely (claim : Expr) : W Bool := do
  let s ← get
  let some_ := s.near.extract 0 30
  return 2 * (some_.filter fun i => trueIn s i claim == some true).size ≥ some_.size
/-- Stands for all facts there are, among the facts for a question. -/
def all : Expr := mkConst `all
/-- A proof as a theorem of its own about the names in it. The kernel looks at it once and away from everything else; as a part of the whole it would be gone through again for every name before it. -/
def apart_ (claim proof : Expr) : MetaM Expr := do
  let proof ← instantiateMVars proof
  if !proof.isApp || proof.hasExprMVar then return proof
  let mut state := collectFVars (collectFVars {} claim) proof
  let mut k := 0
  while h : k < state.fvarIds.size do
    state := collectFVars state (← instantiateMVars (← state.fvarIds[k].getType)); k := k + 1
  let ctx ← getLCtx
  let vars := state.fvarIds.qsort (fun x y => (ctx.get! x).index < (ctx.get! y).index) |>.map mkFVar
  let type ← mkForallFVars vars claim; let value ← mkLambdaFVars vars proof
  return mkAppN (mkConst (← mkAuxLemma [] type value)) vars
theorem up_le {e u n : Int} (h : e ≤ u) (d : decide (u ≤ n) = true) : e ≤ n := Int.le_trans h (of_decide_eq_true d)
theorem up_lt {e u n : Int} (h : e ≤ u) (d : decide (u < n) = true) : e < n := Int.lt_of_le_of_lt h (of_decide_eq_true d)
theorem low_le {e l n : Int} (h : l ≤ e) (d : decide (n ≤ l) = true) : n ≤ e := Int.le_trans (of_decide_eq_true d) h
theorem low_lt {e l n : Int} (h : l ≤ e) (d : decide (n < l) = true) : n < e := Int.lt_of_lt_of_le (of_decide_eq_true d) h
theorem by_eq_le {x e u : Int} (h : x = e) (k : e ≤ u) : x ≤ u := h ▸ k
theorem le_by_eq {x e l : Int} (h : x = e) (k : l ≤ e) : l ≤ x := h ▸ k
theorem times_le {k x u : Int} (d : decide (0 ≤ k) = true) (h : x ≤ u) : k * x ≤ k * u := Int.mul_le_mul_of_nonneg_left h (of_decide_eq_true d)
theorem times_ge {k x l : Int} (d : decide (k ≤ 0) = true) (h : l ≤ x) : k * x ≤ k * l := Int.mul_le_mul_of_nonpos_left (of_decide_eq_true d) h
theorem rest_same {x n : Int} (h : 0 ≤ x) (k : x < n) : x % n = x := Int.emod_eq_of_lt h k
/-- A number, also one that comes from the natural numbers. -/
def plain? (e : Expr) : Option Int := e.int? <|> (if e.isAppOfArity ``Nat.cast 3 then e.appArg!.nat?.map Int.ofNat else none)
/-- The upper limit (`up`) or the lower one of a sum, from the limits of its parts: the limit, its value, and the proof. -/
partial def endOf (st : State) (equations : Array (Expr × Expr × Expr)) (up : Bool) (e : Expr) (depth : Nat := 6) : Option (Expr × Int × Expr) := do
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  if let some n := plain? e then return (e, n, mkApp (mkConst ``Int.le_refl) e)
  if e.isFVar then
    if let some l := st.limits[e]? then return if up then (toExpr l.hi, l.hi, l.high) else (toExpr l.lo, l.lo, l.low)
    if depth == 0 then none
    let (_, v, h) ← equations.find? (·.1 == e)
    let (u, n, p) ← endOf st equations up v (depth - 1)
    return (u, n, if up then mkApp5 (mkConst ``by_eq_le) e v u h p else mkApp5 (mkConst ``le_by_eq) e v u h p)
  let a := e.getAppArgs
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (u, n, p) ← endOf st equations up a[4]! depth; let (w, m, q) ← endOf st equations up a[5]! depth
    let (x, y, u', w') := if up then (a[4]!, a[5]!, u, w) else (u, w, a[4]!, a[5]!)
    return (mkApp2 e.appFn!.appFn! u w, n + m, mkApp6 (mkConst ``Int.add_le_add) x u' y w' p q)
  if e.isAppOfArity ``HSub.hSub 6 then
    let (u, n, p) ← endOf st equations up a[4]! depth; let (w, m, q) ← endOf st equations (!up) a[5]! depth
    return (mkApp2 e.appFn!.appFn! u w, n - m, if up then mkApp6 (mkConst ``Int.sub_le_sub) a[4]! u w a[5]! p q else mkApp6 (mkConst ``Int.sub_le_sub) u a[4]! a[5]! w p q)
  if e.isAppOfArity ``HMul.hMul 6 then
    let k ← plain? a[4]!
    let (u, n, p) ← endOf st equations (if k ≥ 0 then up else !up) a[5]! depth
    let whole := mkApp e.appFn! u
    let (low, high) := if up == decide (k ≥ 0) then (a[5]!, u) else (u, a[5]!)
    return (whole, k * n, if k ≥ 0 then mkApp5 (mkConst ``times_le) a[4]! low high yes p else mkApp5 (mkConst ``times_ge) a[4]! high low yes p)
  none
/-- Comparisons that the limits decide, without a search. -/
partial def quickly (facts : Array Expr) (claim : Expr) : W (Option Expr) := do
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let st ← get
  let compare (strict : Bool) (x y : Expr) : W (Option Expr) := do
    let mut equations := #[]
    for h in facts do
      let t ← inGoal (do instantiateMVars (← inferType h))
      if let some (_, a, b) := t.eq? then if a.isFVar && a != b then equations := equations.push (a, b, h)
    let fits (a b : Int) := if strict then a < b else a ≤ b
    if let some k := plain? y then
      let some (u, n, p) := endOf st equations true x | return none
      return if fits n k then some (mkApp5 (mkConst (if strict then ``up_lt else ``up_le)) x u y p yes) else none
    if let some k := plain? x then
      let some (l, n, p) := endOf st equations false y | return none
      return if fits k n then some (mkApp5 (mkConst (if strict then ``low_lt else ``low_le)) y l x p yes) else none
    return none
  match_expr claim with
  | LE.le t _ x y => if t.isConstOf ``Int then compare false x y else return none
  | LT.lt t _ x y => if t.isConstOf ``Int then compare true x y else return none
  | Not c => match_expr c with
    | LE.le t _ x y => if t.isConstOf ``Int then return (← compare true y x).map fun h => mkApp3 (mkConst ``Int.not_le_of_gt) x y h else return none
    | LT.lt t _ x y => if t.isConstOf ``Int then return (← compare false y x).map fun h => mkApp3 (mkConst ``Int.not_lt_of_ge) x y h else return none
    | _ => return none
  | Eq _ x y =>
    if x.isAppOfArity ``HMod.hMod 6 && x.getArg! 4 == y then
      let some h ← compare false (toExpr (0 : Int)) y | return none
      let some k ← compare true y x.appArg! | return none
      return some (mkApp4 (mkConst ``rest_same) y x.appArg! h k)
    if y.isAppOfArity ``HMod.hMod 6 && y.getArg! 4 == x then
      let some h ← compare false (toExpr (0 : Int)) x | return none
      let some k ← compare true x y.appArg! | return none
      return some (mkApp4 (mkConst ``small_mod) x y.appArg! h k)
    return none
  | _ => return none
def typed_ (h claim : Expr) : W Expr := inGoal (do mkExpectedTypeHint h claim)
/-- A sum with the factor of each number in it. -/
structure Parts where
  form : Expr
  most : Array Int := #[]
  one : Int := 0
  deriving Inhabited
/-- The numbers of a claim that `adding` works on, in the order in which they are found. -/
abbrev Adding := StateM (Array Expr)
def Parts.plus (k : Int) (a b : Parts) (form : Expr) : Parts :=
  { form, one := a.one + k * b.one, most := (Array.range (max a.most.size b.most.size)).map fun i => a.most.getD i 0 + k * b.most.getD i 0 }
def Parts.times (k : Int) (a : Parts) (form : Expr) : Parts := { form, one := k * a.one, most := a.most.map (k * ·) }
partial def partsOf (e : Expr) : Adding Parts := do
  let plain (e : Expr) : Option Int := e.int? <|> (if e.isAppOfArity ``Nat.cast 3 then e.appArg!.nat?.map Int.ofNat else none)
  if let some n := plain e then return { form := mkApp (mkConst ``Sum.k) (toExpr n), one := n }
  let two (c : Name) (k : Int) : Adding Parts := do
    let x ← partsOf (e.getArg! 4); let y ← partsOf e.appArg!
    return x.plus k y (mkApp2 (mkConst c) x.form y.form)
  if e.isAppOfArity ``HAdd.hAdd 6 then return ← two ``Sum.add 1
  if e.isAppOfArity ``HSub.hSub 6 then return ← two ``Sum.sub (-1)
  if e.isAppOfArity ``Neg.neg 3 then let x ← partsOf e.appArg!; return x.times (-1) (mkApp (mkConst ``Sum.neg) x.form)
  if e.isAppOfArity ``HMul.hMul 6 then
    if let some k := plain (e.getArg! 4) then let x ← partsOf e.appArg!; return x.times k (mkApp2 (mkConst ``Sum.mul) (toExpr k) x.form)
    if let some k := plain e.appArg! then let x ← partsOf (e.getArg! 4); return x.times k (mkApp2 (mkConst ``Sum.rmul) x.form (toExpr k))
  let known ← get
  let i := (known.findIdx? (· == e)).getD known.size
  if i == known.size then set (known.push e)
  return { form := mkApp (mkConst ``Sum.v) (mkRawNatLit i), most := (Array.replicate i 0).push 1 }
/-- One given equation or inequality `x ≤ y`: its two sides, what it says, and the proof. -/
structure Given where
  x : Parts
  y : Parts
  says : Expr
  proof : Expr
  equation : Bool
  times : Int := 0
  deriving Inhabited
/-- A claim about sums that is an equation plus multiples of these equations and limits. Nothing is searched for here: numbers with a definition are replaced by it, and the others by their limits. -/
partial def adding (facts : Array Expr) (claim : Expr) : W (Option Expr) := do
  match_expr claim with
  | And p q =>
    let some h ← adding facts p | return none
    let some k ← adding facts q | return none
    return some (mkApp4 (mkConst ``And.intro) p q h k)
  | Not c => match_expr c with
    | LE.le t i x y => if !t.isConstOf ``Int then return none else
      return (← sums facts claim y x true).map fun h => mkApp3 (mkConst ``Int.not_le_of_gt) x y h
    | LT.lt t i x y => if !t.isConstOf ``Int then return none else
      return (← sums facts claim y x false).map fun h => mkApp3 (mkConst ``Int.not_lt_of_ge) x y h
    | _ => return none
  | LE.le t _ x y =>
    unless t.isConstOf ``Int do return none
    if let some h ← sums facts claim x y false then return some h
    -- A limit of a quotient, from its whole multiple.
    let q := if x.isFVar then x else y
    unless q.isFVar && (x.isFVar && y.int?.isSome || x.int?.isSome) do return none
    for h in facts do
      let t ← inGoal (do instantiateMVars (← inferType h))
      let some times := t.find? fun e => e.isAppOfArity ``HMul.hMul 6 && e.appArg! == q && ((e.getArg! 4).int?.getD 0) > 1 | continue
      let d := times.getArg! 4
      let (p, r) ← inGoal (do return (← mkAppM ``HMul.hMul #[d, x], ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[d, y], ← mkAppM ``HSub.hSub #[d, lit 1]]))
      if let some h ← sums facts claim p r false then return some (mkApp5 (mkConst ``by_times) d x y yes h)
    return none
  | LT.lt t _ x y => if t.isConstOf ``Int then sums facts claim x y true else return none
  | Eq t x y => if t.isConstOf ``Int then sums facts claim x y false true else return none
  | _ => return none
where
  yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  /-- `x ≤ y`, or `x + 1 ≤ y`, or `x = y`. -/
  sums (facts : Array Expr) (_claim x y : Expr) (strict : Bool) (equal := false) : W (Option Expr) := do
    let up (x : Parts) : Parts := { x with form := mkApp2 (mkConst ``Sum.add) x.form (mkApp (mkConst ``Sum.k) (toExpr (1 : Int))), one := x.one + 1 }
    let ((X, Y), known) := (do let X ← partsOf x; let Y ← partsOf y; return (if strict then up X else X, Y) : Adding (Parts × Parts)).run #[]
    let mut known := known
    let mut given : Array Given := #[]
    let mut todo : List (Expr × Expr) := []
    for h in facts.reverse do todo := (← inGoal (do instantiateMVars (← inferType h)), h) :: todo
    repeat
      let (t, h) :: more := todo | break
      todo := more
      let mut found : Option (Expr × Expr × Bool × Bool) := none
      match_expr t with
      | And p q => todo := (p, mkApp3 (mkConst ``And.left) p q h) :: (q, mkApp3 (mkConst ``And.right) p q h) :: todo
      | Eq a x y => if a.isConstOf ``Int then found := some (x, y, false, true)
      | LE.le a _ x y => if !equal && a.isConstOf ``Int then found := some (x, y, false, false)
      | LT.lt a _ x y => if !equal && a.isConstOf ``Int then found := some (x, y, true, false)
      | _ => pure ()
      if let some (x, y, less, equation) := found then
        let ((x, y), known') := (do let X ← partsOf x; let Y ← partsOf y; return (if less then up X else X, Y) : Adding (Parts × Parts)).run known
        known := known'
        given := given.push { x, y, says := t, proof := h, equation }
    let mut left := Y.plus (-1) X X.form
    -- Every number that has a definition is replaced by it.
    let mut turns := 3 * given.size
    let mut again := true
    while again && turns > 0 do
      again := false
      for i in [0:given.size] do
        let g := given[i]!
        if !g.equation || turns == 0 then continue
        let one (p : Parts) : Option Nat := match p.form with | .app (.const ``Sum.v _) (.lit (.natVal n)) => some n | _ => none
        for (a, b, k) in #[(g.x, g.y, (1 : Int)), (g.y, g.x, -1)] do
          let some v := one a | continue
          let c := left.most.getD v 0
          if c == 0 || b.most.getD v 0 != 0 || !again && k == -1 && (one b).isSome then continue
          -- `left - c * (a - b)`
          left := left.plus (-c) (a.plus (-1) b a.form) a.form
          given := given.set! i { g with times := g.times - k * c }
          again := true; turns := turns - 1
          break
    let mut rows : Array Given := given.filter fun g => g.equation && g.times != 0
    if equal then
      if left.one != 0 || left.most.any (· != 0) then return none
    else
      let st ← get
      for i in [0:left.most.size] do
        let c := left.most[i]!
        if c == 0 then continue
        -- The best limit of this number on the side where it matters.
        let mut best : Option (Int × Given) := none
        for g in given do
          if g.equation then continue
          let d := g.y.plus (-1) g.x g.x.form
          let k := d.most.getD i 0
          if k.natAbs != 1 || k.sign != c.sign || (d.most.filter (· != 0)).size != 1 then continue
          if (best.map fun (b, _) => decide (d.one < b)).getD true then best := some (d.one, g)
        if let some l := known[i]?.bind (st.limits[·]?) then
          let v : Parts := { form := mkApp (mkConst ``Sum.v) (mkRawNatLit i), most := (Array.replicate i 0).push 1 }
          let n (k : Int) : Parts := { form := mkApp (mkConst ``Sum.k) (toExpr k), one := k }
          let (one, x, y, h) := if c > 0 then (-l.lo, n l.lo, v, l.low) else (l.hi, v, n l.hi, l.high)
          if (best.map fun (b, _) => decide (one < b)).getD true then best := some (one, { x, y, says := ← inGoal (do instantiateMVars (← inferType h)), proof := h, equation := false })
        let some (_, g) := best | return none
        left := left.plus (-c.natAbs) (g.y.plus (-1) g.x g.x.form) g.x.form
        rows := rows.push { g with times := c.natAbs }
      if left.one < 0 || left.most.any (· != 0) then return none
    let list (t : Expr) (a : Array Expr) : Expr := a.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) t x r) (mkApp (mkConst ``List.nil [0]) t)
    let c := list int known
    let row (g : Given) : Expr := if g.equation then mkApp3 (mkConst ``Row.same) (toExpr g.times) g.x.form g.y.form else mkApp3 (mkConst ``Row.upto) (mkRawNatLit g.times.natAbs) g.x.form g.y.form
    let (_, held) := rows.foldr (fun g (P, h) => (mkAnd g.says P, mkApp4 (mkConst ``And.intro) g.says P g.proof h)) (mkConst ``True, mkConst ``True.intro)
    return some (mkApp6 (mkConst (if equal then ``adds_eq else ``adds_le)) c (list (mkConst ``Row) (rows.map row)) X.form Y.form held yes)
/-- Asks `omega` for a claim from these facts alone. -/
partial def askOf (facts : Array Expr) (claim : Expr) (work : Nat := 1500) : W (Option Expr) := do
  if !claim.hasFVar && !claim.isConstOf ``False then
    if let some r ← inGoal (do decided claim) then return r
  if ← refuted claim then return none
  if let some h ← quickly facts claim then return some (← typed_ h claim)
  if facts.size ≤ 30 then if let some h ← adding facts claim then return some (← typed_ h claim)
  modify fun s => { s with asked := s.asked + 1 }
  let goal := (← get).goal
  let act (purse : Purse) : MetaM (Option Expr) := goal.withContext do
    let saved ← saveState
    tryCatchRuntimeEx (do
      let m ← mkFreshExprSyntheticOpaqueMVar claim
      let before := (← getLCtx).getFVarIds.size
      let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
      g.withContext do
        let all := (← getLCtx).getFVarIds
        contradiction (facts ++ (all.extract before all.size).map mkFVar).toList g purse
      let m ← instantiateMVars m
      return some (← if claim.isAppOf ``Not || claim.isAppOf ``Ne then mkExpectedTypeHint m claim else pure m))
      fun _ => do saved.restore; return none
  let start ← IO.monoMsNow; let from_ ← IO.getNumHeartbeats
  let purse ← IO.mkRef work
  let r ← withTheReader Core.Context (fun c => { c with maxHeartbeats := (1000 + work / 4) * 1000 }) <| withCurrHeartbeats <| act purse
  let time := (← IO.monoMsNow) - start; let cost := ((← IO.getNumHeartbeats) - from_) / 1000
  if time > 100 || work > 10000 then goal.withContext do show_ fun _ => return m!"  {time} ms, {work - (← purse.get)} work, {cost} cost, {facts.size} facts, {r.isSome}: {claim}"
  -- A proof from the few facts that it needs is much smaller.
  if let some h := r then
   if facts.size > 20 then
    let used := Id.run do
      let vars := (collectFVars {} h).fvarSet
      return facts.filter fun f => if f.isFVar then vars.contains f.fvarId! else true
    if used.size * 2 < facts.size then if let some h ← askOf used claim (10 * work) then return some h
   return some (← inGoal (do apart_ claim h))
  return none
/-- Asks the solver for whole numbers of `grind`, which finds its way among many facts. The facts are stated for themselves, away from the method; the limit counts steps. -/
def askLia (facts : Array Expr) (claim : Expr) (steps : Nat := 20000) (splits : Nat := 40) : W (Option Expr) := do
  if ← refuted claim then return none
  modify fun s => { s with asked := s.asked + 1 }
  let goal := (← get).goal
  if steps > 50000 then goal.withContext do show_ fun _ => return m!"  lia asked for long, {facts.size} facts: {claim}"
  let start ← IO.monoMsNow
  let act : MetaM (Option Expr) := goal.withContext do
    let mut types : Array Expr := #[]; let mut kept : Array Expr := #[]
    for h in facts do
      let t ← instantiateMVars (← inferType h)
      unless types.contains t do types := types.push t; kept := kept.push h
    let claim ← instantiateMVars claim
    let whole := types.foldr (fun t c => mkForall `h .default t c) claim
    let vars := (varsOf whole).map mkFVar
    let closed ← mkForallFVars vars whole
    if closed.hasFVar || closed.hasMVar then return none
    let saved ← saveState
    tryCatchRuntimeEx (withLCtx {} {} do
      let m ← mkFreshExprSyntheticOpaqueMVar closed
      let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := steps * 1000 }) <| withCurrHeartbeats do
        let (_, g) ← m.mvarId!.introN (vars.size + types.size)
        Term.TermElabM.run' (Tactic.run g do Tactic.evalTactic (← `(tactic| lia (splits := $(quote splits)))))
      unless left.isEmpty do throwError "left"
      let proof ← instantiateMVars m
      if proof.hasMVar then throwError "not whole"
      let name ← mkAuxLemma [] closed proof
      return some (mkAppN (mkConst name) (vars ++ kept)))
      fun _ => do saved.restore; return none
  let r ← act
  let time := (← IO.monoMsNow) - start
  goal.withContext do show_ fun _ => return m!"  lia {time} ms, {facts.size} facts, {r.isSome}: {claim}"
  return r
def push (h : Expr) : W Unit := do
  if (← get).facts.contains h then return
  let type ← inGoal (do instantiateMVars (← inferType h))
  if let some h' := (← get).said[type]? then if (← get).facts.contains h' then return
  modify fun s =>
    let alive := s.alive.filter fun i => trueIn s i type != some false
    { s with alive, near := if alive.isEmpty then s.near else alive }
  modify fun s => { s with facts := s.facts.push h, about := s.about.insert h (varsOf type), said := s.said.insert type h }
/-- The facts that say how the numbers in the claim come about, down to the arguments of the method. -/
def beneath (claim : Expr) (more : Array Expr) (depth : Nat := 1000) : W (Array Expr) := inGoal do
  let st ← get; let ctx ← getLCtx
  let age (v : FVarId) : Nat := (ctx.find? v).map (·.index) |>.getD 0
  let mut inside : Std.HashSet FVarId := {}
  let mut todo := varsOf claim
  for h in more do todo := todo ++ varsOf (← instantiateMVars (← inferType h))
  let mut by_ : Std.HashMap FVarId (Array Expr) := {}
  for h in st.facts do
    let vars := st.about.getD h #[]
    if vars.isEmpty then continue
    let newest := vars.foldl (fun a v => if age v > age a then v else a) vars[0]!
    by_ := by_.insert newest ((by_.getD newest #[]).push h)
  for _ in [0:depth] do
    let mut next : Array FVarId := #[]
    for v in todo do
      if inside.contains v then continue
      inside := inside.insert v
      for h in by_.getD v #[] do next := next ++ st.about.getD h #[]
      if let some o := st.beside[v]? then next := next.push o
    if next.isEmpty then break
    todo := next
  for v in todo do inside := inside.insert v
  return st.facts.filter fun h => (st.about.getD h #[]).all inside.contains
/-- Asks for a claim from what a number was made of, and no further. -/
def askNear (v claim : Expr) : W (Option Expr) := do
  if !v.isFVar then return ← askOf #[] claim
  let st ← get
  let own ← inGoal (do
    let ctx ← getLCtx; let age (v : FVarId) : Nat := (ctx.find? v).map (·.index) |>.getD 0
    return st.facts.filter fun h => let vars := st.about.getD h #[]; vars.contains v.fvarId! && vars.all fun o => age o ≤ age v.fvarId!)
  askOf own claim
/-- The facts in which the numbers of the claim occur, and those about nothing but the numbers that these name. The order of two dates is left out: it leads to everything about the other one. -/
def around (claim : Expr) : W (Array Expr) := do
  let st ← get
  let own := varsOf claim
  let vars := fun h => st.about.getD h #[]
  let days := st.dates.map (·.1.fvarId!)
  let near := st.facts.foldl (fun (s : Std.HashSet FVarId) h => if (vars h).any own.contains && ((vars h).filter days.contains).size < 2 then s.insertMany (vars h) else s) {}
  return st.facts.filter fun h => !(vars h).isEmpty && (vars h).all near.contains
/-- How far a question goes that will be asked again with better facts when this does not answer it. -/
def brief : Nat := 12000
/-- Asks for a claim from these facts. With `all` among them first from those that the numbers in it are made of, then from everything. -/
def askNew (facts : Array Expr) (claim : Expr) : W (Option Expr) := do
  if let some h := (← get).said[mkConst ``False]? then if (← get).facts.contains h then return some (mkApp2 (mkConst ``False.elim [0]) claim h)
  if claim.hasFVar || claim.isConstOf ``False then if ← refuted claim then return none
  let work := (← get).work
  let equal := (← get).equal
  let facts ← if equal.isEmpty || !facts.contains all then pure facts else do
    let mut vars := varsOf claim
    for h in facts do if h != all then vars := vars ++ varsOf (← inGoal (do instantiateMVars (← inferType h)))
    pure (vars.foldl (fun facts x => match equal[mkFVar x]? with | some (_, h) => if facts.contains h then facts else facts.push h | none => facts) facts)
  if !facts.contains all then return ← askOf facts claim
  let more := facts.filter (· != all)
  let known := (← get).facts
  if known.size ≤ 12 then return ← askOf (known ++ more) claim work
  let final := work ≥ 10000
  let mut near := more
  for v in varsOf claim do if let some l := (← get).limits[mkFVar v]? then near := near.push l.low |>.push l.high
  if !claim.isConstOf ``False then if let some h ← askOf near claim then return some h
  if !(← get).dates.isEmpty && work ≥ 3000 && !claim.isConstOf ``False then
    let some_ ← around claim
    if some_.size ≤ 75 then
      if let some h ← askOf (some_ ++ more) claim 1500 then return some h
      if final then if let some h ← askLia (some_ ++ more) claim 5000 then return some h
    inGoal (do show_ fun _ => return m!"  around: {some_.size}")
  -- First from the numbers in the claim, then with what the last questions gave.
  let learned := (← get).learned.reverse
  let mut before := 0
  for k in if claim.isConstOf ``False then [1, 2, 3, 100] else if final then [0, 1, 2, 3, 100] else [0, 100] do
    if k > learned.size && k != 100 then continue
    let claim' ← inGoal (do (learned.extract 0 k).foldlM (fun c h => do return mkAnd (← instantiateMVars (← inferType h)) c) claim)
    for depth in [1, 2, 4, 1000] do
      let some_ ← beneath claim' more depth
      if some_.size > (if final then 30 else 60) then break
      if some_.size == before then continue
      before := some_.size
      if let some h ← askOf (some_ ++ more) claim (if final then 5000 else work) then return some h
  if final then
    -- Days first, without the facts about parts of a day: those have large factors, which make the search long.
    let own := varsOf claim
    let days ← inGoal (do known.filterM fun h => do
      let t ← instantiateMVars (← inferType h)
      return (varsOf t).any own.contains || (t.find? fun e => e.isAppOfArity ``HMul.hMul 6 && ((e.appArg!.int?.getD 0).natAbs ≥ 10000 || (e.appFn!.appArg!.int?.getD 0).natAbs ≥ 10000)).isNone)
    if days.size + 5 < known.size then if let some h ← askLia (days ++ more) claim 20000 then return some h
    if let some h ← askLia (known ++ more) claim (if work == brief then 20000 else 100000) then return some h
    if known.size ≤ 130 then askOf (known ++ more) claim work else return none
  else
    let claim' ← inGoal (do learned.foldlM (fun c h => do return mkAnd (← instantiateMVars (← inferType h)) c) claim)
    let some_ ← beneath claim' more
    if some_.size ≤ 20 then return none
    askLia (some_ ++ more) claim 3000
/-- The same, but a question that had no answer is not asked again before something new is known. -/
def ask (facts : Array Expr) (claim : Expr) : W (Option Expr) := do
  unless facts == #[all] do return ← askNew facts claim
  let state : W (Array Expr × Nat × Nat) := do let s ← get; return (s.facts, s.learned.size, s.work)
  let (known, learned, work) ← state
  if let some (known', learned', work') := (← get).failed[claim]? then if learned' == learned && work ≤ work' && known' == known then return none
  let r ← askNew facts claim
  if r.isNone then modify fun s => { s with failed := s.failed.insert claim (known, learned, work) }
  return r
def everything : W (Array Expr) := return #[all]
/-- Ends the walk with this message. -/
def stuck {α : Type} (m : MessageData) : W α := do throwError (← inGoal (do addMessageContextFull m))

def limitsOf (v : Expr) : W Limits := do
  if let some n := v.int? then
    let h := mkApp (mkConst ``Int.le_refl) v
    return { lo := n, hi := n, low := h, high := h }
  match (← get).limits[v]? with | some l => return l | none => stuck m!"no limits of {v}"
def bounds (v : Expr) : W (Array Expr) := do
  if v.int?.isSome then return #[]
  let l ← limitsOf v; return #[l.low, l.high]

/-- The value written with the oldest of equal names, and the proof that it is the same. -/
def oldest (v : Expr) : W (Expr × Option Expr) := do
  let equal := (← get).equal
  if equal.isEmpty then return (v, none)
  let mut v := v; let mut proof : Option Expr := none
  for x in (varsOf v).map mkFVar do if let some (y, h) := equal[x]? then
    let v' := v.replaceFVar x y
    let step ← inGoal (do mkAppOptM ``congrArg #[int, int, x, y, ← mkLambdaFVars #[x] v, h])
    let step ← inGoal (do mkExpectedTypeHint step (← mkEq v v'))
    proof := some (← match proof with | none => pure step | some p => inGoal (do mkEqTrans p step))
    v := v'
  return (v, proof)
/-- A name for a value: a new variable `s` with `s = v`. -/
def name (v : Expr) : W (Expr × Expr) := do
  if let some r := (← get).names[v]? then return r
  let (v', same) ← oldest v
  let (s, h) ← new v'
  let some same := same | return (s, h)
  let r := (s, ← inGoal (do mkEqTrans h (← mkEqSymm same)))
  modify fun st => { st with names := st.names.insert v r }
  return r
where
  new (v : Expr) : W (Expr × Expr) := do if let some r := (← get).names[v]? then return r else inGoal do
    let g := (← get).goal
    let t ← g.getType
    let eq := mkApp3 (mkConst ``Eq [1]) int (mkBVar 0) v
    let m ← mkFreshExprSyntheticOpaqueMVar (mkForall `s .default int (mkForall `is .default eq t))
    g.assign (mkApp4 (mkConst ``name_on [1]) int t v m)
    let (new, g) ← m.mvarId!.introNP 2
    let r := (mkFVar new[0]!, mkFVar new[1]!)
    modify fun s => { s with goal := g, names := s.names.insert v r }
    follow r.1 v
    return r
/-- A proof as a hypothesis, so that later proofs stay small. -/
def keep (type proof : Expr) : W Expr := inGoal do
  let g := (← get).goal
  let t ← g.getType
  let m ← mkFreshExprSyntheticOpaqueMVar (mkForall `h .default type t)
  g.assign (mkApp4 (mkConst ``keep_on) type t proof m)
  let (h, g) ← m.mvarId!.intro1P
  modify fun s => { s with goal := g }
  return mkFVar h
def note (proof : Expr) : W Expr := do
  let h ← keep (← inGoal (do Core.betaReduce (← instantiateMVars (← inferType proof)))) proof; push h; return h

def limit (v : Expr) (lo hi : Int) (low high : Expr) (quiet := false) : W Unit := do
  if let some old := (← get).limits[v]? then modify fun s => { s with facts := s.facts.filter fun h => h != old.low && h != old.high }
  let low ← keep (← inGoal (do mkAppM ``LE.le #[lit lo, v])) low
  let high ← keep (← inGoal (do mkAppM ``LE.le #[v, lit hi])) high
  unless quiet do push low; push high
  modify fun s => { s with limits := s.limits.insert v { lo, hi, low, high } }
/-- Limits of a new variable: these if the facts give them. -/
def limitBy (v : Expr) (lo hi : Int) (from_ : Array Expr) (quiet := false) : W Unit := do
  if let some l := (← get).limits[v]? then if l.lo ≥ lo && l.hi ≤ hi then return
  let some low ← ask from_ (← inGoal (do mkAppM ``LE.le #[lit lo, v])) | stuck m!"no lower limit {lo} of {v}"
  let some high ← ask from_ (← inGoal (do mkAppM ``LE.le #[v, lit hi])) | stuck m!"no upper limit {hi} of {v}\nfrom {← from_.mapM fun h => inGoal (do inferType h)}"
  limit v lo hi low high quiet

def typed (is claim : Expr) : W Expr := inGoal (do mkExpectedTypeHint is claim)
def transEq (h k : Expr) : W Expr := inGoal (do mkEqTrans h k)
def symmEq (h : Expr) : W Expr := inGoal (do mkEqSymm h)
/-- A plain number, also one that comes from the natural numbers. -/
def number? (e : Expr) : Option Int := e.int? <|> (if e.isAppOfArity ``Nat.cast 3 then e.appArg!.nat?.map Int.ofNat else none)
/-- A number as a sum of others: the factor of each, what is left without one, and the facts that say so. With `d` also quotients by `d` are put together again with their rests. -/
partial def linear (v : Expr) (d : Int := 0) (depth : Nat := 12) : W (Std.HashMap Expr Int × Int × Array Expr) := do
  if let some n := number? v then return ({}, n, #[])
  let join (a b : Std.HashMap Expr Int × Int × Array Expr) (k : Int) :=
    (b.1.fold (fun m x c => m.insert x (m.getD x 0 + k * c)) a.1, a.2.1 + k * b.2.1, a.2.2 ++ b.2.2)
  let from_ (h : Expr) (r : Std.HashMap Expr Int × Int × Array Expr) := (r.1, r.2.1, r.2.2.push h)
  if v.isAppOfArity ``HAdd.hAdd 6 then return join (← linear (v.getArg! 4) d depth) (← linear v.appArg! d depth) 1
  if v.isAppOfArity ``HSub.hSub 6 then return join (← linear (v.getArg! 4) d depth) (← linear v.appArg! d depth) (-1)
  if v.isAppOfArity ``Neg.neg 3 then return join ({}, 0, #[]) (← linear v.appArg! d depth) (-1)
  if v.isAppOfArity ``HMul.hMul 6 then
    if let some c := number? (v.getArg! 4) then return join ({}, 0, #[]) (← linear v.appArg! d depth) c
    if let some c := number? v.appArg! then return join ({}, 0, #[]) (← linear (v.getArg! 4) d depth) c
  if depth == 0 then return ({ (v, 1) }, 0, #[])
  let st ← get
  if let some (e, h) := st.equal[v]? then return from_ h (← linear e d (depth - 1))
  if let some (e, h) := st.sums'[v]? then return from_ h (← linear e d (depth - 1))
  if d != 0 then if let some (q, _, r, _, h) := st.whole[(v, d)]? then
    -- A rest that was itself made from `v` stays as it is.
    let rest ← if (st.sums'[r]?.map fun (e, _) => e.containsFVar v.fvarId!) == some true then pure ({ (r, 1) }, 0, #[]) else linear r d (depth - 1)
    return from_ h (join rest (← linear q d (depth - 1)) d)
  return ({ (v, 1) }, 0, #[])
/-- What is left of a number without its whole multiples is the rest: `v - d * q` is `r`. -/
def rests (p : Std.HashMap Expr Int × Int × Array Expr) : W (Std.HashMap Expr Int × Int × Array Expr) := do
  let size (m : Std.HashMap Expr Int) : Nat := m.fold (fun n _ k => if k == 0 then n else n + 1) 0
  let mut p := p
  for ((v, d), (q, _, r, _, h)) in (← get).whole do
    let c := p.1.getD q 0
    if c == 0 || c % d != 0 || !q.isFVar then continue
    let k := -(c / d)
    let of ← linear v; let rest ← linear r
    let mut m := p.1.insert q 0
    for (x, n) in of.1 do m := m.insert x (m.getD x 0 - k * n)
    for (x, n) in rest.1 do m := m.insert x (m.getD x 0 + k * n)
    if size m < size p.1 then p := (m, p.2.1 - k * of.2.1 + k * rest.2.1, (p.2.2 ++ of.2.2 ++ rest.2.2).push h)
  return p
def sumOf (parts : Array (Int × Expr)) (c : Int) : W Expr := inGoal do
  let mut e : Option Expr := none
  for (k, x) in parts do
    let t ← if k == 1 then pure x else mkAppM ``HMul.hMul #[lit k, x]
    e := some (← match e with | none => pure t | some whole => mkAppM ``HAdd.hAdd #[whole, t])
  match e with
  | none => return lit c
  | some whole => if c == 0 then return whole else mkAppM ``HAdd.hAdd #[whole, lit c]
def ordered (parts : Std.HashMap Expr Int) : Array (Int × Expr) :=
  parts.toArray.filter (·.2 != 0) |>.map (fun (x, k) => (k, x)) |>.qsort fun x y => Expr.lt x.2 y.2
def isSum (e : Expr) : Bool := e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Neg.neg 3 ||
  e.isAppOfArity ``HMul.hMul 6 && ((number? (e.getArg! 4)).isSome || (number? e.appArg!).isSome)
/-- The one form of a sum that all sums with the same value have, and the proof `v = form`. -/
def canon (v : Expr) : W (Expr × Option Expr) := do
  if !isSum v then return (v, none)
  let (parts, c, facts) ← rests (← linear v)
  let e ← sumOf (ordered parts) c
  if e == v then return (v, none)
  let some h ← askOf facts (← inGoal (do mkEq v e)) | return (v, none)
  return (e, some h)
/-- The limits that follow from the limits of the parts of a sum. -/
def interval (e : Expr) : W (Int × Int × Array Expr) := do
  let mut lo := 0; let mut hi := 0; let mut from_ := #[]; let mut todo := [e]
  repeat
    let x :: rest := todo | break
    todo := rest
    if let some n := x.int? then lo := lo + n; hi := hi + n
    else if x.isAppOfArity ``HAdd.hAdd 6 then todo := x.getArg! 4 :: x.appArg! :: todo
    else
      let (k, v) := if x.isAppOfArity ``HMul.hMul 6 then ((x.getArg! 4).int?.getD 1, x.appArg!) else (1, x)
      let l ← limitsOf v
      from_ := from_ ++ (← bounds v)
      lo := lo + min (k * l.lo) (k * l.hi); hi := hi + max (k * l.lo) (k * l.hi)
  return (lo, hi, from_)
/-- A name for a sum, with its limits; a number alone stays as it is. Returns `s = v`. -/
def nameSum (v : Expr) : W (Expr × Expr) := do
  let (e, p) ← canon v
  let back (s h : Expr) : W (Expr × Expr) := do match p with | none => return (s, h) | some p => return (s, ← transEq h (← symmEq p))
  if e.isFVar || e.int?.isSome || !isSum e then return ← back e (← inGoal (do mkEqRefl e))
  let (s, h) ← name e
  if (← get).limits[s]?.isNone then
    push h
    modify fun st => { st with sums' := st.sums'.insert s (e, h) }
    let (lo, hi, from_) ← interval e
    limitBy s lo hi (from_.push h) (quiet := true)
  back s h
/-- `a - b`, when that is a plain number whatever the rest is. -/
def apart (a b : Expr) : W (Option Int) := do
  let (parts, c, _) ← linear (← inGoal (do mkAppM ``HSub.hSub #[a, b]))
  return if (ordered parts).isEmpty then some c else none
/-- What is known of `x` is known of `y`, and is written about `y` alone. -/
def rewrite (x y h : Expr) : W Unit := do
  let mut types : Std.HashSet Expr := {}
  let st ← get
  let old := st.facts.filter fun f => (st.about.getD f #[]).contains x.fvarId!
  if old.isEmpty then return
  for f in st.facts do types := types.insert (← inGoal (do instantiateMVars (← inferType f)))
  modify fun s => { s with facts := s.facts.filter fun f => !old.contains f }
  let bound := (st.limits[x]?.map fun l => #[l.low, l.high]).getD #[]
  if let some l := st.limits[x]? then if y.isFVar then
    let by_ (side : Name) (n : Int) (p : Expr) : W Expr := inGoal (do
      let P ← mkLambdaFVars #[x] (← if side == `low then mkAppM ``LE.le #[lit n, x] else mkAppM ``LE.le #[x, lit n])
      mkAppM ``Eq.mp #[← mkCongrArg P h, p])
    match st.limits[y]? with
    | none => limit y l.lo l.hi (← by_ `low l.lo l.low) (← by_ `high l.hi l.high)
    | some k => if l.lo > k.lo || l.hi < k.hi then
        limit y (max l.lo k.lo) (min l.hi k.hi) (← if l.lo > k.lo then by_ `low l.lo l.low else pure k.low) (← if l.hi < k.hi then by_ `high l.hi l.high else pure k.high)
  for f in old do
    if bound.contains f then continue
    let P ← inGoal (do instantiateMVars (← inferType f))
    let P' := P.replaceFVar x y
    if types.contains P' then continue
    if let some (_, a, b) := P'.eq? then if a == b then continue
    if !P'.hasFVar then continue
    types := types.insert P'
    let new ← keep P' (← inGoal (do mkAppM ``Eq.mp #[← mkCongrArg (← mkLambdaFVars #[x] P) h, f]))
    push new
    -- A question that names the number still leads to what was known of it.
    if st.byRounds && !y.isFVar then
      let ctx ← inGoal getLCtx; let age (v : FVarId) : Nat := (ctx.find? v).map (·.index) |>.getD 0
      if (st.about.getD f #[]).all (age · ≤ age x.fvarId!) then if let some v := (varsOf P').foldl (fun a v => match a with | some a => if age v > age a then some v else some a | none => some v) none then
        modify fun s => { s with beside := s.beside.insertIfNew x.fvarId! v }
/-- The common divisor of a number with zero or with itself, and the proof. -/
def plainCommon (x y : Expr) : W (Option (Expr × Expr)) := do
  let (v, rule) ← if y.int? == some 0 then pure (x, ``gcd_none) else if x.int? == some 0 then pure (y, ``gcd_none') else if x == y then pure (x, ``gcd_self) else return none
  if (← limitsOf v).lo < 0 then return none
  let some h ← askOf (← bounds v) (← inGoal (do mkAppM ``LE.le #[lit 0, v])) | return none
  return some (v, ← inGoal (do mkAppM rule #[h]))
/-- `a = b` is known: whatever was calculated in the same way from both is equal too. -/
partial def equate (a b h : Expr) (deep : Nat := 60) : W Unit := do
  let (a, pa) ← oldest a; let (b, pb) ← oldest b
  if a == b || deep == 0 then return
  let h ← inGoal (do
    let h ← match pa with | some p => mkEqTrans (← mkEqSymm p) h | none => pure h
    match pb with | some p => mkEqTrans h p | none => pure h)
  let ctx ← inGoal getLCtx
  let age (v : Expr) : Nat := if v.isFVar then (ctx.find? v.fvarId!).map (·.index) |>.getD 0 else 0
  let (x, y, h) ← if a.isFVar && (!b.isFVar || age a > age b) then pure (a, b, h) else if b.isFVar then pure (b, a, ← inGoal (do mkEqSymm h)) else return
  let h ← keep (← inGoal (do mkEq x y)) h
  let mut equal := (← get).equal
  for (v, (r, p)) in (← get).equal do if r == x then equal := equal.insert v (y, ← inGoal (do mkEqTrans p h))
  equal := equal.insert x (y, h)
  modify fun s => { s with equal }
  let mut found : Array (Expr × Expr × Expr) := #[]
  for (v, (s, is)) in (← get).names do
    unless v.containsFVar x.fvarId! do continue
    let (v', some same) ← oldest v | continue
    let (v', again) ← canon v'
    let same ← match again with | none => pure same | some p => inGoal (do mkEqTrans same p)
    let is' ← inGoal (do mkEqTrans is same)
    if let some (s', is'') := (← get).names[v']? then
      if s != s' then found := found.push (s, s', ← inGoal (do mkEqTrans is' (← mkEqSymm is'')))
    else modify fun st => { st with names := st.names.insert v' (s, is') }
    if v'.isFVar && v' != s then found := found.push (s, v', is')
    if v'.isAppOfArity ``gcdZ 2 then if let some (g, k) ← plainCommon v'.appFn!.appArg! v'.appArg! then
      found := found.push (s, g, ← inGoal (do mkEqTrans is' (← mkEqSymm k)))
    if !v'.hasFVar then
      let n ← withAtLeastTransparency .all (whnf v')
      if let some n := n.int? <|> (← plain? n) then
        found := found.push (s, lit n, ← inGoal (do mkEqTrans is' (← mkDecideProof (← mkEq v' (lit n)))))
  rewrite x y h
  for (s, s', k) in found do equate s s' k (deep - 1)
  turned x y h deep
where
  /-- With `x = z + c`, the name of `y - c` is `z` from now on. -/
  turned (x y h : Expr) (deep : Nat) : W Unit := do
    let some (e, h') := (← get).sums'[x]? | return
    let (parts, c, facts) ← linear e
    let #[(k, z)] := ordered parts | return
    if !z.isFVar || k.natAbs != 1 then return
    let (more, c', facts') ← linear y
    if more.contains z then return
    let v ← sumOf ((ordered more).map fun (n, x) => (k * n, x)) (k * (c' - c))
    if !isSum v then return
    let some is ← askOf (facts ++ facts' ++ #[h, h']) (← inGoal (do mkEq z v)) | return
    if let some (s, is') := (← get).names[v]? then
      if s != z then equate z s (← inGoal (do mkEqTrans is (← mkEqSymm is'))) (deep - 1)
    else modify fun st => { st with names := st.names.insert v (z, is) }
  plain? (n : Expr) : MetaM (Option Int) := do
    if n.isAppOfArity ``Int.ofNat 1 then return (← getNatValue? n.appArg!) |>.map Int.ofNat
    if n.isAppOfArity ``Int.negSucc 1 then return (← getNatValue? n.appArg!) |>.map Int.negSucc
    return none
/-- The number with this value, named. `is` proves `x = v`. -/
def made (v is : Expr) (lo hi : Int) (from_ : Array Expr) (linear := true) : W Num := do
  if v.int?.isSome then return { val := v, is }
  let (s, h) ← name v
  if linear then push h
  limitBy s lo hi (from_.push h)
  return { val := s, is := ← transEq is (← symmEq h) }

def wanting {α : Type} (c : Expr) : W α := do
  modify fun s => { s with want := some c }; throwError "a question that is open: {c}"

def isTypeOf (e : Expr) (n : Name) (k : Nat) : MetaM Bool := return (← instantiateMVars e).isAppOfArity n k
def widthOf (e : Expr) : W (Option Nat) := inGoal do
  let t ← whnfR (← inferType e)
  if t.isAppOfArity ``BitVec 1 then return ← getNatValue? t.appArg! else return none

mutual
/-- The product of two numbers, named, with what is known of it. Returns the variable and a proof that it is the product. -/
partial def product (a b : Expr) (depth : Nat := 4) : W (Expr × Expr) := do
  let (a, b, turned) := if b.int?.isSome || (a.int?.isNone && Expr.lt b a) then (b, a, true) else (a, b, false)
  let back (s h : Expr) : W (Expr × Expr) := do
    if turned then return (s, ← transEq h (← inGoal (do mkAppM ``Int.mul_comm #[a, b]))) else return (s, h)
  if let some (s, h) := (← get).products[(a, b)]? then return ← back s h
  if let some n := a.int? then
    let plain ← inGoal (do mkAppM ``HMul.hMul #[a, b])
    if let some k := b.int? then return ← back (lit (n * k)) (← inGoal (do mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int (lit (n * k))) (← mkEq (lit (n * k)) plain)))
    if n == 0 then return ← back (lit 0) (← inGoal (do mkEqSymm (← mkAppM ``Int.zero_mul #[b])))
    if n == 1 then return ← back b (← inGoal (do mkEqSymm (← mkAppM ``Int.one_mul #[b])))
  -- A factor of which it is only known that it is a common divisor, where the product with that one has a name.
  if a.isFVar && b.isFVar then for (v, o) in #[(a, b), (b, a)] do for (g, _, _, _) in (← get).commons do
    if g == v || (← get).commons.any (·.1 == v) then continue
    let some (s, h) := (← get).products[if Expr.lt o g then (o, g) else (g, o)]? | continue
    let some k ← ask (← everything) (← inGoal (do mkEq g v)) | continue
    let h ← if Expr.lt o g then transEq h (← inGoal (do mkAppM ``Int.mul_comm #[o, g])) else pure h
    let h ← transEq h (← inGoal (do mkCongrFun (← mkCongrArg (← withLocalDeclD `x int fun x => do withLocalDeclD `y int fun y => do mkLambdaFVars #[x, y] (← mkAppM ``HMul.hMul #[x, y])) k) o))
    let h ← inGoal (do mkExpectedTypeHint h (← mkEq s (← mkAppM ``HMul.hMul #[v, o])))
    let h ← if v == a then pure h else transEq h (← inGoal (do mkAppM ``Int.mul_comm #[v, o]))
    return ← back s h
  if a.int?.isSome then
    let (s, h) ← nameSum (← inGoal (do mkAppM ``HMul.hMul #[a, b]))
    modify fun st => { st with products := st.products.insert (a, b) (s, h), parts := st.parts.insert s (a, b, h) }
    return ← back s h
  let la ← limitsOf a; let lb ← limitsOf b
  let (s, h) ← name (← inGoal (do mkAppM ``HMul.hMul #[a, b]))
  modify fun st => { st with products := st.products.insert (a, b) (s, h), parts := st.parts.insert s (a, b, h) }
  let ends := #[la.lo * lb.lo, la.lo * lb.hi, la.hi * lb.lo, la.hi * lb.hi]
  let lo := ends.foldl min ends[0]!; let hi := ends.foldl max ends[0]!
  if a.int?.isSome then push h; limitBy s lo hi (#[h] ++ (← bounds b))
  else
    let c ← inGoal (do mkAppM ``corners #[h, la.low, la.high, lb.low, lb.high])
    let c ← note c
    limitBy s lo hi (#[c] ++ (← bounds a) ++ (← bounds b))
    if depth > 0 then for (p, y) in #[(a, b), (b, a)] do
      -- `x / g * y` is `y / g * x`, and `g` times that is `x * y`.
      let some (_, g, (x, hx), (_, hy, q)) := (← get).shares.find? fun (p', _, _, (y', _, _)) => p' == p && y' == y | continue
      let h' ← if p == a then pure h else transEq h (← inGoal (do mkAppM ``Int.mul_comm #[a, b]))
      let known (u v s h : Expr) : W Unit := do
        let (u, v, h) ← if Expr.lt v u then pure (v, u, ← transEq h (← inGoal (do mkAppM ``Int.mul_comm #[u, v]))) else pure (u, v, h)
        modify fun st => { st with products := st.products.insertIfNew (u, v) (s, h) }
      known q x s (← inGoal (do mkAppM ``share_turn #[hx, hy, h']))
      let (t, ht) ← product x y (depth - 1)
      let ht ← inGoal (do mkAppM ``share_all #[hx, h', ht])
      known g s t ht
      if let some low ← ask (← bounds s) (← inGoal (do mkAppM ``LE.le #[lit 0, s])) then if let some one ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[lit 1, g])) then
        discard <| note (← inGoal (do mkAppM ``share_less #[ht, low, one]))
      break
    if depth > 0 then
      if let some (plus, c, d, e) := (← get).sums[a]? then
        let (_, hq) ← product c b (depth - 1); let (_, hr) ← product d b (depth - 1)
        discard <| note (← inGoal (do mkAppM (if plus then ``product_add else ``product_sub) #[e, h, hq, hr]))
      else if let some (plus, c, d, e) := (← get).sums[b]? then
        let (_, hq) ← product c a (depth - 1); let (_, hr) ← product d a (depth - 1)
        let h' ← transEq h (← inGoal (do mkAppM ``Int.mul_comm #[a, b]))
        discard <| note (← inGoal (do mkAppM (if plus then ``product_add else ``product_sub) #[e, h', hq, hr]))
  back s h
end


/-- The greatest common divisor of two numbers, named, with what is known of it. It goes back to the numbers from which these two were made: a rest has the same divisors together with the number by which it was divided as the number before. -/
partial def common (x y : Expr) (deep : Nat := 8) : W (Expr × Expr) := do
  let (x', px) ← oldest x; let (y', py) ← oldest y
  let (g, h) ← go x' y'
  -- By now it may be known to be another one.
  let (g, h) ← match ← oldest g with | (g', some k) => pure (g', ← transEq (← symmEq k) h) | _ => pure (g, h)
  inGoal (do show_ fun _ => return m!"  common {x'} {y'}: {g}")
  if px.isNone && py.isNone then return (g, h)
  let same (p : Option Expr) (v : Expr) : W Expr := match p with | some p => pure p | none => inGoal (do mkEqRefl v)
  let k ← inGoal (do mkCongr (← mkCongrArg (mkConst ``gcdZ) (← same px x)) (← same py y))
  return (g, ← transEq h (← symmEq k))
where
  go (x y : Expr) : W (Expr × Expr) := do
    if let some r ← plainCommon x y then return r
    for (g, x', y', h) in (← get).commons do
      if x == x' && y == y' then return (g, h)
      if x == y' && y == x' then return (g, ← inGoal (do mkAppM ``gcd_turn #[h]))
      -- One of the numbers is a common divisor of the other one already.
      for (u, v, turn) in #[(x, y, false), (y, x, true)] do if u == g && (v == x' || v == y') then
        let both ← inGoal (do mkAppM ``gcd_part #[h])
        let k ← inGoal (do mkAppM (if v == y' then ``And.left else ``And.right) #[both])
        return (g, ← if turn then inGoal (do mkAppM ``gcd_turn #[k]) else pure k)
    if deep > 0 then for (u, v, turn) in #[(x, y, false), (y, x, true)] do
      let back (z : Expr) (rule : Expr → MetaM Expr) : W (Expr × Expr) := do
        let (g, h) ← common z v (deep - 1)
        let k ← inGoal (rule h)
        let k ← if turn then inGoal (do mkAppM ``gcd_turn #[k]) else pure k
        known g k; return (g, k)
      for ((cut, n, d), (_, _, r, hr)) in (← get).quotients.toList do if r == u && d == v && n != u then
        return ← back n fun h => mkAppM (if cut then ``gcd_trunc else ``gcd_floor) #[hr, h]
      let (parts, c, facts) ← linear u
      let k := parts.getD v 0
      if k != 0 && u.isFVar && v.isFVar then
        let rest := parts.erase v
        let (z, hz) ← nameSum (← sumOf (ordered rest) c)
        if let some h ← askOf (facts.push hz) (← inGoal (do mkEq u (← mkAppM ``HAdd.hAdd #[z, ← mkAppM ``HMul.hMul #[v, lit k]]))) then
          return ← back z fun h' => mkAppM ``gcd_sum #[h, h']
    let (g, h) ← name (← inGoal (do mkAppM ``gcdZ #[x, y]))
    known g h; return (g, h)
  /-- What is known of the divisor of these two. -/
  known (g h : Expr) : W Unit := do
    let some (_, _, v) := (← inGoal (do instantiateMVars (← inferType h))).eq? | return
    let (x, y) := (v.appFn!.appArg!, v.appArg!)
    let lx ← limitsOf x; let ly ← limitsOf y
    let zero (v : Expr) : W (Option Expr) := do ask (← bounds v) (← inGoal (do mkAppM ``LE.le #[lit 0, v]))
    let facts ← match ← zero x, ← zero y with
      | some a, some b => inGoal (do mkAppM ``gcd_facts' #[h, a, b])
      | _, _ => inGoal (do mkAppM ``gcd_facts #[h])
    let facts ← note facts
    if g.isFVar && (← get).limits[g]?.isNone then
      let most := max (max lx.lo.natAbs lx.hi.natAbs) (max ly.lo.natAbs ly.hi.natAbs)
      limitBy g 0 most (#[facts, ← inGoal (do mkAppM ``gcd_low #[h])] ++ (← bounds x) ++ (← bounds y))
    modify fun s => { s with commons := s.commons.push (g, x, y, h) }
/-- Both numbers divided by their common divisor. -/
def shared (g : Expr) : W Unit := do
  if (← get).shares.any fun (_, g', _) => g' == g then return
  let some (_, x, y, h) := (← get).commons.find? (·.1 == g) | return
  let one (x h : Expr) : W (Expr × Expr) := do
    let (p, hp) ← name (← inGoal (do mkAppM ``HDiv.hDiv #[x, g]))
    let is ← inGoal (do mkAppM ``gcd_share #[h, hp])
    let l ← limitsOf x
    if let some low ← ask (← bounds x) (← inGoal (do mkAppM ``LE.le #[lit 0, x])) then
      let size ← note (← inGoal (do mkAppM ``share_size #[h, hp, low]))
      limitBy p (if l.lo ≥ 1 then 1 else 0) l.hi (#[size] ++ (← bounds x))
    else
      let size ← note (← inGoal (do mkAppM ``share_size' #[h, hp]))
      limitBy p l.lo (max l.hi 0) (#[size] ++ (← bounds x))
    let (a, b, is') ← if Expr.lt p g then pure (p, g, ← transEq is (← inGoal (do mkAppM ``Int.mul_comm #[g, p]))) else pure (g, p, is)
    modify fun s => { s with products := s.products.insert (a, b) (x, is') }
    return (p, is)
  let (p, hx) ← one x h
  let (q, hy) ← one y (← inGoal (do mkAppM ``gcd_turn #[h]))
  modify fun s => { s with shares := s.shares ++ #[(p, g, (x, hx), (y, hy, q)), (q, g, (y, hy), (x, hx, p))] }

/-- A proof whose type has no function applied to a value in it. -/
def tidy (h : Expr) : W Expr := inGoal (do mkExpectedTypeHint h (← Core.betaReduce (← instantiateMVars (← inferType h))))
def shown (x : Option Expr) : W Expr := match x with | some x => pure x | none => throwError "not shown"
def nonzero (b : Expr) : W (Option Expr) := do
  let claim ← inGoal (do mkAppM ``Ne #[b, lit 0])
  if let some h ← ask (← bounds b) claim then return some h
  ask (← everything) claim
/-- Quotient and rest of a number that is a known multiple of the divisor, or lies less than one divisor above it. -/
def again (cut : Bool) (a b n : Expr) : W (Option (Expr × Expr × Expr × Expr)) := do
  let known ← everything
  let both (h : Expr) (q r : Expr) : W (Option (Expr × Expr × Expr × Expr)) := do
    return some (q, ← inGoal (do mkAppM ``And.left #[h]), r, ← inGoal (do mkAppM ``And.right #[h]))
  if let some h ← (if a == b then some <$> inGoal (do mkEqRefl a) else do ask known (← inGoal (do mkEq a b))) then
    return ← both (← inGoal (do mkAppM (if cut then ``self_trunc else ``self_floor) #[h, n])) (lit 1) (lit 0)
  let less ← inGoal (do mkAppM ``LT.lt #[a, b])
  let low ← inGoal (do if cut then mkAppM ``LT.lt #[← mkAppM ``Neg.neg #[a], b] else mkAppM ``LE.le #[lit 0, a])
  if let some h ← ask known (mkAnd low less) then
    return ← both (← inGoal (do mkAppM (if cut then ``small_trunc else ``small_floor) #[h])) (lit 0) a
  -- Another number that was divided by the same one, a few divisors away.
  let (lb, cb, fb) ← linear b; let (la, ca, fa) ← linear a
  if let some (x, kb) := (ordered lb)[0]?.map fun (k, x) => (x, k) then for ((cut', a', d), (q, hq, r, hr)) in (← get).quotients.toList do
    if cut' != cut || d != b || a' == a || !a'.isFVar then continue
    let (l', c', f') ← linear a'
    let gap := la.getD x 0 - l'.getD x 0
    if gap == 0 || gap % kb != 0 || (gap / kb).natAbs > 4 then continue
    let k := gap / kb
    let left := l'.fold (fun m x c => m.insert x (m.getD x 0 - c)) la
    let left := lb.fold (fun m x c => m.insert x (m.getD x 0 - k * c)) left
    if ca - c' != k * cb || !(ordered left).isEmpty then continue
    let some h ← askOf (fa ++ f' ++ fb) (← inGoal (do mkEq a (← mkAppM ``HAdd.hAdd #[a', ← mkAppM ``HMul.hMul #[lit k, b]]))) | continue
    let (s, hs) ← nameSum (← inGoal (do mkAppM ``HAdd.hAdd #[q, lit k]))
    if !cut then return ← both (← inGoal (do mkAppM ``next_floor #[h, n, hq, hr, hs])) s r
    let zero (v : Expr) : W (Option Expr) := do ask known (← inGoal (do mkAppM ``LE.le #[lit 0, v]))
    let some l ← zero a' | continue
    let some m ← zero a | continue
    return ← both (← inGoal (do mkAppM ``next_trunc #[h, n, hq, hr, hs, l, m])) s r
  for ((x, y), (p, _)) in (← get).products.toList do
    if x == b || y == b then
      let q := if x == b then y else x
      let (_, hp) ← product b q
      if cut then if let some h ← ask known (← inGoal (do mkEq a p)) then return ← both (← inGoal (do mkAppM ``back_exact #[hp, h, n])) q (lit 0)
      -- One divisor more than a known multiple.
      let more ← inGoal (do mkAppM ``HAdd.hAdd #[p, b])
      if let some h ← ask known (← inGoal (do mkEq a more)) then
        let (q', hq) ← nameSum (← inGoal (do mkAppM ``HAdd.hAdd #[q, lit 1]))
        let hp' ← inGoal (do mkAppM ``one_more #[hp, hq])
        if cut then return ← both (← inGoal (do mkAppM ``back_exact #[hp', h, n])) q' (lit 0)
        if let some pos ← ask known (← inGoal (do mkAppM ``LT.lt #[lit 0, b])) then
          let same ← inGoal (do mkAppM ``as_sum #[h]); let none_ ← inGoal (do mkAppM ``Int.le_refl #[lit 0])
          return ← both (← inGoal (do mkAppM ``back_floor #[hp', same, none_, pos])) q' (lit 0)
      let rest ← inGoal (do mkAppM ``HSub.hSub #[a, p])
      let some near ← ask known (← inGoal (do return mkAnd (← mkAppM ``LE.le #[lit 0, rest]) (← mkAppM ``LT.lt #[rest, b]))) | continue
      let zero? ← if cut then ask known (← inGoal (do mkAppM ``LE.le #[lit 0, a])) else pure none
      if cut && zero?.isNone then continue
      let (r, hr) ← nameSum rest
      let some h ← ask (known.push hr) (← inGoal (do mkEq a (← mkAppM ``HAdd.hAdd #[p, r]))) | continue
      let some near ← ask #[near, hr] (← inGoal (do return mkAnd (← mkAppM ``LE.le #[lit 0, r]) (← mkAppM ``LT.lt #[r, b]))) | continue
      let few ← inGoal (do return #[hp, h, ← mkAppM ``And.left #[near], ← mkAppM ``And.right #[near]])
      let h ← match zero? with | some z => inGoal (do mkAppM ``back_trunc (few.push z)) | none => inGoal (do mkAppM ``back_floor few)
      return ← both h q r
  return none
/-- Quotient and rest, named, with what is known of both; rounded towards zero (`cut`) or down. -/
partial def divided (cut : Bool) (a b : Expr) : W (Option (Expr × Expr × Expr × Expr)) := do
  if let some r := (← get).quotients[(cut, a, b)]? then return some r
  inGoal (do show_ fun _ => return m!"  divide {cut} {a} by {b}")
  if let some n := a.int? then if let some k := b.int? then if k != 0 && (cut || k > 0) then
    let one (f : Name) (v : Int) : W Expr := inGoal (do mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int (lit v)) (← mkEq (lit v) (← mkAppM f #[a, b])))
    let (q, r) := if cut then (n.tdiv k, n.tmod k) else (n / k, n % k)
    return some (lit q, ← one (if cut then ``Int.tdiv else ``HDiv.hDiv) q, lit r, ← one (if cut then ``Int.tmod else ``HMod.hMod) r)
  if let some d := b.int? then if d > 0 then
    let l ← limitsOf a
    let save (r : Expr × Expr × Expr × Expr) : W (Option (Expr × Expr × Expr × Expr)) := do
      modify fun s => { s with quotients := s.quotients.insert (cut, a, b) r }
      let (q, hq, rest, hr) := r
      if !cut && q.isFVar then
        -- Only of an older name, so that a chain of quotients has an end.
        let ctx ← inGoal getLCtx
        let age (v : Expr) : Nat := (ctx.find? v.fvarId!).map (·.index) |>.getD 0
        if !(← get).halves.contains q && a.isFVar && age a < age q then modify fun s => { s with halves := s.halves.insert q (a, d, hq) }
        let k ← limitsOf q
        if l.lo / d > k.lo || l.hi / d < k.hi then
          let all ← inGoal (do mkAppM ``floor #[hq, hr, ← mkEqRefl (← mkAppM ``HMul.hMul #[b, q]), ← mkDecideProof (← mkAppM ``LT.lt #[lit 0, b])])
          let whole ← inGoal (do mkAppM ``HMul.hMul #[b, q])
          let all ← typed all (← inGoal (do return mkAnd (← mkEq a (← mkAppM ``HAdd.hAdd #[whole, rest])) (mkAnd (← mkAppM ``LE.le #[lit 0, rest]) (← mkAppM ``LT.lt #[rest, b]))))
          limitBy q (max (l.lo / d) k.lo) (min (l.hi / d) k.hi) (#[all] ++ (← bounds a) ++ (← bounds q))
      return some r
    if l.lo ≥ 0 then
      let zero ← shown (← askOf (← bounds a) (← inGoal (do mkAppM ``LE.le #[lit 0, a])))
      if cut then
        let some (q, hq, r, hr) ← divided false a b | return none
        return ← save (q, ← inGoal (do mkAppM ``trunc_floor #[zero, hq]), r, ← inGoal (do mkAppM ``rest_floor #[zero, hr]))
      if l.hi < d then
        let less ← shown (← askOf (← bounds a) (← inGoal (do mkAppM ``LT.lt #[a, b])))
        return ← save (lit 0, ← inGoal (do mkAppM ``small_div #[zero, less]), a, ← inGoal (do mkAppM ``small_mod #[zero, less]))
    if cut && l.hi ≤ 0 && a.isFVar then
      -- Of what is below zero, by the number without its sign.
      let minus (x : Expr) : W (Expr × Expr) := do nameSum (← inGoal (do mkAppM ``Neg.neg #[x]))
      let below ← shown (← askOf (← bounds a) (← inGoal (do mkAppM ``LE.le #[a, lit 0])))
      let (n, hn) ← minus a
      let some (q, hq, r, hr) ← divided false n b | return none
      let (q', hq') ← minus q; let (r', hr') ← minus r
      return ← save (q', ← inGoal (do mkAppM ``trunc_below #[below, hn, hq, hq']), r', ← inGoal (do mkAppM ``rest_below #[below, hn, hr, hr']))
    if !cut && d > 1 then
      -- A quotient of a quotient is one quotient.
      if let (some (v, c, h), false) := ((← get).halves[a]?, (← get).dividing.contains (a, d)) then
        modify fun s => { s with dividing := s.dividing.push (a, d) }
        let whole ← try divided false v (lit (c * d)) finally modify fun s => { s with dividing := s.dividing.pop }
        let some (q, hq, _, _) := whole | return none
        let pos ← inGoal (do mkDecideProof (← mkAppM ``LE.le #[lit 0, lit c]))
        let he ← inGoal (do mkDecideProof (← mkEq (lit (c * d)) (← mkAppM ``HMul.hMul #[lit c, b])))
        let hq ← inGoal (do mkAppM ``nest_div #[h, pos, he, hq])
        let (r, hr) ← nameSum (← inGoal (do mkAppM ``HSub.hSub #[a, ← mkAppM ``HMul.hMul #[b, q]]))
        let hr ← inGoal (do mkAppM ``rest_of #[hq, hr])
        if r.isFVar then
          let (lo, hi) ← inGoal (do return (← mkAppM ``LE.le #[lit 0, r], ← mkAppM ``LT.lt #[r, b]))
          let all ← inGoal (do mkAppM ``floor #[hq, hr, ← mkEqRefl (← mkAppM ``HMul.hMul #[b, q]), ← mkDecideProof (← mkAppM ``LT.lt #[lit 0, b])])
          let all ← note (← inGoal (do mkExpectedTypeHint all (mkAnd (← mkEq a (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[b, q], r])) (mkAnd lo hi))))
          let first ← inGoal (do mkAppM ``And.left #[all])
          modify fun s => { s with whole := s.whole.insert (a, d) (q, hq, r, hr, first) }
          let old ← limitsOf r
          limitBy r (max 0 old.lo) (min (d - 1) old.hi) (#[all] ++ (← bounds r))
        return ← save (q, hq, r, hr)
      -- Numbers that go up by rounds: each is told by the rest of the first one.
      if (← get).byRounds && d ≤ 1000 then
        let (parts, c, _) ← linear a
        if let #[(1, x)] := ordered parts then if x != a && c != 0 && x.isFVar && !(← get).dividing.contains (x, d) then
          modify fun s => { s with dividing := s.dividing.push (a, d) }
          try discard <| divided false x b finally modify fun s => { s with dividing := s.dividing.pop }
      let mut found : Option (Array (Int × Expr) × Int × Int × Array (Int × Expr) × Array Expr) := none
      for d' in [d, 0] do if found.isNone then
        let (parts, c, facts) ← linear a d'
        let parts := ordered parts
        let outer := parts.filter (·.1 % d == 0); let inner := parts.filter (·.1 % d != 0)
        let c' := if inner.isEmpty || (← get).byRounds then c % d else if c % d == 0 then 0 else c
        if !facts.isEmpty && (!outer.isEmpty || c' != c) then
          -- With quotients put together only when no rest has to be divided again.
          let (lo, hi, _) ← interval (← sumOf inner c')
          if d' == 0 || lo ≥ 0 && hi < d then found := some (outer, c, c', inner, facts)
      -- Not when that is the very number for which this one is asked.
      if let some (_, _, c', inner, _) := found then
        if (← get).dividing.contains ((← nameSum (← sumOf inner c')).1, d) then found := none
      if let some (outer, c, c', inner, facts) := found then
        let (m, hm) ← nameSum (← sumOf (outer.map fun (k, x) => (k / d, x)) ((c - c') / d))
        let (R, hR) ← nameSum (← sumOf inner c')
        let some h ← askOf (facts ++ #[hm, hR]) (← inGoal (do mkEq a (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[b, m], R]))) | throwError "not the sum"
        modify fun s => { s with dividing := s.dividing.push (a, d) }
        let some (q, hq, r, hr) ← (try divided false R b finally modify fun s => { s with dividing := s.dividing.pop }) | return none
        let pos ← inGoal (do mkDecideProof (← mkAppM ``LT.lt #[lit 0, b]))
        let (n, hn) ← if q.int? == some 0 then do
            let (some h) ← askOf #[] (← inGoal (do mkEq m (← mkAppM ``HAdd.hAdd #[m, q]))) | throwError "not the same"
            pure (m, h)
          else if m.int? == some 0 then do
            let (some h) ← askOf #[] (← inGoal (do mkEq q (← mkAppM ``HAdd.hAdd #[m, q]))) | throwError "not the same"
            pure (q, h)
          else nameSum (← inGoal (do mkAppM ``HAdd.hAdd #[m, q]))
        return ← save (n, ← inGoal (do mkAppM ``shift_div #[h, pos, hq, hn]), r, ← inGoal (do mkAppM ``shift_mod #[h, hr]))
      -- A factor that everything has.
      let (parts, c, facts) ← linear a
      let parts := ordered parts
      let g : Int := (parts.foldl (fun g (k, _) => Nat.gcd g k.natAbs) (Nat.gcd c.natAbs d.natAbs) : Nat)
      if g > 1 && !parts.isEmpty then
        let (R, hR) ← nameSum (← sumOf (parts.map fun (k, x) => (k / g, x)) (c / g))
        let some h ← askOf (facts.push hR) (← inGoal (do mkEq a (← mkAppM ``HMul.hMul #[lit g, R]))) | throwError "not the multiple"
        let some (q, hq, r', hr') ← divided false R (lit (d / g)) | return none
        let pos ← inGoal (do mkDecideProof (← mkAppM ``LT.lt #[lit 0, lit g]))
        let hd ← inGoal (do mkDecideProof (← mkEq b (← mkAppM ``HMul.hMul #[lit g, lit (d / g)])))
        let (r, hr) ← nameSum (← inGoal (do mkAppM ``HMul.hMul #[lit g, r']))
        return ← save (q, ← inGoal (do mkAppM ``scale_div #[h, pos, hd, hq]), r, ← inGoal (do mkAppM ``scale_mod #[h, pos, hd, hr', hr]))
  if b.isFVar && !(← get).commons.isEmpty then
    if (← get).commons.any (·.1 == b) then shared b
    else for (g, _, _, _) in (← get).commons do
      -- A divisor of which it is only known that it is the common one.
      let some h ← ask (← everything) (← inGoal (do mkEq g b)) | continue
      let some (q, hq, r, hr) ← divided cut a g | return none
      let turn (h' : Expr) : W Expr := inGoal (do
        let P ← instantiateMVars (← inferType h')
        mkExpectedTypeHint (← mkAppM ``Eq.mp #[← mkCongrArg (← mkLambdaFVars #[g] P) h, h']) (P.replaceFVar g b))
      let r := (q, ← turn hq, r, ← turn hr)
      modify fun s => { s with quotients := s.quotients.insert (cut, a, b) r }
      return some r
  let some n ← nonzero b | return none
  if b.int?.isNone then if let some r ← again cut a b n then
    modify fun s => { s with quotients := s.quotients.insert (cut, a, b) r }
    return some r
  let la ← limitsOf a; let lb ← limitsOf b
  let plus := la.lo ≥ 0 && lb.lo ≥ 0
  unless cut || plus || b.int?.any (· > 0) do return none
  let (q, hq) ← name (← inGoal (do mkAppM (if cut then ``Int.tdiv else ``HDiv.hDiv) #[a, b]))
  let (r, hr) ← name (← inGoal (do mkAppM (if cut then ``Int.tmod else ``HMod.hMod) #[a, b]))
  modify fun s => { s with beside := s.beside.insert q.fvarId! r.fvarId! }
  let pos ← if cut then pure n else shown (← ask ((← everything).push n ++ (← bounds b)) (← inGoal (do mkAppM ``LT.lt #[lit 0, b])))
  let spec (hp : Expr) : W Expr := inGoal (do mkAppM (if cut then ``Walk.trunc else ``Walk.floor) #[hq, hr, hp, pos])
  let top := max lb.lo.natAbs lb.hi.natAbs - 1
  if let some c := b.int? then
    let whole ← inGoal (do mkAppM ``HMul.hMul #[b, q])
    let all ← spec (mkApp2 (mkConst ``Eq.refl [1]) int whole)
    let facts := #[all] ++ (← bounds a)
    let one := if cut then la.lo.tdiv c else la.lo / c; let two := if cut then la.hi.tdiv c else la.hi / c
    if plus || !cut then
      let zero ← inGoal (do mkAppM ``LE.le #[lit 0, r]); let less ← inGoal (do mkAppM ``LT.lt #[r, b])
      let sum ← inGoal (do mkEq a (← mkAppM ``HAdd.hAdd #[whole, r]))
      let all ← note (← shown (← ask facts (mkAnd sum (mkAnd zero less))))
      let first ← inGoal (do mkAppM ``And.left #[all])
      modify fun s => { s with whole := s.whole.insert (a, c) (q, hq, r, hr, first), halves := s.halves.insert q (a, c, hq) }
    else discard <| note all
    limitBy q (min one two) (max one two) facts
    limitBy r (if plus || !cut then 0 else if la.lo ≥ 0 then 0 else -(top : Int)) (if la.hi ≤ 0 && cut then 0 else top) facts
  else
    let size := max la.lo.natAbs la.hi.natAbs
    if plus then
      let ha ← shown (← ask (← bounds a) (← inGoal (do mkAppM ``LE.le #[lit 0, a]))); let hb ← shown (← ask (← bounds b) (← inGoal (do mkAppM ``LE.le #[lit 0, b])))
      let low ← tidy <| ← inGoal (do mkEqMPR (← mkCongrArg (← withLocalDeclD `x int fun x => do mkLambdaFVars #[x] (← mkAppM ``LE.le #[lit 0, x])) hq) (← mkAppOptM (if cut then ``trunc_nonneg else ``floor_nonneg) #[a, b, ha, hb]))
      let high ← if cut then do
          let l ← shown (← ask (← bounds a) (← inGoal (do mkAppM ``LE.le #[lit (-la.hi), a])))
          inGoal (do mkAppM ``And.right #[← mkAppOptM ``trunc_size #[a, b, lit la.hi, l, la.high]])
        else inGoal (do mkAppOptM ``floor_size #[a, b, ha])
      let high ← tidy <| ← inGoal (do mkEqMPR (← mkCongrArg (← withLocalDeclD `x int fun x => do mkLambdaFVars #[x] (← mkAppM ``LE.le #[x, if cut then lit la.hi else a])) hq) high)
      discard <| note high
      limitBy q 0 la.hi (#[low, high] ++ (← bounds a))
    else
      let l ← shown (← ask (← bounds a) (← inGoal (do mkAppM ``LE.le #[lit (-(size : Int)), a]))); let h ← shown (← ask (← bounds a) (← inGoal (do mkAppM ``LE.le #[a, lit size])))
      let both ← inGoal (do mkAppOptM ``trunc_size #[a, b, lit size, l, h])
      let both ← tidy <| ← inGoal (do mkEqMPR (← mkCongrArg (← withLocalDeclD `x int fun x => do mkLambdaFVars #[x] (mkAnd (← mkAppM ``LE.le #[lit (-(size : Int)), x]) (← mkAppM ``LE.le #[x, lit size]))) hq) both)
      limitBy q (-(size : Int)) size #[both]
    let (_, hp) ← product b q
    let all ← note (← spec hp)
    -- On its own, so that a question about the rest finds it without the product.
    let less ← inGoal (do mkAppM ``LT.lt #[r, b])
    let small ← if cut && !plus then inGoal (do return mkAnd (← mkAppM ``LT.lt #[← mkAppM ``Neg.neg #[b], r]) less) else pure less
    if let some h ← askOf (#[all] ++ (← bounds a) ++ (← bounds b)) small then discard <| note h
    limitBy r (if la.lo ≥ 0 then 0 else -(top : Int)) (if la.hi ≤ 0 && cut then 0 else top) (#[all, n] ++ (← bounds a) ++ (← bounds b))
  let plain (v hv : Expr) : W (Expr × Expr) := do
    let some l := (← get).limits[v]? | return (v, hv)
    if l.lo != l.hi then return (v, hv)
    let some h ← askOf #[l.low, l.high] (← inGoal (do mkEq (lit l.lo) v)) | return (v, hv)
    return (lit l.lo, ← transEq h hv)
  let (q, hq) ← plain q hq; let (r, hr) ← plain r hr
  let out := (q, hq, r, hr)
  modify fun s => { s with quotients := s.quotients.insert (cut, a, b) out }
  return some out

open Lean Meta Elab Tactic

/-- A loop whose number of rounds nobody knows. What holds of its variables before one round (`I`) and holds again when it comes back is enough, if a number that is never negative gets smaller each time. The claim may be about everything that comes after the loop. -/
theorem by_rounds {σ α : Type} {round : σ → Outcome (Step σ α)} (G : Outcome α → Prop) (I : σ → Prop) (m : σ → Int) (s : σ) (start : I s)
    (each : ∀ s, I s → (∀ t, I t → 0 ≤ m t → m t < m s → G (loop round t)) → G (loop round s)) : G (loop round s) := by
  generalize size : (m s).toNat = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih => exact each s start fun t ht low less => ih (m t).toNat (by omega) t ht rfl
/-- What follows a round. -/
def after {σ α : Type} (round : σ → Outcome (Step σ α)) : Step σ α → Outcome α
  | .next t => loop round t
  | .done a => .value a
/-- A round seen from outside: so a loop inside it comes to the front. -/
theorem loop_open {σ α : Type} (round : σ → Outcome (Step σ α)) (s : σ) {r : Outcome (Step σ α)} (h : round s = r) : loop round s = r.bind (after round) := by
  rw [loop_eq, h]; cases r with
  | value v => cases v <;> rfl
  | throws e => rfl
  | unfinished => rfl
theorem goes_on {β : Type} {C : β → Prop} {x y : β} (h : x = y) (k : C y) : C x := h ▸ k

/-! ### Loops in the examples -/

/-- The parts of the variables of a loop, each with its type. -/
partial def leaves (e t : Expr) : MetaM (Array (Expr × Expr)) := do
  let t ← whnfR t
  if t.isAppOfArity ``Prod 2 then
    return (← leaves (← mkAppM ``Prod.fst #[e]) (t.getArg! 0)) ++ (← leaves (← mkAppM ``Prod.snd #[e]) (t.getArg! 1))
  return #[(e, t)]
/-- Fields of what is written out are taken from there. -/
def outright (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce (← instantiateMVars e)
  Meta.transform e (post := fun e => do
    if let .proj _ i x := e then if let some y ← projectCore? x i then return .visit y.headBeta
    let .const n _ := e.getAppFn | return .continue
    let some info ← getProjectionFnInfo? n | return .continue
    if info.fromClass || e.getAppNumArgs != info.numParams + 1 then return .continue
    let some y ← projectCore? e.appArg! info.i | return .continue
    return .visit y.headBeta)
def kernelValue (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
def bitsOf (e : Expr) : MetaM (Option Nat) := do
  let v ← kernelValue (← mkAppM ``BitVec.toNat #[e]); return v.rawNatLit? <|> v.nat?
def fixedBits (w n : Nat) : Expr := toExpr (BitVec.ofNat w n)
/-- A value without variables, calculated as far as the code asks for it: numbers and what is built of them. -/
partial def calculated (e : Expr) (fuel : Nat := 40) : MetaM Expr := do
  if fuel == 0 then return e
  let t ← whnfR (← inferType e)
  if t.isAppOfArity ``BitVec 1 then
    let some w ← getNatValue? t.appArg! | return e
    let some n ← bitsOf e | return e
    return fixedBits w n
  let v ← kernelValue e
  let .const c _ := v.getAppFn | return e
  let some (.ctorInfo info) := (← getEnv).find? c | return e
  let mut a := v.getAppArgs
  for i in [info.numParams:a.size] do a := a.set! i (← calculated a[i]! (fuel - 1))
  return mkAppN v.getAppFn a
/-- What a method without variables ends with; also through loops, where the kernel does not go. Nothing when it takes too many steps or stands still. -/
partial def run (e : Expr) (steps : IO.Ref Nat) : MetaM (Option Expr) := do
  let n ← steps.get
  if n == 0 then return none
  steps.set (n - 1)
  let e := e.consumeMData
  if e.isLet then
    let v ← if e.letValue!.isLambda then pure e.letValue! else calculated e.letValue!
    return ← run (e.letBody!.instantiate1 v) steps
  if e.isHeadBetaTarget then return ← run e.headBeta steps
  let .const c _ := e.getAppFn | do
    let e' ← whnfCore e
    if e' == e then return none else return ← run e' steps
  let a := e.getAppArgs
  if c == ``Outcome.value || c == ``Outcome.throws || c == ``Outcome.unfinished then return some e
  if c == ``Outcome.bind && a.size == 4 then
    let some x ← run a[2]! steps | return none
    if x.isAppOfArity ``Outcome.value 2 then return ← run (.app a[3]! (← calculated x.appArg!)) steps
    if x.isAppOfArity ``Outcome.throws 2 then return some (mkApp2 (mkConst ``Outcome.throws) a[1]! x.appArg!)
    return none
  if c == ``Dotnet.loop && a.size == 4 then
    let some (_, some r) ← rounds a[2]! a[3]! 400 | return none
    return some r
  if (c == ``ite || c == ``cond) && a.size ≥ 4 then
    let b ← kernelValue (← if c == ``ite then mkAppOptM ``Decidable.decide #[a[1]!, a[2]!] else pure a[1]!)
    let rest := if c == ``ite then 5 else 4
    if b.isConstOf ``Bool.true then return ← run (mkAppN a[rest-2]! a[rest:]) steps
    if b.isConstOf ``Bool.false then return ← run (mkAppN a[rest-1]! a[rest:]) steps
    return none
  if (`Compiled).isPrefixOf c then if let some e' ← delta? e then return ← run e' steps
  let e' ← whnfCore e
  if e' != e then return ← run e' steps
  let e' ← kernelValue e
  if e' == e then return none else run e' steps
where
  /-- The variables before each round, and what the loop ends with. -/
  rounds (round s : Expr) (most : Nat) : MetaM (Option (Array Expr × Option Expr)) := do
    let mut s ← calculated s
    let mut all := #[s]
    for _ in [0:most] do
      let some r ← run (.app round s) steps | return some (all, none)
      unless r.isAppOfArity ``Outcome.value 2 do return some (all, some r)
      let v ← kernelValue r.appArg!
      if v.isAppOfArity ``Step.done 3 then
        let α := v.getArg! 1
        return some (all, some (mkApp2 (mkConst ``Outcome.value) α v.appArg!))
      unless v.isAppOfArity ``Step.next 3 do return some (all, none)
      s ← calculated v.appArg!
      all := all.push s
    return some (all, none)

/-! The same by the interpreter, which is a hundred times faster. A loop without an end would never come back there, so every loop in a method that is run gets a last round. -/

/-- A loop that is given up after 200 rounds. -/
def bounded {σ α : Type} (round : σ → Outcome (Step σ α)) (s : σ) : Outcome α := go 200 s
where go : Nat → σ → Outcome α
  | 0, _ => .unfinished
  | n + 1, s => match round s with
    | .value (.next t) => go n t
    | .value (.done a) => .value a
    | .throws e => .throws e
    | .unfinished => .unfinished
/-- The variables before each round, and whether the loop ends in time. -/
def trail {σ α : Type} (round : σ → Outcome (Step σ α)) (parts : σ → Array Nat) (most : Nat) (s : σ) : Array (Array Nat) × Bool := go most s #[parts s]
where go : Nat → σ → Array (Array Nat) → Array (Array Nat) × Bool
  | 0, _, a => (a, false)
  | n + 1, s, a => match round s with
    | .value (.next t) => go n t (a.push (parts t))
    | .unfinished => (a, false)
    | _ => (a, true)
abbrev Trails := Array (Array Nat) → Array (Array (Array Nat) × Bool)
unsafe def trailsUnsafe (e : Expr) : MetaM Trails := Lean.Meta.evalExpr Trails (mkConst ``Trails) e (checkMeta := false)
@[implemented_by trailsUnsafe] opaque trailsOf (e : Expr) : MetaM Trails
/-- A term in which all loops, also those in the methods that it calls, have a last round. Nothing when a method calls itself. -/
partial def tamed (e : Expr) (names : IO.Ref (NameMap Name)) (deep : Nat := 100) : MetaM (Option Expr) := do
  if deep == 0 then return none
  for c in e.getUsedConstants do
    if (← names.get).contains c then continue
    if c == ``Dotnet.recursion then return none
    if c == ``Dotnet.loop then names.modify (·.insert c ``bounded); continue
    let some (.defnInfo d) := (← getEnv).find? c | continue
    unless (`Compiled).isPrefixOf c || (`Dotnet).isPrefixOf c do continue
    if c == ``bounded then continue
    let some v ← tamed d.value names (deep - 1) | return none
    if v == d.value then names.modify (·.insert c c); continue
    let new := c ++ `tamed
    addAndCompile (.defnDecl { d with name := new, value := v, all := [new] })
    names.modify (·.insert c new)
  let all ← names.get
  return some (e.replace fun
    | .const c us => match all.find? c with | some n => if n == c then none else some (.const n us) | none => none
    | _ => none)
/-- The loop in these examples, given as the bits of the variables in `vars`. -/
def trails (round start σ : Expr) (vars : Array (Expr × Nat)) (runs : Array (Array Nat)) (most : Nat) : W (Option (Array (Array (Array Nat) × Bool))) := do
  let old ← getEnv
  let (env, known) := (← get).runner.getD (old.unlockAsync, {})
  let names ← IO.mkRef known
  let before := env
  let (r, env) ← inGoal (do
    try
      setEnv env
      let some round ← tamed round names | return (none, env)
      let some start ← tamed start names | return (none, env)
      let env ← getEnv
      let nat := mkConst ``Nat
      let e ← withLocalDeclD `x (← mkAppM ``Array #[nat]) fun x => do
        let parts ← withLocalDeclD `s σ fun s => do
          mkLambdaFVars #[s] (← mkArrayLit nat (← (← leaves s σ).toList.mapM fun (e, t) => do if t.isAppOfArity ``BitVec 1 then mkAppM ``BitVec.toNat #[e] else return mkNatLit 0))
        let body ← mkAppM ``trail #[round, parts, mkNatLit most, start]
        let mut body := body
        for (v, w) in vars, k in [0:vars.size] do
          let n ← mkAppM ``Array.getD #[x, mkNatLit k, mkNatLit 0]
          body := body.replaceFVar v (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) n)
        mkLambdaFVars #[x] body
      let e ← withLocalDeclD `a (← mkAppM ``Array #[← mkAppM ``Array #[nat]]) fun a => do mkLambdaFVars #[a] (← mkAppM ``Array.map #[e, a])
      if e.hasFVar || e.hasMVar then return (none, before)
      let f ← trailsOf e
      return (some (f runs), env)
    catch problem =>
      show_ fun _ => return m!"  not run by the interpreter: {problem.toMessageData}"
      return (none, before))
  setEnv old
  let names ← names.get
  modify fun s => { s with runner := some (env, if r.isSome then names else known) }
  return r

/-! ### What may hold before every round -/

/-- Something that may hold of the variables, from their parts. -/
structure Guess where
  text : String
  says : Array Expr → MetaM Expr
  /-- What has to have a name first: how far this rest has come on these ways. The names stand behind the parts. -/
  names : Option (Expr × Array (Int × Int)) := none
  /-- What is tried when it turns out not to be so. -/
  instead : Array Guess := #[]
instance : Inhabited Guess := ⟨{ text := "", says := fun _ => return mkConst ``True }⟩
/-- A loop on which an induction runs. -/
structure Plan where
  guesses : Array Guess
  /-- The number that gets smaller, from the parts of the variables. -/
  measure : Array Expr → MetaM Expr
  /-- What else may get smaller. -/
  others : Array (Array Expr → MetaM Expr) := #[]
  /-- The variables in some examples: which example, and the parts. -/
  samples : Array (Nat × Array (Option Nat))
  /-- All examples make the same small number of rounds. -/
  counted : Bool := false
/-- The number that goes one way in a loop, in an example and as a term. -/
structure Leading where
  /-- Which variable it is, when it is one of them as it stands. -/
  place : Option Nat := none
  value : Array (Option Nat) → Int
  says : Array Expr → MetaM Expr
  least : Int
  most : Int
def signedOf (w n : Nat) : Int := if 2 * n < 2 ^ w then n else (n : Int) - 2 ^ w
def intOf (e : Expr) : MetaM Expr := mkAppM ``BitVec.toInt #[e]
def natOf (e : Expr) : MetaM Expr := do mkAppOptM ``Nat.cast #[int, none, ← mkAppM ``BitVec.toNat #[e]]
/-- The numbers written in a term, also in the methods that it calls. -/
def constantsIn (e : Expr) : MetaM (Array Nat) := do
  let found ← IO.mkRef (#[] : Array Nat)
  let seen ← IO.mkRef ({} : NameSet)
  let rec go (e : Expr) (deep : Nat) : MetaM Unit := do
    let deep + 1 := deep | return
    let todo ← IO.mkRef (#[] : Array Name)
    e.forEach fun e => do
      if e.isAppOfArity ``BitVec.ofNat 2 then if let some n := (e.getArg! 1).nat? <|> (e.getArg! 1).rawNatLit? then unless (← found.get).contains n do found.modify (·.push n)
      if e.isAppOfArity ``OfNat.ofNat 3 then if (e.getArg! 0).isAppOfArity ``BitVec 1 then if let some n := (e.getArg! 1).rawNatLit? then unless (← found.get).contains n do found.modify (·.push n)
      if let .const c _ := e then if (`Compiled).isPrefixOf c then unless (← seen.get).contains c do seen.modify (·.insert c); todo.modify (·.push c)
    for c in ← todo.get do if let some (.defnInfo d) := (← getEnv).find? c then go d.value deep
  go e 6; found.get
/-- Whether the code, also in the methods that it calls, divides or compares numbers with a sign. -/
def hasSign (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let mut seen : NameSet := {}; let mut todo := e.getUsedConstants
  repeat
    let some c := todo.back? | break
    todo := todo.pop
    if c ∈ [``BitVec.srem, ``BitVec.sdiv, ``BitVec.slt, ``BitVec.sle] then return true
    if seen.contains c || !(`Compiled).isPrefixOf c then continue
    seen := seen.insert c
    if let some (.defnInfo d) := env.find? c then todo := todo ++ d.value.getUsedConstants
  return false
/-- An expression without the short names. -/
def written (s : State) (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [0:1000] do
    let some v := (varsOf e).map mkFVar |>.find? s.longs.contains | break
    let some (long, _) := s.longs[v]? | break
    e := e.replaceFVar v long
  return e
/-- What an expression is in the example `i`, without variables. -/
def inputsIn (s : State) (i : Nat) (e : Expr) : Option Expr := Id.run do
  let mut e := e
  for _ in [0:1000] do
    let some v := (varsOf e).map mkFVar |>.find? s.longs.contains | break
    let some (long, _) := s.longs[v]? | break
    e := e.replaceFVar v long
  for v in varsOf e do
    let some (w, a) := s.inputs[mkFVar v]? | return none
    e := e.replaceFVar (mkFVar v) (fixedBits w (a[i]?.getD 0))
  return some e

/-- Runs the loop in some examples and looks at what is the same in all of them. -/
def plan (round start : Expr) : W (Option Plan) := do
  let σ ← inGoal (do inferType start)
  -- Every value from outside has to have examples.
  for v in varsOf (mkApp round start) do
    let x := mkFVar v
    let w? ← inGoal (do let t ← whnfR (← inferType x); if t.isAppOfArity ``BitVec 1 then getNatValue? t.appArg! else return none)
    if let some w := w? then give x w
  let st ← get
  let parts ← inGoal (do withLocalDeclD `s σ fun s => return (← leaves s σ).map (·.2))
  let widths ← inGoal (do parts.mapM fun t => do if t.isAppOfArity ``BitVec 1 then getNatValue? t.appArg! else return none)
  -- The first ones are enough: a loop runs long, and what is guessed from it need not change with the number of examples.
  let few := (if st.alive.isEmpty then st.near else st.alive)
  let first := few.filter (· < 240)
  let few := if first.isEmpty then few else first
  -- Some from everywhere among them.
  let few := (few.extract 0 10 ++ (Array.range 20).map fun k => few[(k + 1) * few.size / 21]?.getD 0).foldl (fun a i => if a.contains i then a else a.push i) #[]
  let mut runs : Array (Nat × Array (Array (Option Nat)) × Bool) := #[]
  let steps ← IO.mkRef 60000
  let began ← IO.monoMsNow
  let one (i limit : Nat) : W (Option (Nat × Array (Array (Option Nat)) × Bool)) := do
    let (some r, some s) := (inputsIn st i round, inputsIn st i start) | return none
    let some (states, last) ← (run.rounds steps r s limit : MetaM _) | return none
    let states ← states.mapM fun s => do (← leaves s σ).mapM fun (e, _) => do let e ← outright e; if (← whnfR (← inferType e)).isAppOfArity ``BitVec 1 then bitsOf e else return none
    return some (i, states, last.isSome)
  -- Short names written out, so that only the values from outside are left.
  let (roundOut, startOut) := (written st round, written st start)
  let vars ← inGoal (do (varsOf (mkApp roundOut startOut)).mapM fun v => do
    let t ← whnfR (← inferType (mkFVar v))
    if t.isAppOfArity ``BitVec 1 then return (mkFVar v, (← getNatValue? t.appArg!).getD 0) else return (mkFVar v, 0))
  let many (which : Array Nat) (limit : Nat) : W (Array (Nat × Array (Array (Option Nat)) × Bool)) := do
    let given := which.filterMap fun i =>
      let values := vars.map fun (v, _) => (st.inputs[v]?.bind fun (_, a) => a[i]?)
      if values.all (·.isSome) then some (i, values.map (·.getD 0)) else none
    let which := given.map (·.1); let values := given.map (·.2)
    if let some all ← trails roundOut startOut σ vars values limit then
      return which.zip all |>.map fun (i, states, last) => (i, states.map fun s => (Array.range parts.size).map fun j => if (widths[j]?.join).isSome then s[j]? else none, last)
    (which.extract 0 30).filterMapM fun i => one i limit
  for i in few.extract 0 1 do if (inputsIn st i round).isNone || (inputsIn st i start).isNone then return none
  runs ← many few 60
  inGoal (do show_ fun _ => return m!"  loop in {runs.size} examples, {(← IO.monoMsNow) - began} ms, rounds {runs.map fun r => (r.2.1.size, r.2.2)}")
  if runs.isEmpty then return none
  let size := runs[0]!.2.1.size
  let counted := runs.size ≥ 4 && size ≤ 40 && runs.all fun (_, s, last) => last && s.size == size
  let int_ (j : Nat) (s : Array (Option Nat)) : Int := match widths[j]?.join, s[j]?.join with | some w, some n => signedOf w n | _, _ => 0
  let numbers := (Array.range parts.size).filter fun j => (widths[j]?.join).isSome && runs.all fun (_, s, _) => s.all fun s => (s[j]?.join).isSome
  -- The number that goes one way: the one with the smallest step, because most often the others go along with it.
  let steps_ (f : Array (Option Nat) → Int) : Array Int := runs.foldl (fun a (_, s, _) => (Array.range (s.size - 1)).foldl (fun a k => a.push (f s[k+1]! - f s[k]!)) a) #[]
  let oneWay (value : Array (Option Nat) → Int) : Option (Bool × Nat) := do
    let d := (steps_ value).filter (· != 0)
    guard !d.isEmpty
    let up := d.all (· > 0)
    guard (up || d.all (· < 0))
    -- For a few rounds it may stay as it is.
    guard <| runs.all fun (_, s, _) => ((Array.range (s.size - 1)).foldl (fun (now, most) k => let now := if value s[k+1]! == value s[k]! then now + 1 else 0; (now, max most now)) (0, 0)).2 ≤ 8
    return (up, d.foldl (fun a x => max a x.natAbs) 0)
  let plain (j : Nat) (s : Array (Option Nat)) : Int := (((s[j]?.join).getD 0 : Nat) : Int)
  let bits (j : Nat) : Nat := (widths[j]?.join).getD 1
  let mut best : Option (Leading × Bool × Nat) := none
  let mut others : Array (Leading × Bool) := #[]
  for j in numbers do if let some (up, size) := oneWay (int_ j) then
    let one : Leading := { place := some j, value := int_ j, says := fun s => intOf s[j]!, least := -(2 : Int) ^ (bits j - 1), most := 2 ^ (bits j - 1) - 1 }
    others := others.push (one, up)
    if best.all fun (_, _, k) => size < k then best := some (one, up, size)
  -- Otherwise one that has no sign, or two together, as in a loop that takes the smaller one from the larger one.
  let signed := best.isSome
  let signedCode ← hasSign round
  for j in numbers do if let some (up, size) := oneWay (plain j) then
    let one : Leading := { value := plain j, says := fun s => natOf s[j]!, least := 0, most := 2 ^ bits j - 1 }
    if !signed || (oneWay (int_ j)).isNone || bits j < 32 || !signedCode then others := others.push (one, up)
    if !signed && best.all fun (_, _, k) => size < k then best := some (one, up, size)
  if best.isNone then for i in numbers do for j in numbers do if i < j && best.isNone then
    for (value, says) in #[(int_, intOf), (plain, natOf)] do if best.isNone && runs.all fun (_, s, _) => s.all fun s => value i s ≥ 0 && value j s ≥ 0 then
      let both (s : Array (Option Nat)) : Int := value i s + value j s
      -- Only downwards: from above there is no limit that both have together.
      if let some (false, size) := oneWay both then
        best := some ({ value := both, says := fun s => do mkAppM ``HAdd.hAdd #[← says s[i]!, ← says s[j]!], least := 0, most := 0 }, false, size)
  let some (lead, up, _) := best | do
    if counted then return some { guesses := #[], measure := fun _ => return lit 0, samples := #[], counted }
    return none
  -- The variables each time that number has changed.
  let cutsOf (runs : Array (Nat × Array (Array (Option Nat)) × Bool)) : Array (Nat × Array (Array (Option Nat))) := runs.map fun (i, s, _) =>
    (i, s.foldl (fun c x => if c.isEmpty || lead.value c.back! != lead.value x then c.push x else c) #[])
  let cuts := cutsOf runs
  -- Where these examples end soon, others show how the loop goes, as long as every number goes the same way in them.
  let mut wide := runs
  if runs.foldl (fun n (_, s, _) => n + s.size - 1) 0 < 40 then
    let ways (runs : Array (Nat × Array (Array (Option Nat)) × Bool)) (j : Nat) : Bool × Bool := runs.foldl (fun a (_, s, _) => (Array.range (s.size - 1)).foldl (fun (u, d) k => (u || int_ j s[k+1]! > int_ j s[k]!, d || int_ j s[k+1]! < int_ j s[k]!)) a) (false, false)
    for r in ← many ((Array.range 60).map (4 * · + 1) |>.filter fun i => !few.contains i) 30 do
      if numbers.all fun j => r.2.1.all (fun s => (s[j]?.join).isSome) && (let (u, d) := ways runs j; let (u', d') := ways #[r] j; !u && !d || (!u' || u) && (!d' || d)) then wide := wide.push r
  let wideCuts := cutsOf wide
  -- A loop that is over after a few rounds is followed.
  if wide.size ≥ 10 && wide.all fun (_, s, last) => last && s.size ≤ 4 then return some { guesses := #[], measure := fun _ => return lit 0, samples := #[], counted := true }
  let all : Array (Nat × Array (Option Nat)) := cuts.foldl (fun a (i, c) => a ++ c.map (i, ·)) #[]
  -- What stays outside: values in the code of the loop, and the variables at the beginning.
  let first ← inGoal (do (← leaves start σ).mapM fun (e, t) => return (← outright e, t))
  let mut widthIn : Std.HashMap Expr Nat := {}
  let mut outside : Array (Expr × Bool × Std.HashMap Nat Int) := #[]
  for (e, t) in (← inGoal (do (varsOf round).mapM fun v => return (mkFVar v, ← whnfR (← inferType (mkFVar v))))) ++ first do
    unless t.isAppOfArity ``BitVec 1 && e.hasFVar do continue
    let some w ← inGoal (do getNatValue? t.appArg!) | continue
    if outside.any (·.1 == e) then continue
    widthIn := widthIn.insert e w
    let mut values : Std.HashMap Nat Nat := {}
    for (i, _) in wideCuts do if let some e := inputsIn st i e then if let some n ← (bitsOf e : MetaM _) then values := values.insert i n
    if values.size != wideCuts.size then continue
    let as (f : Nat → Int) : Std.HashMap Nat Int := values.toArray.foldl (fun m (i, n) => m.insert i (f n)) {}
    if w ≥ 32 then outside := outside.push (e, true, as (signedOf w))
    if values.toArray.any fun (_, n) => signedOf w n < 0 then outside := outside.push (e, false, as fun n => (n : Int))
    else if w < 32 then outside := outside.push (e, false, as fun n => (n : Int))
  let constants := (← constantsIn (mkApp round start)).qsort (· < ·)
  -- A question for the last bit is one for the rest by two.
  let rests := if constants.contains 1 && !constants.contains 2 then #[2] ++ constants else constants
  let mut guesses : Array Guess := #[]
  let add (g : Array Guess) (text : String) (says : Array Expr → MetaM Expr) (instead : Array Guess := #[]) : Array Guess := if g.any (·.text == text) then g else g.push { text, says, instead }
  let le (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
  -- One number counts only some places of a cycle that another one goes through, as the working days. Where the other one is: for each state in an example, and as a term.
  let counts (c : Nat) (way : String) (at_ : Nat → Array (Option Nat) → Int) (place : Array Expr → MetaM Expr) : MetaM (Array (Nat × Guess)) := do
    let some (l, _) := first[c]? | return #[]
    -- Where it goes along evenly there is nothing to count.
    if wideCuts.all fun (i, x) => (Array.range (x.size - 1)).all fun k => (int_ c x[k+1]! - int_ c x[k]!).natAbs == (at_ i x[k+1]! - at_ i x[k]!).natAbs then return #[]
    for M in constants do
      if M < 3 || M > 400 then continue
      -- Counted is the place where it arrives, or the one that it leaves.
      for arrive in [true, false] do
        let where_ (i : Nat) (x : Array (Array (Option Nat))) (k : Nat) : Nat := (at_ i x[if arrive then k + 1 else k]! % M).toNat
        let steps (counted : Bool) : Array Nat := wide.foldl (fun a (i, x, _) => (Array.range (x.size - 1)).foldl (fun a k =>
          if at_ i x[k+1]! != at_ i x[k]! && (int_ c x[k+1]! != int_ c x[k]!) == counted then a.push (where_ i x k) else a) a) #[]
        let (yes, no) := (steps true, steps false)
        let met := (Array.range M).filter yes.contains
        if met.size == M || met.isEmpty || met.any no.contains then continue
        -- How often an example confirms what another one has shown already.
        let sure := yes.size + no.size - (Array.range M).foldl (fun n r => if yes.contains r || no.contains r then n + 1 else n) 0
        if sure < 4 then continue
        -- A place that no example comes to is taken for a counted one first.
        let more := (Array.range M).filter fun r => !no.contains r
        for met in if more == met || more.size == M then #[met] else #[more, met] do
          -- How many of the counted places come before a place, with it or without it.
          for (own, sign) in #[(1, (1 : Int)), (1, -1), (0, 1), (0, -1)] do
            let before (r : Nat) : Int := ((met.filter fun x => x < r + own).size : Int)
            let up_ (x : Int) : Int := (met.size : Int) * (x / M) + before (x % M).toNat
            let fits := wideCuts.all fun (i, x) => x.all fun s => sign * (int_ c s - int_ c x[0]!) == up_ (at_ i s) - up_ (at_ i x[0]!)
            unless fits do continue
            -- The cycle in pieces in which the count goes evenly: from, to, count at 0, slope.
            let mut pieces : Array (Nat × Nat × Int × Int) := #[]
            let mut from_ := 0
            while from_ < M do
              let slope := if from_ + 1 < M then before (from_ + 1) - before from_ else 0
              let mut to := from_
              while to + 1 < M && before (to + 1) - before to == slope do to := to + 1
              pieces := pieces.push (from_, to, before from_ - slope * from_, slope)
              from_ := to + 1
            -- The counted places in a row, and how far the beginning has come in each of them.
            let ways := (Array.range M).foldl (fun a r => if !met.contains r then a else match a.back? with
              | some (x, y) => if y + own == (r : Int) then a.pop.push (x, (r : Int) + 1 - own) else a.push ((r : Int) - own, (r : Int) + 1 - own)
              | none => #[((r : Int) - own, (r : Int) + 1 - own)]) (#[] : Array (Int × Int))
            let start ← place (first.map (·.1))
            let says (pieces : Array (Nat × Nat × Int × Int)) (atStart : Bool) (s : Array Expr) : MetaM Expr := do
              let x ← place (s.extract 0 parts.size)
              let (q, r) := (← mkAppM ``HDiv.hDiv #[x, lit M], ← mkAppM ``HMod.hMod #[x, lit M])
              let add_ (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
              let times (k : Int) (a : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[lit k, a]
              let first_ ← (s.extract parts.size s.size).foldlM add_ (← times met.size (← mkAppM ``HDiv.hDiv #[start, lit M]))
              let mut all := #[]
              if atStart then all := all.push (← mkAppM ``And #[← mkEq x start, ← mkEq (← intOf s[c]!) (← intOf l)])
              for (from_, to, zero, slope) in pieces do
                let gone ← mkAppM ``HSub.hSub #[← add_ (← add_ (← times met.size q) (← times slope r)) (lit zero), first_]
                let count ← add_ (← intOf l) (← times sign gone)
                all := all.push (← mkAppM ``And #[← mkAppM ``And #[← le (lit from_) r, ← le r (lit to)], ← mkEq (← intOf s[c]!) count])
              (all.pop).foldrM (fun a b => mkAppM ``Or #[a, b]) all.back!
            let names := some (← mkAppM ``HMod.hMod #[start, lit M], ways)
            let seen := pieces.filter fun p => wideCuts.any fun (i, x) => (x.extract 1 x.size).any fun s => let r := (at_ i s % M).toNat; p.1 ≤ r && r ≤ p.2.1
            let whole : Guess := { text := s!"#{c} counts the places {met} of {way} % {M}, all cases", says := says pieces false, names }
            return #[(sure, if seen.size == pieces.size then whole else { text := s!"#{c} counts the places {met} of {way} % {M}", says := says seen true, names, instead := #[whole] })]
    return #[]
  for j in numbers do
    let w := (widths[j]?.join).getD 0
    let z := all.map fun (_, s) => int_ j s
    let lo := z.foldl min z[0]!; let hi := z.foldl max z[0]!
    -- Plain limits.
    let marks : Array Int := (constants.foldl (fun a c => let c := signedOf w (c % 2 ^ w); a ++ #[c - 1, c, c + 1]) #[0, 1, -1]) ++ #[lo, hi]
    let below := marks.filter (· ≤ lo); let above := marks.filter (· ≥ hi)
    let ends : Array Int := if below.isEmpty then #[] else
      let next := (below.filter (· != lo)).foldl max (-(2 : Int) ^ (w - 1)); #[if next > -(2 : Int) ^ (w - 1) then next else lo, lo] ++ (if lo ≥ 1 then #[1] else #[]) ++ if lo ≥ 0 then #[0] else #[]
    for k in ends do guesses := add guesses s!"{k} ≤ #{j}" fun s => do le (lit k) (← intOf s[j]!)
    let ends : Array Int := if above.isEmpty then #[] else #[(above.filter (· != hi)).foldl min (2 ^ (w - 1)), hi]
    for k in ends do if k < 2 ^ (w - 1) - 1 then guesses := add guesses s!"#{j} ≤ {k}" fun s => do le (← intOf s[j]!) (lit k)
    -- Without a sign only whether it is zero.
    if lo < 0 && all.all fun (_, s) => plain j s ≥ 1 then guesses := add guesses s!"1 ≤ #{j} without a sign" fun s => do le (lit 1) (← natOf s[j]!)
    -- Limits by values from outside.
    for (e, sign, values) in outside, n in [0:outside.size] do
      -- A count and a point in time have nothing to say to each other.
      let great := values.fold (fun a _ n => max a n.natAbs) 1; let own := max (max lo.natAbs hi.natAbs) 1
      if great > 100000 * own || own > 100000 * great then continue
      let away := all.map fun (i, s) => int_ j s - values.getD i 0
      let (lo, hi) := (away.foldl min away[0]!, away.foldl max away[0]!)
      if lo == hi && lo.natAbs > 2 then continue
      for k in #[lo, 0] do if k ≤ lo && k ≥ -2 && k ≤ 2 then guesses := add guesses s!"@{n} + {k} ≤ #{j}" fun s => do le (← mkAppM ``HAdd.hAdd #[← if sign then intOf e else natOf e, lit k]) (← intOf s[j]!)
      for k in #[hi, 0] do if k ≥ hi && k ≥ -2 && k ≤ 2 then guesses := add guesses s!"#{j} ≤ @{n} + {k}" fun s => do le (← intOf s[j]!) (← mkAppM ``HAdd.hAdd #[← if sign then intOf e else natOf e, lit k])
    -- Rests that stay.
    let own := all.map fun (_, s) => (s[j]!.getD 0)
    for K in rests do
      if K < 2 || K ≥ 2 ^ (w - 1) || own.all (· == own[0]!) || own.all (· < K) || K < 400 && own.any (· > 1000000000000) then continue
      let r := own[0]! % K
      if own.all (· % K == r) then guesses := add guesses s!"#{j} % {K} = {r}" fun s => do mkEq (← mkAppM ``HMod.hMod #[s[j]!, fixedBits w K]) (fixedBits w r)
      else if let some (e, _) := first[j]? then if e.hasFVar then
        let mut same := true
        for (_, c) in cuts do for s in c do if (s[j]!.getD 0) % K != (c[0]![j]!.getD 0) % K then same := false
        if same then guesses := add guesses s!"#{j} % {K} as at the beginning" fun s => do mkEq (← mkAppM ``HMod.hMod #[s[j]!, fixedBits w K]) (← mkAppM ``HMod.hMod #[e, fixedBits w K])
      -- A place in a cycle, as the day in the week.
      if K < 1000 then continue
      for M in constants do
        if M < 3 || M > 400 then continue
        let v := wideCuts.foldl (fun a (_, c) => a ++ c.map fun s => (s[j]!.getD 0) / K % M) #[]
        if v.all (· == v[0]!) then continue
        let (lo, hi) := (v.foldl min v[0]!, v.foldl max v[0]!)
        let inside (lo hi : Nat) (s : Array Expr) : MetaM Expr := do
          let p ← natOf (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[s[j]!, fixedBits w K], fixedBits w M]); mkAppM ``And #[← le (lit lo) p, ← le p (lit hi)]
        if v.size > 2 * M && hi - lo + 1 < M then guesses := add guesses s!"{lo} ≤ #{j} / {K} % {M} ≤ {hi}" (inside lo hi)
        else
          let v := wideCuts.foldl (fun a (_, c) => a ++ (c.extract 1 c.size).map fun s => (s[j]!.getD 0) / K % M) #[]
          if v.size > 2 * M then
            let (lo, hi) := (v.foldl min v[0]!, v.foldl max v[0]!)
            if hi - lo + 1 < M then guesses := add guesses s!"at the beginning, or {lo} ≤ #{j} / {K} % {M} ≤ {hi}" fun s => do
              mkAppM ``Or #[← mkEq (← lead.says s) (← lead.says (first.map (·.1))), ← inside lo hi s]
    -- The rest of another one, divided by a number that stays.
    for i in numbers do if i != j && widths[i]?.join == some w then
      let divisors : Array (Expr × (Nat → Array (Option Nat) → Int)) := (outside.filterMap fun (e, sign, values) => if sign && widthIn.getD e 0 == w then some (e, fun i _ => values.getD i 0) else none)
      for (e, value) in divisors, n in [0:divisors.size] do
        let fits := all.all fun (i', s) => let m := value i' s; m > 0 && int_ i s ≥ 0 && int_ i s % m == int_ j s
        if fits && !own.all (· == own[0]!) then guesses := add guesses s!"#{j} = #{i} % @{n}" fun s => do mkEq s[j]! (← mkAppM ``BitVec.srem #[s[i]!, e])
    -- How far it goes for each step of the leading one.
    if lead.place != some j then if let some (e, _) := first[j]? then
      let mut least : Option (Int × Int) := none; let mut size := (0 : Int)
      for (_, c) in cuts do for k in [0:c.size - 1] do
        let d := int_ j c[k+1]! - int_ j c[k]!; let p := ((lead.value c[k+1]! - lead.value c[k]!).natAbs : Int)
        size := max size p
        let (a, b) := (d / p, -((-d) / p))
        least := some (match least with | none => (a, b) | some (x, y) => (min x a, max y b))
      if let some (a, b) := least then
        let off (e x : Expr) : MetaM Expr := do mkAppM ``HSub.hSub #[← intOf x, ← intOf e]
        let far (k : Int) (s : Array Expr) : MetaM Expr := do
          let d ← mkAppM ``HSub.hSub #[← lead.says s, ← lead.says (first.map (·.1))]; mkAppM ``HMul.hMul #[lit (if up then k else -k), d]
        let limits := add (add #[] s!"#{j} goes {a} at least" fun s => do le (← far a s) (← off e s[j]!)) s!"#{j} goes {b} at most" fun s => do le (← off e s[j]!) (← far b s)
        let places ← inGoal (do
          let some lead := lead.place | return #[]
          for K in #[1] ++ constants.filter (fun K => K ≥ 1000 && K < 2 ^ (w - 1)) do
            let g ← counts lead s!"#{j} / {K}" (fun _ s => (s[j]!.getD 0 / K : Nat)) fun s => do if K == 1 then natOf s[j]! else natOf (← mkAppM ``HDiv.hDiv #[s[j]!, fixedBits w K])
            unless g.isEmpty do return g.map (·.2)
          return #[])
        let weaker := if places.isEmpty then limits else places.mapIdx fun k g => if k == 0 then { g with instead := g.instead ++ limits } else g
        if a == b then guesses := add guesses s!"#{j} goes {a} for each" (fun s => do mkEq (← off e s[j]!) (← far a s)) weaker
        else for g in if places.isEmpty then limits else places ++ limits do unless guesses.any (·.text == g.text) do guesses := guesses.push g
  -- The same with a day outside that the numbers of the loop are added to.
  for j in numbers do if (widths[j]?.join) == some 32 then for c in numbers do if c != j then
    let mut found : Array (Nat × Guess) := #[]
    for (e, sign, values) in outside, n in [0:outside.size] do if widthIn.getD e 0 == 64 && sign then
      for K in constants do if K ≥ 1000 && K < 2 ^ 62 then
        found := found ++ (← inGoal (counts c s!"(@{n} / {K} + #{j})" (fun i s => values.getD i 0 / K + int_ j s) fun s => do
          mkAppM ``HAdd.hAdd #[← natOf (← mkAppM ``HDiv.hDiv #[e, fixedBits 64 K]), ← intOf s[j]!]))
    -- The best confirmed one, and the next one only when that is wrong.
    if let some g := (found.qsort (·.1 > ·.1)).foldr (fun (_, g) last => match last with | none => some g | some l => some { g with instead := g.instead.push l }) none then guesses := guesses.push g
  -- The common divisor of two numbers, as Euclid keeps it.
  for i in numbers do for j in numbers do if i < j && widths[i]?.join == widths[j]?.join then
    let (some (a, _), some (b, _)) := (first[i]?, first[j]?) | continue
    if !(a.hasFVar || b.hasFVar) then continue
    let moved (j : Nat) : Bool := cuts.any fun (_, c) => c.any fun s => plain j s != plain j c[0]!
    -- After one such loop a few examples are enough for the next one.
    if (← get).commons.isEmpty then if !moved i || !moved j || all.size < 2 * cuts.size then continue
    if !moved i && !moved j then continue
    let ways := #[(int_, intOf, ""), (plain, natOf, " without a sign")]
    for (value, says, how) in if signedCode && bits i ≥ 32 then ways else ways.reverse do
      if cuts.all fun (_, c) => c.all fun s => gcdZ (value i s) (value j s) == gcdZ (value i c[0]!) (value j c[0]!) then
        guesses := add guesses s!"the common divisor of #{i} and #{j} stays{how}" fun s => do mkEq (← mkAppM ``gcdZ #[← says s[i]!, ← says s[j]!]) (← mkAppM ``gcdZ #[← says a, ← says b])
        break
  -- Then the numbers do not go along with each other.
  if guesses.any (·.text.startsWith "the common divisor") then guesses := guesses.filter fun g => (g.text.splitOn " goes ").length == 1
  let measure (lead : Leading) (up : Bool) (s : Array Expr) : MetaM Expr := do
    let x ← lead.says s
    if up then mkAppM ``HSub.hSub #[lit lead.most, x] else mkAppM ``HAdd.hAdd #[x, lit (-lead.least)]
  -- With a sign and without it are two ways to read the same one, so at most one of them is among the others.
  let further := (others.filter fun (o, _) => o.place != lead.place || o.place.isNone && lead.place.isSome).map fun (o, up) => measure o up
  -- States of all these examples: first where the loop ends, then where it begins, then from between.
  let mut samples : Array (Nat × Array (Option Nat)) := #[]
  for turn in [0:60] do for (i, c) in cuts do if samples.size < 240 && turn < c.size then
    samples := samples.push (i, c[if turn == 0 then c.size - 1 else if turn % 2 == 1 then (turn - 1) / 2 else c.size - 1 - turn / 2]!)
  -- Without a sign first, where the code has none.
  let plainOnes := if guesses.any (fun g => g.text.startsWith "the common divisor" && g.text.endsWith "without a sign") then (others.filter (·.1.place.isNone)).map fun (o, up) => measure o up else #[]
  if let (some first, true) := (plainOnes[0]?, lead.place.isSome) then
    return some { guesses, measure := first, others := plainOnes.extract 1 plainOnes.size |>.push (measure lead up), samples, counted }
  return some { guesses, measure := measure lead up, others := if lead.place.isSome then further else #[], samples, counted }

open Lean Meta Elab Tactic
section
variable {w : Nat} {M : Nat} {x y : BitVec w} {a b s : Int}
theorem s_both (hM : 2 ^ w = 2 * M) (hs : s = x.toInt) (h : (x.toNat : Int) = a) : a < M ∧ s = a ∨ M ≤ a ∧ s = a - 2 * M := by rw [hs]; exact s_of_both hM h
theorem u_both (hM : 2 ^ w = 2 * M) (hs : s = (x.toNat : Int)) (h : x.toInt = a) : 0 ≤ a ∧ s = a ∨ a < 0 ∧ s = a + 2 * M := by rw [hs]; exact u_of_both hM h
theorem s_atom (hM : 2 ^ w = 2 * M) (hs : s = x.toInt) : -(M : Int) ≤ s ∧ s ≤ M - 1 := by rw [hs]; exact s_range hM x
theorem u_atom (hM : 2 ^ w = 2 * M) (hs : s = (x.toNat : Int)) : 0 ≤ s ∧ s ≤ 2 * M - 1 := by rw [hs]; exact u_range hM x
theorem is_uaddOverflow (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x.uaddOverflow y = true) ↔ 2 * (M : Int) ≤ a + b := by
  simp only [BitVec.uaddOverflow, decide_eq_true_eq, hM]; omega
theorem is_usubOverflow (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x.usubOverflow y = true) ↔ a < b := by
  simp only [BitVec.usubOverflow, decide_eq_true_eq]; omega
theorem is_umulOverflow (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x.umulOverflow y = true) ↔ 2 * (M : Int) ≤ a * b := by
  simp only [BitVec.umulOverflow, decide_eq_true_eq, hM, ← hx, ← hy, ge_iff_le]; norm_cast
theorem is_ssubOverflow (hM : 2 ^ w = 2 * M) (p : 0 < w) (hx : x.toInt = a) (hy : y.toInt = b) : (x.ssubOverflow y = true) ↔ ¬(-(M : Int) ≤ a - b ∧ a - b < M) := by
  have h : (2 : Int) ^ (w - 1) = M := by
    have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have : 2 ^ (w - 1) = M := by omega
    rw [← this]; norm_cast
  simp only [BitVec.ssubOverflow, hx, hy, h, Bool.or_eq_true, decide_eq_true_eq]; omega
theorem is_lt (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x < y) ↔ a < b := by rw [BitVec.lt_def]; omega
theorem is_le (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x ≤ y) ↔ a ≤ b := by rw [BitVec.le_def]; omega
theorem xor_same (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x ^^^ y = 0#w) ↔ a = b := by rw [xor_zero, eq_u hx hy]
theorem bool_via {a b : Bool} {P : Prop} (p : a = b) (h : (b = true) ↔ P) : (a = true) ↔ P := by rw [p]; exact h
end
theorem same_iff_is {p q : Prop} (h : p ↔ (q ↔ q)) : p ↔ True := h.trans (iff_of_true Iff.rfl trivial)
theorem taken {c : Prop} {i : Decidable c} (h : c) {α : Sort u} {x y : α} : ite c x y = x := by cases i with | isTrue _ => rfl | isFalse n => exact absurd h n
theorem left_out {c : Prop} {i : Decidable c} (h : ¬c) {α : Sort u} {x y : α} : ite c x y = y := by cases i with | isTrue n => exact absurd n h | isFalse _ => rfl

def rhs (is : Expr) : W Expr := inGoal do
  let some (_, _, v) := (← instantiateMVars (← inferType is)).eq? | throwError "no equation"
  Core.betaReduce v
/-- The value of a closed term. -/
def evalInt (v : Expr) : MetaM (Option Int) := do
  match ← whnfD v with
  | .app (.const ``Int.ofNat _) n => return (← getNatValue? (← whnf n)).map Int.ofNat <|> (← whnf n).rawNatLit?.map Int.ofNat
  | .app (.const ``Int.negSucc _) n => return ((← whnf n).rawNatLit?).map Int.negSucc
  | _ => return none
/-- `v` with a name for the first rest of a sum in it, and the proof that it is the same. -/
def wrapped (v : Expr) : W (Option (Expr × Expr)) := do
  let some m := v.find? fun e => e.isAppOfArity ``HMod.hMod 6 && !e.hasLooseBVars && (e.getArg! 4).hasFVar | return none
  if v == m then return none
  let some k := (← inGoal (do evalInt m.appArg!)) | return none
  if k ≤ 1 then return none
  let (parts, _, _) ← linear (m.getArg! 4)
  if parts.toArray.any fun (x, _) => !x.isFVar then return none
  let (x, hx) ← nameSum (m.getArg! 4)
  let some (_, _, r, hr) ← divided false x (lit k) | return none
  let same ← inGoal (do
    let one ← mkCongrArg (← withLocalDeclD `x int fun y => do mkLambdaFVars #[y] (mkAppN m.getAppFn ((m.getAppArgs.set! 4 y)))) (← mkEqSymm hx)
    let one ← mkExpectedTypeHint one (← mkEq m (← mkAppM ``HMod.hMod #[x, lit k]))
    mkEqTrans one (← mkEqSymm hr))
  let v' := v.replace fun e => if e == m then some r else none
  let fn ← inGoal (do withLocalDeclD `x int fun y => mkLambdaFVars #[y] (v.replace fun e => if e == m then some y else none))
  return some (v', ← typed (← inGoal (do mkCongrArg fn same)) (← inGoal (do mkEq v v')))
/-- The value that `is` gives, under a name; the limits follow from `from_`. When it can only be `same`, that is taken. -/
partial def value (is : Expr) (lo hi : Int) (from_ : Array Expr) (same : Option Expr := none) : W (Num × Option Expr) := do
  let v ← rhs is
  if let some (v', p) ← wrapped v then
    -- What may have wrapped around: the rest gets its name first.
    return ← value (← transEq is p) lo hi from_ (if v' == v then none else same)
  if v.int?.isSome || v.isFVar then return ({ val := v, is }, none)
  if !v.hasFVar then
    if let some n := (← inGoal (do withAtLeastTransparency .default (whnf v))).int? <|> (← inGoal (do evalInt v)) then
      return ({ val := lit n, is := ← transEq is (← inGoal (do mkExpectedTypeHint (← mkEqRefl v) (← mkEq v (lit n)))) }, none)
  if v.isAppOfArity ``HAdd.hAdd 6 then
    if (v.getArg! 5).int? == some 0 then return ({ val := v.getArg! 4, is := ← transEq is (← inGoal (do mkAppM ``Int.add_zero #[v.getArg! 4])) }, none)
    if (v.getArg! 4).int? == some 0 then return ({ val := v.getArg! 5, is := ← transEq is (← inGoal (do mkAppM ``Int.zero_add #[v.getArg! 5])) }, none)
  if v.isAppOfArity ``HSub.hSub 6 then
    if (v.getArg! 5).int? == some 0 then return ({ val := v.getArg! 4, is := ← transEq is (← inGoal (do mkAppM ``Int.sub_zero #[v.getArg! 4])) }, none)
  let (v', p) ← canon v
  let is ← match p with | some p => transEq is p | none => pure is
  let v := v'
  if v.isFVar || v.int?.isSome then return ({ val := v, is }, none)
  let same := if lo == hi then some (lit lo) else same
  if let some w := same then
    if let some h ← ask from_ (← inGoal (do mkEq v w)) then return ({ val := w, is := ← transEq is h }, none)
  if isSum v then
    let (s, h) ← nameSum v
    let l ← limitsOf s
    if l.lo < lo || l.hi > hi then limitBy s (max lo l.lo) (min hi l.hi) (from_ ++ (match p with | some p => #[h, p] | none => #[h]) ++ #[l.low, l.high])
    return ({ val := s, is := ← transEq is (← symmEq h) }, some (← match p with | some p => transEq h (← symmEq p) | none => pure h))
  let (s, h) ← name v
  push h; limitBy s lo hi (from_.push h)
  return ({ val := s, is := ← transEq is (← symmEq h) }, some h)

theorem shr_same {w v v' : Nat} {x y : BitVec w} {a : BitVec v} {b : BitVec v'} (h : x = y) (k : a.toNat = b.toNat) : x >>> a = y >>> b := by
  subst h; exact congrArg (x.ushiftRight ·) k
theorem shl_same {w v v' : Nat} {x y : BitVec w} {a : BitVec v} {b : BitVec v'} (h : x = y) (k : a.toNat = b.toNat) : x <<< a = y <<< b := by
  subst h; exact congrArg (x.shiftLeft ·) k
theorem sar_same {w v v' : Nat} {x y : BitVec w} {a : BitVec v} {b : BitVec v'} (h : x = y) (k : a.toNat = b.toNat) : x.sshiftRight' a = y.sshiftRight' b := by
  subst h; exact congrArg (x.sshiftRight ·) k

def toI (e : Expr) : W Expr := inGoal (do mkAppM ``BitVec.toInt #[e])
def toN (e : Expr) : W Expr := inGoal (do mkAppOptM ``Nat.cast #[int, none, ← mkAppM ``BitVec.toNat #[e]])
def natIs (e : Expr) (k : Nat) : W Expr := inGoal (do mkExpectedTypeHint (refl k) (← mkEq (← mkAppM ``BitVec.toNat #[e]) (natLit k)))
def constant? (e : Expr) : W (Option Nat) := inGoal do
  if let some ⟨_, v⟩ ← getBitVecValue? e then return some v.toNat else return none
def bitLength (n : Int) : Nat := if n ≤ 0 then 0 else n.toNat.log2 + 1

/-- One of the calculations that both kinds of value know. -/
inductive Op | add | sub | mul deriving BEq
def Op.of? (c : Name) : Option Op := if c == ``HAdd.hAdd then some .add else if c == ``HSub.hSub then some .sub else if c == ``HMul.hMul then some .mul else none

/-- The entries of an array that is written out. -/
partial def table? (e : Expr) : Option (Array Expr) := do
  if !e.isAppOfArity ``List.toArray 2 then none
  let rec go (l : Expr) (r : Array Expr) : Option (Array Expr) :=
    if l.isAppOfArity ``List.cons 3 then go (l.getArg! 2) (r.push (l.getArg! 1)) else if l.isAppOfArity ``List.nil 1 then some r else none
  go e.appArg! #[]

/-- Methods that give year, month or day, with what they calculate; whether they take the 64 bits themselves. -/
def dateCode? (c : Name) : Option (List Name × Bool) :=
  if c == `Compiled.System.DateTime.get_Year then some ([``Calendar.yearCode], false)
  else if c == `Compiled.System.DateTime.GetYear then some ([``Calendar.yearCode], true)
  else if c == `Compiled.System.DateTime.get_Month then some ([``Calendar.monthCode], false)
  else if c == `Compiled.System.DateTime.get_Day then some ([``Calendar.dayCode], false)
  else if c == `Compiled.System.DateTime.get_DayOfYear then some ([``Calendar.yearDayCode], false)
  else if c == `Compiled.System.DateTime.GetDate_ulong_int__int__int_ then some ([``Calendar.yearPart, ``Calendar.monthPart, ``Calendar.dayPart], true)
  else none
def dateThm? (c : Name) : Option (Name × Nat) :=
  if c == ``Calendar.yearCode then some (``Calendar.is_year, 0) else if c == ``Calendar.monthCode then some (``Calendar.is_month, 1) else if c == ``Calendar.dayCode then some (``Calendar.is_day, 2)
  else if c == ``Calendar.yearDayCode then some (``Calendar.is_yearDay, 3)
  else if c == ``Calendar.yearPart then some (``Calendar.is_yearPart, 0) else if c == ``Calendar.monthPart then some (``Calendar.is_monthPart, 1) else if c == ``Calendar.dayPart then some (``Calendar.is_dayPart, 2)
  else none
def toMonth (l : Bool) : Array Nat := if l then #[0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335, 366] else #[0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365]
def inMonth (l : Bool) : Array Nat := if l then #[31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31] else #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
/-- One of the four tables of the calendar: whether for leap years, and whether days before the month (or in it). -/
def monthTable? (entries : Array Expr) : MetaM (Option (Bool × Bool)) := do
  unless entries.size == 12 || entries.size == 13 do return none
  let values ← entries.mapM fun e => return (← getBitVecValue? e).map (·.2.toNat)
  for l in [false, true] do
    if values == (toMonth l).map some then return some (l, true)
    if values == (inMonth l).map some then return some (l, false)
  return none
/-- How long a month is, about the names. -/
def lengths (l : Bool) (i m h h' zero small hm : Expr) : W Expr := do
  let c (v : Expr) := mkApp2 (mkConst ``Calendar.cumZ) (toExpr l) v
  let raw ← inGoal (do mkAppM ``Calendar.month_length #[toExpr l, zero, small, hm])
  let form (s' s : Expr) : W Expr := inGoal (do
    let d ← mkAppM ``HSub.hSub #[s', s]
    return mkAnd (← mkAppM ``LE.le #[lit 28, d]) (mkAnd (← mkAppM ``LE.le #[d, lit 31]) (mkAnd (← mkAppM ``LE.le #[← mkAppM ``HMul.hMul #[lit 28, i], s]) (← mkAppM ``LE.le #[s, ← mkAppM ``HMul.hMul #[lit 31, i]]))))
  let raw ← typed raw (← form (c m) (c i))
  inGoal (do
    let one ← mkEqMP (← mkCongrArg (← withLocalDeclD `x int fun x => do mkLambdaFVars #[x] ((← instantiateMVars (← inferType raw)).replace fun t => if t == c i then some x else none)) (← mkEqSymm h)) raw
    let one ← mkExpectedTypeHint one (← Core.betaReduce (← instantiateMVars (← inferType one)))
    let two ← mkEqMP (← mkCongrArg (← withLocalDeclD `x int fun x => do mkLambdaFVars #[x] ((← instantiateMVars (← inferType one)).replace fun t => if t == c m then some x else none)) (← mkEqSymm h')) one
    mkExpectedTypeHint two (← Core.betaReduce (← instantiateMVars (← inferType two))))
/-- A number moved to the right by `is : _ = v / K`: the quotient. -/
def shifted (is v : Expr) (K : Int) : W Num := do
  let some (q, hq, _, _) ← divided false v (lit K) | throwError "no quotient"
  let is ← typed is (← inGoal (do mkEq (← instantiateMVars (← inferType is)).appFn!.appArg! (← mkAppM ``HDiv.hDiv #[v, lit K])))
  return { val := q, is := ← transEq is (← symmEq hq) }
/-- A month that was carried over into the next year: both ways are gone, with or without the carry. -/
def carried (i : Expr) : W Unit := do
  for (_, x) in ordered (← linear i).1 do
    for ((_, d), (q, _, r, _, _)) in (← get).whole do
      if d == 12 && (q == x || r == x) && q.isFVar && !(← get).equal.contains q then
        let l ← limitsOf q
        if l.lo + 1 == l.hi then wanting (← inGoal (do mkEq q (lit l.lo)))
/-- The days before a month, named. The proof says `name = cumZ leap month`. -/
partial def before (l : Bool) (i : Expr) : W (Expr × Expr) := do
  let v := mkApp2 (mkConst ``Calendar.cumZ) (toExpr l) i
  if let some k := i.int? then
    let n := Calendar.cumZ l k
    return (lit n, ← inGoal (do mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int (lit n)) (← mkEq (lit n) v)))
  carried i
  if let (i', some same) ← oldest i then
    let (s, h) ← before l i'
    return (s, ← transEq h (← symmEq (← inGoal (do mkCongrArg (mkApp (mkConst ``Calendar.cumZ) (toExpr l)) same))))
  for (l', i', s, h) in (← get).months do if l' == l then
    if i' == i then return (s, h)
    if let some same ← askOf ((← bounds i) ++ (← bounds i') ++ (← sumsOf i) ++ (← sumsOf i')) (← inGoal (do mkEq i' i)) then
      return (s, ← transEq h (← inGoal (do mkCongrArg (mkApp (mkConst ``Calendar.cumZ) (toExpr l)) same)))
  let (s, h) ← name v
  let r ← inGoal (do mkEqMPR (← mkCongrArg (← withLocalDeclD `x int fun s => do mkLambdaFVars #[s] (mkAnd (← mkAppM ``LE.le #[lit 0, s]) (← mkAppM ``LE.le #[s, lit 366]))) h) (mkApp2 (mkConst ``Calendar.cum_range) (toExpr l) i))
  limitBy s 0 366 #[← tidy r]
  let others := (← get).months
  modify fun st => { st with months := st.months.push (l, i, s, h) }
  for (l', j, t, k) in others do if l' == l then
    match ← apart i j with
    | some 1 => follow j t k i s h
    | some (-1) => follow i s h j t k
    | _ => pure ()
  return (s, h)
where
  follow (i s h m t k : Expr) : W Unit := do
    let li ← limitsOf i
    if (← get).paired.contains (s, t) || li.lo < 0 || li.hi > 11 then return
    let zero ← shown (← ask (← bounds i) (← inGoal (do mkAppM ``LE.le #[lit 0, i]))); let small ← shown (← ask (← bounds i) (← inGoal (do mkAppM ``LE.le #[i, lit 11])))
    let some hm ← askOf (← linear (← inGoal (do mkAppM ``HSub.hSub #[m, i]))).2.2 (← inGoal (do mkEq m (← mkAppM ``HAdd.hAdd #[i, lit 1]))) | return
    modify fun st => { st with paired := st.paired.push (s, t) |>.push (t, s) }
    discard <| note (← lengths l i m h k zero small hm)
  sumsOf (v : Expr) : W (Array Expr) := do if let some (_, _, _, h) := (← get).sums[v]? then return #[h] else return #[]
/-- A name for `v`, with the proof `name = v`. -/
def named (v : Expr) (lo hi : Int) (from_ : Array Expr) : W (Expr × Expr) := do
  let (n, _) ← value (← inGoal (do mkEqRefl v)) lo hi from_
  return (n.val, ← symmEq n.is)
/-- `x = y` by calculation, one step. -/
def same (x y : Expr) : W Expr := inGoal (do mkExpectedTypeHint (← mkEqRefl y) (← mkEq x y))
/-- `x = z` from `x = y` and `y = z`, with `y` written as in both, so that nothing has to be compared by calculation. -/
def chain (x y z p k : Expr) : W Expr := inGoal do
  let t ← inferType x; let u ← getLevel t
  return mkAppN (mkConst ``Eq.trans [u]) #[t, x, y, z, p, k]
/-- Follows an equation of two parts that may both be there. -/
def follow? (x y z : Expr) (p k : Option Expr) : W (Option Expr) := do
  match p, k with
  | none, k => return k
  | p, none => return p
  | some p, some k => return some (← chain x y z p k)
/-- A short name for a value with which the method goes on, so that what is said later does not say again how it came about. With a proof of `v = name`. -/
partial def shorten (v : Expr) : W (Expr × Option Expr) := do
  if v.isFVar || !v.hasFVar || v.approxDepth < 8 then return (v, none)
  if let some y ← inGoal (do
      let .const n _ := v.getAppFn | return none
      let some info ← getProjectionFnInfo? n | return none
      if info.fromClass || v.getAppNumArgs != info.numParams + 1 then return none
      projectCore? v.appArg! info.i) then
    let (z, k) ← shorten y
    return (z, ← follow? v y z (some (← same v y)) k)
  let t ← inGoal (do whnfR (← inferType v))
  if t.isAppOfArity ``BitVec 1 then
    -- The code asks for the form of these.
    if v.isAppOf ``HXor.hXor || v.isAppOf ``HShiftLeft.hShiftLeft then return (v, none)
    if let some (b, h) := (← get).shorts[v]? then return (b, some (← symmEq h))
    let g := (← get).goal
    let m ← inGoal (do mkFreshExprSyntheticOpaqueMVar (mkForall `b .default t (mkForall `is .default (mkApp3 (mkConst ``Eq [1]) t (mkBVar 0) v) (← g.getType))))
    g.assign (mkApp4 (mkConst ``name_on [1]) t (← g.getType) v m)
    let (new, g) ← m.mvarId!.introNP 2
    let (b, h) := (mkFVar new[0]!, mkFVar new[1]!)
    modify fun s => { s with goal := g, shorts := s.shorts.insert v (b, h), longs := s.longs.insert b (v, h) }
    return (b, some (← symmEq h))
  let .const c _ := v.getAppFn | return (v, none)
  let some (.ctorInfo info) := (← getEnv).find? c | return (v, none)
  if info.numFields == 0 || v.getAppNumArgs != info.numParams + info.numFields || (getStructureInfo? (← getEnv) info.induct).isNone && info.induct != ``PUnit || info.induct == ``Array then return (v, none)
  let mut now := v; let mut proof := none
  for i in [info.numParams:info.numParams + info.numFields] do
    let a := now.getAppArgs
    let (y, k) ← shorten a[i]!
    let some k := k | continue
    let next := mkAppN v.getAppFn (a.set! i y)
    let step ← inGoal (do
      let fn ← withLocalDeclD `x (← inferType y) fun x => mkLambdaFVars #[x] (mkAppN v.getAppFn (a.set! i x))
      mkExpectedTypeHint (← mkCongrArg fn k) (← mkEq now next))
    proof ← follow? v now next proof (some step)
    now := next
  return (now, proof)
/-- A term with the values in place of their short names, and `x = x'`. -/
partial def lengthen (x : Expr) : W (Expr × Option Expr) := do
  let longs := (← get).longs
  if longs.isEmpty then return (x, none)
  let mut now := x; let mut proof := none
  for _ in [0:1000] do
    let some b := (varsOf now).map mkFVar |>.find? longs.contains | break
    let some (v, h) := longs[b]? | break
    let fn ← inGoal (do mkLambdaFVars #[b] now)
    let next := now.replaceFVar b v
    proof ← follow? x now next proof (some (← inGoal (do mkExpectedTypeHint (← mkCongrArg fn h) (← mkEq now next))))
    now := next
  return (now, proof)
/-- The years for which the method divided as one does to count the days before a year; with a sum, those that are in it. -/
def yearsIn (sum : Option (Std.HashMap Expr Int)) : W (Array Expr) := do
  let mut years := #[]
  for ((v, d), (q, _)) in (← get).whole do if d == 4 || d == 100 then
    if let some sum := sum then if !q.isFVar || sum.getD q 0 != (if d == 4 then 1 else -1) then continue
    let (parts, c, _) ← linear v
    let k := if d == 4 then 1461 else 1
    if parts.isEmpty || c % k != 0 || parts.fold (fun some_ _ n => some_ || n % k != 0) false then continue
    let Y ← sumOf ((ordered parts).map fun (n, x) => (n / k, x)) (c / k + 1)
    unless years.contains Y do years := years.push Y
  return years
/-- The days before this month, which has turned out to be the `m`th after the first. -/
def monthIs (l : Bool) (i h : Expr) (m : Int) : W Unit := do
  let some same ← ask (← everything) (← inGoal (do mkEq i (lit m))) | return
  let f := mkApp (mkConst ``Calendar.cumZ) (toExpr l)
  let is ← inGoal (do mkEqTrans h (← mkEqTrans (← mkCongrArg f same) (← mkExpectedTypeHint (← mkEqRefl (lit (Calendar.cumZ l m))) (← mkEq (mkApp f (lit m)) (lit (Calendar.cumZ l m))))))
  discard <| note is
/-- The same for every month that is written as a certain number by now. -/
def certainMonths : W Unit := do
  for (l, i, k, h) in (← get).months do if k.isFVar && !(← get).equal.contains k then
    let r ← linear i
    if (ordered r.1).isEmpty then monthIs l i h r.2.1
/-- How the days before a month in a leap year and in another year relate, where nothing says it yet: without cases, or with them. -/
def leapPairs (cases : Bool) : W Unit := do
  let months := (← get).months
  for (l, i, c, hc) in months do if !l then for (l', j, d, hd) in months do
    let done := if cases then (c, d) else (d, c)
    if !l' || j != i || (← get).equal.contains c || (← get).equal.contains d || (← get).paired.contains done then continue
    modify fun st => { st with paired := st.paired.push done }
    let some h ← ask (← bounds i) (← inGoal (do mkAppM ``LE.le #[lit 0, i])) | continue
    let some h' ← ask (← bounds i) (← inGoal (do mkAppM ``LE.le #[i, lit 12])) | continue
    discard <| note (← inGoal (do mkAppM (if cases then ``Calendar.month_leap else ``Calendar.month_leap_near) #[h, h', hc, hd]))

/-- Whether a term stands still at a loop. -/
partial def atLoop (x : Expr) : Bool := x.isAppOfArity ``Dotnet.loop 4 || x.isAppOfArity ``Outcome.bind 4 && atLoop (x.getArg! 2)
/-- The loop at which a term stands still, and the term as a function of what the loop gives. -/
partial def aroundLoop (x : Expr) : MetaM (Option (Expr × Expr)) := do
  if x.isAppOfArity ``Dotnet.loop 4 then
    let t := mkApp (mkConst ``Outcome) (x.getArg! 1); return some (x, .lam `o t (.bvar 0) .default)
  unless x.isAppOfArity ``Outcome.bind 4 do return none
  let some (l, f) ← aroundLoop (x.getArg! 2) | return none
  let a := x.getAppArgs
  return some (l, .lam `o f.bindingDomain! (mkAppN x.getAppFn (a.set! 2 f.bindingBody!)) .default)
/-- Asks with the order of the dates, and without how a day is counted from year and month: most questions about two dates need nothing of that. -/
def byDates {α : Type} (act : W α) : W α := do
  let s ← get
  let mut counted := s.years.foldl (fun a (_, parts, _) => a ++ parts.extract 1 parts.size) (s.months.map fun (_, _, k, _) => k)
  let years := s.years.foldl (fun a (Y, parts, _) => a ++ #[Y, parts[0]!, parts[1]!]) #[]
  for ((v, _), (q, _, r, _)) in s.whole do if years.contains v then counted := counted ++ #[q, r]
  counted := counted.filter fun v => v.isFVar && !s.dates.any fun (n, Y, _, M, _, D, _) => v == n || v == Y || v == M || v == D
  let kept ← inGoal (do s.facts.filterM fun h => do return !(varsOf (← instantiateMVars (← inferType h))).any fun v => counted.contains (mkFVar v))
  inGoal (do show_ fun _ => return m!"by dates: {kept.size} of {s.facts.size} facts, {s.dates.size} dates")
  -- What has turned out to be a certain number, too.
  let same := s.equal.fold (fun a v (_, h) => if counted.contains v || kept.contains h then a else a.push h) #[]
  modify fun s => { s with facts := kept ++ same }
  try act finally modify fun s' => { s' with facts := s.facts }
/-- Asks in the middle of the way. What is true in every example of it, but not found at once, is asked again with the order of the dates. -/
def askHere (claim : Expr) : W (Option Expr) := do
  if let some h ← ask (← everything) claim then return some h
  let s ← get
  if s.dates.size < 2 || s.alive.size < 4 || s.work ≥ 3000 || (← refuted claim) then return none
  byDates (do askLia (← get).facts claim 5000)
-- These call each other, so the compiler gets them as one piece.
set_option maxHeartbeats 1000000 in
mutual
/-- The beginning of a term, as far as it can be seen: names unfolded, answered questions decided. With a proof when that took more than calculation. -/
partial def head (x : Expr) : W (Expr × Option Expr) := do
  let x := x.consumeMData
  if x.isFVar then if let some (v, h) := (← get).longs[x]? then
    let (z, k) ← head v
    return (z, ← follow? x v z (some h) k)
  if !x.isApp && !x.isConst && !x.isLet && !x.isProj then return (x, none)
  if let some r := (← get).heads[x]? then return r
  let r ← headOf x
  modify fun s => { s with heads := s.heads.insert x r }
  return r
partial def headOf (x : Expr) : W (Expr × Option Expr) := do
  -- Each step is a small equation of its own: comparing the ends of a long way would make the kernel calculate.
  let go (y : Expr) (p : Option Expr := none) : W (Expr × Option Expr) := do
    let p ← match p with | some p => pure p | none => same x y
    let (z, k) ← head y
    match k with | some k => return (z, some (← chain x y z p k)) | none => return (z, some p)
  if x.isLet then
    let y := x.letBody!.instantiate1 x.letValue!
    let (v, some k) ← shorten x.letValue! | return ← go y
    let z := x.letBody!.instantiate1 v
    let step ← inGoal (do mkExpectedTypeHint (← mkCongrArg (.lam x.letName! x.letType! x.letBody! .default) k) (← mkEq y z))
    return ← go z (some (← chain x y z (← same x y) step))
  if x.isHeadBetaTarget then return ← go x.headBeta
  if let .proj n i s := x then
    let (s', p) ← head s
    let inside ← if s' == s then pure none else match p with
      | none => pure none
      | some p => inGoal (do some <$> (do mkExpectedTypeHint (← mkCongrArg (← withLocalDeclD `x (← inferType s) fun v => mkLambdaFVars #[v] (.proj n i v)) p) (← mkEq x (.proj n i s'))))
    if s'.isAppOf ``Prod.mk then
      let field ← inGoal (do whnfCore (x.updateProj! s'))
      if field.isProj then return (x, none)
      return ← go field (← inside.mapM fun p => do chain x (.proj n i s') field p (← same (.proj n i s') field))
    return (x, none)
  let f := x.getAppFn
  let .const c _ := f | return (x, none)
  let a := x.getAppArgs
  unless (← get).answers.isEmpty do
    if let some (y, h) := (← get).answers[x]? then return ← go y (some h)
    let (x', some p) ← lengthen x | pure ()
    if let some (y, h) := (← get).answers[x']? then return ← go y (some (← chain x x' y p h))
  if c == ``Outcome.bind && a.size == 4 then
    let (first, p) ← head a[2]!
    let step (thm : Expr) (y : Expr) : W (Expr × Option Expr) := do
      go y (some (← match p with | some p => chain x (mkAppN f (a.set! 2 first)) y (mkAppN (mkConst ``bind_same) #[a[0]!, a[1]!, a[2]!, first, p, a[3]!]) thm | none => pure thm))
    if first.isAppOfArity ``Outcome.value 2 then
      let own := mkAppN (mkConst ``bind_value) #[a[0]!, a[1]!, first.appArg!, a[3]!]
      let (v, some k) ← shorten first.appArg! | return ← step own (mkApp a[3]! first.appArg!)
      return ← step (← chain (mkAppN f (a.set! 2 first)) (mkApp a[3]! first.appArg!) (mkApp a[3]! v) own (← inGoal (do mkCongrArg a[3]! k))) (mkApp a[3]! v)
    if first.isAppOfArity ``Outcome.throws 2 then return ← step (mkAppN (mkConst ``bind_throws) #[a[0]!, a[1]!, first.appArg!, a[3]!]) (mkApp2 (mkConst ``Outcome.throws) a[1]! first.appArg!)
    if first.isAppOfArity ``Outcome.unfinished 1 then return ← step (mkAppN (mkConst ``bind_unfinished) #[a[0]!, a[1]!, a[3]!]) (mkApp (mkConst ``Outcome.unfinished) a[1]!)
    -- What comes before a loop is done, and the loop is looked at from outside.
    if let some p := p then if first != a[2]! && atLoop first then return (mkAppN f (a.set! 2 first), some (mkAppN (mkConst ``bind_same) #[a[0]!, a[1]!, a[2]!, first, p, a[3]!]))
    return (x, none)
  if c == ``Dotnet.loop && a.size == 4 then
    if (← get).byRounds then unless (← get).followed.contains x || (← get).rolled.contains x do return (x, none)
    if (← get).rounds > (← get).most then stuck m!"too many rounds"
    modify fun s => { s with rounds := s.rounds + 1 }
    let one := mkApp a[2]! a[3]!
    let (r, p) ← head one
    let is ← match p with | some p => pure p | none => inGoal (do mkEqRefl one)
    if r.isAppOfArity ``Outcome.throws 2 then return ← go (mkApp2 (mkConst ``Outcome.throws) a[1]! r.appArg!) (some (← inGoal (do mkAppOptM ``loop_throws #[a[0]!, a[1]!, a[2]!, a[3]!, r.appArg!, is])))
    if (← get).byRounds && atLoop r then
      return (← inGoal (do mkAppM ``Outcome.bind #[r, mkAppN (mkConst ``after) #[a[0]!, a[1]!, a[2]!]]), some (← inGoal (do mkAppM ``loop_open #[a[2]!, a[3]!, is])))
    unless r.isAppOfArity ``Outcome.value 2 do return (x, none)
    let (v, q) ← head r.appArg!
    let is ← match q with | none => pure is | some q => transEq is (← inGoal (do mkCongrArg r.appFn! q))
    if v.isAppOfArity ``Step.next 3 then
      let own ← inGoal (do mkAppOptM ``loop_next #[a[0]!, a[1]!, a[2]!, a[3]!, v.appArg!, is])
      let on (y : Expr) : W Unit := do if (← get).followed.contains x then modify fun s => { s with followed := s.followed.insert y }
      on (mkApp x.appFn! v.appArg!)
      let (w, some k) ← shorten v.appArg! | return ← go (mkApp x.appFn! v.appArg!) (some own)
      on (mkApp x.appFn! w)
      return ← go (mkApp x.appFn! w) (some (← chain x (mkApp x.appFn! v.appArg!) (mkApp x.appFn! w) own (← inGoal (do mkCongrArg x.appFn! k))))
    if v.isAppOfArity ``Step.done 3 then return ← go (mkApp2 (mkConst ``Outcome.value) a[1]! v.appArg!) (some (← inGoal (do mkAppOptM ``loop_done #[a[0]!, a[1]!, a[2]!, a[3]!, v.appArg!, is])))
    return (x, none)
  if c == ``after && a.size == 4 then
    let (v, p) ← head a[3]!
    let p ← p.mapM fun p => inGoal (do mkCongrArg x.appFn! p)
    let y := if v.isAppOfArity ``Step.next 3 then mkApp2 (mkAppN (mkConst ``Dotnet.loop) (a.extract 0 2)) a[2]! v.appArg! else if v.isAppOfArity ``Step.done 3 then mkApp2 (mkConst ``Outcome.value) a[1]! v.appArg! else x
    if y == x then return (x, none)
    return ← go y (some (← match p with | some p => chain x (.app x.appFn! v) y p (← same (.app x.appFn! v) y) | none => same x y))
  if c == ``Array.getD && a.size == 4 then
    let (t, tp) ← head a[1]!
    if let some (y, h) ← elementOf x a t tp then return ← go y (some h)
    let some entries := table? t | return (x, none)
    if tp.isSome then return (x, none)
    let some n ← natural a[2]! | return (x, none)
    let calendar ← if entries.size == 12 || entries.size == 13 then inGoal (do monthTable? entries) else pure none
    let l ← limitsOf n.val
    if l.hi ≥ entries.size then
      if let some h ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[n.val, lit (entries.size - 1)])) then
        limit n.val l.lo (entries.size - 1) l.low h
    let l ← limitsOf n.val
    let n ← if l.lo == l.hi && n.val.isFVar then do
        let same ← shown (← askOf #[l.low, l.high] (← inGoal (do mkEq n.val (lit l.lo))))
        pure { n with val := lit l.lo, is := ← transEq n.is same }
      else pure n
    if let some k := n.val.int? then
      let entry := entries[k.toNat]?.getD a[3]!
      let own ← inGoal (do mkExpectedTypeHint (← mkEqRefl entry) (← mkEq (mkAppN f #[a[0]!, a[1]!, natLit k.toNat, a[3]!]) entry))
      return ← go entry (some (← inGoal (do mkAppOptM ``looked_up #[a[0]!, a[1]!, a[2]!, natLit k.toNat, a[3]!, entry, n.is, own])))
    if l.hi - l.lo > 40 || (calendar.isSome && l.hi < entries.size && l.lo ≥ 0) then return (x, none)
    let i := a[2]!.consumeMData
    unless i.isAppOfArity ``BitVec.toNat 2 do return (x, none)
    let i := i.appArg!
    let some w ← widthOf i | return (x, none)
    wanting (← inGoal (do mkEq (← mkAppM ``BitVec.ult #[i, toExpr (BitVec.ofNat w ((l.lo + l.hi + 1) / 2).toNat)]) (mkConst ``Bool.true)))
  if (c == ``ite || c == ``cond) then
    let q ← if c == ``ite then pure a[1]! else inGoal (do mkEq a[1]! (mkConst ``Bool.true))
    let rest := if c == ``ite then 5 else 4
    if a.size < rest then return (x, none)
    let applied (p : Expr) : W Expr := inGoal (do a[rest:].foldlM (fun p v => mkCongrFun p v) p)
    if q.consumeMData.isConstOf ``True then return ← go (mkAppN a[rest-2]! a[rest:]) (some (← applied (← inGoal (do mkAppOptM ``taken #[q, a[2]!, mkConst ``True.intro, a[0]!, a[3]!, a[4]!]))))
    match (← get).known[q]? with
    | none => wanting q
    | some (yes, h) =>
      let p ← inGoal (if c == ``ite then mkAppOptM (if yes then ``taken else ``left_out) #[q, a[2]!, h, a[0]!, a[3]!, a[4]!]
        else mkAppOptM (if yes then ``cond_yes else ``cond_no) #[a[0]!, a[1]!, a[2]!, a[3]!, h])
      return ← go (mkAppN (if yes then a[rest-2]! else a[rest-1]!) a[rest:]) (some (← applied p))
  -- `field` is what this gives for `s'`, and `p` says that this is the last argument.
  let ofLast (s' field : Expr) (p : Option Expr) : W (Expr × Option Expr) := do
    let last := a.size - 1
    let own ← inGoal (do mkExpectedTypeHint (← mkEqRefl field) (← mkEq (mkAppN f (a.set! last s')) field))
    let p ← match p with
      | none => pure own
      | some p => do
        let fn ← inGoal (do withLocalDeclD `x (← inferType a[last]!) fun v => mkLambdaFVars #[v] (mkAppN f (a.set! last v)))
        let y := mkAppN f (a.set! last s')
        chain x y field (← inGoal (do mkExpectedTypeHint (← mkCongrArg fn p) (← mkEq x y))) own
    go field (some p)
  -- A text in the code.
  if (c == ``Text.units || c == ``Text.isNull) && a.size == 1 then
    let (s', p) ← head a[0]!
    if s'.isAppOfArity ``Text.of 1 then return ← ofLast s' (if c == ``Text.units then s'.appArg! else mkConst ``Bool.false) p
    if s'.isConstOf ``Text.null then
      let empty ← inGoal (mkArrayLit (mkApp (mkConst ``BitVec) (mkRawNatLit 16)) [])
      return ← ofLast s' (if c == ``Text.units then empty else mkConst ``Bool.true) p
    return (x, none)
  if let some info ← getProjectionFnInfo? c then
    if a.size == info.numParams + 1 && !info.fromClass then
      let (s', p) ← head a[info.numParams]!
      if let some ctor := s'.getAppFn.constName? then
        if (← getEnv).isConstructor ctor then return ← ofLast s' s'.getAppArgs[info.numParams + info.i]! p
      return (x, none)
  if c == `Compiled.System.DateTime.DateToTicks && a.size == 3 then
    unless (← get).composed.contains (a[0]!, a[1]!, a[2]!) do modify fun s => { s with composed := s.composed.push (a[0]!, a[1]!, a[2]!) }
  if let some (code, inside) := dateCode? c then if a.size == 1 then
    let d := if inside then a[0]! else mkApp (mkConst `Compiled.System.DateTime._dateData) a[0]!
    let y ← inGoal (do
      let one (n : Name) : Expr := mkApp (mkConst n) d
      mkAppM ``Outcome.value #[← match code with | [n] => pure (one n) | [n, m, k] => do mkAppM ``Prod.mk #[one n, ← mkAppM ``Prod.mk #[one m, one k]] | _ => throwError "no code"])
    if (Kernel.isDefEq (← getEnv) (← inGoal getLCtx) x y).toOption == some true then return ← go y
  if (`Compiled).isPrefixOf c then
    if let some y ← inGoal (do delta? x) then return ← go y
  if let .reduced y ← inGoal (do withTransparency .instances (reduceMatcher? x)) then return ← go y
  return (x, none)

/-- What an array has at a place after something was written into it. `t` is what the array of `x` is. Whether it is the place that was written to can be a question of its own. -/
partial def elementOf (x : Expr) (a : Array Expr) (t : Expr) (tp : Option Expr) : W (Option (Expr × Expr)) := do
  let b := t.getAppArgs; let c := t.getAppFn.constName?.getD .anonymous
  unless (c == ``Array.setIfInBounds && b.size == 4) || (c == ``Dotnet.copy && b.size == 6) || (c == ``Array.replicate && b.size == 3) || (c == ``Array.push && b.size == 3) do return none
  let some i ← natural a[2]! | return none
  let is ← match tp with | some p => pure p | none => inGoal (do mkExpectedTypeHint (← mkEqRefl t) (← mkEq a[1]! t))
  let read (u i : Expr) : Expr := mkAppN x.getAppFn #[a[0]!, u, i, a[3]!]
  let sizeIs (u : Expr) : W (Option Num) := do natural (← inGoal (do mkAppM ``Array.size #[u]))
  let holds (P : MetaM Expr) : W (Option Expr) := do ask (← everything) (← inGoal P)
  if c == ``Array.replicate then
    let some n ← natural b[1]! | return none
    let some inside ← holds (mkAppM ``LT.lt #[i.val, n.val]) | return none
    return some (b[2]!, ← inGoal (do mkAppOptM ``read_replicated #[none, none, none, none, none, a[3]!, none, none, is, i.is, n.is, inside]))
  if c == ``Array.setIfInBounds || c == ``Array.push then
    let pushed := c == ``Array.push
    let some n ← sizeIs b[1]! | return none
    let some j ← (if pushed then pure (some n) else natural b[2]!) | return none
    let there ← inGoal (do mkEq i.val j.val)
    if let some same ← ask (← everything) there then
      if pushed then return some (b[2]!, ← inGoal (do mkAppOptM ``read_pushed #[none, none, none, none, none, a[3]!, none, none, is, i.is, j.is, same]))
      let some inside ← holds (mkAppM ``LT.lt #[j.val, n.val]) | return none
      return some (b[3]!, ← inGoal (do mkAppOptM ``read_written #[none, none, none, none, none, none, a[3]!, none, none, none, is, i.is, j.is, n.is, same, inside]))
    if let some other ← ask (← everything) (mkNot there) then
      let h ← inGoal (if pushed then mkAppOptM ``read_not_pushed #[none, none, none, none, none, a[3]!, none, none, is, i.is, j.is, other] else mkAppOptM ``read_beside #[none, none, none, none, none, none, a[3]!, none, none, is, i.is, j.is, other])
      return some (read b[1]! a[2]!, h)
    if pushed then return none
    wanting (← inGoal (do mkEq a[2]! b[2]!))
  let some s ← natural b[2]! | return none
  let some p ← natural b[4]! | return none
  let some n ← natural b[5]! | return none
  let some x' ← sizeIs b[1]! | return none
  let some y ← sizeIs b[3]! | return none
  let some from_ ← holds (do mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[s.val, n.val], x'.val]) | return none
  let some to ← holds (do mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[p.val, n.val], y.val]) | return none
  let what := #[is, s.is, p.is, n.is, x'.is, y.is, from_, to, i.is]
  let low ← holds (mkAppM ``LE.le #[p.val, i.val])
  let high ← holds (do mkAppM ``LT.lt #[i.val, ← mkAppM ``HAdd.hAdd #[p.val, n.val]])
  if let (some low, some high) := (low, high) then
    let index ← inGoal (do mkAppM ``HAdd.hAdd #[b[2]!, ← mkAppM ``HSub.hSub #[a[2]!, b[4]!]])
    return some (read b[1]! index, ← inGoal (do mkExpectedTypeHint (← mkAppOptM ``read_copied ((Array.replicate 8 none).push (some a[3]!) ++ Array.replicate 6 none ++ (what ++ #[low, high]).map some)) (← mkEq x (read b[1]! index))))
  if let some outside ← holds (do return mkOr (← mkAppM ``LT.lt #[i.val, p.val]) (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[p.val, n.val], i.val])) then
    return some (read b[3]! a[2]!, ← inGoal (do mkExpectedTypeHint (← mkAppOptM ``read_not_copied ((Array.replicate 8 none).push (some a[3]!) ++ Array.replicate 6 none ++ (what.push outside).map some)) (← mkEq x (read b[3]! a[2]!))))
  wanting (← inGoal (do if low.isNone then mkAppM ``LE.le #[b[4]!, a[2]!] else mkAppM ``LT.lt #[a[2]!, ← mkAppM ``HAdd.hAdd #[b[4]!, b[5]!]]))

/-- A natural number that is a value of fixed size or a constant. -/
partial def natural (e : Expr) : W (Option Num) := do
  let e := e.consumeMData
  if let some n ← inGoal (do getNatValue? e) then return some { val := lit n, is := ← inGoal (do mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int (lit n)) (← mkEq (← mkAppOptM ``Nat.cast #[int, none, e]) (lit n))) }
  if e.isAppOfArity ``BitVec.toNat 2 then return some (← number false e.appArg!)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let some x ← natural (e.getArg! 4) | return none
    let some y ← natural e.appArg! | return none
    let lx ← limitsOf x.val; let ly ← limitsOf y.val
    return some (← value (← inGoal (do mkAppM ``nat_add_is #[x.is, y.is])) (lx.lo + ly.lo) (lx.hi + ly.hi) ((← bounds x.val) ++ (← bounds y.val))).1
  if e.isAppOfArity ``HSub.hSub 6 then
    let some x ← natural (e.getArg! 4) | return none
    let some y ← natural e.appArg! | return none
    let some h ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[y.val, x.val])) | return none
    let lx ← limitsOf x.val; let ly ← limitsOf y.val
    return some (← value (← inGoal (do mkAppM ``nat_sub_is #[x.is, y.is, h])) (max 0 (lx.lo - ly.hi)) (lx.hi - ly.lo) ((← bounds x.val) ++ (← bounds y.val) |>.push h)).1
  if e.isAppOfArity ``Array.size 2 then
    let (t, p) ← head e.appArg!
    let same ← match p with | some p => pure p | none => inGoal (do mkEqRefl t)
    if t.isAppOfArity ``Array.replicate 3 then
      let some n ← natural (t.getArg! 1) | return none
      return some { n with is := ← inGoal (do mkAppM ``size_replicated #[same, n.is]), atom := false }
    if t.isAppOfArity ``Array.push 3 then
      let some n ← natural (← inGoal (do mkAppM ``Array.size #[t.getArg! 1])) | return none
      let l ← limitsOf n.val
      return some (← value (← inGoal (do mkAppM ``size_pushed #[same, n.is])) (l.lo + 1) (l.hi + 1) (← bounds n.val)).1
    if t.isAppOfArity ``Array.setIfInBounds 4 then
      let some n ← natural (← inGoal (do mkAppM ``Array.size #[t.getArg! 1])) | return none
      return some { n with is := ← inGoal (do mkAppM ``size_written #[same, n.is]), atom := false }
    if t.isAppOfArity ``Dotnet.copy 6 then
      let some s ← natural (t.getArg! 2) | return none
      let some p ← natural (t.getArg! 4) | return none
      let some n ← natural (t.getArg! 5) | return none
      let some x ← natural (← inGoal (do mkAppM ``Array.size #[t.getArg! 1])) | return none
      let some y ← natural (← inGoal (do mkAppM ``Array.size #[t.getArg! 3])) | return none
      let some from_ ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[s.val, n.val], x.val])) | return none
      let some to ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[p.val, n.val], y.val])) | return none
      return some { y with is := ← inGoal (do mkAppM ``size_copied #[same, s.is, p.is, n.is, x.is, y.is, from_, to]), atom := false }
    let some entries := table? t | return ← sizeOf t same
    let n := entries.size
    if p.isSome then return some { val := lit n, is := ← inGoal (do mkExpectedTypeHint (← mkAppM ``size_table #[same, refl n]) (← mkEq (← mkAppOptM ``Nat.cast #[int, none, e]) (lit n))) }
    return some { val := lit n, is := ← inGoal (do mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int (lit n)) (← mkEq (← mkAppOptM ``Nat.cast #[int, none, e]) (lit n))) }
  return none

/-- The length of an array of which nothing is known but a condition that says how long it can be. Without one it is no number that a value of fixed size could have. -/
partial def sizeOf (t same : Expr) : W (Option Num) := do
  let size ← inGoal (do mkAppM ``Array.size #[t])
  for h in (← get).facts do
    let some k ← inGoal (do
      let P ← instantiateMVars (← inferType h)
      if P.isAppOfArity ``LT.lt 4 && P.getArg! 2 == size then getNatValue? P.appArg! else return none) | continue
    let (s, hs) ← name (← inGoal (do mkAppOptM ``Nat.cast #[int, none, size]))
    unless (← get).limits.contains s do limitBy s 0 (k - 1) #[← inGoal (do mkAppM ``size_least #[hs]), ← inGoal (do mkAppM ``size_most #[hs, h])]
    return some { val := s, is := ← inGoal (do mkAppM ``size_same #[same, hs]) }
  return none

partial def number (sign : Bool) (e : Expr) : W Num := do
  let e := e.consumeMData
  let st ← get
  let cache := if sign then st.signed else st.unsigned
  if let some n := cache[e]? then
    if n.loose then modify fun s => { s with loose := s.loose + 1 }
    return n
  let before := st.loose
  let (e', p) ← head e
  let keepNum (e : Expr) (n : Num) : W Unit := modify fun s => if sign then { s with signed := s.signed.insert e n } else { s with unsigned := s.unsigned.insert e n }
  if e' == e then inGoal (do show_ fun _ => return m!"  number {sign} {e.getAppFn} {e.getAppNumArgs}")
  let n ← if e' == e then fresh sign e else number sign e'
  let n := { n with loose := (← get).loose != before }
  if e' == e then keepNum e n; return n
  let is ← match p with
    | none => pure n.is
    | some p => inGoal (do mkAppOptM (if sign then ``s_same else ``u_same) #[none, e, e', n.val, p, n.is])
  let n := { n with is }
  keepNum e n; return n

/-- The other kind of value. -/
partial def turned (toSigned : Bool) (e : Expr) (w : Nat) (n : Num) : W Num := do
  let (hM, M) ← half w
  let l ← limitsOf n.val
  let (inside, outside) : Bool × Bool := if toSigned then (decide (l.hi < M), decide (l.lo ≥ M)) else (decide (l.lo ≥ 0), decide (l.hi < 0))
  let yes ← inGoal (do if toSigned then mkAppM ``LT.lt #[n.val, lit M] else mkAppM ``LE.le #[lit 0, n.val])
  let no ← inGoal (do if toSigned then mkAppM ``LE.le #[lit M, n.val] else mkAppM ``LT.lt #[n.val, lit 0])
  let ask' (claim : Expr) : W (Option Expr) := do if inside || outside then ask (← bounds n.val) claim else askHere claim
  if !outside then
    if let some h ← ask' yes then
      unless inside do
        if toSigned then
          let high ← shown (← ask #[h] (← inGoal (do mkAppM ``LE.le #[n.val, lit (M - 1)]))); limit n.val l.lo (M - 1) l.low high
        else limit n.val 0 l.hi h l.high
      return { val := n.val, is := ← inGoal (do mkAppM (if toSigned then ``s_of_u else ``u_of_s) #[hM, n.is, h]) }
  if !inside then
    if let some h ← ask' no then
      let is ← inGoal (do mkAppM (if toSigned then ``s_of_high else ``u_of_neg) #[hM, n.is, h])
      let (lo, hi) := if toSigned then (max l.lo M - 2 * M, l.hi - 2 * M) else (l.lo + 2 * M, min l.hi (-1) + 2 * M)
      return (← value is lo hi ((← bounds n.val).push h)).1
  modify fun s => { s with loose := s.loose + 1 }
  let is ← inGoal (do mkAppOptM (if toSigned then ``is_sOf else ``is_uOf) #[none, e, none, n.is])
  let (s, hs) ← name (← rhs is)
  let hs ← transEq hs (← symmEq is)
  let both ← note (← inGoal (do mkAppM (if toSigned then ``s_both else ``u_both) #[hM, hs, n.is]))
  let (lo, hi) := if toSigned then (-M, M - 1) else (0, 2 * M - 1)
  limitBy s lo hi (#[both] ++ (← bounds n.val))
  return { val := s, is := ← symmEq hs }

partial def fresh (sign : Bool) (e : Expr) : W Num := do
  let some w ← widthOf e | stuck m!"a number without a width: {e}"
  let (hM, M) ← half w
  if let some n ← constant? e then
    let v : Int := if sign && (n : Int) ≥ M then n - 2 * M else n
    return { val := lit v, is := ← inGoal (do mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int (lit v)) (← mkEq (← if sign then mkAppM ``BitVec.toInt #[e] else mkAppOptM ``Nat.cast #[int, none, ← mkAppM ``BitVec.toNat #[e]]) (lit v))) }
  let a := e.getAppArgs; let c := e.getAppFn.constName?.getD .anonymous
  if c == ``BitVec.ofNat && a.size == 2 then
    if let some n ← natural a[1]! then if (← limitsOf n.val).hi < 2 * M then
      if sign then return ← turned sign e w (← number false e)
      let small ← shown (← ask (← bounds n.val) (← inGoal (do mkAppM ``LT.lt #[n.val, ← mkAppM ``HMul.hMul #[lit 2, ← mkAppOptM ``Nat.cast #[int, none, natLit M.toNat]]])))
      return { n with is := ← inGoal (do mkAppM ``u_ofNat #[hM, n.is, small]), atom := false }
  if let some (thm, part) := dateThm? c then
    if sign then return ← turned sign e w (← number false e)
    let and ← inGoal (do mkAppM ``HAnd.hAnd #[a[0]!, toExpr 4611686018427387903#64])
    let t ← number false and
    let some valid ← ask (← everything) (← inGoal (do mkAppM ``LT.lt #[t.val, lit 4611686400000000000])) | return ← plainly
    let some (n, hn, _, _) ← divided false t.val (lit 864000000000) | return ← plainly
    let some (Y, hY, M, hM, D, hD) ← dateOf n | return ← plainly
    if part == 3 then
      if n.int?.isSome || Y.int?.isSome then return ← plainly
      let (parts, proofs) ← dateParts Y M
      let v ← inGoal (do mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[n, lit 1], parts[1]!], parts[0]!], parts[2]!])
      let all ← inGoal (do mkAppM thm #[t.is, valid, hn, hY, proofs[0]!, proofs[2]!, proofs[3]!, proofs[4]!, proofs[5]!, ← mkEqRefl v])
      let is ← inGoal (do mkAppM ``And.left #[all])
      return (← value is 1 366 #[← tidy (← inGoal (do mkAppM ``And.right #[all]))]).1
    let (v, h) := if part == 0 then (Y, hY) else if part == 1 then (M, hM) else (D, hD)
    return { val := v, is := ← transEq (← inGoal (do mkAppM thm #[t.is, valid, hn])) (← symmEq h) }
  if c == ``Array.getD && a.size == 4 then
    if let some r ← monthEntry e a then
      if sign then return ← turned sign e w r
      return r
  let other : W Num := do turned sign e w (← number (!sign) e)
  let atom : W Num := plain
  if let some op := Op.of? c then
    if a.size == 6 then return ← arithmetic sign op e a[4]! a[5]! w hM M
  if c == ``Neg.neg && a.size == 3 then
    let x ← number true a[2]!; let l ← limitsOf x.val
    -- Of the smallest number only the reading without a sign is exact.
    if l.lo == -M then
      let below ← inGoal (do mkAppM ``LT.lt #[x.val, lit 0])
      if let some h ← (if l.hi < 0 then do ask (← bounds x.val) below else askHere below) then
        if sign then return ← other
        return (← value (← inGoal (do mkAppM ``u_neg_below #[hM, x.is, h])) (max 1 (-l.hi)) M ((← bounds x.val).push h)).1
    if !sign then return ← other
    let v ← inGoal (do mkAppM ``Neg.neg #[x.val])
    let from_ ← if -l.lo < M then bounds x.val else everything
    if let some h ← ask from_ (← inGoal (do mkAppM ``LT.lt #[v, lit M])) then
      let low ← shown (← ask (← bounds x.val) (← inGoal (do mkAppM ``LE.le #[lit (-M), v])))
      return (← value (← inGoal (do mkAppM ``s_neg #[hM, x.is, low, h])) (-l.hi) (min (-l.lo) (M - 1)) ((← bounds x.val).push h)).1
    return (← value (← inGoal (do mkAppM ``s_neg' #[hM, x.is])) (-M) (M - 1) (← bounds x.val)).1
  if (c == ``BitVec.sdiv || c == ``BitVec.srem) && a.size == 3 then
    if !sign then return ← other
    let x ← number true a[1]!; let y ← number true a[2]!
    let some (q, hq, r, hr) ← divided true x.val y.val | return ← atom
    if c == ``BitVec.srem then return { val := r, is := ← transEq (← inGoal (do mkAppM ``s_rem #[x.is, y.is])) (← symmEq hr) }
    let bad ← inGoal (do return mkAnd (← mkEq x.val (lit (-M))) (← mkEq y.val (lit (-1))))
    let small := (← limitsOf x.val).lo > -M || y.val.int?.any (· != -1)
    let from_ ← if small then do pure ((← bounds x.val) ++ (← bounds y.val)) else everything
    let some n ← ask from_ (mkNot bad) | return ← atom
    let n ← typed n (mkNot (← inGoal (do return mkAnd (← mkEq x.val (← mkAppM ``Neg.neg #[← mkAppOptM ``Nat.cast #[int, none, natLit M.toNat]])) (← mkEq y.val (lit (-1))))))
    return { val := q, is := ← transEq (← inGoal (do mkAppM ``s_div #[hM, x.is, y.is, n])) (← symmEq hq) }
  if (c == ``HDiv.hDiv || c == ``HMod.hMod) && a.size == 6 then
    if sign then return ← other
    let x ← number false a[4]!; let y ← number false a[5]!
    let some (q, hq, r, hr) ← divided false x.val y.val | return ← atom
    if c == ``HMod.hMod then return { val := r, is := ← transEq (← inGoal (do mkAppM ``u_mod #[x.is, y.is])) (← symmEq hr) }
    return { val := q, is := ← transEq (← inGoal (do mkAppM ``u_div #[x.is, y.is])) (← symmEq hq) }
  if c == ``HShiftRight.hShiftRight && a.size == 6 then
    if sign then return ← other
    let some k ← shift a[5]! | return ← byAmount a[4]! a[5]!
    let x ← number false a[4]!; let K := (2 ^ k : Nat)
    let is ← inGoal (do if (← whnfR (← inferType a[5]!)).isConstOf ``Nat then mkAppM ``u_shr_nat #[x.is, ← power k] else mkAppM ``u_shr #[x.is, ← natIsM a[5]! k, ← power k])
    return ← shifted is x.val K
  if c == ``BitVec.sshiftRight' && a.size == 4 then
    if !sign then return ← other
    let some k ← shift a[3]! | return ← byAmount a[2]! a[3]!
    let x ← number true a[2]!; let K := (2 ^ k : Nat)
    return ← shifted (← inGoal (do mkAppM ``s_sar #[x.is, ← natIsM a[3]! k, ← power k])) x.val K
  if c == ``HShiftLeft.hShiftLeft && a.size == 6 then
    let some k ← shift a[5]! | return ← byAmount a[4]! a[5]!
    if (← inGoal (do return (← whnfR (← inferType a[5]!)).isConstOf ``Nat)) then return ← atom
    let K := (2 ^ k : Nat)
    if sign then
      let x ← number true a[4]!; let l ← limitsOf x.val
      if l.lo * K ≥ -M && l.hi * K < M then
        let v ← inGoal (do mkAppM ``HMul.hMul #[x.val, ← mkAppOptM ``Nat.cast #[int, none, natLit K]])
        let low ← shown (← ask (← bounds x.val) (← inGoal (do mkAppM ``LE.le #[← mkAppM ``Neg.neg #[← mkAppOptM ``Nat.cast #[int, none, natLit M.toNat]], v])))
        let high ← shown (← ask (← bounds x.val) (← inGoal (do mkAppM ``LT.lt #[v, ← mkAppOptM ``Nat.cast #[int, none, natLit M.toNat]])))
        return (← value (← inGoal (do mkAppM ``s_shl #[hM, x.is, ← natIsM a[5]! k, ← power k, low, high])) (l.lo * K) (l.hi * K) (← bounds x.val)).1
      return ← other
    let x ← number false a[4]!; let l ← limitsOf x.val
    let is ← inGoal (do mkAppM ``u_shl' #[hM, x.is, ← natIsM a[5]! k, ← power k])
    if l.hi * K < 2 * M then
      let v ← inGoal (do mkAppM ``HMul.hMul #[x.val, ← mkAppOptM ``Nat.cast #[int, none, natLit K]])
      let h ← shown (← ask (← bounds x.val) (← inGoal (do mkEq (← rhs is) v)))
      return (← value (← transEq is h) (l.lo * K) (l.hi * K) (← bounds x.val)).1
    return (← value is 0 (2 * M - 1) (← bounds x.val)).1
  if c == ``BitVec.setWidth && a.size == 3 then
    let some v ← widthOf a[2]! | return ← atom
    if v ≤ w then
      if sign then return ← other
      let x ← number false a[2]!
      return { val := x.val, is := ← inGoal (do mkAppM ``u_wide #[x.is, ← mkDecideProof (← mkAppM ``LE.le #[natLit v, natLit w])]) }
    return ← narrow sign e a[2]! w v hM M
  if c == ``BitVec.signExtend && a.size == 3 then
    let some v ← widthOf a[2]! | return ← atom
    if v > w then return ← atom
    if !sign then return ← other
    let x ← number true a[2]!
    return { val := x.val, is := ← inGoal (do mkAppM ``s_wide #[x.is, ← mkDecideProof (← mkAppM ``LE.le #[natLit v, natLit w])]) }
  if c == ``Complement.complement && a.size == 3 then
    if sign then return ← other
    let x ← number false a[2]!; let l ← limitsOf x.val
    return (← value (← inGoal (do mkAppM ``u_not #[hM, x.is])) (2 * M - 1 - l.hi) (2 * M - 1 - l.lo) (← bounds x.val)).1
  if c == ``HAnd.hAnd && a.size == 6 then
    if sign then return ← other
    let x ← number false a[4]!; let y ← number false a[5]!; let lx ← limitsOf x.val; let ly ← limitsOf y.val
    if let some m := y.val.int? then
      if m > 0 then
        let k := (List.range w).find? (fun k => m.toNat.testBit k) |>.getD 0
        let j := bitLength (m / (2 ^ k : Nat))
        if m == ((2 ^ j - 1) * 2 ^ k : Nat) then
          let J := (2 ^ j : Nat); let K := (2 ^ k : Nat)
          if k == 0 then
            if lx.hi < J && lx.lo ≥ 0 then
              let some (_, _, r, hr) ← divided false x.val (lit J) | return ← atom
              let is ← inGoal (do mkAppM ``u_and_low' #[x.is, ← power j, ← exactly y m.toNat (← mkAppM ``HSub.hSub #[natLit J, natLit 1]), hr])
              if let some h ← ask (← bounds x.val) (← inGoal (do mkEq (← mkAppM ``HMod.hMod #[x.val, lit J]) x.val)) then
                return { val := x.val, is := ← transEq is (← transEq hr (← typed h (← inGoal (do mkEq (← mkAppM ``HMod.hMod #[x.val, lit J]) x.val)))) }
              return { val := r, is }
            let some (_, _, r, hr) ← divided false x.val (lit J) | return ← atom
            return { val := r, is := ← inGoal (do mkAppM ``u_and_low' #[x.is, ← power j, ← exactly y m.toNat (← mkAppM ``HSub.hSub #[natLit J, natLit 1]), hr]) }
          if k + j == w then
            let some (q, hq, _, _) ← divided false x.val (lit K) | return ← atom
            let hc ← inGoal (do exactly y m.toNat (← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[natLit 2, natLit w], natLit K]))
            let all ← inGoal (do mkExpectedTypeHint (refl (2 ^ w)) (← mkEq (← mkAppM ``HPow.hPow #[natLit 2, natLit w]) (← mkAppM ``HMul.hMul #[natLit K, natLit J])))
            let lq ← limitsOf q
            return (← value (← inGoal (do mkAppM ``u_and_high' #[x.is, ← power k, all, hc, hq])) (K * lq.lo) (K * lq.hi) (← bounds q)).1
          let hc ← inGoal (do exactly y m.toNat (← mkAppM ``HMul.hMul #[← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[natLit 2, natLit j], natLit 1], ← mkAppM ``HPow.hPow #[natLit 2, natLit k]]))
          let is ← inGoal (do mkAppM ``u_and #[x.is, y.is, hc, ← power j, ← power k])
          let some (q, hq, _, _) ← divided false x.val (lit K) | return ← atom
          let some (_, _, r, hr) ← divided false q (lit J) | return ← atom
          let is ← inGoal (do
            let part (f : Expr → MetaM Expr) (h : Expr) : MetaM Expr := do mkCongrArg (← withLocalDeclD `x int fun x => do mkLambdaFVars #[x] (← f x)) (← mkEqSymm h)
            let one ← part (fun x => do mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[x, lit J], lit K]) hq
            let two ← part (fun x => do mkAppM ``HMul.hMul #[x, lit K]) hr
            let sum (x : Expr) : MetaM Expr := do mkAppM ``HMul.hMul #[x, lit K]
            let first ← sum (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[x.val, lit K], lit J]); let last ← sum r
            let is ← mkExpectedTypeHint is (← mkEq (← toNM e) first)
            let both ← mkEqTrans one two
            mkEqTrans is (← mkExpectedTypeHint both (← mkEq first last)))
          let l ← limitsOf r
          return (← value is (K * l.lo) (K * l.hi) (← bounds r)).1
      if m == 0 then
        let most ← inGoal (do mkAppM ``u_and_most #[x.is, y.is])
        let zero ← shown (← ask #[most] (← inGoal (do mkEq (← toNM e) (lit 0))))
        return { val := lit 0, is := zero }
    let is ← inGoal (do mkAppM ``is_andZ #[x.is, y.is])
    let (s, hs) ← name (← rhs is)
    let hs ← transEq hs (← symmEq is)
    let most ← note (← inGoal (do mkEqMPR (← mkCongrArg (← withLocalDeclD `x int fun s => do mkLambdaFVars #[s] (mkAnd (← mkAppM ``LE.le #[lit 0, s]) (mkAnd (← mkAppM ``LE.le #[s, x.val]) (← mkAppM ``LE.le #[s, y.val])))) hs) (← mkAppM ``u_and_most #[x.is, y.is])))
    limitBy s 0 (min lx.hi ly.hi) (#[most] ++ (← bounds x.val) ++ (← bounds y.val))
    return { val := s, is := ← symmEq hs }
  if (c == ``HOr.hOr || c == ``HXor.hXor) && a.size == 6 then
    if sign then return ← other
    let x ← number false a[4]!; let y ← number false a[5]!; let lx ← limitsOf x.val; let ly ← limitsOf y.val
    if c == ``HOr.hOr then
      if let some m := y.val.int? then
        let k := bitLength m; let K := (2 ^ k : Nat)
        if m == (K : Int) - 1 then
          if m == 0 then return { val := x.val, is := ← inGoal (do mkAppM ``u_or_zero #[x.is, y.is]) }
          let some (q, hq, _, _) ← divided false x.val (lit K) | return ← atom
          let is ← inGoal (do mkAppM ``u_or_low' #[x.is, ← power k, ← exactly y m.toNat (← mkAppM ``HSub.hSub #[natLit K, natLit 1]), hq])
          return (← value is (lx.lo / K * K + (K - 1)) (lx.hi / K * K + (K - 1)) (← bounds q)).1
      if x.val.int? == some 0 then return { val := y.val, is := ← inGoal (do mkAppM ``zero_u_or #[x.is, y.is]) }
      -- One of the two is zero, and it may stay open which one.
      if lx.lo ≥ 0 && ly.lo ≥ 0 && !(← get).commons.isEmpty then
        if let some h ← ask (← everything) (← inGoal (do return mkOr (← mkEq x.val (lit 0)) (← mkEq y.val (lit 0)))) then
          let is ← inGoal (do mkAppM ``u_or_one #[x.is, y.is, h])
          let sum ← rhs is
          for (g, _, _, _) in (← get).commons do
            if let some k ← ask (← everything) (← inGoal (do mkEq sum g)) then return { val := g, is := ← transEq is k }
          return (← value is 0 (max lx.hi ly.hi) ((← bounds x.val) ++ (← bounds y.val) |>.push h)).1
      for (x, y, i, _, l) in #[(x, y, 4, 5, lx), (y, x, 5, 4, ly)] do
        let k := bitLength l.hi; let K := (2 ^ k : Nat)
        if k ≥ w then continue
        let some h ← ask (← bounds x.val) (← inGoal (do mkAppM ``LT.lt #[x.val, ← mkAppOptM ``Nat.cast #[int, none, natLit K]])) | continue
        let rest ← inGoal (do mkEq (← mkAppM ``HMod.hMod #[y.val, ← mkAppOptM ``Nat.cast #[int, none, natLit K]]) (lit 0))
        let some z ← askNear y.val rest | continue
        let is ← inGoal (do mkAppM ``u_or #[x.is, y.is, ← power k, h, z])
        let is ← if i == 4 then pure is else transEq (← inGoal (do do
          mkCongrArg (← withLocalDeclD `x (← inferType e) fun v => do mkLambdaFVars #[v] (← toNM v)) (← mkAppM ``BitVec.or_comm #[a[4]!, a[5]!]))) is
        return (← value is (lx.lo + ly.lo) (lx.hi + ly.hi) ((← bounds x.val) ++ (← bounds y.val))).1
    let k := bitLength (max lx.hi ly.hi); let K := (2 ^ k : Nat)
    let below (v : Num) : W Expr := do shown (← ask (← bounds v.val) (← inGoal (do mkAppM ``LT.lt #[v.val, ← mkAppOptM ``Nat.cast #[int, none, natLit K]])))
    let fact ← inGoal (do pure ()) *> do inGoal (do mkAppM (if c == ``HOr.hOr then ``u_or_range else ``u_xor_range) #[x.is, y.is, ← inGoal (do power k), ← below x, ← below y])
    let is ← inGoal (do mkAppM (if c == ``HOr.hOr then ``is_orZ else ``is_xorZ) #[x.is, y.is])
    let (s, hs) ← name (← rhs is)
    let hs ← transEq hs (← symmEq is)
    let type ← inGoal (do instantiateMVars (← inferType fact))
    let whole ← toN e
    let fact ← inGoal (do mkEqMPR (← mkCongrArg (← withLocalDeclD `x int fun s => mkLambdaFVars #[s] (type.replace fun t => if t == whole then some s else none)) hs) fact)
    let fact ← note fact
    limitBy s (if c == ``HOr.hOr then max lx.lo ly.lo else 0) (K - 1) (#[fact] ++ (← bounds x.val) ++ (← bounds y.val))
    return { val := s, is := ← symmEq hs }
  atom
where
  /-- A shift by an amount that is not known: how large the result can be. -/
  byAmount (x n : Expr) : W Num := do
    let some v ← widthOf n | plain
    let some w ← widthOf e | plain
    let right := e.isAppOfArity ``HShiftRight.hShiftRight 6
    let signed := e.isAppOfArity ``BitVec.sshiftRight' 4
    if sign != signed then return ← turned sign e w (← number (!sign) e)
    let (hM, M) ← half w
    let x ← number signed x; let lx ← limitsOf x.val
    let k ← number false n; let lk ← limitsOf k.val
    if v == 0 || !right && !signed && (lk.hi ≥ w || lx.hi * 2 ^ lk.hi.toNat ≥ 2 * M) then return ← plain
    give e w
    let (s, hs) ← name (← if sign then toI e else toN e)
    let is ← symmEq hs
    if (← get).limits[s]?.isSome then return { val := s, is }
    let least ← shown (← askOf (← bounds k.val) (← inGoal (do mkAppM ``LE.le #[← mkAppOptM ``Nat.cast #[int, none, natLit lk.lo.toNat], k.val])))
    let from_ ← bounds x.val
    if signed then
      let all ← note (← inGoal (do mkAppM ``sar_between #[x.is, hs]))
      limitBy s (min lx.lo 0) (max lx.hi (-1)) (from_.push all)
    else if right then
      let all ← note (← inGoal (do mkAppM ``shr_between #[x.is, k.is, hs, least, ← power lk.lo.toNat]))
      limitBy s 0 (lx.hi / 2 ^ lk.lo.toNat) (from_.push all)
    else
      let most ← shown (← askOf (← bounds k.val) (← inGoal (do mkAppM ``LE.le #[k.val, ← mkAppOptM ``Nat.cast #[int, none, natLit lk.hi.toNat]])))
      let top : Nat := 2 ^ lk.hi.toNat
      let fits ← shown (← ask from_ (← inGoal (do mkAppM ``LT.lt #[← mkAppM ``HMul.hMul #[x.val, ← mkAppOptM ``Nat.cast #[int, none, natLit top]], ← mkAppM ``HMul.hMul #[lit 2, ← mkAppOptM ``Nat.cast #[int, none, natLit M.toNat]]])))
      let all ← note (← inGoal (do mkAppM ``shl_between #[hM, x.is, k.is, hs, least, most, ← power lk.lo.toNat, ← power lk.hi.toNat, fits]))
      limitBy s (lx.lo * 2 ^ lk.lo.toNat) (lx.hi * top) (from_.push all)
    return { val := s, is }
  /-- A value of which nothing is known but its size. -/
  plain : W Num := do
    let some w ← widthOf e | throwError "no value"
    let (hM, M) ← half w
    let st ← get
    if let some n := (if sign then st.unsigned else st.signed)[e]? then return ← turned sign e w n
    give e w
    let (s, hs) ← name (← if sign then toI e else toN e)
    let both ← inGoal (do mkAppM (if sign then ``s_atom else ``u_atom) #[hM, hs])
    limitBy s (if sign then -M else 0) (if sign then M - 1 else 2 * M - 1) #[both]
    return { val := s, is := ← symmEq hs, atom := true }
  /-- The calculation itself, when it is not known to be about a date. -/
  plainly : W Num := do
    let y := (← inGoal (do delta? e)).getD e
    let n ← number sign y
    return { n with is := ← typed n.is (← inGoal (do mkEq (← if sign then mkAppM ``BitVec.toInt #[e] else toNM e) n.val)) }
  /-- `y.toNat = n` where the number `y` is known to be `m`, and `n` is `m` by calculation. -/
  exactly (y : Num) (m : Nat) (n : Expr) : MetaM Expr := do
    let same ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int y.val) (← mkEq y.val (← mkAppOptM ``Nat.cast #[int, none, natLit m]))
    let h ← mkAppM ``nat_of #[y.is, same]
    let some (_, l, _) := (← inferType h).eq? | throwError "no equation"
    mkExpectedTypeHint h (← mkEq l n)
  natIsM (e : Expr) (k : Nat) : MetaM Expr := do mkExpectedTypeHint (refl k) (← mkEq (← mkAppM ``BitVec.toNat #[e]) (natLit k))
  toNM (e : Expr) : MetaM Expr := do mkAppOptM ``Nat.cast #[int, none, ← mkAppM ``BitVec.toNat #[e]]
  shift (e : Expr) : W (Option Nat) := do
    if let some k ← constant? e then return some k
    inGoal (do getNatValue? e)

/-- An entry of a table of the calendar. -/
partial def monthEntry (e : Expr) (a : Array Expr) : W (Option Num) := do
  let some entries := table? a[1]! | return none
  let some (l, sums) ← inGoal (do monthTable? entries) | return none
  let some n ← natural a[2]! | return none
  let last : Int := entries.size - 1
  let li ← limitsOf n.val
  -- That the index is one of the table can follow from more than its own limits.
  if n.val.isFVar && li.hi > last && li.lo ≤ last then if let some h ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[n.val, lit last])) then limit n.val li.lo last li.low h
  let li ← limitsOf n.val
  if n.val.isFVar && li.lo < 0 && li.hi ≥ 0 then if let some h ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[lit 0, n.val])) then limit n.val 0 li.hi h li.high
  let li ← limitsOf n.val
  if li.lo < 0 || li.hi > last then return none
  let thm := if sums then ``Calendar.looks_up else ``Calendar.length_up
  let small ← shown (← ask (← bounds n.val) (← inGoal (do mkAppM ``LE.le #[n.val, lit last])))
  if sums then
    let (s, h) ← before l n.val
    let is ← inGoal (do mkAppOptM thm #[none, toExpr l, a[1]!, ← mkEqRefl a[1]!, none, n.is, small])
    return some { val := s, is := ← transEq (← typed is (← inGoal (do mkEq (← toN e) (mkApp2 (mkConst ``Calendar.cumZ) (toExpr l) n.val)))) (← symmEq h) }
  let (m, hm) ← named (← inGoal (do mkAppM ``HAdd.hAdd #[n.val, lit 1])) (li.lo + 1) (li.hi + 1) (← bounds n.val)
  let (s, h) ← before l n.val; let (s', h') ← before l m
  let zero ← shown (← ask (← bounds n.val) (← inGoal (do mkAppM ``LE.le #[lit 0, n.val])))
  let facts ← note (← lengths l n.val m h h' zero small hm)
  let is ← inGoal (do mkAppOptM thm #[m, none, toExpr l, a[1]!, ← mkEqRefl a[1]!, none, n.is, small, hm])
  let diff ← inGoal (do mkAppM ``HSub.hSub #[s', s])
  let same ← shown (← askOf #[h, h'] (← inGoal (do mkEq (← mkAppM ``HSub.hSub #[mkApp2 (mkConst ``Calendar.cumZ) (toExpr l) m, mkApp2 (mkConst ``Calendar.cumZ) (toExpr l) n.val]) diff)))
  return some (← value (← transEq (← typed is (← inGoal (do mkEq (← toN e) (← mkAppM ``HSub.hSub #[mkApp2 (mkConst ``Calendar.cumZ) (toExpr l) m, mkApp2 (mkConst ``Calendar.cumZ) (toExpr l) n.val])))) same) 28 31 #[facts]).1
/-- Everything that is said about a year and a month: the arguments of the theorems about dates, from `y` to `k6'`. -/
partial def dateParts (Y M : Expr) : W (Array Expr × Array Expr) := do
  let lY ← limitsOf Y; let lM ← limitsOf M
  let (y, hy) ← named (← inGoal (do mkAppM ``HSub.hSub #[Y, lit 1])) (lY.lo - 1) (lY.hi - 1) (← bounds Y)
  let (i, hi) ← named (← inGoal (do mkAppM ``HSub.hSub #[M, lit 1])) (lM.lo - 1) (lM.hi - 1) (← bounds M)
  let got (r : Option (Expr × Expr × Expr × Expr)) : W (Expr × Expr × Expr × Expr) := match r with | some r => pure r | none => throwError "no quotient"
  let (a, ha, _, _) ← got (← divided false y (lit 100))
  let (p, hp) ← product (lit 1461) y
  let (b, hb, _, _) ← got (← divided false p (lit 4))
  let (e, he, _, _) ← got (← divided false a (lit 4))
  let (_, _, r4, h4) ← got (← divided false Y (lit 4))
  let (_, _, r16, h16) ← got (← divided false Y (lit 16))
  let (_, _, r25, h25) ← got (← divided false Y (lit 25))
  let (k5, h5) ← before false i; let (k5', h5') ← before false M
  let (k6, h6) ← before true i; let (k6', h6') ← before true M
  if (← get).years.all (·.1 != Y) then
    let first (Y : Expr) : W (Option Expr) := do ask (← bounds Y) (← inGoal (do mkAppM ``LE.le #[lit 1, Y]))
    let new := (Y, #[y, a, b, e, r4, r16, r25], #[hy, ha, hp, hb, he, h4, h16, h25])
    for old in (← get).years do
      for (u, v) in #[(old, new), (new, old)] do
        let (_, _, pu) := u; let (_, _, pv) := v
        if (← apart v.1 u.1) == some 1 then if let some one ← ask (← everything) (← inGoal (do mkEq v.1 (← mkAppM ``HAdd.hAdd #[u.1, lit 1]))) then
          let some h ← first u.1 | continue
          discard <| note (← inGoal (do mkAppM ``Calendar.year_next (#[h] ++ pu ++ pv.extract 0 5 ++ #[one])))
          modify fun st => { st with paired := st.paired.push (old.1, Y) }
          break
    modify fun st => { st with years := st.years.push new }
  return (#[a, b, e, r4, r16, r25, k5, k5', k6, k6'], #[hy, hi, ha, hp, hb, he, h4, h16, h25, h5, h5', h6, h6'])
/-- Year, month and day of a day, named, with the proofs that they are. -/
partial def dateOf (n : Expr) : W (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  for (m, r) in (← get).dates do if m == n then return some r
  let l ← limitsOf n
  if l.lo < 0 || l.hi ≥ 5337600 then return none
  let of (f : Name) : Expr := mkApp (mkConst f) n
  if let some k := n.int? then
    let one (f : Name) (v : Int) : W Expr := inGoal (do mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) int (lit v)) (← mkEq (lit v) (of f)))
    let (Y, M, D) := (Calendar.yearZ k, Calendar.monthZ k, Calendar.dayZ k)
    return some (lit Y, ← one ``Calendar.yearZ Y, lit M, ← one ``Calendar.monthZ M, lit D, ← one ``Calendar.dayZ D)
  let zero ← shown (← ask (← bounds n) (← inGoal (do mkAppM ``LE.le #[lit 0, n])))
  let save (r : Expr × Expr × Expr × Expr × Expr × Expr) : W Unit := modify fun s => { s with dates := s.dates.push (n, r) }
  -- A day that the method itself made of year, month and day.
  if !(← get).busy.contains n then for (y, m, d) in (← get).composed.reverse do
    if let some r ← made n (do isMade n zero ((← number false y).val, (← number false m).val, (← number false d).val)) then save r; return some r
  if !(← get).busy.contains n then
    if let some r ← made n (counted n zero) then save r; return some r
    if let some r ← made n (beside n zero) then save r; return some r
  -- The last day of a month that is known already.
  if !(← get).busy.contains n then
    let mut seen : Array (Expr × Expr) := #[]
    for (_, Y, _, M, _, _, _) in (← get).dates do
      for pair in #[(Y, M), (Y, lit 12)] do unless seen.contains pair do seen := seen.push pair
    for (Y, M) in seen.reverse do
      let busy := (← get).busy
      modify fun s => { s with busy := busy.push n }
      let r ← try monthEnd n Y M zero catch _ => pure none
      modify fun s => { s with busy }
      if let some r := r then save r; return some r
  for (m, r) in (← get).dates do if m == n then return some r
  let small ← shown (← ask (← bounds n) (← inGoal (do mkAppM ``LT.lt #[n, lit 5337600])))
  let (Y, hY) ← name (of ``Calendar.yearZ); let (M, hM) ← name (of ``Calendar.monthZ); let (D, hD) ← name (of ``Calendar.dayZ)
  let ends ← inGoal (do mkAppM ``Calendar.date_limits #[zero, small, hY, hM, hD])
  let years ← inGoal (do
    let h ← mkAppM ``Calendar.year_between #[← mkDecideProof (← mkAppM ``LE.le #[lit 0, lit l.lo]), l.low, l.high, hY]
    let (lo, hi) := (Calendar.yearZ l.lo, Calendar.yearZ l.hi)
    mkExpectedTypeHint h (mkAnd (← mkAppM ``LE.le #[lit lo, Y]) (← mkAppM ``LE.le #[Y, lit hi])))
  limitBy Y (Calendar.yearZ l.lo) (Calendar.yearZ l.hi) #[years]; limitBy M 1 12 #[ends]; limitBy D 1 31 #[ends]
  let (_, proofs) ← dateParts Y M
  let all ← inGoal (do mkAppM ``Calendar.date_belongs (#[zero, hY, hM, hD] ++ proofs))
  discard <| note (← inGoal (do mkExpectedTypeHint all (← unfoldDefinition (← instantiateMVars (← inferType all)))))
  for (m, _, hY', _, hM', _, hD') in (← get).dates do
    let zero' ← if m.int?.isSome then shown (← askOf #[] (← inGoal (do mkAppM ``LE.le #[lit 0, m]))) else shown (← ask (← bounds m) (← inGoal (do mkAppM ``LE.le #[lit 0, m])))
    discard <| note (← inGoal (do mkAppM ``Calendar.date_order #[zero, zero', hY, hM, hD, hY', hM', hD']))
    modify fun s => { s with paired := s.paired.push (m, n) }
  let r := (Y, hY, M, hM, D, hD)
  save r; return some r
where
  made (n : Expr) (find : W (Option (Expr × Expr × Expr × Expr × Expr × Expr))) : W (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
    let busy := (← get).busy
    modify fun s => { s with busy := busy.push n }
    let r ← try find catch problem => do
      inGoal (do show_ fun _ => return m!"not made: {n}: {problem.toMessageData}")
      pure none
    modify fun s => { s with busy }
    if let some (Y, _, M, _, D, _) := r then inGoal (do show_ fun _ => return m!"made: {n} of {Y}, {M}, {D}")
    return r
  isMade (n zero : Expr) : Expr × Expr × Expr → W (Option (Expr × Expr × Expr × Expr × Expr × Expr))
    | (Y, M, D) => do
      let all_ ← everything
      let some a1 ← ask all_ (← inGoal (do mkAppM ``LE.le #[lit 1, Y])) | return none
      let some a2 ← ask all_ (← inGoal (do mkAppM ``LE.le #[lit 1, M])) | return none
      let some a3 ← ask all_ (← inGoal (do mkAppM ``LE.le #[M, lit 12])) | return none
      let some a4 ← ask all_ (← inGoal (do mkAppM ``LE.le #[lit 1, D])) | return none
      let lY ← limitsOf Y; let lM ← limitsOf M
      if Y.isFVar && lY.lo < 1 then limit Y 1 lY.hi a1 lY.high
      if M.isFVar && (lM.lo < 1 || lM.hi > 12) then limit M (max lM.lo 1) (min lM.hi 12) (if lM.lo < 1 then a2 else lM.low) (if lM.hi > 12 then a3 else lM.high)
      let (parts, proofs) ← dateParts Y M
      certainMonths
      let claim ← belongs (#[n, D] ++ parts)
      let some all ← (do if let some h ← settle' claim then return some h else eitherWay (#[n, D] ++ parts) claim : W (Option Expr)) | return none
      let h ← inGoal (do mkAppM ``Calendar.date_of (#[zero, a1, a2, a3, a4] ++ proofs ++ #[all]))
      let hY ← inGoal (do mkAppM ``And.left #[h]); let h ← inGoal (do mkAppM ``And.right #[h])
      return some (Y, hY, M, ← inGoal (do mkAppM ``And.left #[h]), D, ← inGoal (do mkAppM ``And.right #[h]))
  /-- Year, month and day of a sum of the days before a year, the days before a month in it, and a day. -/
  counted (n zero : Expr) : W (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
    let (sum, _, _) ← linear n
    for Y in ← yearsIn sum do
      if let some r ← try inYear n zero sum (← nameSum Y).1 catch _ => pure none then return r
    return none
  /-- Another day of a month that is known already. -/
  beside (n zero : Expr) : W (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
    for (m, Y, _, M, _, D, _) in (← get).dates do
      let (day, _) ← nameSum (← inGoal (do mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[n, m], D]))
      let l ← limitsOf day
      if 1 ≤ l.lo && l.hi ≤ 31 then
        -- What the number of the day has to do with year and month is said by an older fact, not by one about this day.
        let work := (← get).work
        modify fun s => { s with work := 10000 }
        let r ← isMade n zero (Y, M, day)
        modify fun s => { s with work }
        if r.isSome then return r
    return none
  inYear (n zero : Expr) (sum : Std.HashMap Expr Int) (Y : Expr) : W (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
    let st ← get
    let sub (x y : Expr) : W Expr := inGoal (do mkAppM ``HSub.hSub #[x, y])
    let left (M : Expr) : W Expr := do
      let (parts, _) ← dateParts Y M
      sub (← inGoal (do mkAppM ``HAdd.hAdd #[← sub (← sub n parts[1]!) parts[2]!, parts[0]!])) (lit (-1))
    if let some (_, i, k, _) := st.months.find? fun (_, _, k, _) => k.isFVar && sum.getD k 0 == 1 then
      let (M, _) ← nameSum (← inGoal (do mkAppM ``HAdd.hAdd #[i, lit 1]))
      return ← isMade n zero (Y, ← among M (← sub (← left M) k))
    -- The month is a fixed one, and the days before it are a part of the number.
    let (whole, _) ← nameSum (← left (lit 1))
    -- The day of another date behind it says which month.
    let (parts, c, _) ← linear whole
    if let #[(1, D)] := ordered parts then
      let l ← limitsOf D
      if l.lo ≥ 1 && l.hi ≤ 31 then for leap in [false, true] do for m in [1:13] do if Calendar.cumZ leap (m - 1) == c then
        if let some r ← isMade n zero (Y, lit m, D) then return r
    let l ← limitsOf whole
    for leap in [false, true] do for m in [1:13] do
      let before := Calendar.cumZ leap (m - 1)
      if before < l.lo && l.hi ≤ Calendar.cumZ leap m then
        if let some r ← isMade n zero (Y, ← among (lit m) (← sub (← left (lit m)) (lit before))) then return r
    throwError "no month"
  among (M day : Expr) : W (Expr × Expr) := do
    let (D, _) ← nameSum day
    let l ← limitsOf D
    if l.lo < 1 || l.hi > 31 then throwError "no day"
    return (M, D)
  monthEnd (n Y M zero : Expr) : W (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
    let (parts, proofs) ← dateParts Y M
    for (k, k', left) in #[(parts[8]!, parts[9]!, true), (parts[6]!, parts[7]!, false)] do
      let l ← limitsOf k; let l' ← limitsOf k'
      let (D, is) ← if let (some a, some b) := (k.int?, k'.int?) then pure (lit (b - a), none) else do
        let (D, is) ← name (← inGoal (do mkAppM ``HSub.hSub #[k', k])); pure (D, some is)
      if let some is := is then
        push is
        if (← get).limits[D]?.isNone then limitBy D (l'.lo - l.hi) (l'.hi - l.lo) (#[is] ++ (← bounds k) ++ (← bounds k'))
      let some first ← ask (← everything) (← inGoal (do mkAppM ``LE.le #[lit 1, D])) | continue
      let claim ← belongs (#[n, D] ++ parts)
      let_expr Or A B := claim | continue
      let some all ← side (if left then A else B) | continue
      let all ← inGoal (do mkAppOptM (if left then ``Or.inl else ``Or.inr) #[A, B, all])
      let a1 ← shown (← ask (← bounds Y) (← inGoal (do mkAppM ``LE.le #[lit 1, Y])))
      let a2 ← shown (← ask (← bounds M) (← inGoal (do mkAppM ``LE.le #[lit 1, M])))
      let a3 ← shown (← ask (← bounds M) (← inGoal (do mkAppM ``LE.le #[M, lit 12])))
      let h ← inGoal (do mkAppM ``Calendar.date_of (#[zero, a1, a2, a3, first] ++ proofs ++ #[all]))
      return some (Y, ← inGoal (do mkAppM ``And.left #[h]), M, ← inGoal (do mkAppM ``And.left #[← mkAppM ``And.right #[h]]), D, ← inGoal (do mkAppM ``And.right #[← mkAppM ``And.right #[h]]))
    return none
  side (P : Expr) : W (Option Expr) := do
    let_expr And X Y := P | return none
    let_expr And Y1 Y2 := Y | return none
    -- The number of the day is the question that fails soonest.
    let some y ← ask (← everything) Y1 | return none
    let some z ← ask (← everything) Y2 | return none
    let some x ← ask (← everything) X | return none
    return some (← inGoal (do mkAppM ``And.intro #[x, ← mkAppM ``And.intro #[y, z]]))
  belongs (args : Array Expr) : W Expr := inGoal (do unfoldDefinition (mkAppN (mkConst ``Calendar.Belongs) args))
  /-- The date is right in both kinds of years. -/
  eitherWay (args : Array Expr) (P : Expr) : W (Option Expr) := do
    let_expr Or A B := P | return none
    let_expr And _ A' := A | return none
    let_expr And _ B' := B | return none
    let mut proofs := #[]
    for side in [A', B'] do
      let_expr And X Y := side | return none
      for part in [X, Y] do
        let some h ← ask (← everything) part | return none
        proofs := proofs.push (some h)
    let h ← inGoal (do mkAppOptM ``Calendar.belongs_both (args.map some ++ proofs))
    return some (← typed h P)
  settle' (P : Expr) : W (Option Expr) := do
    -- One of the two sides of the `or`, whichever the facts allow.
    let_expr Or A B := P | return none
    let_expr And A1 A2 := A | return none
    let_expr And B1 B2 := B | return none
    let both (X Y : Expr) : W (Option Expr) := do
      let some x ← ask (← everything) X | return none
      let_expr And Y1 Y2 := Y | return none
      let some y ← ask (← everything) Y1 | return none
      let mut last ← ask (← everything) Y2
      if last.isNone && (← get).work < 10000 then
        -- That the day is not after the end of the month can come from the same month in another year.
        leapPairs false; leapPairs true
        let work := (← get).work
        modify fun s => { s with work := 10000 }
        last ← ask (← everything) Y2
        modify fun s => { s with work }
      let some z := last | return none
      return some (← inGoal (do mkAppM ``And.intro #[x, ← mkAppM ``And.intro #[y, z]]))
    if let some h ← both A1 A2 then return some (← inGoal (do mkAppOptM ``Or.inl #[A, B, h]))
    if let some h ← both B1 B2 then return some (← inGoal (do mkAppOptM ``Or.inr #[A, B, h]))
    return none

partial def narrow (sign : Bool) (e x : Expr) (w v : Nat) (hM : Expr) (M : Int) : W Num := do
  if sign then
    let n ← number true x; let l ← limitsOf n.val
    let low ← inGoal (do mkAppM ``LE.le #[lit (-M), n.val]); let high ← inGoal (do mkAppM ``LT.lt #[n.val, lit M])
    let from_ ← if l.lo ≥ -M && l.hi < M then bounds n.val else everything
    if let some h ← ask from_ low then if let some k ← ask from_ high then
      return { val := n.val, is := ← inGoal (do mkAppM ``s_narrow #[hM, n.is, ← mkDecideProof (← mkAppM ``LE.le #[natLit w, natLit v]), h, k]) }
    return ← turned true e w (← number false e)
  let n ← number false x; let l ← limitsOf n.val
  let is ← inGoal (do mkAppM ``u_narrow #[n.is, ← power w])
  return (← value is (if l.hi < 2 * M then l.lo else 0) (min l.hi (2 * M - 1)) (← bounds n.val) (if l.hi < 2 * M then some n.val else none)).1

partial def arithmetic (sign : Bool) (op : Op) (e x y : Expr) (w : Nat) (hM : Expr) (M : Int) : W Num := do
  let cheap (e : Expr) : W Bool := do
    if (← constant? e).isSome || (← get).unsigned.contains e then return true
    if let some n := (← get).signed[e]? then return (← limitsOf n.val).lo ≥ 0 else return false
  -- `full`: ask all facts and not only the limits. Nothing when it may not fit.
  let attempt (s full : Bool) : W (Option Num) := do
    let a ← number s x; let b ← number s y; let la ← limitsOf a.val; let lb ← limitsOf b.val
    let (v, h?) ← match op with
      | .mul => do let (p, h) ← product a.val b.val; pure (p, some h)
      | .add => return ← sum s full a b la lb true
      | .sub => return ← sum s full a b la lb false
    let l ← limitsOf v
    let (least, most) := if s then (-M, M - 1) else (0, 2 * M - 1)
    if !full && !(l.lo ≥ least && l.hi ≤ most) then return none
    let some h := h? | return none
    let from_ ← if full then everything else bounds v
    let some low ← ask from_ (← inGoal (do mkAppM ``LE.le #[lit least, v])) | return none
    let some high ← ask from_ (← inGoal (do mkAppM ``LE.le #[v, lit most])) | return none
    let high' ← shown (← ask #[high, h] (← inGoal (do mkAppM ``LT.lt #[← mkAppM ``HMul.hMul #[a.val, b.val], ← top s M])))
    let is ← if s then do
        let low' ← shown (← ask #[low, h] (← inGoal (do mkAppM ``LE.le #[← mkAppM ``Neg.neg #[← cast M.toNat], ← mkAppM ``HMul.hMul #[a.val, b.val]])))
        inGoal (do mkAppM ``s_mul #[hM, a.is, b.is, low', high'])
      else inGoal (do mkAppM ``u_mul #[hM, a.is, b.is, high'])
    if full then limit v (max l.lo least) (min l.hi most) (if l.lo ≥ least then l.low else low) (if l.hi ≤ most then l.high else high)
    return some { val := v, is := ← transEq is (← symmEq h) }
  -- What is left after dividing by a common divisor is a number without a sign, and so is what it is multiplied by.
  if sign && op == .mul && !(← get).commons.isEmpty then
    let a ← number false x; let b ← number false y
    if (← limitsOf a.val).hi ≥ M || (← limitsOf b.val).hi ≥ M then if (← get).shares.any fun (p, _) => p == a.val || p == b.val then return ← turned sign e w (← number false e)
  if let some n ← attempt sign false then return n
  if (← cheap x) && (← cheap y) || !sign then if let some n ← attempt (!sign) false then return ← turned sign e w n
  if let some n ← attempt sign true then return n
  if (← cheap x) && (← cheap y) then if let some n ← attempt (!sign) true then return ← turned sign e w n
  -- It may wrap around.
  modify fun s => { s with loose := s.loose + 1 }
  let a ← number sign x; let b ← number sign y
  let is ← inGoal (do mkAppM (match op, sign with | .add, true => ``s_add' | .sub, true => ``s_sub' | .mul, true => ``s_mul' | .add, false => ``u_add' | .sub, false => ``u_sub' | .mul, false => ``u_mul') #[hM, a.is, b.is])
  let from_ := (← bounds a.val) ++ (← bounds b.val)
  let is ← if op == .mul then do
      let (_, h) ← product a.val b.val
      let v ← rhs is; let whole ← inGoal (do mkAppM ``HMul.hMul #[a.val, b.val])
      let fn ← inGoal (do withLocalDeclD `x int fun s => mkLambdaFVars #[s] (v.replace fun t => if t == whole then some s else none))
      transEq is (← inGoal (do mkCongrArg fn (← mkEqSymm h)))
    else pure is
  return (← value is (if sign then -M else 0) (if sign then M - 1 else 2 * M - 1) from_).1
where
  cast (n : Nat) : MetaM Expr := mkAppOptM ``Nat.cast #[int, none, natLit n]
  top (s : Bool) (M : Int) : MetaM Expr := do if s then cast M.toNat else mkAppM ``HMul.hMul #[lit 2, ← cast M.toNat]
  sum (s full : Bool) (a b : Num) (la lb : Limits) (plus : Bool) : W (Option Num) := do
    let (lo, hi) := if plus then (la.lo + lb.lo, la.hi + lb.hi) else (la.lo - lb.hi, la.hi - lb.lo)
    let (least, most) := if s then (-M, M - 1) else (0, 2 * M - 1)
    if !full && !(lo ≥ least && hi ≤ most) then return none
    let v ← inGoal (do mkAppM (if plus then ``HAdd.hAdd else ``HSub.hSub) #[a.val, b.val])
    let limits := (← bounds a.val) ++ (← bounds b.val)
    let from_ ← if full then everything else pure limits
    let mut args := #[hM, a.is, b.is]; let mut found := limits
    if s then
      let some low ← ask from_ (← inGoal (do mkAppM ``LE.le #[← mkAppM ``Neg.neg #[← cast M.toNat], v])) | return none
      args := args.push low; found := found.push low
    else if !plus then
      let some low ← ask from_ (← inGoal (do mkAppM ``LE.le #[lit 0, v])) | return none
      args := args.push low; found := found.push low
    if s || plus then
      let some high ← ask from_ (← inGoal (do mkAppM ``LT.lt #[v, ← top s M])) | return none
      args := args.push high; found := found.push high
    let is ← inGoal (do mkAppM (match plus, s with | true, true => ``s_add | false, true => ``s_sub | true, false => ``u_add | false, false => ``u_sub) args)
    let (n, h) ← value is (max lo least) (min hi most) found
    if let some h := h then modify fun st => { st with sums := st.sums.insert n.val (plus, a.val, b.val, h) }
    return some n
end

mutual
/-- The other side of an equivalence with `True` and `False` calculated away. -/
partial def simpler (h : Expr) : MetaM (Expr × Expr) := do
  let t ← instantiateMVars (← inferType h)
  let_expr Iff _ P := t | throwError "no equivalence"
  let P ← Core.betaReduce P
  let part (a : Expr) : MetaM (Option (Expr × Expr)) := do
    let (a', k) ← simpler (← mkAppM ``Iff.refl #[a])
    return if a' == a then none else some (a', k)
  let two (thm : Name) (a b : Expr) : MetaM (Option Expr) := do
    match ← part a, ← part b with
    | none, none => return none
    | some (_, h), some (_, k) => return some (← mkAppM thm #[h, k])
    | some (_, h), none => return some (← mkAppM thm #[h, ← mkAppM ``Iff.refl #[b]])
    | none, some (_, k) => return some (← mkAppM thm #[← mkAppM ``Iff.refl #[a], k])
  let inner ← match_expr P with
    | Not q => match ← part q with | some (_, k) => some <$> mkAppM ``not_prop #[k] | none => pure none
    | And a b => two ``and_congr a b
    | Or a b => two ``or_congr a b
    | Iff a b => two ``iff_congr a b
    | _ => pure none
  if let some k := inner then simplerTop (← mkAppM ``Iff.trans #[h, k]) else simplerTop h
partial def simplerTop (h : Expr) : MetaM (Expr × Expr) := do
  let t ← instantiateMVars (← inferType h)
  let_expr Iff p P := t | throwError "no equivalence"
  let P ← Core.betaReduce P
  let yes := P.isConstOf ``True; let no := P.isConstOf ``False
  if yes || no then return (P, h)
  let by_ (thm : Name) (Q : Expr) : MetaM (Expr × Expr) := do
    let k ← mkAppM thm #[h]
    if Q.isAppOfArity ``Not 1 then simplerTop (← mkExpectedTypeHint k (← mkAppM ``Iff #[p, Q])) else return (Q, k)
  let T := mkConst ``True; let F := mkConst ``False
  match_expr P with
  | Not q => if q.isConstOf ``True then return ← by_ ``not_true_is F
             if q.isConstOf ``False then return ← by_ ``not_false_is T
             if q.isAppOfArity ``Not 1 then return ← by_ ``not_not_is q.appArg!
  | And a b => if a.isConstOf ``True then return ← by_ ``true_and_is b
               if b.isConstOf ``True then return ← by_ ``and_true_is a
               if a.isConstOf ``False then return ← by_ ``false_and_is F
               if b.isConstOf ``False then return ← by_ ``and_false_is F
  | Or a b => if a.isConstOf ``True then return ← by_ ``true_or_is T
              if b.isConstOf ``True then return ← by_ ``or_true_is T
              if a.isConstOf ``False then return ← by_ ``false_or_is b
              if b.isConstOf ``False then return ← by_ ``or_false_is a
  | Iff a b => if a == b then return ← by_ ``same_iff_is T
               if a.isConstOf ``True then return ← by_ ``true_iff_is b
               if b.isConstOf ``True then return ← by_ ``iff_true_is a
               if a.isConstOf ``False then return ← by_ ``false_iff_is (mkNot b)
               if b.isConstOf ``False then return ← by_ ``iff_false_is (mkNot a)
  | _ => pure ()
  if !P.hasFVar && !P.hasMVar then
    if let some i ← synthInstance? (mkApp (mkConst ``Decidable) P) then
      let r ← withAtLeastTransparency .default (whnf (mkApp2 (mkConst ``Decidable.decide) P i))
      if r.isConstOf ``Bool.true then return (T, ← mkAppM ``Iff.trans #[h, ← mkAppM ``yes_is #[← mkDecideProof P]])
      if r.isConstOf ``Bool.false then return (F, ← mkAppM ``Iff.trans #[h, ← mkAppM ``no_is #[← mkDecideProof (mkNot P)]])
  return (P, h)
end

def atomic (c : Expr) : W (Expr × Expr) := return (c, ← inGoal (do mkAppM ``Iff.refl #[c]))
/-- A term about whole numbers with names in place of the values of fixed size in it and of what is divided. -/
def reading (c : Expr) : W (Expr × Option Expr) := do
  let mut now := c; let mut proof := none
  repeat
    let some e := now.find? fun e => !e.hasLooseBVars && (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``Nat.cast 3 && e.appArg!.isAppOfArity ``BitVec.toNat 2) | break
    let sign := e.isAppOf ``BitVec.toInt
    let n ← number sign (if sign then e.appArg! else e.appArg!.appArg!)
    let (next, step) ← put now e n.val n.is
    proof ← follow? c now next proof (some step)
    now := next
  repeat
    let some e := now.find? fun e => !e.hasLooseBVars && (e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6) && e.appFn!.appFn!.appFn!.appArg! == int && ((e.appArg!.int?).getD 0) > 0 && (e.find? fun t => t != e && (t.isAppOfArity ``HDiv.hDiv 6 || t.isAppOfArity ``HMod.hMod 6)).isNone | break
    let (a, d) := (e.appFn!.appArg!, e.appArg!)
    let (s, h) ← if a.isFVar || a.int?.isSome then pure (a, ← inGoal (do mkEqRefl a)) else nameSum a
    let some (q, hq, r, hr) ← divided false s d | break
    let is ← inGoal (do
      let f ← withLocalDeclD `x int fun x => mkLambdaFVars #[x] (mkApp2 e.appFn!.appFn! x d)
      mkEqTrans (← mkExpectedTypeHint (← mkCongrArg f (← mkEqSymm h)) (← mkEq e (f.beta #[s]))) (← mkEqSymm (if e.isAppOf ``HDiv.hDiv then hq else hr)))
    let (next, step) ← put now e (if e.isAppOf ``HDiv.hDiv then q else r) is
    proof ← follow? c now next proof (some step)
    now := next
  repeat
    let some e := now.find? fun e => !e.hasLooseBVars && e.isAppOfArity ``gcdZ 2 && (e.find? fun t => t != e && t.isAppOfArity ``gcdZ 2).isNone | break
    let (x, hx) ← nameSum e.appFn!.appArg!; let (y, hy) ← nameSum e.appArg!
    let (g, h) ← common x y
    let h ← inGoal (do mkEqTrans (← mkEqSymm (← mkCongr (← mkCongrArg (mkConst ``gcdZ) hx) hy)) (← mkEqSymm h))
    let (next, step) ← put now e g h
    proof ← follow? c now next proof (some step)
    now := next
  return (now, proof)
where
  put (now e v is : Expr) : W (Expr × Expr) := do
    let next := now.replace fun t => if t == e then some v else none
    let step ← inGoal (do
      let fn ← withLocalDeclD `x int fun x => mkLambdaFVars #[x] (now.replace fun t => if t == e then some x else none)
      mkExpectedTypeHint (← mkCongrArg fn is) (← mkEq now next))
    return (next, step)
/-- What is said of whole numbers, with names in place of the values of fixed size in it. -/
def whole (c : Expr) : W (Expr × Expr) := do
  match (← reading c).2 with
  | none => atomic c
  | some p => return ← inGoal (do simpler (← mkAppM ``iff_of_eq #[p]))
mutual
/-- A condition as one about plain numbers, with a proof that they say the same. Conditions of another kind are left as they are. -/
partial def isProp (c : Expr) : W (Expr × Expr) := do
  let c := c.consumeMData
  if let some (yes, h) := (← get).known[c]? then return (mkConst (if yes then ``True else ``False), ← inGoal (do mkAppM (if yes then ``yes_is else ``no_is) #[h]))
  let two (thm : Name) (sign : Bool) (x y : Expr) : W (Expr × Expr) := do
    let a ← number sign x; let b ← number sign y; done (← inGoal (do mkAppM thm #[a.is, b.is]))
  match_expr c with
  | Eq t a b =>
    if t.isConstOf ``Bool then
      if b.isConstOf ``Bool.true then return ← isTrue a
      let (_, h) ← isTrue a
      if b.isConstOf ``Bool.false then return ← done (← inGoal (do mkAppM ``false_is #[h]))
      let (_, k) ← isTrue b; return ← done (← inGoal (do mkAppM ``same_is #[h, k]))
    if t.isConstOf ``Int then return ← whole c
    if t.isAppOfArity ``BitVec 1 then
      if let some (v, h) := (← get).longs[a]? then
        let c' ← inGoal (do mkEq v b)
        let same ← inGoal (do mkAppM ``iff_of_eq #[← typed' (← mkCongrArg (← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (← mkEq x b)) h) (← mkEq c c')])
        let (P, k) ← isProp c'
        return (P, ← inGoal (do mkAppM ``Iff.trans #[same, k]))
      if (← constant? b) == some 0 then
        let (a', _) ← head a
        if a'.isAppOfArity ``HXor.hXor 6 && a' == a then return ← two ``xor_same false (a.getArg! 4) (a.getArg! 5)
        if a'.isAppOfArity ``HShiftLeft.hShiftLeft 6 && a' == a then if (← widthOf a) == some 64 && (← constant? (a.getArg! 5)) == some 2 then
          let (i, _) ← head (a.getArg! 4)
          if i.isAppOfArity ``HXor.hXor 6 then
            let x ← number false (i.getArg! 4); let y ← number false (i.getArg! 5)
            let low (v : Expr) : W (Expr × Expr) := do
              let l ← limitsOf v
              if 0 ≤ l.lo && l.hi < 4611686018427387904 then
                let all ← inGoal (do mkEq v (← mkAppM ``HMod.hMod #[v, lit 4611686018427387904]))
                if let some h ← askOf (← bounds v) all then return (v, h)
              let some (_, _, r, hr) ← divided false v (lit 4611686018427387904) | throwError "no rest"
              return (r, hr)
            let (c', hc) ← low x.val; let (d', hd) ← low y.val
            let h ← inGoal (do mkAppOptM ``same_low' #[i.getArg! 4, i.getArg! 5, x.val, y.val, c', d', x.is, y.is, hc, hd])
            let (P, h) ← done h
            return (P, ← typed h (← inGoal (do mkAppM ``Iff #[c, P])))
      let s := (← get); let some' (e : Expr) := s.signed.contains e; let u (e : Expr) := s.unsigned.contains e
      let sign := (some' a || some' b) || !(u a || u b || unsigned a || unsigned b)
      -- A question about a number of which the common divisor is known without a sign.
      let divides (e : Expr) : W Bool := do
        if (← get).commons.isEmpty || !e.hasFVar then return false
        let n ← number false e
        if n.val.isFVar && (← get).commons.any fun (g, x, y, _) => g == n.val || x == n.val || y == n.val then return true
        -- Two products that may wrap around, as in a least common multiple.
        let some w ← widthOf e | return false
        return (← head e).1.isAppOfArity ``HMul.hMul 6 && !(← get).shares.isEmpty && (← limitsOf n.val).hi ≥ 2 ^ (w - 1)
      let sign ← if sign then pure !((← divides a) || (← divides b)) else pure false
      return ← two (if sign then ``eq_s else ``eq_u) sign a b
    if t.isConstOf ``Nat then if let some x ← natural a then if let some y ← natural b then return ← done (← inGoal (do mkAppM ``nat_eq_is #[x.is, y.is]))
    if ← inGoal (do withReducible (isDefEq a b)) then return (mkConst ``True, ← inGoal (do mkAppM ``yes_is #[← mkEqRefl a]))
    atomic c
  | Ne t a b => do let (P, h) ← isProp (mkApp3 (mkConst ``Eq [1]) t a b); done (← typed (← inGoal (do mkAppM ``not_prop #[h])) (← inGoal (do mkAppM ``Iff #[c, mkNot P])))
  | Not p => do let (_, h) ← isProp p; done (← inGoal (do mkAppM ``not_prop #[h]))
  | And p q => do let (_, h) ← isProp p; let (_, k) ← isProp q; done (← inGoal (do mkAppM ``and_congr #[h, k]))
  | Or p q => do let (_, h) ← isProp p; let (_, k) ← isProp q; done (← inGoal (do mkAppM ``or_congr #[h, k]))
  | LT.lt t _ a b => do
    if t.isConstOf ``Nat then if let some x ← natural a then if let some y ← natural b then return ← done (← inGoal (do mkAppM ``nat_lt_is #[x.is, y.is]))
    if t.isAppOfArity ``BitVec 1 then two ``is_lt false a b else whole c
  | LE.le t _ a b => do
    if t.isConstOf ``Nat then if let some x ← natural a then if let some y ← natural b then return ← done (← inGoal (do mkAppM ``nat_le_is #[x.is, y.is]))
    if t.isAppOfArity ``BitVec 1 then two ``is_le false a b else whole c
  | _ => atomic c
where
  typed' (h t : Expr) : MetaM Expr := mkExpectedTypeHint h t
  unsigned (e : Expr) : Bool := (e.getAppFn.constName?.getD .anonymous) ∈ [``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``HShiftRight.hShiftRight]
  done (h : Expr) : W (Expr × Expr) := inGoal (do simpler h)
partial def isTrue (b : Expr) : W (Expr × Expr) := do
  let b := b.consumeMData
  let claim ← inGoal (do mkEq b (mkConst ``Bool.true))
  if let some (yes, h) := (← get).known[claim]? then return (mkConst (if yes then ``True else ``False), ← inGoal (do mkAppM (if yes then ``yes_is else ``no_is) #[h]))
  let (b', p) ← head b
  if b' != b then
    let (P, h) ← isTrue b'
    let p ← match p with | some p => pure p | none => inGoal (do mkExpectedTypeHint (← mkEqRefl b') (← mkEq b b'))
    return (P, ← inGoal (do mkAppOptM ``bool_via #[b, b', P, p, h]))
  let two (thm : Name) (sign : Bool) (x y : Expr) (big := false) (pos := false) : W (Expr × Expr) := do
    let a ← number sign x; let c ← number sign y
    let some w ← widthOf x | atomic claim
    let mut args := #[]
    if big then args := args.push (← half w).1
    if pos then args := args.push (← inGoal (do mkDecideProof (← mkAppM ``LT.lt #[natLit 0, natLit w])))
    done (← inGoal (do mkAppM thm (args ++ #[a.is, c.is])))
  match_expr b with
  | Bool.true => return (mkConst ``True, ← inGoal (do mkAppM ``yes_is #[← mkEqRefl b]))
  | Bool.false => done (← inGoal (do mkAppM ``no_is #[mkConst ``Bool.false_ne_true]))
  | Bool.and x y => do let (_, h) ← isTrue x; let (_, k) ← isTrue y; done (← inGoal (do mkAppM ``and_is #[h, k]))
  | Bool.or x y => do let (_, h) ← isTrue x; let (_, k) ← isTrue y; done (← inGoal (do mkAppM ``or_is #[h, k]))
  | Bool.xor x y => do let (_, h) ← isTrue x; let (_, k) ← isTrue y; done (← inGoal (do mkAppM ``xor_is #[h, k]))
  | Bool.not x => do let (_, h) ← isTrue x; done (← inGoal (do mkAppM ``not_is #[h]))
  | Decidable.decide p i => do let (P, h) ← isProp p; done (← inGoal (do mkAppOptM ``decide_is #[p, P, i, h]))
  | BitVec.slt _ x y => two ``is_slt true x y
  | BitVec.sle _ x y => two ``is_sle true x y
  | BitVec.ult _ x y => two ``is_ult false x y
  | BitVec.ule _ x y => two ``is_ule false x y
  | BitVec.sdivOverflow _ x y => two ``is_sdivOverflow true x y true true
  | BitVec.saddOverflow _ x y => two ``is_saddOverflow true x y true true
  | BitVec.ssubOverflow _ x y => two ``is_ssubOverflow true x y true true
  | BitVec.usubOverflow _ x y => two ``is_usubOverflow false x y
  | BitVec.smulOverflow _ x y => times true x y (← two ``is_smulOverflow true x y true true)
  | BitVec.umulOverflow _ x y => times false x y (← two ``is_umulOverflow false x y true)
  | BitVec.uaddOverflow _ x y => two ``is_uaddOverflow false x y true
  | _ => atomic claim
where
  /-- With a name for the product. -/
  times (sign : Bool) (x y : Expr) : Expr × Expr → W (Expr × Expr) := fun (P, k) => do
    let a ← number sign x; let c ← number sign y; let (_, h) ← product a.val c.val
    let whole ← inGoal (do mkAppM ``HMul.hMul #[a.val, c.val])
    let fn ← inGoal (do withLocalDeclD `x int fun s => mkLambdaFVars #[s] (P.replace fun t => if t == whole then some s else none))
    done (← inGoal (do mkAppM ``Iff.trans #[k, ← mkAppM ``iff_of_eq #[← mkCongrArg fn (← mkEqSymm h)]]))
  done (h : Expr) : W (Expr × Expr) := inGoal (do simpler h)
end
/-- What a condition says of the limits of the numbers in it. -/
def refine (P proof : Expr) : W Unit := do
  let limits := (← get).limits
  let vars := (P.foldConsts #[] fun _ a => a) |> fun (_ : Array Name) => (collectFVars {} P).fvarIds.map mkFVar |>.filter limits.contains
  let numbers ← IO.mkRef (#[0] : Array Int)
  P.forEach fun e => do if let some n := e.int? then unless (← numbers.get).contains n do numbers.modify (·.push n)
  let numbers ← numbers.get
  if vars.size > 2 || numbers.size > 4 then return
  for v in vars do
    for n in numbers do
      for (least, k) in #[(true, n + 1), (true, n), (false, n - 1), (false, n)] do
        let l ← limitsOf v
        if least && k > l.lo && k ≤ l.hi then
          if let some h ← ask ((← bounds v).push proof) (← inGoal (do mkAppM ``LE.le #[lit k, v])) then limit v k l.hi h l.high
        if !least && k < l.hi && k ≥ l.lo then
          if let some h ← ask ((← bounds v).push proof) (← inGoal (do mkAppM ``LE.le #[v, lit k])) then limit v l.lo k l.low h
/-- From now on `b` stands for `a`: `h` proves `a = b`. What was calculated is calculated again. -/
def replace (a b h : Expr) : W Unit := do
  let equal := (← get).equal
  let turn (m : Std.HashMap Expr Num) : W (Std.HashMap Expr Num) := do
    let mut r := {}
    for (e, n) in m do
      if n.atom then
        if n.val == a then r := r.insert e { n with val := b, is := ← transEq n.is h }
        -- Others may have become equal because of these two.
        else if let some (v, k) := equal[n.val]? then r := r.insert e { n with val := v, is := ← transEq n.is k }
        else r := r.insert e n
    return r
  let signed ← turn (← get).signed; let unsigned ← turn (← get).unsigned
  modify fun s => { s with signed, unsigned }
mutual
/-- `h` proves `v = k` for a plain number `k`: the name goes, and what was divided to get it lies closer. -/
partial def fix (v : Expr) (k : Int) (h : Expr) : W Unit := do
  equate v (lit k) h; replace v (lit k) h
  if let some (e, h') := (← get).sums'[v]? then
    let (parts, c, from_) ← linear e
    if let #[(q, x)] := ordered parts then if x.isFVar && x != v && !(← get).equal.contains x && (k - c) % q == 0 then
      if let some h ← askOf (from_ ++ #[h, h']) (← inGoal (do mkEq x (lit ((k - c) / q)))) then fix x ((k - c) / q) h
  let some (a, d, hq) := (← get).halves[v]? | return
  if !a.isFVar then return
  let l ← limitsOf a
  let (lo, hi) := (max l.lo (d * k), min l.hi (d * k + d - 1))
  if lo > l.lo || hi < l.hi then
    limitBy a lo hi (#[h, hq] ++ (← bounds a))
    single a
/-- A name that can only be one number. -/
partial def single (v : Expr) : W Unit := do
  if let some l := (← get).limits[v]? then if l.lo == l.hi && !(← get).equal.contains v then
    if let some h ← askOf #[l.low, l.high] (← inGoal (do mkEq v (lit l.lo))) then fix v l.lo h
end

/-- Conditions in a claim that are not about numbers. -/
def others (P : Expr) : W (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  let rec go (p : Expr) (deep : Nat) : MetaM Unit := do
    let deep + 1 := deep | return
    match_expr p with
    | Not p => go p deep
    | And p q => go p deep; go q deep
    | Or p q => go p deep; go q deep
    | Iff p q => go p deep; go q deep
    | Eq t _ _ => unless t.isConstOf ``Int do found.modify (·.push p)
    | _ => return
  go P 200; return (← found.get).filter fun p => !p.hasLooseBVars
/-- What a new fact gives beside itself. -/
partial def learn (P proof : Expr) : W Unit := do
  if P.isAppOfArity ``And 2 then
    learn (P.getArg! 0) (← inGoal (do mkAppM ``And.left #[proof])); learn P.appArg! (← inGoal (do mkAppM ``And.right #[proof])); return
  -- No example says whether that is so.
  unless (← others P).isEmpty do modify fun s => { s with alive := #[] }
  refine P proof
  if let some (t, a, b) := P.eq? then if t.isConstOf ``Int then
    if let (true, some k) := (a.isFVar, b.int?) then return ← fix a k proof
    if let (true, some k) := (b.isFVar, a.int?) then return ← fix b k (← symmEq proof)
    if a.isFVar && b.isFVar then equate a b proof; return ← replace a b proof
  for v in (collectFVars {} P).fvarIds.map mkFVar do single v
  modify fun s => { s with signed := s.signed.filter fun _ n => !n.loose, unsigned := s.unsigned.filter fun _ n => !n.loose }

/-- A claim about plain numbers from all facts: taken apart where `and`, `or` and `not` allow it, and the rest given to `omega`. -/
partial def settle (yes : Bool) (P : Expr) : W (Option Expr) := do
  let whole : W (Option Expr) := do ask (← everything) (if yes then P else mkNot P)
  match_expr P with
  | True => if yes then return some (mkConst ``True.intro) else return none
  | False => if yes then ask (← everything) P else return some (mkConst ``not_false)
  | Not p => do
    let some h ← settle (!yes) p | return none
    if yes then return some h else return some (← inGoal (do mkAppM ``not_not_intro #[h]))
  | And p q => do
    if yes then
      let some h ← settle true p | return none
      let some k ← settle true q | return none
      return some (← inGoal (do mkAppM ``And.intro #[h, k]))
    if let some h ← whole then return some h
    -- The parts say more than the whole, so they are worth a question only in a long search.
    if (← get).work < 3000 then return none
    if let some h ← settle false p then return some (← inGoal (do mkAppM ``not_and_of_not_left #[q, h]))
    if let some h ← settle false q then return some (← inGoal (do mkAppM ``not_and_of_not_right #[p, h]))
    return none
  | Or p q => do
    if !yes then
      let some h ← settle false p | return none
      let some k ← settle false q | return none
      return some (← inGoal (do mkAppM ``not_or_intro #[h, k]))
    if let some h ← whole then return some h
    if (← get).work < 3000 then return none
    if let some h ← settle true p then return some (← inGoal (do mkAppOptM ``Or.inl #[p, q, h]))
    if let some h ← settle true q then return some (← inGoal (do mkAppOptM ``Or.inr #[p, q, h]))
    return none
  | _ => whole

/-- The years whose first day the method counted itself. -/
def countedYears : W Unit := do
  for Y in ← yearsIn none do
    let (Y, _) ← nameSum Y
    if (← get).years.all (·.1 != Y) then try discard <| dateParts Y (lit 1) catch _ => pure ()
/-- The one value that a number has in all examples that agree with everything known. It is only worth a question. -/
def always? (v : Expr) : W (Option Int) := do
  let s ← get
  let some i := s.alive[0]? | return none
  let some n := inExample s i v | return none
  return if s.alive.all fun i => inExample s i v == some n then some n else none
/-- The days before a month that has turned out to be a certain one. -/
def fixedMonths : W Unit := do
  for (l, i, k, h) in (← get).months do if k.isFVar && !(← get).equal.contains k then
    let mut n := i.int?
    if n.isNone then
      let r ← linear i
      n ← if (ordered r.1).isEmpty then pure (some r.2.1) else always? i
    let some m := n | continue
    monthIs l i h m
/-- How the days before different years relate, where nothing says it yet. -/
def yearPairs : W Unit := do
  countedYears
  let years := (← get).years
  for (Y, _, p) in years, a in [0:years.size] do for (Y', _, p') in years.extract (a + 1) years.size do
    if (← get).paired.contains (Y, Y') || (← get).equal.contains Y || (← get).equal.contains Y' then continue
    modify fun st => { st with paired := st.paired.push (Y, Y') }
    -- Without an example of this way, both are worth a question.
    let ways ← if (← get).alive.isEmpty then pure #[1, -1] else
      pure (match ← always? (← inGoal (do mkAppM ``HSub.hSub #[Y', Y])) with | some 1 => #[1] | some (-1) => #[-1] | _ => #[])
    let mut done := false
    for (n : Int) in ways do unless done do
      let ((X, p), (X', p')) := if n == 1 then ((Y, p), (Y', p')) else ((Y', p'), (Y, p))
      if let some h ← ask (← bounds X) (← inGoal (do mkAppM ``LE.le #[lit 1, X])) then
        let next ← inGoal (do mkEq X' (← mkAppM ``HAdd.hAdd #[X, lit 1]))
        -- When it is so, the facts about these two years say it.
        let near ← around next
        let one ← if ← refuted next then pure none else if let some one ← askOf near next then pure (some one) else if near.size ≤ 75 then askLia near next 5000 else pure none
        if let some one := one then
          discard <| note (← inGoal (do mkAppM ``Calendar.year_next (#[h] ++ p ++ p'.extract 0 5 ++ #[one])))
          done := true
    if done then continue
    let some h ← ask (← bounds Y) (← inGoal (do mkAppM ``LE.le #[lit 1, Y])) | continue
    let some h' ← ask (← bounds Y') (← inGoal (do mkAppM ``LE.le #[lit 1, Y'])) | continue
    discard <| note (← inGoal (do mkAppM ``Calendar.year_pair (#[h] ++ p.extract 0 5 ++ #[h'] ++ p'.extract 0 5)))
/-- How the days before the months of different dates relate, where nothing says it yet. -/
def monthPairs : W Unit := do
  let months := (← get).months
  for (l, i, c, hc) in months, a in [0:months.size] do for (l', j, d, hd) in months.extract (a + 1) months.size do
    if l' != l || c == d || (← get).equal.contains c || (← get).equal.contains d then continue
    if (← get).paired.contains (c, d) then continue
    modify fun st => { st with paired := st.paired.push (c, d) }
    let some h ← ask (← bounds i) (← inGoal (do mkAppM ``LE.le #[lit 0, i])) | continue
    let some h' ← ask (← bounds i) (← inGoal (do mkAppM ``LE.le #[i, lit 12])) | continue
    let some k ← ask (← bounds j) (← inGoal (do mkAppM ``LE.le #[lit 0, j])) | continue
    let some k' ← ask (← bounds j) (← inGoal (do mkAppM ``LE.le #[j, lit 12])) | continue
    discard <| note (← inGoal (do mkAppM ``Calendar.month_pair #[toExpr l, h, h', k, k', hc, hd]))
/-- `P` without the cases in `no` (each with the proof that it is not so), and the proof that `P` gives it. Nothing when no case is left. -/
partial def without (no : Array (Expr × Expr)) (P : Expr) : MetaM (Option Expr × Expr) := do
  if let some (_, h) := no.find? (·.1 == P) then return (none, h)
  let_expr Or A B := P | return (some P, ← withLocalDeclD `x P fun x => mkLambdaFVars #[x] x)
  let (A', f) ← without no A; let (B', g) ← without no B
  withLocalDeclD `x P fun x => do
    match A', B' with
    | some A', some B' => return (some (mkOr A' B'), ← mkLambdaFVars #[x] (← mkAppM ``Or.imp #[f, g, x]))
    | some A', none => return (some A', ← mkLambdaFVars #[x] (.app f (← mkAppM ``Or.resolve_right #[x, g])))
    | none, some B' => return (some B', ← mkLambdaFVars #[x] (.app g (← mkAppM ``Or.resolve_left #[x, f])))
    | none, none => return (none, ← mkLambdaFVars #[x] (← mkAppM ``Or.elim #[x, f, g]))
/-- Leaves out of every `or` among the facts what the other facts exclude. Each case fewer halves the work of a question. Where none is left, the facts contradict each other. -/
def sharpen : W Unit := do
  let rec cases (P : Expr) (depth : Nat) : List Expr :=
    match depth, P.app2? ``Or with
    | depth + 1, some (A, B) => cases A depth ++ cases B depth
    | _, _ => [P]
  let work := (← get).work
  modify fun s => { s with work := 3000 }
  for f in (← get).facts do
    let P ← inGoal (do instantiateMVars (← inferType f))
    if !P.isAppOfArity ``Or 2 then continue
    let mut no := #[]
    for A in cases P 8 do
      let s ← get
      if s.alive.any fun i => trueIn s i A != some false then continue
      if let some h ← ask (← everything) (← inGoal (do instantiateMVars (mkNot A))) then no := no.push (A, h)
    if no.isEmpty then continue
    let (Q?, g) ← inGoal (without no P)
    let some Q := Q? | do
      -- No case is left, so there is no such way through the method.
      discard <| note (← inGoal (do mkExpectedTypeHint (.app g f) (mkConst ``False)))
      break
    let h ← inGoal (do mkExpectedTypeHint (← Core.betaReduce (.app g f)) Q)
    modify fun s => { s with facts := s.facts.filter (· != f) }
    let h ← note h
    -- Two names of one number become one, so that what was calculated from both is the same.
    unless (← get).commons.isEmpty do same Q h
  unless (← get).commons.isEmpty do
    for (p, _, (x, hx), (y, hy, q)) in (← get).shares do
      let (s, hs) ← product p y; let (t, ht) ← product q x
      if s != t then
        let h ← transEq (← inGoal (do mkAppM ``share_turn #[hx, hy, hs])) (← symmEq ht)
        equate s t h; replace s t h
  modify fun s => { s with work }
where
  same (P h : Expr) (deep : Nat := 20) : W Unit := do
    let deep + 1 := deep | return
    if P.isAppOfArity ``And 2 then
      same (P.getArg! 0) (← inGoal (do mkAppM ``And.left #[h])) deep; same P.appArg! (← inGoal (do mkAppM ``And.right #[h])) deep
    else if let some (t, a, b) := P.eq? then if t.isConstOf ``Int && a.isFVar && b.isFVar then equate a b h; replace a b h
/-- How far a number has come on some ways, each with a name. -/
def clipped (e : Expr) (ways : Array (Int × Int)) : W (Array Expr) := do
  let (v, _) ← reading e
  let r ← if v.isFVar || v.int?.isSome then pure v else (·.1) <$> nameSum v
  ways.mapM fun (a, b) => do
    if let some n := r.int? then return lit (clip a b n)
    let v ← inGoal (do mkAppM ``clip #[lit a, lit b, r])
    if let some (s, _) := (← get).names[v]? then return s
    let (s, is) ← name v
    let up ← inGoal (do mkDecideProof (← mkAppM ``LE.le #[lit a, lit b]))
    limit s 0 (b - a) (← inGoal (do mkAppM ``clip_low #[is, up])) (← inGoal (do mkAppM ``clip_high #[is, up]))
    let le (x y : Expr) : MetaM Expr := mkAppM ``LE.le #[x, y]
    let (on, over) ← inGoal (do
      let far ← mkEq s (← mkAppM ``HSub.hSub #[r, lit a])
      return (far, mkAnd (← le (lit (b + 1)) r) (← mkEq s (lit (b - a)))))
    if let some from_ ← ask (← bounds r) (← inGoal (le (lit a) r)) then
      discard <| note (← inGoal (do mkExpectedTypeHint (← mkAppM ``clip_from #[is, up, from_]) (mkOr (mkAnd (← le r (lit b)) on) over)))
    else
      discard <| note (← inGoal (do mkExpectedTypeHint (← mkAppM ``clip_is #[is, up]) (mkOr (mkAnd (← le r (lit a)) (← mkEq s (lit 0))) (mkOr (mkAnd (mkAnd (← le (lit (a + 1)) r) (← le r (lit b))) on) over))))
    return s
/-- Asks without how a year is divided to count its days: what follows from the numbers of those days is found sooner then. -/
def undivided {α : Type} (question : W (Option α)) : W (Option α) := do
  let facts := (← get).facts
  let kept ← inGoal (do facts.filterM fun h => do
    let some (is, _) := (← instantiateMVars (← inferType h)).app2? ``And | return true
    let some (_, _, sum) := is.eq? | return true
    let some (whole, _) := binary? ``HAdd.hAdd sum | return true
    let some (k, _) := binary? ``HMul.hMul whole | return true
    return !(#[4, 16, 25, 100, 400] : Array Int).contains (k.int?.getD 0))
  if (← get).years.isEmpty || kept.size == facts.size then return none
  modify fun s => { s with facts := kept }
  try question finally modify fun s => { s with facts := facts ++ s.facts.filter fun h => !kept.contains h }
where
  binary? (f : Name) (e : Expr) : Option (Expr × Expr) := if e.isAppOfArity f 6 then some (e.getArg! 4, e.appArg!) else none
/-- Asks again with what is added to the facts, one after the other, when they do not decide an end. The cases that are left out of them come only after a question without that. -/
def further (far : Bool) (question : W (Option Expr)) : W (Option Expr) := do
  let changes (act : W Unit) : W Bool := do let before := (← get).facts; act; return before != (← get).facts
  for (act, first) in #[(do fixedMonths; leapPairs false; yearPairs, true), (monthPairs, false), (leapPairs true, false)] do
    let new ← changes act
    if new || first && !far then
      -- Not for long: without the cases that are left out the search may have no end.
      let work := (← get).work
      modify fun s => { s with work := brief }
      let r ← question
      let r ← if first || r.isSome then pure r else undivided question
      modify fun s => { s with work }
      if r.isSome then return r
    if new || first then if ← changes sharpen then if let some h ← question then return some h
  return none
/-- A day that the method built from year, month and day is a date too, and every two dates have an order. The days are looked for behind the points in time that the question and the earlier ones are about. -/
def dated (P : Expr) : W Unit := do
  let mut times := varsOf P
  for h in (← get).learned do times := times ++ varsOf (← inGoal (do instantiateMVars (← inferType h)))
  let day := 864000000000
  for t in times.map mkFVar do
    try
      let (parts, c, from_) ← linear t
      let days := (ordered parts).filter fun (k, _) => k % day == 0
      if (← get).timed.contains t then continue
      modify fun s => { s with timed := s.timed.push t }
      let known (n : Expr) : W Bool := do
        if (← get).dates.any (·.1 == n) then return true
        let l ← limitsOf n
        if l.lo < 0 || l.hi ≥ 5337600 || (← yearsIn (some (← linear n).1)).isEmpty then return false
        let some zero ← ask (← bounds n) (← inGoal (do mkAppM ``LE.le #[lit 0, n])) | return false
        -- What does not come out soon is left for later.
        let work := (← get).work
        modify fun s => { s with work := 3000 }
        let r ← dateOf.made n (dateOf.counted n zero)
        modify fun s => { s with work }
        let some r := r | return false
        modify fun s => { s with dates := s.dates.push (n, r) }
        return true
      if days.isEmpty then discard <| known t; continue
      let (n, hn) ← nameSum (← sumOf (days.map fun (k, x) => (k / day, x)) (c / day))
      if n.int?.isSome then continue
      unless ← known n do continue
      -- The point in time from its day, without how the day is counted.
      let rest ← sumOf (#[(day, n)] ++ (ordered parts).filter fun (k, _) => k % day != 0) (c % day)
      let is ← inGoal (do mkEq t rest)
      let (_, _, from') ← linear n
      if let some h ← askOf (from_ ++ from' ++ #[hn]) is then discard <| note h
      else inGoal (do show_ fun _ => return m!"not in days: {is}")
    catch problem => inGoal (do show_ fun _ => return m!"no date: {problem.toMessageData}")
  let dates := (← get).dates
  let zero (n : Expr) : W (Option Expr) := do
    if n.int?.isSome then askOf #[] (← inGoal (do mkAppM ``LE.le #[lit 0, n])) else ask (← bounds n) (← inGoal (do mkAppM ``LE.le #[lit 0, n]))
  for (n, _, hY, _, hM, _, hD) in dates, i in [0:dates.size] do for (m, _, hY', _, hM', _, hD') in dates.extract (i + 1) dates.size do
    if n == m || (← get).paired.contains (n, m) then continue
    let some a ← zero n | continue
    let some b ← zero m | continue
    modify fun s => { s with paired := s.paired.push (n, m) }
    discard <| note (← inGoal (do mkAppM ``Calendar.date_order #[a, b, hY, hM, hD, hY', hM', hD']))
/-- Quotients that were rounded towards zero before the sign of the number was known: with the sign they are plain quotients. Where nothing says the sign, both ways are gone. -/
partial def signs (fuel : Nat := 40) : W Bool := do
  if fuel == 0 then return false
  let ctx ← inGoal getLCtx
  let age (v : Expr) : Nat := (ctx.find? v.fvarId!).map (·.index) |>.getD 0
  let cuts := (← get).quotients.toArray.filter fun ((cut, a, b), _) => cut && a.isFVar && b.int?.any (· > 0)
  for ((_, a, b), (q, hq, r, hr)) in cuts.qsort fun x y => age x.1.2.1 < age y.1.2.1 do
    if (← get).rounded.contains (a, b) then continue
    if (← oldest a).1 != a then continue
    let l ← limitsOf a
    if l.lo < 0 && l.hi > 0 then
      let up ← inGoal (do mkAppM ``LE.le #[lit 0, a])
      if let some h ← ask (← everything) up then learn up h
      else
        let down ← inGoal (do mkAppM ``LE.le #[a, lit 0])
        if let some h ← ask (← everything) down then learn down h else wanting up
    let l ← limitsOf a
    if l.lo < 0 && l.hi > 0 then continue
    modify fun s => { s with quotients := s.quotients.erase (true, a, b), rounded := s.rounded.push (a, b) }
    let some (q', hq', r', hr') ← divided true a b | continue
    for (x, hx, y, hy) in #[(q, hq, q', hq'), (r, hr, r', hr')] do if x != y then
      learn (← inGoal (do mkEq x y)) (← transEq hx (← symmEq hy))
    if q == q' && r == r' then continue
    discard <| signs (fuel - 1); return true
  return false
/-- The search at an end goes far. Where there are dates, a short one comes first, and then the facts about them that need no cases. -/
def long : W Bool := do
  if (← get).years.isEmpty && (← get).months.isEmpty then modify fun s => { s with work := 15000 }; return true
  modify fun s => { s with work := 3000 }; return false
partial def walk (fuel : Nat := 4000) : W Unit := do
  if fuel == 0 then throwError "too many steps"
  try step fuel
  catch problem =>
    let some c := (← get).want | throw problem
    modify fun s => { s with want := none }
    -- The question may need the answer of another one first.
    let answer ← try pure (some (← isProp c)) catch problem => do
      if (← get).want.isNone then throw problem
      pure none
    let some (P, h) := answer | do
      let some d := (← get).want | throw problem
      modify fun s => { s with want := none }
      split d fuel
    decideOn c P h fuel
where
  /-- A claim about values at the end of a way. -/
  atEnd (c : Expr) : W Expr := do
    let c ← inGoal (do Core.betaReduce (← instantiateMVars c))
    let c ← inGoal (do Meta.transform c (post := fun e => do
      if let .proj _ i x := e then if let some y ← projectCore? x i then return .visit y.headBeta
      let .const n _ := e.getAppFn | return .continue
      let some info ← getProjectionFnInfo? n | return .continue
      if info.fromClass || e.getAppNumArgs != info.numParams + 1 then return .continue
      let some y ← projectCore? e.appArg! info.i | return .continue
      return .visit y.headBeta))
    if let some h ← inGoal (do
        let some (_, a, b) := c.eq? | return none
        if ← withReducible (isDefEq a b) then some <$> mkEqRefl a else return none) then return ← typed h c
    let early := !(← get).commons.isEmpty
    if early then sharpen
    let (P, h) ← isProp c
    if P.isConstOf ``True then return ← inGoal (do mkAppM ``holds #[h, mkConst ``True.intro])
    unless early || (← get).cuts.isEmpty do sharpen
    let far ← long
    if let some proof ← settle true P then return ← inGoal (do mkAppM ``holds #[h, proof])
    modify fun s => { s with work := 15000 }
    if !far && !(← get).dates.isEmpty then
      dated P
      if let some proof ← byDates (settle true P) then return ← inGoal (do mkAppM ``holds #[h, proof])
    if let some c := (← others P)[0]? then if !(← get).known.contains c && P != c then wanting c
    if let some proof ← partwise c then return proof
    if !(← false? P) then if ← signs then if let some proof ← settle true P then return ← inGoal (do mkAppM ``holds #[h, proof])
    if let some proof ← further far (settle true P) then return ← inGoal (do mkAppM ``holds #[h, proof])
    unless ← false? P do if let some h ← direct c then return h
    stuck m!"left: {P}{← against P}\nlearned {← (← get).learned.mapM fun h => inGoal (do inferType h)}\nfrom {← (← get).facts.mapM fun h => inGoal (do inferType h)}"
  /-- Equal values that are built in the same way, one part after the other. -/
  partwise (c : Expr) : W (Option Expr) := do
    if c.isAppOfArity ``And 2 then
      let some h ← partwise c.appFn!.appArg! | return none
      let some k ← partwise c.appArg! | return none
      return some (← inGoal (do mkAppM ``And.intro #[h, k]))
    let some (t, a, b) := c.eq? | return none
    unless t.isAppOfArity ``BitVec 1 && (← built a) && (← built b) do return none
    same a b 12
  built (a : Expr) : W Bool := return (((← get).longs[a]?.map (·.1)).getD a).isApp
  same (a b : Expr) (depth : Nat) : W (Option Expr) := do
    if a == b then return some (← inGoal (do mkEqRefl a))
    if depth == 0 then return none
    if let some (long, h) := (← get).longs[a]? then
      let some k ← same long b (depth - 1) | return none
      return some (← inGoal (do mkEqTrans h k))
    if let some (long, h) := (← get).longs[b]? then
      let some k ← same a long (depth - 1) | return none
      return some (← inGoal (do mkEqTrans k (← mkEqSymm h)))
    if let some h ← sameParts a b (depth - 1) then return some h
    let c ← inGoal (do mkEq a b)
    if let some h ← equal c then return some h
    if depth == 12 || (← no c) then return none
    direct c
  sameParts (a b : Expr) (depth : Nat) : W (Option Expr) := do
    let .const f _ := a.getAppFn | return none
    let n := a.getAppNumArgs
    unless b.isAppOfArity f n do return none
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    let shift := if f == ``HShiftRight.hShiftRight && n == 6 then some ``shr_same else if f == ``HShiftLeft.hShiftLeft && n == 6 then some ``shl_same
      else if f == ``BitVec.sshiftRight' && n == 4 then some ``sar_same else none
    if let some thm := shift then
      let (x, y, k, l) := (xs[n - 2]!, ys[n - 2]!, xs[n - 1]!, ys[n - 1]!)
      let value (e : Expr) : W Bool := inGoal (do return (← whnfR (← inferType e)).isAppOfArity ``BitVec 1)
      unless (← value x) && (← value k) && (← value l) && (← inGoal (do isDefEq (← inferType x) (← inferType y))) do return none
      let some h ← same x y depth | return none
      let some p ← equal (← inGoal (do mkEq (← toNat k) (← toNat l))) | return none
      return some (← typed (← inGoal (do mkAppM thm #[h, p])) (← inGoal (do mkEq a b)))
    let mut proof ← inGoal (do mkEqRefl a.getAppFn)
    for x in xs, y in ys do
      if x == y then proof ← inGoal (do mkCongrFun proof x)
      else
        unless ← inGoal (do return (← whnfR (← inferType x)).isAppOfArity ``BitVec 1 && (← isDefEq (← inferType x) (← inferType y))) do return none
        let some h ← same x y depth | return none
        proof ← inGoal (do mkCongr proof h)
    return some proof
  toNat (e : Expr) : MetaM Expr := mkAppM ``BitVec.toNat #[e]
  /-- An equation that the numbers decide. -/
  equal (c : Expr) : W (Option Expr) := do
    let some (P, h) ← read c | return none
    if P.isConstOf ``True then return some (← inGoal (do mkAppM ``holds #[h, mkConst ``True.intro]))
    if ← false? P then return none
    modify fun s => { s with work := 3000 }
    let some proof ← settle true P | return none
    return some (← inGoal (do mkAppM ``holds #[h, proof]))
  no (c : Expr) : W Bool := do
    let some (P, _) ← read c | return true
    false? P
  read (c : Expr) : W (Option (Expr × Expr)) := do
    let before := (← get).want
    try return some (← isProp c) catch problem =>
      if (← get).want.isNone then throw problem
      modify fun s => { s with want := before }
      return none
  /-- The claim from the conditions on the way alone, by the other ways that there are. -/
  direct (c : Expr) : W (Option Expr) := do
    -- In a loop the conditions say little without what stays true in it.
    unless (← get).cuts.isEmpty do return none
    inGoal (do show_ fun _ => return m!"DIRECT {c}")
    let goal := (← get).goal
    -- What the short names stand for belongs to it.
    let mut whole := (← get).path
    let mut seen : Array Expr := #[]
    let mut todo := varsOf c ++ (← whole.foldlM (fun a h => return a ++ varsOf (← inGoal (do instantiateMVars (← inferType h)))) #[])
    repeat
      let some v := todo.back? | break
      todo := todo.pop
      if let some (long, h) := (← get).longs[mkFVar v]? then if !seen.contains h then
        seen := seen.push h; todo := todo ++ varsOf long
    let path := whole ++ seen
    let named := !seen.isEmpty
    let act : MetaM (Option Expr) := goal.withContext do
      let types ← path.mapM fun h => do instantiateMVars (← inferType h)
      let whole := types.foldr (fun t c => mkForall `h .default t c) c
      let vars := (← collectForwardDeps ((varsOf whole).map mkFVar) false).filter fun v => (varsOf whole).contains v.fvarId!
      let closed ← mkForallFVars vars whole
      if closed.hasFVar || closed.hasMVar then return none
      for way in #[← `(tactic| by_its_bits), ← `(tactic| (simp_all; done)), ← `(tactic| grind)] do
        let saved ← saveState
        let r ← tryCatchRuntimeEx (withLCtx {} {} do
            let m ← mkFreshExprSyntheticOpaqueMVar closed
            let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats do
              let (_, g) ← m.mvarId!.introN (vars.size + types.size)
              Term.TermElabM.run' (Tactic.run g do
                if named then Tactic.evalTactic (← `(tactic| subst_vars))
                Tactic.evalTactic way)
            unless left.isEmpty do throwError "left"
            let proof ← instantiateMVars m
            if proof.hasMVar || proof.hasSorry then throwError "not whole"
            return some (mkAppN (mkConst (← mkAuxLemma [] closed proof)) (vars ++ path)))
          fun _ => do saved.restore; return none
        if r.isSome then return r
      return none
    act
  /-- The facts on this way contradict each other. -/
  never (m : Unit → W MessageData) : W Expr := do
    unless (← get).cuts.isEmpty do sharpen
    let far ← long
    let mut answer ← ask (← everything) (mkConst ``False)
    modify fun s => { s with work := 15000 }
    if answer.isNone && !far && !(← get).dates.isEmpty then
      dated (mkConst ``False)
      answer ← byDates (do ask (← everything) (mkConst ``False))
    if answer.isNone && !(← false? (mkConst ``False)) then if ← signs then answer ← ask (← everything) (mkConst ``False)
    if answer.isNone then answer ← further far (do ask (← everything) (mkConst ``False))
    if answer.isNone && !(← get).path.isEmpty && !(← false? (mkConst ``False)) then answer ← direct (mkConst ``False)
    let some no := answer | stuck m!"{← m ()}{← against (mkConst ``False)}\nlearned {← (← get).learned.mapM fun h => inGoal (do inferType h)}\nfrom {← (← get).facts.mapM fun h => inGoal (do inferType h)}"
    let goal := (← get).goal
    inGoal (do mkFalseElim (← goal.getType) no)
  isEnd (x : Expr) : Bool := x.isAppOfArity ``Outcome.value 2 || x.isAppOfArity ``Outcome.throws 2 || x.isAppOfArity ``Outcome.unfinished 1
  /-- The call at which a term stands still. -/
  asked (x : Expr) : Option Expr :=
    if x.isAppOfArity ``Outcome.bind 4 then asked (x.getArg! 2)
    else if x.getAppFn.isConst && !x.isAppOf ``ite && !x.isAppOf ``dite && !x.isAppOf ``cond && !x.isAppOf ``Dotnet.loop then some x else none
  headIs (x : Expr) : W (Expr × Expr) := do
    let (x', p) ← head x
    return (x', ← match p with | some p => pure p | none => inGoal (do mkExpectedTypeHint (← mkEqRefl x') (← mkEq x x')))
  step (fuel : Nat) : W Unit := do
    let t ← inGoal (do instantiateMVars (← (← get).goal.getType))
    let finish (proof : Expr) : W Unit := do (← get).goal.assign proof
    let next (x' : Expr) (p : Expr) (C : Expr → MetaM Expr) : W Unit := do
      if atLoop x' then return ← inLoop x' p C fuel
      let some q := asked x' | stuck m!"no way on from {x'}"
      if (← get).answers.contains q then stuck m!"no way on from {x'}"
      answered q fuel
    if let some (α, x, y) := t.eq? then if α.isAppOfArity ``Outcome 1 then
      let (x', p) ← headIs x
      if x'.isAppOfArity ``Outcome.value 2 then
        let (y', k) ← headIs y
        if y'.isAppOfArity ``Outcome.value 2 then
          let h ← atEnd (← inGoal (do mkEq x'.appArg! y'.appArg!)); return ← finish (← inGoal (do mkAppM ``ends_as #[p, k, h]))
        if !isEnd y' then return ← next y' k fun o => mkEq x o
      else if x'.isAppOfArity ``Outcome.throws 2 then
        let (y', k) ← headIs y
        if y'.isAppOfArity ``Outcome.throws 2 then if ← inGoal (do isDefEq x'.appArg! y'.appArg!) then
          return ← finish (← inGoal (do mkAppM ``throws_as #[p, k, ← mkEqRefl x'.appArg!]))
      else if !isEnd x' then return ← next x' p fun o => mkEq o y
      return ← finish (← never fun _ => return m!"it may throw {x'}")
    let sure := t.isAppOfArity ``Outcome.returns 3
    unless sure || t.isAppOfArity ``Outcome.ifReturns 3 do
      return ← finish (← atEnd t)
    let (x', p) ← headIs (t.getArg! 1)
    if x'.isAppOfArity ``Outcome.value 2 then
      let h ← atEnd (mkApp (t.getArg! 2) x'.appArg!)
      let h ← typed h (← inGoal (do Core.betaReduce (← instantiateMVars (mkApp (t.getArg! 2) x'.appArg!))))
      return ← finish (← inGoal (do mkAppOptM (if sure then ``ends_in else ``ends_if) #[none, none, none, t.getArg! 2, p, h]))
    if !isEnd x' then return ← next x' p fun o => return mkAppN t.getAppFn (t.getAppArgs.set! 1 o)
    if sure then return ← finish (← never fun _ => return m!"it may throw {x'}")
    finish (← inGoal (do mkAppOptM (if x'.isAppOf ``Outcome.throws then ``throws_if else ``unfinished_if) (if x'.isAppOf ``Outcome.throws then #[none, none, none, t.getArg! 2, p] else #[none, none, t.getArg! 2, p])))
  /-- A loop. When it is one that an induction is about, the claim is known if everything holds again and the number has become smaller; otherwise it goes on. A new one gets an induction of its own. -/
  inLoop (x' p : Expr) (C : Expr → MetaM Expr) (fuel : Nat) : W Unit := do
    let some (l, around) ← inGoal (do aroundLoop x') | throwError "no loop"
    let a := l.getAppArgs
    let (round, now) := (a[2]!, a[3]!)
    let goal := (← get).goal
    let (G, new) ← inGoal (do
      let G ← withLocalDeclD `o around.bindingDomain! fun o => do mkLambdaFVars #[o] (← C (around.beta #[o]))
      return (G, ← mkFreshExprSyntheticOpaqueMVar (G.beta #[l])))
    -- `claim before = claim now` by the way so far.
    goal.assign (← inGoal (do
      let β ← inferType x'
      let C' ← withLocalDeclD `o β fun o => do mkLambdaFVars #[o] (← C o)
      mkExpectedTypeHint (← mkAppOptM ``goes_on #[β, C', none, none, p, new]) (← goal.getType)))
    modify fun s => { s with goal := new.mvarId! }
    let turn (id? : Option Nat) : W Unit := do
      modify fun s => { s with rolled := s.rolled.push l, heads := {}, cuts := match id? with | some k => s.cuts.modify k fun c => { c with turns := c.turns + 1 } | none => s.cuts }
      walk (fuel - 1)
    let G ← inGoal (do Core.betaReduce (← instantiateMVars G))
    -- The same loop may come once more later on; then something else comes after it.
    if let some id := (← get).cuts.findIdx? fun cut => cut.round == round && cut.claim == G then
      let cut := (← get).cuts[id]!
      if cut.here == now then return ← turn none
      let says (f : Expr) : W Expr := inGoal (do outright (f.beta #[now]))
      let holds (c : Expr) : W (Option Expr) := do
        let (P, h) ← isProp c
        modify fun s => { s with work := 3000 }
        let mut answer ← settle true P
        -- Where no example speaks against it, it is worth a longer look.
        if answer.isNone && !(← refuted P) then
          modify fun s => { s with work := 15000 }
          answer ← settle true P
        modify fun s => { s with work := 3000 }
        let some k := answer | do
          let s ← get
          let no := s.alive.filter fun i => trueIn s i P == some false
          inGoal (do show_ fun _ => return m!"  not kept: {P}\n  examples against it {no.extract 0 3} of {s.alive.size}: {no[0]?.map fun i => (varsOf P).map fun v => (mkFVar v, inExample s i (mkFVar v))}\n  facts {← s.facts.mapM fun h => inferType h}")
          return none
        return some (← typed (← inGoal (do mkAppM ``holds #[h, k])) c)
      let m ← says cut.measure
      let old ← inGoal (do outright (cut.measure.beta #[cut.here]))
      let less ← holds (← inGoal (do mkAppM ``LT.lt #[m, old]))
      inGoal (do show_ fun _ => return m!"LOOP {id} comes back, smaller {less.isSome}")
      let some less := less | do
        if cut.turns ≥ 3 && cut.others then
          modify fun s => { s with weak := some (id, #["what gets smaller"]) }
          stuck m!"it does not get smaller"
        if cut.turns ≥ 9 then stuck m!"a loop that does not come to an end"
        -- What is known of a common divisor is noted for the numbers of this round too.
        for (text, f) in cut.holds do if text.startsWith "the common divisor" then discard <| isProp (← says f)
        return ← turn id
      let low ← shown (← holds (← inGoal (do mkAppM ``LE.le #[lit 0, m])))
      let mut proof := mkConst ``True.intro; let mut bad := #[]
      for (text, f) in cut.holds.reverse do
        match ← holds (← says f) with
        | some h => if bad.isEmpty then proof ← inGoal (do mkAppM ``And.intro #[h, proof])
        | none => bad := bad.push text
      unless bad.isEmpty do
        inGoal (do show_ fun _ => return m!"LOOP {id} does not keep {bad}")
        modify fun s => { s with weak := some (id, bad) }
        stuck m!"not so after a round: {bad}"
      (← get).goal.assign (← inGoal (do mkExpectedTypeHint (mkAppN cut.later #[now, proof, low, less]) (← (← get).goal.getType)))
      return
    let some plan ← plan round now | do
      inGoal (do show_ fun _ => return m!"LOOP without a plan: {l}")
      modify fun s => { s with followed := s.followed.insert l, heads := {} }; walk (fuel - 1)
    if plan.counted then modify fun s => { s with followed := s.followed.insert l, heads := {} }; return ← walk (fuel - 1)
    if (← get).cuts.size ≥ 12 then stuck m!"too many loops in each other"
    begin G round now plan fuel
  begin (G round start : Expr) (plan : Plan) (fuel : Nat) : W Unit := do
    let σ ← inGoal (do inferType start)
    let over (f : Array Expr → MetaM Expr) : W Expr := inGoal (do withLocalDeclD `s σ fun s => do mkLambdaFVars #[s] (← f ((← leaves s σ).map (·.1))))
    let mut measures := (← (#[plan.measure] ++ plan.others).mapM fun m => over m).toList
    -- The first one has a longer time when no other one is left.
    if measures.length > 1 then measures := measures ++ measures.take 1
    -- What is not so at the beginning is no candidate, but perhaps what stands behind it.
    let rec atFirst (g : Guess) (deep : Nat) : W (Array (Guess × Expr × Expr)) := do
      let named ← match g.names with | none => pure #[] | some (e, ways) => clipped e ways
      let f ← over fun s => g.says (s ++ named)
      let c ← inGoal (do outright (f.beta #[start]))
      let (P, h) ← isProp c
      modify fun s => { s with work := 3000 }
      if let some k ← settle true P then return #[(g, f, ← typed (← inGoal (do mkAppM ``holds #[h, k])) c)]
      let deep + 1 := deep | return #[]
      g.instead.foldlM (fun a g => do return a ++ (← atFirst g deep)) #[]
    let mut some_ : Array (Guess × Expr × Expr) := #[]
    for g in plan.guesses do for n in ← atFirst g 4 do unless some_.any (·.1.text == n.1.text) do some_ := some_.push n
    inGoal (do show_ fun _ => return m!"LOOP begins: {some_.map (·.1.text)}\nNOT AT FIRST {plan.guesses.filterMap fun g => if some_.any (·.1.text == g.text) then none else some g.text}")
    let mut before ← get; let mut saved ← (saveState : MetaM _)
    let id := before.cuts.size
    for _ in [0:12 + measures.length] do
      let now := some_; let measure := measures.head!
      try
        let goal := (← get).goal
        let (I, start') ← inGoal (do
          let I ← withLocalDeclD `s σ fun s => do mkLambdaFVars #[s] (← now.foldrM (fun (_, f, _) r => mkAppM ``And #[f.beta #[s], r]) (mkConst ``True))
          return (I, ← now.foldrM (fun (_, _, h) r => mkAppM ``And.intro #[h, r]) (mkConst ``True.intro)))
        let start' ← typed start' (← inGoal (do return I.beta #[start]))
        let rule ← inGoal (do mkAppOptM ``by_rounds #[σ, none, round, G, I, measure, start, start'])
        let each ← inGoal (do mkFreshExprSyntheticOpaqueMVar (← inferType rule).bindingDomain!)
        goal.assign (← inGoal (do mkExpectedTypeHint (.app rule each) (← goal.getType)))
        let (new, g) ← each.mvarId!.introNP 3
        -- The variables one by one.
        let (here, know, later, g) ← apart g new[0]! new[1]! new[2]!
        modify fun s => { s with goal := g, heads := {}, cuts := s.cuts.push { round, claim := G, holds := now.map fun (g, f, _) => (g.text, f), measure, others := measures.length > 1, here, later } }
        let parts ← inGoal (do (← leaves here σ).mapM fun (e, _) => outright e)
        -- From here on an example is one of the old ones together with one state of the loop.
        let again {α : Type} (none_ : α) (a : Array α) : Array α := (Array.range many).map fun k => (plan.samples[k]?.bind fun (i, _) => a[i]?).getD none_
        modify fun s => { s with
          inputs := s.inputs.map fun _ (w, a) => (w, again 0 a)
          given := s.given.map fun _ a => again 0 a
          values := s.values.map fun _ a => again 0 a
          alive := (Array.range plan.samples.size).filter fun k => s.alive.contains plan.samples[k]!.1
          near := Array.range plan.samples.size }
        for x in parts, j in [0:parts.size] do if x.isFVar then
          let some w ← inGoal (do let t ← whnfR (← inferType x); if t.isAppOfArity ``BitVec 1 then getNatValue? t.appArg! else return none) | continue
          let a := (Array.range many).map fun k => (plan.samples[k]?.bind fun (_, s) => s[j]?.join).getD 0
          modify fun s => { s with inputs := s.inputs.insert x (w, a) }
        let mut h := know
        for (_, f, _) in now do
          let c ← inGoal (do outright (f.beta #[here]))
          let one ← typed (← inGoal (do mkAppM ``And.left #[h])) c
          h ← inGoal (do mkAppM ``And.right #[h])
          noted c one
        walk (fuel - 1)
        return
      catch problem =>
        let some (k, bad) := (← get).weak | throw problem
        if k != id then throw problem
        saved.restore; set before
        if bad == #["what gets smaller"] then measures := measures.tail!; continue
        let gone := some_.filter fun g => bad.contains g.1.text
        some_ := some_.filter fun g => !bad.contains g.1.text
        for (g, _) in gone do for g in g.instead do for n in ← atFirst g 4 do unless some_.any (·.1.text == n.1.text) || bad.contains n.1.text do some_ := some_.push n
        before ← get; saved ← (saveState : MetaM _)
    stuck m!"nothing stays true in the loop"
  /-- The variables of a loop taken apart, and what is known of them. -/
  apart (g : MVarId) (s know later : FVarId) : W (Expr × Expr × Expr × MVarId) := do
    let mut g := g; let mut whole := mkFVar s; let mut know := mkFVar know; let mut later := mkFVar later
    for _ in [0:40] do
      let some v ← g.withContext (do (varsOf whole).findM? fun v => do return (← whnfR (← inferType (mkFVar v))).isAppOfArity ``Prod 2) | break
      let some one := (← g.cases v)[0]? | throwError "no parts"
      g := one.mvarId; whole := one.subst.apply whole; know := one.subst.apply know; later := one.subst.apply later
    return (whole, know, later, g)
  /-- One more thing that is known, as a condition of the method would be. -/
  noted (c h : Expr) : W Unit := do
    let (P, k) ← isProp c
    if P.isConstOf ``True || P.isConstOf ``False then return
    let fact ← note (← inGoal (do mkAppM ``Iff.mp #[k, h]))
    learn P fact
  /-- A call that nothing says anything about: whatever it gives. -/
  answered (q : Expr) (fuel : Nat) : W Unit := do
    inGoal (do show_ fun _ => return m!"answer of {q}")
    let goal := (← get).goal; let g ← goal.getType
    let kinds ← inGoal (do
      let α := (← whnfR (← inferType q)).appArg!
      let v ← withLocalDeclD `a α fun a => do mkForallFVars #[a] (← mkArrow (← mkEq q (mkApp2 (mkConst ``Outcome.value) α a)) g)
      let t ← withLocalDeclD `e (mkConst ``Exn) fun e => do mkForallFVars #[e] (← mkArrow (← mkEq q (mkApp2 (mkConst ``Outcome.throws) α e)) g)
      let u ← mkArrow (← mkEq q (mkApp (mkConst ``Outcome.unfinished) α)) g
      #[v, t, u].mapM fun t => mkFreshExprSyntheticOpaqueMVar t)
    goal.assign (← inGoal (do mkAppM ``each_answer #[q, kinds[0]!, kinds[1]!, kinds[2]!]))
    let before ← get
    for (m, n) in kinds.zip #[2, 2, 1] do
      let asked := (← get).asked
      let (new, g) ← m.mvarId!.introNP n
      let h := mkFVar new[n - 1]!
      set { before with goal := g, asked }
      let some (_, _, y) := (← inGoal (do instantiateMVars (← inferType h))).eq? | throwError "no answer"
      modify fun s => { s with answers := s.answers.insert q (y, h), heads := {} }
      walk (fuel - 1)
  split (c : Expr) (fuel : Nat) : W Unit := do
    let answer ← try pure (some (← isProp c)) catch problem => do if (← get).want.isNone then throw problem else pure none
    match answer with
    | some (P, h) => decideOn c P h fuel
    | none => do
      let some d := (← get).want | throwError "no question"
      modify fun s => { s with want := none }
      split d (fuel - 1)
  /-- Where no example goes, maybe nothing goes: then the rest of the way needs no look. -/
  closed : W Bool := do
    let s ← get
    if s.dates.isEmpty || !s.alive.isEmpty then return false
    dated (mkConst ``False)
    let answer ← byDates (do ask (← everything) (mkConst ``False))
    let learned := (← get).learned
    let some no := answer | inGoal (do show_ fun _ => return m!"open way {← learned.mapM fun h => inferType h}"); return false
    inGoal (do show_ fun _ => return m!"closed way")
    let goal := (← get).goal
    goal.assign (← inGoal (do mkFalseElim (← goal.getType) no))
    return true
  decideOn (c P h : Expr) (fuel : Nat) : W Unit := do
    inGoal (do show_ fun _ => return m!"question {4000 - fuel}: {P}")
    let know (yes : Bool) (proof : Expr) : W Unit := modify fun s => { s with known := s.known.insert c (yes, proof) }
    let numeric := !(← others P).contains P && !P.isConstOf ``True && !P.isConstOf ``False
    if P.isConstOf ``True then know true (← inGoal (do mkAppM ``Iff.mpr #[h, mkConst ``True.intro])); return ← walk (fuel - 1)
    if P.isConstOf ``False then know false (← inGoal (do mkAppM ``Iff.mp #[h])); return ← walk (fuel - 1)
    if numeric then
      let first ← likely P
      for side in [first, !first] do
        if let some p ← settle side P then
          know side (← inGoal (do if side then mkAppM ``Iff.mpr #[h, p] else mkAppM ``of_no #[h, p])); refine (if side then P else mkNot P) p; return ← walk (fuel - 1)
    let goal := (← get).goal; let g ← goal.getType
    let yes ← inGoal (do mkFreshExprSyntheticOpaqueMVar (← mkArrow c g)); let no ← inGoal (do mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNot c) g))
    goal.assign (← inGoal (do mkAppOptM ``split_on #[c, g, yes, no]))
    let before ← get
    for (m, side) in #[(yes, true), (no, false)] do
      let asked := (← get).asked
      let (x, g) ← m.mvarId!.intro1P
      set { before with goal := g, asked := asked, path := before.path.push (mkFVar x) }
      know side (mkFVar x)
      unless numeric do modify fun s => { s with alive := #[] }
      if numeric then
        let fact ← inGoal (do if side then mkAppM ``Iff.mp #[h, mkFVar x] else do mkAppM ``mt #[← mkAppM ``Iff.mpr #[h], mkFVar x])
        let fact ← note fact
        modify fun s => { s with learned := s.learned.push fact }
        learn (← inGoal (do instantiateMVars (← inferType fact))) fact
        if !before.alive.isEmpty then
          refresh
          if ← closed then continue
      walk (fuel - 1)
/-- A condition of the claim itself, from the beginning. -/
def assume (h : Expr) : W Unit := do
  let t ← inGoal (do instantiateMVars (← inferType h))
  unless ← inGoal (do isProp_ t) do return
  modify fun s => { s with path := s.path.push h, known := s.known.insert t (true, h) }
  if t.isAppOfArity ``Not 1 then modify fun s => { s with known := s.known.insert t.appArg! (false, h) }
  if let some (α, x, y) := t.eq? then if α.isAppOfArity ``Outcome 1 then
    modify fun s => { s with answers := s.answers.insert x (y, h) }; return
  let (P, k) ← isProp' t
  if P.isConstOf ``True then return
  if !(← others P).isEmpty then modify fun s => { s with alive := #[] }; return
  let fact ← note (← inGoal (do mkAppM ``Iff.mp #[k, h]))
  modify fun s => { s with learned := s.learned.push fact }
  learn P fact
where
  isProp_ (t : Expr) : MetaM Bool := Meta.isProp t
  isProp' (t : Expr) : W (Expr × Expr) := do
    let known := (← get).known
    modify fun s => { s with known := {} }
    let r ← Dotnet.Walk.isProp t
    modify fun s => { s with known }; return r

/-- Whether a claim is about a method with a loop, also in what it calls. -/
def hasLoop (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let mut seen : NameSet := {}; let mut todo := e.getUsedConstants
  repeat
    let some c := todo.back? | break
    todo := todo.pop
    if c == ``Dotnet.loop then return true
    if seen.contains c || !(`Compiled).isPrefixOf c then continue
    seen := seen.insert c
    if let some (.defnInfo d) := env.find? c then todo := todo ++ d.value.getUsedConstants
  return false
end Dotnet.Walk

open Dotnet.Walk in
/-- Walks through the method in the order in which it runs: every value gets a name and what is known of it, every question is answered where the facts decide it, and both ways are gone where they do not. Loops are followed round by round; where that does not come to an end, an induction with what stays true in them is tried. The limits count steps, never the time. -/
elab "by_its_walk" : tactic => do
  let (_, g) ← (← getMainGoal).intros
  g.withContext do
    let given := (← getLCtx).decls.toArray.filterMap fun d => d.bind fun d => if d.isImplementationDetail || d.isLet then none else some d.toExpr
    let type ← instantiateMVars (← g.getType)
    let limit := Dotnet.walk.limit.get (← getOptions)
    -- A claim about few inputs is run for each of them.
    let saved ← saveState
    match ← tryCatchRuntimeEx (Sum.inl <$> Dotnet.Runs.allInputs type given 8192 (limit / 6)) fun problem => return .inr problem with
    | .inl proof =>
      g.assign (← mkAuxTheorem type proof)
      show_ fun _ => return m!"every input was run"
      replaceMainGoal []
      return
    | .inr problem => saved.restore; show_ fun _ => return m!"not every input: {problem.toMessageData}"
    let work : W Unit := do
      for x in given do assume x
      walk
    -- `part`: how much of the limit it gets, in hundredths.
    let one (byRounds : Bool) (most part : Nat) : TacticM Expr := do
      let own ← mkFreshExprSyntheticOpaqueMVar type
      let (_, s) ← withTheReader Core.Context ({ · with maxHeartbeats := limit * 10 * part }) (withCurrHeartbeats (work.run { goal := own.mvarId!, byRounds, most }))
      show_ fun _ => return m!"walked, {s.asked} questions"
      let proof ← instantiateMVars own
      if proof.hasExprMVar then throwError "the proof is not whole"
      return proof
    let looped ← hasLoop (← given.foldlM (fun e h => do return mkApp e (← instantiateMVars (← inferType h))) type)
    -- A loop with many rounds takes long to follow, so an induction is tried before that goes on.
    let ways : List (Bool × Nat × Nat) := if Dotnet.walk.rounds.get (← getOptions) then [(true, 300, 300)] else if looped then [(false, 300, 25), (true, 300, 300), (false, 1500, 100)] else [(false, 300, 100)]
    let rec first (ways : List (Bool × Nat × Nat)) (before : Option (Bool × Exception)) : TacticM Expr := do
      let (byRounds, most, part) :: rest := ways | match before with | some (_, problem) => throw problem | none => throwError "no way"
      -- Longer only where it was over too soon.
      if !byRounds && !(before.all (·.1)) then return ← first rest before
      let saved ← saveState
      let r ← tryCatchRuntimeEx (Sum.inl <$> one byRounds most part) fun problem => return .inr problem
      match r with
      | .inl proof => return proof
      | .inr problem =>
        let text ← problem.toMessageData.toString
        let many := ["too many rounds", "number of heartbeats"].any fun reason => (text.splitOn reason).length > 1
        saved.restore
        first rest (some (if byRounds then ((before.map (·.1)).getD false, problem) else (many, problem)))
    let proof ← first ways none
    -- As a theorem of its own the long proof is read once and not once more by everything that comes after a tactic.
    g.assign (← mkAuxTheorem type proof)
    show_ fun _ => return m!"checked"
    replaceMainGoal []
