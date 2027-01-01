-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Cutoffs
import ConLeche.Model.IndTier
/-!
# The program

What the machine runs: a declaration is read from a tree, compared with it, and checked by con-leche's own `checkDecl`.
-/
decode ConLeche.Name ConLeche.Level ConLeche.Literal ConLeche.Expr ConLeche.ReducibilityHint ConLeche.ConstantVal ConLeche.RecRuleFire ConLeche.RecRule ConLeche.IndFlags ConLeche.IndCaps ConLeche.ConstantInfo ConLeche.QuotKind ConLeche.NatOpPinSet ConLeche.Declaration
namespace Machine
open ConLeche
/-- Trees are compared as a whole. -/
noncomputable instance : DecidableEq Val := fun _ _ => Classical.propDecidable _
abbrev limit : Nat := maxNatSizeDefault
/-- The pinned values that some checks compare with. -/
noncomputable def readPins (tree : Val) : CheckM (List NatOpPinSet) :=
  match (dec tree : Option (List NatOpPinSet)) with
  | none => .error (.invalid "these are no pins")
  | some pins => if enc pins = tree then .ok pins else .error (.invalid "these are no pins")
theorem readPins_ok {pins : List NatOpPinSet} {tree : Val} (h : readPins tree = .ok pins) : enc pins = tree := by
  unfold readPins at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h
/-- One declaration after others. -/
noncomputable def check (pins : List NatOpPinSet) (env : Env) (tree : Val) : CheckM Env :=
  match (dec tree : Option Declaration) with
  | none => .error (.invalid "this is no declaration")
  | some d => if enc d = tree then checkDecl (.verified limit) (pureOps (.verified limit)) false pins env d else .error (.invalid "this is no declaration")

theorem check_ok {pins : List NatOpPinSet} {env env' : Env} {tree : Val} (h : check pins env tree = .ok env') :
    ∃ d, enc d = tree ∧ checkDecl (.verified limit) (pureOps (.verified limit)) false pins env d = .ok env' := by
  unfold check at h
  split at h
  · cases h
  · split at h
    · exact ⟨_, ‹_›, h⟩
    · cases h

/-! ### Whether a declaration is stored -/

/-- The environment has a constant with this name, these universe parameters and this type. -/
def storesConstant (env : Env) (val : ConstantVal) : Bool :=
  match env.find? val.name with
  | some c => decide (c.toConstantVal = val)
  | none => false
/-- It has all of these. -/
def storesConstants (env : Env) : List ConstantInfo → Bool
  | [] => true
  | c :: cs => storesConstant env c.toConstantVal && storesConstants env cs
/-- It has a definition with this name, these universe parameters, this type and this value. -/
def storesDefinition (env : Env) (val : ConstantVal) (value : ConLeche.Expr) : Bool :=
  match env.find? val.name with
  | some (.defnInfo val' value' _) => decide (val' = val) && decide (value' = value)
  | _ => false
/-- What a declaration says is stored. `sorryAx` never is, and that is the one exception. -/
def stores (env : Env) : Declaration → Bool
  | .axiomDecl val => decide (val.name = sorryAxName) || storesConstant env val
  | .defnDecl val value _ => storesDefinition env val value
  | .thmDecl val _ => storesConstant env val
  | .opaqueDecl val _ => storesConstant env val
  | .indDecl block _ => storesConstants env block
  | .quotDecl _ val => storesConstant env val
/-- The same for a declaration that is read from a tree. -/
noncomputable def checkStored (env : Env) (tree : Val) : CheckM Unit :=
  match (dec tree : Option Declaration) with
  | none => .error (.invalid "this is no declaration")
  | some d => if enc d = tree then (if stores env d then .ok () else .error (.invalid "this is not stored")) else .error (.invalid "this is no declaration")

theorem checkStored_ok {env : Env} {tree : Val} (h : checkStored env tree = .ok ()) : ∃ d, enc d = tree ∧ stores env d = true := by
  unfold checkStored at h
  split at h
  · cases h
  · split at h
    · split at h
      · exact ⟨_, ‹_›, ‹_›⟩
      · cases h
    · cases h

/-! ### A declaration whose questions are answered already -/

/-- con-leche's check of a theorem, a definition or an opaque constant, unless it does something special at the name. Other declarations are an error. -/
def checkPlain (ops : CheckerOps CheckM) (env : Env) (d : Declaration) : CheckM Env :=
  if declStoresString d || !basisNamesOk d then .error (.notImplemented "this is not plain")
  else match d with
  | .defnDecl val value hint =>
    if natOpName val.name then .error (.notImplemented "this is not plain")
    else do
      checkConstantVal ops env val true
      checkDefnVal ops env val value hint
  | .thmDecl val value => do
    checkConstantVal ops env val
    checkThmVal ops env val value
  | .opaqueDecl val value =>
    if reduceOpNames.contains val.name then .error (.notImplemented "this is not plain")
    else do
      checkConstantVal ops env val (allowReduce := true)
      checkOpaqueVal ops env val value
  | _ => .error (.notImplemented "this is not plain")
/-- Where it says yes, it is con-leche's whole check. -/
theorem checkPlain_ok {ops : CheckerOps CheckM} {cfg : CoreConfig} {allow : Bool} {pins : List NatOpPinSet} {env env' : Env} {d : Declaration} (h : checkPlain ops env d = .ok env') :
    checkDecl cfg ops allow pins env d = .ok env' := by
  unfold checkPlain at h
  split at h
  · cases h
  rename_i names
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at names
  unfold checkDecl strGateBefore strGateAfter
  rw [names.1, names.2]
  suffices k : checkDeclKind ops allow pins env d = .ok env' by simp only [k]; rfl
  cases d with
  | defnDecl val value hint =>
    dsimp only at h
    split at h
    · cases h
    rename_i n
    simp only [natOpName, Bool.or_eq_true, not_or, Bool.not_eq_true] at n
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := n
    simp only [checkDeclKind, checkOfListGate, n1, n2, n3, n4]
    revert h
    simp only [bind, Except.bind, pure, Except.pure]
    cases checkConstantVal ops env val true with
    | error => nofun
    | ok u => cases checkDefnVal ops env val value hint with
      | error => nofun
      | ok r => exact id
  | thmDecl val value => exact h
  | opaqueDecl val value =>
    dsimp only at h
    split at h
    · cases h
    rename_i n
    simp only [Bool.not_eq_true] at n
    simp only [checkDeclKind, n]
    revert h
    simp only [bind, Except.bind, pure, Except.pure]
    cases checkConstantVal ops env val (allowReduce := true) with
    | error => nofun
    | ok u => cases checkOpaqueVal ops env val value with
      | error => nofun
      | ok r => exact id
  | _ => cases h

/-- The answers for one declaration: `type` has the type `typeOfType`, and that is the sort `level`; `value` has the type `typeOfValue`, and that is the same as `type`. Any other question is an error. -/
def given (type typeOfType : ConLeche.Expr) (level : Level) (value typeOfValue : ConLeche.Expr) : CheckerOps CheckM where
  inferType _ _ e := if e = type then .ok typeOfType else if e = value then .ok typeOfValue else .error (.internal "this is not answered")
  isDefEq _ _ a b := if a = typeOfValue then (if b = type then .ok true else .error (.internal "this is not answered")) else .error (.internal "this is not answered")
  ensureSort _ _ e := if e = typeOfType then .ok level else .error (.internal "this is not answered")
  whnf _ _ _ := .error (.internal "this is not answered")
/-- What con-leche asks of a term before it looks at its type: no variable is loose or free, the level parameters are among these, and the constants are declared. -/
structure Suits (env : Env) (ps : List Name) (e : ConLeche.Expr) : Prop where
  closed : e.looseBVarsBounded 0 = true
  noFree : e.hasFvar = false
  levels : e.allLevelParamsDefined ps = true
  constants : e.constsResolve env = true

/-- The questions about the name and the level parameters. -/
def isNew (env : Env) (val : ConstantVal) (allowOp allowReduce : Bool) : Bool :=
  !(env.find? val.name).isSome && (!natOpName val.name || allowOp) && (!reduceOpNames.contains val.name || allowReduce) && !sorryAxNameAt val.name && litShapeOk (.axiomInfo val) && Name.nodup val.levelParams
/-- What is left of `checkPlain` when the type and the value fit and the questions about types are answered. The type of the type is the sort `level`. -/
def checkRest (env : Env) (level : Level) (d : Declaration) : CheckM Env :=
  if declStoresString d || !basisNamesOk d then .error (.notImplemented "this is not plain")
  else match d with
  | .defnDecl val value hint =>
    if !natOpName val.name && isNew env val true false then .ok ⟨.defnInfo val value hint :: env.consts, env.tables⟩ else .error (.notImplemented "this is not plain")
  | .thmDecl val _ =>
    if isNew env val false false && Level.isEquiv level .zero then .ok ⟨.thmInfo val :: env.consts, env.tables⟩ else .error (.notImplemented "this is not plain")
  | .opaqueDecl val _ =>
    if !reduceOpNames.contains val.name && isNew env val false true then .ok ⟨.axiomInfo val :: env.consts, env.tables⟩ else .error (.notImplemented "this is not plain")
  | _ => .error (.notImplemented "this is not plain")

/-- The level parameters, the type and the value of a declaration that has a value. -/
def partsOf : Declaration → Option (List Name × ConLeche.Expr × ConLeche.Expr)
  | .defnDecl val value _ | .thmDecl val value | .opaqueDecl val value => some (val.levelParams, val.type, value)
  | _ => none

theorem checkConstantVal_ok {type typeOfType : ConLeche.Expr} {level : Level} {value typeOfValue : ConLeche.Expr} {env : Env} {val : ConstantVal} {allowOp allowReduce : Bool}
    (h : isNew env val allowOp allowReduce = true) (is : val.type = type) (fits : Suits env val.levelParams type) :
    checkConstantVal (given type typeOfType level value typeOfValue) env val allowOp allowReduce = .ok () := by
  subst is
  simp only [isNew, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h2 : (natOpName val.name && !allowOp) = false := by rcases h2 with h | h <;> simp [h]
  have h3 : (reduceOpNames.contains val.name && !allowReduce) = false := by rcases h3 with h | h <;> simp only [h, Bool.false_and, Bool.not_true, Bool.and_false]
  simp only [List.contains_eq_mem] at h3
  simp [checkConstantVal, -Bool.and_eq_false_imp, h1, h2, h3, h4, h5, h6, fits.closed, fits.noFree, fits.levels, fits.constants, given, bind, Except.bind, pure, Except.pure]

/-- **Where the type and the value fit, the rest is con-leche's whole check with these answers.** -/
theorem checkRest_ok {type typeOfType : ConLeche.Expr} {level : Level} {value typeOfValue : ConLeche.Expr} {env env' : Env} {d : Declaration} {ps : List Name}
    (h : checkRest env level d = .ok env') (parts : partsOf d = some (ps, type, value)) (other : value ≠ type) (fits : Suits env ps type) (fits' : Suits env ps value) :
    checkPlain (given type typeOfType level value typeOfValue) env d = .ok env' := by
  unfold checkRest at h
  unfold checkPlain
  split at h
  · cases h
  rename_i plain
  rw [ite_eq_right plain]
  cases d with
  | defnDecl val value' hint =>
    dsimp only at h ⊢
    split at h
    · rename_i k
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
      cases parts
      simp only [k.1, checkConstantVal_ok k.2 rfl fits]
      simp [checkDefnVal, fits'.closed, fits'.noFree, fits'.levels, fits'.constants, given, other, bind, Except.bind, pure, Except.pure]
    · cases h
  | thmDecl val value' =>
    dsimp only at h ⊢
    split at h
    · rename_i k
      cases h
      simp only [Bool.and_eq_true] at k
      cases parts
      simp only [checkConstantVal_ok k.1 rfl fits]
      simp [k.2, checkThmVal, fits'.closed, fits'.noFree, fits'.levels, fits'.constants, given, other, bind, Except.bind, pure, Except.pure]
    · cases h
  | opaqueDecl val value' =>
    dsimp only at h ⊢
    split at h
    · rename_i k
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
      cases parts
      simp only [k.1, checkConstantVal_ok k.2 rfl fits]
      simp [checkOpaqueVal, fits'.closed, fits'.noFree, fits'.levels, fits'.constants, given, other, bind, Except.bind, pure, Except.pure]
    · cases h
  | _ => cases h

/-- The declaration in this tree, if its type and its value are these. Only the name, the level parameters and the hint are read. -/
noncomputable def declarationWith (tree : Val) (type value : ConLeche.Expr) : Option Declaration := do
  let name : Name ← dec ((tree.part 0).part 0)
  let ps : List Name ← dec ((tree.part 0).part 1)
  -- The tag of a value counts from 1 on. A number has the tag 0.
  if tree.tag = 2 then
    let hint : ReducibilityHint ← dec (tree.part 2)
    some (.defnDecl ⟨name, ps, type⟩ value hint)
  else if tree.tag = 3 then some (.thmDecl ⟨name, ps, type⟩ value)
  else some (.opaqueDecl ⟨name, ps, type⟩ value)
theorem declarationWith_parts {tree : Val} {type value : ConLeche.Expr} {d : Declaration} (h : declarationWith tree type value = some d) : ∃ ps, partsOf d = some (ps, type, value) := by
  simp only [declarationWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨name, -, ps, -, h⟩ := h
  split at h
  · obtain ⟨hint, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨_, rfl⟩
  · split at h <;> cases h <;> exact ⟨_, rfl⟩

/-- What is left of the check of a declaration, when this is its type, this is its value, both fit, and the questions about types are answered. -/
noncomputable def checkAnswered (env : Env) (tree : Val) (type : ConLeche.Expr) (level : Level) (value : ConLeche.Expr) : CheckM Env :=
  match declarationWith tree type value with
  | none => .error (.invalid "this is no declaration")
  | some d =>
    if enc d = tree then
      if value = type then .error (.notImplemented "this is not plain") else checkRest env level d
    else .error (.invalid "this is no declaration")

theorem checkAnswered_ok {env env' : Env} {tree : Val} {type : ConLeche.Expr} {level : Level} {value : ConLeche.Expr}
    (h : checkAnswered env tree type level value = .ok env') :
    ∃ d ps, enc d = tree ∧ partsOf d = some (ps, type, value) ∧ ∀ typeOfType typeOfValue, Suits env ps type → Suits env ps value → checkPlain (given type typeOfType level value typeOfValue) env d = .ok env' := by
  unfold checkAnswered at h
  split at h
  · cases h
  · rename_i d is
    split at h
    · rename_i same
      split at h
      · cases h
      · rename_i other
        obtain ⟨ps, parts⟩ := declarationWith_parts is
        exact ⟨d, ps, same, parts, fun _ _ => checkRest_ok h parts other⟩
    · cases h

/-! ### The bytes of a text -/

/-- The first field of the first field of a text, opened twice: the text has its bytes as its only data, and these have a list of numbers. -/
def bytesOfText (env : Env) : ConLeche.Expr → Option ConLeche.Expr
  | .proj outer i (.proj inner j (.lit (.strVal s))) =>
    match litProj? env inner j (.lit (.strVal s)) with
    | some bytes => litProj? env outer i bytes
    | none => none
  | _ => none
/-- Whether that is this list. -/
def checkOpens (env : Env) (field list : ConLeche.Expr) : CheckM Unit :=
  match bytesOfText env field with
  | none => .error (.invalid "this is no text")
  | some bytes => if bytes = list then .ok () else .error (.invalid "these are other bytes")

theorem checkOpens_ok {env : Env} {field list : ConLeche.Expr} (h : checkOpens env field list = .ok ()) : bytesOfText env field = some list := by
  unfold checkOpens at h
  split at h
  · cases h
  · split at h
    · rename_i same; rwa [← same]
    · cases h

/-! ### What is special about a name -/

/-- The names that a checker of terms has to know, by number: 1 to 14 the operations on numbers, 15 to 17 the type of numbers and its constructors, if all three are stored, 18 and 19 true and false, 20 the type of texts, if all that a text means is stored. Any other name is 0. -/
def nameNumber (env : Env) (n : Name) : Nat :=
  if n = natAddName then 1 else if n = natSubName then 2 else if n = natMulName then 3 else if n = natPowName then 4 else if n = natBeqName then 5 else if n = natBleName then 6
  else if n = natDivName then 7 else if n = natModName then 8 else if n = natGcdName then 9 else if n = natLandName then 10 else if n = natLorName then 11 else if n = natXorName then 12
  else if n = natShiftLeftName then 13 else if n = natShiftRightName then 14
  else if n = natName then (if natLitStored env then 15 else 0) else if n = natZeroName then (if natLitStored env then 16 else 0) else if n = natSuccName then (if natLitStored env then 17 else 0)
  else if n = boolTrueName then 18 else if n = boolFalseName then 19
  else if n = stringName then (if strGateOk env then 20 else 0) else 0
/-- The same for a name that is read from a tree. -/
noncomputable def readName (env : Env) (tree : Val) : CheckM Nat :=
  match (dec tree : Option Name) with
  | none => .error (.invalid "this is no name")
  | some n => if enc n = tree then .ok (nameNumber env n) else .error (.invalid "this is no name")

theorem readName_ok {env : Env} {tree : Val} {k : Nat} (h : readName env tree = .ok k) : ∃ n, enc n = tree ∧ k = nameNumber env n := by
  unfold readName at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨_, ‹_›, rfl⟩
    · cases h
end Machine
