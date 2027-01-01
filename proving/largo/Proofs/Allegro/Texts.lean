-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Shapes
import Allegro.Starting
import Allegro.Projections
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! A text is a term whose name has only this text in it. Its bytes are those that con-leche gives it. -/

namespace Allegro
open Machine (At enc ask after)
variable {E : Env} {j : M} {nm : W → Name}

theorem tag_text {n : Name} {vs : List Machine.Val} (h : enc n = .con 1 vs) : ∃ p s, n = .str p s := by
  cases n with
  | str p s => exact ⟨p, s, rfl⟩
  | _ => injection h with q _; simp at q

theorem tag_nameless {n : Name} {vs : List Machine.Val} (h : enc n = .con 0 vs) : n = .anonymous := by
  cases n with
  | anonymous => rfl
  | _ => injection h with q _; simp at q

theorem addText_joined (h : Joined E j) (name : W) : (j.AddText name).ifReturns fun r => Joined E r.2 := by
  unfold Compiled.Diesis.Rules.Rules.AddText
  extract_lets v1 v2
  refine ask (fun k => ?_) fun _ => h
  simp only [Bool.and_eq_true] at k
  have rn := h.roomNames; have sn := h.sizeNames
  have := range32 name; have := range32 j._nameCount
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at k
  have nz : name ≠ 0#32 := by intro z; subst z; simp at k
  obtain ⟨n, at_⟩ := h.named name nz (by omega)
  refine ask (fun _ => ?_) fun _ => trivial
  refine after (Machine.tag_is h.largo at_) fun t ⟨vs, et⟩ => ?_
  refine ask (fun e1 => ?_) fun _ => h
  subst e1
  obtain ⟨p, s, e⟩ := tag_text et
  subst e
  refine after (branchAt h at_ 0 (by decide) (by inside)) fun r hr => ?_
  refine after (Machine.tag_is h.largo (a := p) hr) fun t ⟨vs, et⟩ => ?_
  refine ask (fun e2 => ?_) fun _ => h
  subst e2
  cases tag_nameless et
  refine h.rule fun nm a => ?_
  have named : nm name = .str .anonymous s := Machine.enc_inj.mp ((a name nz (by omega)).same at_)
  exact addTerm (h.good nm a) _ _ _ _ _ _ _ (.lit (.strVal s)) (by decide) (by decide) (.inl rfl) (by decide) (fun T t _ k f _ _ => .text k (by rw [f]; exact named)) (fun _ _ => rfl)
    (by decide) (fun d => by simp [WS]) (fun _ _ _ => rfl) (fun q => absurd q (by decide))

/-! ### The bytes -/

/-- What con-leche opens is a reduction: first the text inside, then its bytes. -/
theorem bytesOfText_red {a b : Expr} (h : Machine.bytesOfText E a = some b) (d : Nat) : Red E d a b := by
  unfold Machine.bytesOfText at h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  rename_i first
  simp only [litProj?] at first
  split at first
  case isFalse => cases first
  rename_i t
  cases first
  simp only [litProj?] at h
  split at h
  case isFalse => cases h
  rename_i u
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at t u
  obtain ⟨⟨⟨rfl, rfl⟩, t1⟩, t2⟩ := t
  obtain ⟨⟨⟨rfl, rfl⟩, u1⟩, u2⟩ := u
  exact .trans (.projArg (.strProj t1 t2)) (.byteProj u1 u2)

theorem textOpens_joined (h : Joined E j) (before s reduces field list : W) : (j.TextOpens before s reduces field list).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.TextOpens
  rw [pairAt_is h, pairAt_is h]
  simp only [g0.term, kind_is, Outcome.value_bind]
  refine ask (fun k1 => ?_) fun _ => h
  refine ask (fun k2 => ?_) fun _ => h
  have all : (j.Reduced reduces (node j s).Third).ifReturns fun r => ∀ nm, Agrees j nm → ∀ a, Ex (table j) nm (node j s).Third a → r ≠ 0#32 → ∃ b, Ex (table j) nm r b ∧ ∀ d, WS d a → Red E d a b := by
    have each := fun nm (a : Agrees j nm) => reduced_is (h.good nm a) reduces (node j s).Third
    cases q : j.Reduced reduces (node j s).Third with
    | value r => rw [q] at each; exact each
    | throws => trivial
    | unfinished => trivial
  refine after all fun r reduced => ?_
  refine ask (fun k3 => ?_) fun _ => h
  refine ask (fun k4 => ?_) fun _ => h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k2
  obtain ⟨k2, first, second⟩ := k2
  -- both terms of the pairs, and their values
  have terms : ∀ nm, Agrees j nm → ∃ e v b, Ex (table j) nm s (.proj (nm (node j s).First) (node j s).Second.toNat e) ∧ (∀ d, WS d e → Red E d e v) ∧ Ex (table j) nm (pair j list).Term b ∧
      At (V j) (pair j field).Value (enc (Expr.proj (nm (node j s).First) (node j s).Second.toNat v)) ∧ At (V j) (pair j list).Value (enc b) := fun nm a => by
    have g := h.good nm a
    obtain ⟨e, xe, xs⟩ := g.isProj k1
    obtain ⟨v, xv, xo⟩ := g.isProj k2
    rw [first, second] at xo
    obtain ⟨v', xv', red⟩ := reduced nm a e xe (k3 ▸ g.notZero xv)
    obtain rfl := (k3 ▸ xv).one xv'
    obtain ⟨b, xb, _⟩ := g.isTerm (t := (pair j list).Term) (by rw [k4]; decide)
    exact ⟨e, v, b, xs, red, xb, h.value a (g.notZero xo) rfl (x := .term _) xo, h.value a (g.notZero xb) rfl (x := .term _) xb⟩
  obtain ⟨_, v0, b0, _, _, _, one0, other0⟩ := terms nm0 a0
  refine after (Machine.opens_is h.largo h.environment one0 other0) fun ⟨yes, k⟩ ⟨⟨good, more⟩, opened⟩ => ?_
  have h' := h.step good more
  refine ask (fun y => ?_) fun _ => h'
  refine h'.rule fun nm a => ?_
  obtain ⟨e, v, b, xs, red, xb, one, other⟩ := terms nm (h.agreesBack more.values a)
  have opened := opened y
  rw [Machine.enc_inj.mp (one0.same one), Machine.enc_inj.mp (other0.same other)] at opened
  exact step h'.wf (h'.good nm a) _ _ _ ⟨_, _, xs, xb, fun d w => .trans (.projArg (red d w)) (bytesOfText_red opened d)⟩
end Allegro
