-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Read
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! What the private methods say about facts, and the two that write one. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

theorem Ex.kinds {t : W} {e : Expr} (h : Ex T nm t e) : 1 ≤ (kind (T.node t)).toNat ∧ (kind (T.node t)).toNat ≤ 11 := by
  cases h <;> simp_all
theorem Lv.kinds {t : W} {l : Level} (h : Lv T nm t l) : 16 ≤ (kind (T.node t)).toNat ∧ (kind (T.node t)).toNat ≤ 20 := by
  cases h <;> simp_all
theorem Lvs.kinds {t : W} {l : List Level} (h : Lvs T nm t l) : kind (T.node t) = 21#32 ∨ kind (T.node t) = 22#32 := by
  cases h <;> simp_all
theorem Vals.kinds {t : W} {l : List Expr} (h : Vals T nm t l) : kind (T.node t) = 12#32 ∨ kind (T.node t) = 13#32 := by
  cases h <;> simp_all

theorem Is.one {t : W} {x y : Thing} (h : Is T nm t x) (g : Is T nm t y) : x = y := by
  have lvs : ∀ {ls}, Lvs T nm t ls → 21 ≤ (kind (T.node t)).toNat := fun h => by rcases h.kinds with h | h <;> rw [h] <;> decide
  cases x <;> cases y <;> simp only [Is] at h g
  · rw [h.one g]
  · have := h.kinds; have := g.kinds; omega
  · have := h.kinds; have := lvs g; omega
  · have := h.kinds; have := g.kinds; omega
  · rw [h.one g]
  · have := h.kinds; have := lvs g; omega
  · have := lvs h; have := g.kinds; omega
  · have := lvs h; have := g.kinds; omega
  · rw [h.one g]

theorem Good.ok (g : Good nm D env m) {t : W} {e : Expr} (h : Ex (table m) nm t e) : TermOk (node m t) e := by
  obtain ⟨e', x, o⟩ := g.isTerm h.kinds; rwa [h.one x]
theorem Good.notZero (g : Good nm D env m) {t : W} {e : Expr} (h : Ex (table m) nm t e) : t ≠ 0#32 := by
  rintro rfl; have := h.kinds; simp only [table_node, g.first] at this; simp at this
theorem Good.notZeroLevel (g : Good nm D env m) {t : W} {e : Level} (h : Lv (table m) nm t e) : t ≠ 0#32 := by
  rintro rfl; have := h.kinds; simp only [table_node, g.first] at this; simp at this

/-! ### What a fact of each kind says -/

section
variable (g : Good nm D env m) {f : W}
include g
theorem Good.ofReduces (k : says (Allegro.fact m f) = 1#32) : ∃ a b, Ex (table m) nm (Allegro.fact m f).Left a ∧ Ex (table m) nm (Allegro.fact m f).Right b ∧ ∀ d, WS d a → Red env d a b := by
  cases g.facts f (by rw [k]; decide) with
  | reduces _ a b p => exact ⟨_, _, a, b, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

theorem Good.ofEqual (k : says (Allegro.fact m f) = 2#32) : ∃ a b, Ex (table m) nm (Allegro.fact m f).Left a ∧ Ex (table m) nm (Allegro.fact m f).Right b ∧ ∀ d, WS d a → WS d b → DefEq env d a b := by
  cases g.facts f (by rw [k]; decide) with
  | equal _ a b p => exact ⟨_, _, a, b, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

theorem Good.ofTyped (all : Bool) (k : says (Allegro.fact m f) = if all then 3#32 else 4#32) : ∃ e t, Ex (table m) nm (Allegro.fact m f).Left e ∧ Ex (table m) nm (Allegro.fact m f).Right t ∧ ∀ d, WS d e → Infer env (grade all) d e t := by
  cases g.facts f (by rw [k]; cases all <;> decide) with
  | typed all' q a b p =>
    have : all' = all := by have := k.symm.trans q; revert this; cases all <;> cases all' <;> simp
    subst this; exact ⟨_, _, a, b, p⟩
  | _ => exfalso; cases all <;> simp_all <;> split at k <;> simp_all

theorem Good.ofIsType (all : Bool) (k : says (Allegro.fact m f) = if all then 5#32 else 6#32) : ∃ e u, Ex (table m) nm (Allegro.fact m f).Left e ∧ Lv (table m) nm (Allegro.fact m f).Right u ∧ ∀ d, WS d e → ∃ s, Infer env (grade all) d e s ∧ Red env d s (.sort u) := by
  cases g.facts f (by rw [k]; cases all <;> decide) with
  | isType all' q a b p =>
    have : all' = all := by have := k.symm.trans q; revert this; cases all <;> cases all' <;> simp
    subst this; exact ⟨_, _, a, b, p⟩
  | _ => exfalso; cases all <;> simp_all <;> split at k <;> simp_all

theorem Good.ofSpine (all : Bool) (k : says (Allegro.fact m f) = if all then 7#32 else 8#32) : ∃ e b vs, Ex (table m) nm (Allegro.fact m f).Left e ∧ Ex (table m) nm (Allegro.fact m f).Right b ∧ Last (table m) nm (number (Allegro.fact m f)).toNat (Allegro.fact m f).Left vs ∧
      ∀ d, WS d e → ∃ t, Infer env (grade all) d e t ∧ Red env d t (b.instantiateList vs) ∧ (number (Allegro.fact m f) ≠ 0#32 → t = b.instantiateList vs) := by
  cases g.facts f (by rw [k]; cases all <;> decide) with
  | spine all' q a b v p =>
    have : all' = all := by have := k.symm.trans q; revert this; cases all <;> cases all' <;> simp
    subst this; exact ⟨_, _, _, a, b, v, p⟩
  | _ => exfalso; cases all <;> simp_all <;> split at k <;> simp_all

theorem Good.ofWithValues (k : says (Allegro.fact m f) = 9#32) : ∃ e vs, Ex (table m) nm (Allegro.fact m f).Left e ∧ Last (table m) nm (number (Allegro.fact m f)).toNat (Allegro.fact m f).Subject vs ∧ Ex (table m) nm (Allegro.fact m f).Right (e.instantiateList vs) := by
  cases g.facts f (by rw [k]; decide) with
  | withValues _ a b v p => exact ⟨_, _, a, v, p ▸ b⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

theorem Good.ofWithLevels (k : says (Allegro.fact m f) = 10#32) : ∃ x us, Is (table m) nm (Allegro.fact m f).Left x ∧ kind (node m (Allegro.fact m f).Subject) = 4#32 ∧ Lvs (table m) nm (node m (Allegro.fact m f).Subject).Second us ∧
      us.length = (D.parameters (node m (Allegro.fact m f).Subject).First).length ∧ Is (table m) nm (Allegro.fact m f).Right (x.withLevels (D.parameters (node m (Allegro.fact m f).Subject).First) us) := by
  cases g.facts f (by rw [k]; decide) with
  | withLevels _ c l n p r => exact ⟨_, _, p, c, l, n, r⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

theorem Good.ofOpenTyped (all : Bool) (k : says (Allegro.fact m f) = if all then 11#32 else 12#32) : ∃ e t vs, Ex (table m) nm (Allegro.fact m f).Left e ∧ Ex (table m) nm (Allegro.fact m f).Right t ∧ Vals (table m) nm (Allegro.fact m f).Subject vs ∧
      ∀ d, WS d e → (∀ v ∈ vs, WS d v) → Infer env (grade all) d (e.instantiateList vs) (t.instantiateList vs) := by
  cases g.facts f (by rw [k]; cases all <;> decide) with
  | openTyped all' q a b v p =>
    have : all' = all := by have := k.symm.trans q; revert this; cases all <;> cases all' <;> simp
    subst this; exact ⟨_, _, _, a, b, v, p⟩
  | _ => exfalso; cases all <;> simp_all <;> split at k <;> simp_all

theorem Good.ofOpenType (all : Bool) (k : says (Allegro.fact m f) = if all then 13#32 else 14#32) : ∃ e u vs, Ex (table m) nm (Allegro.fact m f).Left e ∧ Lv (table m) nm (Allegro.fact m f).Right u ∧ Vals (table m) nm (Allegro.fact m f).Subject vs ∧
      ∀ d, WS d e → (∀ v ∈ vs, WS d v) → ∃ s, Infer env (grade all) d (e.instantiateList vs) s ∧ Red env d s (.sort u) := by
  cases g.facts f (by rw [k]; cases all <;> decide) with
  | openType all' q a b v p =>
    have : all' = all := by have := k.symm.trans q; revert this; cases all <;> cases all' <;> simp
    subst this; exact ⟨_, _, _, a, b, v, p⟩
  | _ => exfalso; cases all <;> simp_all <;> split at k <;> simp_all

theorem Good.ofOpenEqual (k : says (Allegro.fact m f) = 15#32) : ∃ a b vs, Ex (table m) nm (Allegro.fact m f).Left a ∧ Ex (table m) nm (Allegro.fact m f).Right b ∧ Vals (table m) nm (Allegro.fact m f).Subject vs ∧
      ∀ d, WS d a → WS d b → (∀ v ∈ vs, WS d v) → DefEq env d (a.instantiateList vs) (b.instantiateList vs) := by
  cases g.facts f (by rw [k]; decide) with
  | openEqual _ a b v p => exact ⟨_, _, _, a, b, v, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

theorem Good.ofOpenLambdas (k : says (Allegro.fact m f) = 16#32) : ∃ a b vs, Ex (table m) nm (Allegro.fact m f).Left a ∧ Ex (table m) nm (Allegro.fact m f).Right b ∧ Vals (table m) nm (Allegro.fact m f).Subject vs ∧
      ∀ d, WS d a → WS d b → (∀ v ∈ vs, WS d v) → DefEqLams env d (a.instantiateList vs) (b.instantiateList vs) ∨
        DefEq env d (a.instantiateList vs) (b.instantiateList vs) ∧ ∃ t t', Infer env .full d (a.instantiateList vs) t ∧ Infer env .full d (b.instantiateList vs) t' ∧ DefEq env d t t' := by
  cases g.facts f (by rw [k]; decide) with
  | openLambdas _ a b v p => exact ⟨_, _, _, a, b, v, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

theorem Good.ofAtMost (k : says (Allegro.fact m f) = 17#32) : ∃ l r hs, Lv (table m) nm (Allegro.fact m f).Left l ∧ Lv (table m) nm (Allegro.fact m f).Right r ∧ Assumes (table m) nm (Allegro.fact m f).Subject hs ∧
      ∀ φ, Meets φ hs → (l.eval φ : Int) ≤ r.eval φ + (number (Allegro.fact m f)).toInt := by
  cases g.facts f (by rw [k]; decide) with
  | atMost _ a b v p => exact ⟨_, _, _, a, b, v, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

theorem Good.ofSameLevels (k : says (Allegro.fact m f) = 18#32) : ∃ us vs, Lvs (table m) nm (Allegro.fact m f).Left us ∧ Lvs (table m) nm (Allegro.fact m f).Right vs ∧ Level.isEquivList us vs = true := by
  cases g.facts f (by rw [k]; decide) with
  | sameLevels _ a b p => exact ⟨_, _, a, b, p⟩
  | _ => exfalso; simp_all <;> split at k <;> simp_all

end

/-- A term, or something else with levels in it, that has no parameters. -/
theorem Good.isPlain (g : Good nm D env m) {t : W} {x : Thing} (h : Is (table m) nm t x) (z : marked (node m t) = 0#32) : Plain x := by
  cases x with
  | term e => exact (g.ok h).plain z
  | level l => obtain ⟨l', y, p⟩ := g.isLevel (Lv.kinds h); rw [Lv.one h y]; exact p z
  | levels l => obtain ⟨l', y, p, _⟩ := g.isLevels (Lvs.kinds h); rw [Lvs.one h y]; exact p z

theorem says_of (i l r s : W) : says ⟨i, l, r, s⟩ = i &&& 31#32 := rfl
theorem number_of (i l r s : W) : number ⟨i, l, r, s⟩ = i.sshiftRight' 5#32 := rfl

/-! ### A term with values or with levels -/

theorem withValues_is (g : Good nm D env m) (f t s n : W) : (m.WithValues f t s n).ifReturns fun r =>
    r = 0#32 ∨ loose (node m t) = 0#32 ∧ r = t ∨ ∃ e vs, Ex (table m) nm t e ∧ Last (table m) nm n.toNat s vs ∧ Ex (table m) nm r (e.instantiateList vs) := by
  unfold Compiled.Diesis.Rules.Rules.WithValues
  run g
  split
  · rename_i z; exact .inr (.inl ⟨z, rfl⟩)
  try simp only [Outcome.value_ifReturns]
  split
  · rename_i k
    simp only [Outcome.value_ifReturns]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨c, l, s'⟩ := h
      obtain ⟨_, _, a, v, b⟩ := g.ofWithValues k
      subst c l s'; exact .inr (.inr ⟨_, _, a, v, b⟩)
    · exact .inl rfl
  · exact .inl rfl

/-- From the term to what it becomes. -/
theorem Good.closes (g : Good nm D env m) {t s r : W} {n : Nat} {e : Expr} {vs : List Expr}
    (h : r = 0#32 ∨ loose (node m t) = 0#32 ∧ r = t ∨ ∃ e vs, Ex (table m) nm t e ∧ Last (table m) nm n s vs ∧ Ex (table m) nm r (e.instantiateList vs))
    (x : Ex (table m) nm t e) (l : Last (table m) nm n s vs) (nz : r ≠ 0#32) : Ex (table m) nm r (e.instantiateList vs) := by
  rcases h with h | ⟨z, rfl⟩ | ⟨e', vs', a, b, c⟩
  · exact absurd h nz
  · rwa [instantiateList_eq_self ((g.ok x).loose 0 (by rw [z]; decide))]
  · rwa [x.one a, l.one b]

/-- From what it becomes to the term. -/
theorem Good.opens (g : Good nm D env m) {t s r : W} {n : Nat} {x : Expr} {vs : List Expr}
    (h : r = 0#32 ∨ loose (node m t) = 0#32 ∧ r = t ∨ ∃ e vs, Ex (table m) nm t e ∧ Last (table m) nm n s vs ∧ Ex (table m) nm r (e.instantiateList vs))
    (y : Ex (table m) nm r x) (l : Last (table m) nm n s vs) : ∃ e, Ex (table m) nm t e ∧ x = e.instantiateList vs := by
  rcases h with h | ⟨z, rfl⟩ | ⟨e', vs', a, b, c⟩
  · exact absurd h (g.notZero y)
  · exact ⟨x, y, (instantiateList_eq_self ((g.ok y).loose 0 (by rw [z]; decide))).symm⟩
  · exact ⟨e', a, by rw [l.one b]; exact y.one c⟩

/-- A fact that stays says as much. -/
theorem Good.ofLevelFact (g : Good nm D env m) {f : W} (k : says (Allegro.levelFact m f) = 10#32) : ∃ x us, Is (table m) nm (Allegro.levelFact m f).Left x ∧ kind (node m (Allegro.levelFact m f).Subject) = 4#32 ∧
      Lvs (table m) nm (node m (Allegro.levelFact m f).Subject).Second us ∧ us.length = (D.parameters (node m (Allegro.levelFact m f).Subject).First).length ∧
      Is (table m) nm (Allegro.levelFact m f).Right (x.withLevels (D.parameters (node m (Allegro.levelFact m f).Subject).First) us) := by
  unfold Allegro.levelFact at k ⊢
  split at k
  · rename_i l
    rw [ite_eq_left l]
    obtain ⟨_, c, _, x, us, p, q, r, s⟩ := g.kept.right (~~~f).toNat (by simpa [BitVec.ult] using l)
    exact ⟨x, us, p, c, q, r, s⟩
  · exact absurd k (by decide)

theorem withLevels_is (g : Good nm D env m) (f t c : W) : (m.WithLevels f t c).ifReturns fun r =>
    r = 0#32 ∨ marked (node m t) = 0#32 ∧ r = t ∨ ∃ x us, Is (table m) nm t x ∧ kind (node m c) = 4#32 ∧ Lvs (table m) nm (node m c).Second us ∧ us.length = (D.parameters (node m c).First).length ∧
      Is (table m) nm r (x.withLevels (D.parameters (node m c).First) us) := by
  unfold Compiled.Diesis.Rules.Rules.WithLevels
  simp only [g.levelFact]
  run g
  split
  · rename_i z; exact .inr (.inl ⟨z, rfl⟩)
  split <;> simp only [Outcome.value_ifReturns] <;> split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, l, s'⟩ := h
    obtain ⟨_, _, p⟩ := g.ofLevelFact k
    subst l s'; exact .inr (.inr ⟨_, _, p⟩)
  · exact .inl rfl
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, l, s'⟩ := h
    obtain ⟨_, _, p⟩ := g.ofWithLevels k
    subst l s'; exact .inr (.inr ⟨_, _, p⟩)
  · exact .inl rfl

theorem Good.levelled (g : Good nm D env m) {t c r : W} {x : Thing} {us : List Level}
    (h : r = 0#32 ∨ marked (node m t) = 0#32 ∧ r = t ∨ ∃ x us, Is (table m) nm t x ∧ kind (node m c) = 4#32 ∧ Lvs (table m) nm (node m c).Second us ∧ us.length = (D.parameters (node m c).First).length ∧
      Is (table m) nm r (x.withLevels (D.parameters (node m c).First) us))
    (y : Is (table m) nm t x) (l : Lvs (table m) nm (node m c).Second us) (nz : r ≠ 0#32) : Is (table m) nm r (x.withLevels (D.parameters (node m c).First) us) := by
  rcases h with h | ⟨z, rfl⟩ | ⟨x', us', a, b, c, d, e⟩
  · exact absurd h nz
  · rwa [g.isPlain y z]
  · rwa [y.one a, l.one c]

/-! ### Reductions and equalities -/

theorem reduced_is (g : Good nm D env m) (f t : W) : (m.Reduced f t).ifReturns fun r => ∀ a, Ex (table m) nm t a → r ≠ 0#32 → ∃ b, Ex (table m) nm r b ∧ ∀ d, WS d a → Red env d a b := by
  unfold Compiled.Diesis.Rules.Rules.Reduced
  run g
  split
  · exact fun a x _ => ⟨a, x, fun _ _ => .refl⟩
  try simp only [Outcome.value_ifReturns]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, l⟩ := h
    intro a x _
    obtain ⟨_, _, p, q, r⟩ := g.ofReduces k
    subst l; exact ⟨_, q, x.one p ▸ r⟩
  · exact fun _ _ h => absurd rfl h

/-- With a fact, both sides are terms. -/
theorem reducedBy_is (g : Good nm D env m) (f t : W) (nz : f ≠ 0#32) : (m.Reduced f t).ifReturns fun r => r ≠ 0#32 → ∃ a b, Ex (table m) nm t a ∧ Ex (table m) nm r b ∧ ∀ d, WS d a → Red env d a b := by
  unfold Compiled.Diesis.Rules.Rules.Reduced
  run g
  rw [ite_eq_right nz]
  simp only [Outcome.value_ifReturns]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, l⟩ := h
    intro _
    obtain ⟨_, _, p, q, r⟩ := g.ofReduces k
    subst l; exact ⟨_, _, p, q, r⟩
  · exact fun h => absurd rfl h

/-- That these two are equal. -/
def Equal (nm : W → Name) (env : Env) (m : M) (l r : W) : Prop :=
  l ≠ 0#32 ∧ r ≠ 0#32 ∧ ∀ a b, Ex (table m) nm l a → Ex (table m) nm r b → ∀ d, WS d a → WS d b → DefEq env d a b

theorem same_is (g : Good nm D env m) (f l r : W) : (m.Same f l r).ifReturns fun b => b = true → Equal nm env m l r ∧ (l = r ∨ ∃ a b, Ex (table m) nm l a ∧ Ex (table m) nm r b) := by
  unfold Compiled.Diesis.Rules.Rules.Same
  run g
  split
  · exact nofun
  rename_i nz
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at nz
  split
  · simp only [Outcome.value_ifReturns, decide_eq_true_eq]
    rintro rfl
    exact ⟨⟨nz.1, nz.2, fun a b x y _ _ _ => x.one y ▸ .refl⟩, .inl rfl⟩
  simp only [Outcome.value_ifReturns, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨k, l', r'⟩
  obtain ⟨_, _, p, q, e⟩ := g.ofEqual k
  subst l' r'; exact ⟨⟨nz.1, nz.2, fun a b x y => x.one p ▸ y.one q ▸ e⟩, .inr ⟨_, _, p, q⟩⟩

/-! ### Writing a step -/

theorem step (wf : EnvWF env) (g : Good nm D env m) (before s t : W) (h : ∃ a b, Ex (table m) nm s a ∧ Ex (table m) nm t b ∧ ∀ d, WS d a → Red env d a b) : Keeps nm D env m (m.Step before s t) := by
  obtain ⟨a, b, x, y, r⟩ := h
  unfold Compiled.Diesis.Rules.Rules.Step
  run g
  split
  · exact say g _ _ _ _ fun _ => .reduces (by rw [says_of]; decide) x y r
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, _, p, q, s⟩ := g.ofReduces h.1
    exact say g _ _ _ _ fun _ => .reduces (by rw [says_of]; decide) p y fun d w => by
      have e := (h.2 ▸ q).one x
      exact .trans (s d w) (e ▸ r d (e ▸ (s d w).scoped wf w))
  · exact Kept.refl g

/-! ### What is declared -/

/-- A constant with the right number of levels. -/
def RightLevels (nm : W → Name) (D : Declares) (m : M) (x : N) : Prop := (constant m x.First).Kind ≠ 0#32 ∧ ∀ us, Lvs (table m) nm x.Second us → us.length = (D.parameters x.First).length

theorem hasRightLevels_is (g : Good nm D env m) (x : N) : (m.HasRightLevels x).ifReturns fun b => b = true → RightLevels nm D m x := by
  unfold Compiled.Diesis.Rules.Rules.HasRightLevels
  run g
  split
  · exact nofun
  rename_i k
  simp only [Outcome.value_ifReturns, decide_eq_true_eq]
  intro e
  refine ⟨k, fun us h => ?_⟩
  obtain ⟨ls, a, b⟩ := g.constants.parameters _ k
  obtain ⟨_, a', _, n, _⟩ := g.isLevels a.kinds
  obtain ⟨_, h', _, n', _⟩ := g.isLevels h.kinds
  have : ls.length = us.length := by rw [a.one a', h.one h', ← n, ← n', e]
  rw [← this, b, List.length_map]
end Allegro
