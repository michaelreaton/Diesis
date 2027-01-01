-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Loaded
import Reachable
import Allegro.Adopting
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! New rules with a new interpreter, and the steps of the interpreter that anybody may ask for. -/

namespace Machine
open Loop
open Compiled.Diesis.Largo (Runner)
open ConLeche (Env Declaration)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem few_values : ∀ (f n : Nat), Machine.valueCounts[f]? = some n → n < 256 := by
  have all : Machine.valueCounts.all (fun n => Nat.blt n 256) = true := by decide +kernel
  intro f n e
  have := List.all_eq_true.mp all n (List.mem_of_getElem? e)
  simpa [Nat.blt_eq] using this

/-- A new interpreter has the program and the constants of the assembly, and nothing is declared. -/
theorem checked_is : Compiled.Diesis.Largo.Machine.Checked.ifReturns fun m => Good m ∧ At m._runner._trees m._environment (enc Env.empty) ∧ m._pins = 0#32 := by
  unfold Compiled.Diesis.Largo.Machine.Checked Compiled.Diesis.Largo.Machine.new
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono Machine.code_are fun code ⟨s1, e1⟩ => ?_
  refine Outcome.ifReturns_mono Machine.starts_are fun starts ⟨s2, e2⟩ => ?_
  refine Outcome.ifReturns_mono Machine.counts_are fun counts ⟨s3, e3⟩ => ?_
  refine Outcome.ifReturns_mono Machine.remembered_short fun remembered s4 => ?_
  refine Outcome.ifReturns_mono Machine.steps_are fun steps ⟨s5, e5⟩ => ?_
  refine Outcome.ifReturns_mono (new_ok (K := constants) (D := Does functionCodes) s1 s2 s4 s3 s5 ?_ ?_ ?_) ?_
  · rw [e3]; exact few_values
  · rw [e2, e3]; exact Machine.placed.program rfl e1
  · rw [e5]; exact Machine.constants_are
  rintro r ⟨fixed, tables⟩
  rw [e1] at fixed
  simp only [Runner.Tree, Runner.Tree2, Compiled.Diesis.Largo.ValueSet.new, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (tree_ok tables.trees (vs := []) (start := 0#32) (by intro j h; simp at h) rfl (by decide)) fun x ⟨_, _, a⟩ => ?_
  refine Outcome.ifReturns_mono (tree2_ok a.good a.is a.is) fun y ⟨_, b⟩ => ?_
  refine Outcome.ifReturns_mono (index_ok (tables.with b.good (a.grows.trans b.grows)) (b.grows.is a.is)) ?_
  rintro _ ⟨i, index, rfl, tables'⟩
  refine ⟨⟨_, constants, functionCodes, Machine.program_is.symm, fixed.of_same rfl rfl rfl, tables', ?_, ?_⟩, b.is, trivial⟩
  · exact fun i _ has => absurd has (new_has_nothing _ i)
  · exact fun i _ has => absurd has (new_has_nothing _ i)

/-- An array in .NET has fewer than 2^31 places. -/
theorem requireStored_is {m : Mach} (good : Good m) {E : Env} (env : At m._runner._trees m._environment (enc E)) (declarations : Array (BitVec 32)) (few : declarations.size < 2 ^ 31) :
    (m.RequireStored declarations).ifReturns fun k => (Good k ∧ Grows m k) ∧ ∀ i < declarations.size, ∃ d : Declaration, At k._runner._trees (declarations.getD i 0#32) (enc d) ∧ Stored E d := by
  obtain ⟨C, K, P, hP, r⟩ := good
  exact Outcome.ifReturns_mono (Loop.requireStored_right r hP env declarations few) fun k ⟨keeps, all⟩ => ⟨keeps_of hP keeps, all⟩
end Machine

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit ask after)
variable {E : Env} {j : M} {nm : W → Name}

theorem returned {α : Type} {x : Outcome α} {claim : α → Prop} {a : α} (h : x.ifReturns claim) (e : x = .value a) : claim a := by subst e; exact h

theorem answered {α : Type} {x : Outcome (α × M)} {claim : M → Prop} {r : α} {k : M} (h : x.ifReturns fun r => claim r.2) (e : x = .value (r, k)) : claim k := by subst e; exact h

theorem getD_replicate {α : Type} (n i : Nat) (d : α) : (Array.replicate n d).getD i d = d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

theorem new_joined : Compiled.Diesis.Rules.Rules.new.ifReturns (Joined Env.empty) := by
  unfold Compiled.Diesis.Rules.Rules.new
  refine after Machine.checked_is fun k ⟨good, env, pins⟩ => ?_
  have nodes : ∀ t : W, (if t.toNat < (1#32).toNat then (Array.replicate (65536#32).toNat nothing).getD t.toNat nothing else nothing) = nothing := fun t => by rw [getD_replicate]; split <;> rfl
  have facts : ∀ t : W, (if t.toNat < (1#32).toNat then (Array.replicate (65536#32).toNat noFact).getD t.toNat noFact else noFact) = noFact := fun t => by rw [getD_replicate]; split <;> rfl
  have start : ∀ nm (m : M), m._nodes = Array.replicate (65536#32).toNat nothing → m._nodeCount = 1#32 → m._facts = Array.replicate (65536#32).toNat noFact → m._factCount = 1#32 → m._numbers = Array.replicate (16#32).toNat (BigInteger.of 0) → m._numberCount = 0#32 →
      m._constants = Array.replicate (256#32).toNat noConstant → m._session = 0#32 → m._rows = Array.replicate (1024#32).toNat ⟨0#32, 0#32, 0#32⟩ → m._rowCount = 1#32 → m._numberType = 0#32 → m._zeroName = 0#32 → m._successorName = 0#32 → m._true = 0#32 → m._false = 0#32 → m._textType = 0#32 →
      m._levelFacts = Array.replicate (1024#32).toNat noFact → m._levelFactCount = 0#32 →
      Good nm (declares Env.empty nm) Env.empty m := by
    intro nm m e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
    have n : ∀ t, node m t = nothing := fun t => by rw [node_if, e1, e2]; exact nodes t
    have f : ∀ t, Allegro.fact m t = noFact := fun t => by rw [fact_if, e3, e4]; exact facts t
    have c : ∀ t, Allegro.constant m t = noConstant := fun t => by simp only [Allegro.constant, e7, getD_replicate]; split <;> rfl
    refine ⟨by rw [e2]; decide, by rw [e1, e2]; simp, by rw [e1]; simp, by rw [n]; rfl, fun t k => ?_, fun t k => ?_, by rw [e6]; simp, by rw [e5]; simp, by rw [e4]; decide, by rw [e3, e4]; simp, by rw [e3]; simp, fun t k => ?_, by rw [f]; rfl,
      by rw [e10]; decide, by rw [e9, e10]; simp, by rw [e9]; simp, ?_, .none (by rw [e8]; decide) (by rw [e8]; decide), ⟨by rw [e7]; simp, fun x k => ?_, fun x k => ?_, fun x k => ?_, fun x k => ?_⟩, ⟨fun k => absurd e11 k, fun k => absurd e12 k, fun k => absurd e13 k, fun k => absurd e14 k, fun k => absurd e15 k, fun x k => ?_, fun k => absurd e16 k⟩, by rw [e18]; exact Nat.zero_le _, by rw [e17]; simp, fun i l => by rw [e18] at l; exact absurd l (Nat.not_lt_zero i)⟩
    · rw [n] at k; exact absurd rfl k
    · rw [n] at k; exact absurd k (by decide)
    · rw [f] at k; exact absurd rfl k
    · simp only [row, e9]; exact congrArg Compiled.Diesis.Rules.Row.Term (getD_replicate _ _ noRow)
    · rw [c] at k; exact absurd rfl k
    · rw [c] at k; exact absurd rfl k
    · rw [c] at k; exact absurd rfl k
    · rw [c] at k; exact absurd k (by decide)
    · rw [c] at k; exact absurd rfl k
  have none : ∀ k : W, k ≠ 0#32 → k.toNat < (1#32).toNat → False := fun k z l => not_zero z (Nat.lt_one_iff.mp l)
  have none7 : ∀ c : W, ((if c.ult (BitVec.ofNat 32 (Array.replicate (256#32).toNat noConstant).size) then (Array.replicate (256#32).toNat noConstant).getD c.toNat noConstant else noConstant) : Constant).Kind = 0#32 := fun c => by rw [getD_replicate]; split <;> rfl
  have pairs : ∀ p : W, (if p.toNat < (1#32).toNat then (Array.replicate (4096#32).toNat noPair).getD p.toNat noPair else noPair) = noPair := fun t => by rw [getD_replicate]; split <;> rfl
  refine ⟨good, env, ⟨[], [], .nil, fun q => absurd pins q, fun _ => rfl⟩, by simp, by simp, by simp, fun k z l => (none k z l).elim, by simp, by simp, by simp, by simp, by simp, fun p l => ?_, .inl (show (4294967295#32).slt 0#32 = true by decide),
    fun nm _ => start nm _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun nm _ => start nm _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun nm _ p z => ?_, fun nm _ c k => absurd (none7 c) k⟩
  · show ((Array.replicate (4096#32).toNat noPair).getD p.toNat noPair).Term.toNat < _
    rw [getD_replicate]; exact (show (0#32).toNat < (1#32).toNat by decide)
  · exact absurd (by rw [pair_if]; exact congrArg Pair.Term (pairs p)) z

theorem Joined.wf (h : Joined E j) : EnvWF E := by obtain ⟨_, _, run, _⟩ := h.run; exact run.wf

/-- A step of the interpreter that anybody asks for. -/
theorem own_joined (h : Joined E j) {x : Outcome (W × Compiled.Diesis.Largo.Machine)} (k : Machine.Keeps j._largo x) : (x.bind fun r => .value (r.1, { j with _largo := r.2 })).ifReturns fun r : W × M => Joined E r.2 :=
  after k fun _ ⟨good, grows⟩ => h.step good grows

theorem forget_joined (h : Joined E j) : j.Forget.ifReturns fun r => Joined E r := by
  unfold Compiled.Diesis.Rules.Rules.Forget
  exact after (Machine.forget_keeps h.largo) fun _ ⟨good, grows⟩ => h.step good grows

theorem environment_given (h : Joined E j) : j.Environment.ifReturns fun r => Joined E r.2 :=
  own_joined h (Machine.giveEnvironment_keeps h.largo h.environment)

theorem requireStored_joined (h : Joined E j) (declarations : Array W) (few : declarations.size < 2 ^ 31) : (j.RequireStored declarations).ifReturns fun r => Joined E r := by
  unfold Compiled.Diesis.Rules.Rules.RequireStored
  exact after (Machine.requireStored_is h.largo h.environment declarations few) fun _ ⟨⟨good, grows⟩, _⟩ => h.step good grows

theorem drop_joined (h : Joined E j) : j.Release.ifReturns fun r => Joined E r := by
  obtain ⟨pins, ds, run⟩ := h.run
  have := release_joined (E' := E) h (k := j._largo) h.largo (.refl _) h.environment ⟨pins, ds, run⟩ (fun _ _ => id) (fun _ _ => id) h.unread
  exact this
end Allegro
