-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Shapes
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The projections of a structure become facts. -/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit ask after)
variable {E : Env} {j : M} {nm : W → Name} {m : M} {T : Table}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem environment_joined (h : Joined E j) : j._largo.Environment = .value j._largo._environment := rfl

theorem tableAt_is (h : Joined E j) (name place : W) (known : (constant j name).Kind ≠ 0#32) (pos : name ≠ 0#32) (low : name.toNat < j._nameCount.toNat) : (j.TableAt name place).ifReturns fun r => r.slt 0#32 = false →
    ∃ tbl, At (V j) r (enc tbl) ∧ ∀ nm, Agrees j nm → E.findTable? (nm name) = some tbl := by
  obtain ⟨nm0, a0⟩ := h.names
  unfold Compiled.Diesis.Rules.Rules.TableAt
  refine reading (environment_joined h) ?_
  refine after (branch1 h h.environment (by inside)) fun q hq => ?_
  have hq : At (V j) q (enc E.tables) := hq
  refine ask (fun _ => ?_) fun _ => trivial
  refine loop_ifReturns (fun s => ∃ pre rest, E.tables = pre ++ rest ∧ At (V j) s.1 (enc rest) ∧ ∀ q ∈ pre, q.structName ≠ nm0 name) ⟨[], _, rfl, hq, by simp⟩ ?_
  rintro s ⟨pre, rest, e, a, no⟩
  unfold Compiled.Diesis.Rules.Rules.TableAt.loop1
  refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
  refine ask (fun _ => fun q => absurd q (by decide)) fun z => ?_
  cases rest with
  | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
  | cons tbl rest =>
    refine after (branch0 h a (by inside)) fun q hq => ?_
    have hq : At (V j) q (enc tbl) := hq
    refine ask (fun _ => ?_) fun _ => ?_
    · refine after (branch0 h hq (by inside)) fun q' hq' => ?_
      refine after (nameAt h (n := tbl.structName) hq') fun b hb => ?_
      cases b with
      | false => exact fun q => absurd (show (4294967295#32).slt 0#32 = false from q) (by decide)
      | true =>
        intro _
        refine ⟨tbl, hq, fun nm ag => ?_⟩
        have same := hb rfl
        obtain ⟨ci, _, found⟩ := h.entry known
        rw [Env.findTable?_of_isSome (by rw [found nm ag]; rfl), e, List.find?_append, List.find?_eq_none.mpr fun q hq => by simpa [same nm ag, ← same nm0 a0] using no q hq]
        simp [same nm ag]
    · refine after (branch0 h hq (by inside)) fun q' hq' => ?_
      refine after (Machine.areSame_is h.largo (a0 name pos low) (w := enc tbl.structName) hq') fun d hd => ?_
      refine ask (fun _ => fun q => absurd q (by decide)) fun other => ?_
      refine after (branch1 h a (by inside)) fun q2 hq2 => ?_
      refine ⟨pre ++ [tbl], rest, by rw [e]; simp, hq2, fun q there => ?_⟩
      rcases List.mem_append.mp there with old | new
      · exact no q old
      · cases List.mem_singleton.mp new; exact fun same => other (hd.mpr (by rw [same]))

theorem learnProjections_joined (h : Joined E j) (name place : W) : (j.LearnProjections name place).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.LearnProjections
  refine reading (g0.constant _) ?_
  extract_lets v1
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_false', Bool.not_eq_false] at k
  obtain ⟨known, pos, low⟩ := k
  have rn := h.roomNames; have sn := h.sizeNames
  have := range32 name; have := range32 j._nameCount
  simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at pos low
  have nz : name ≠ 0#32 := by intro z; subst z; simp at pos
  refine after (tableAt_is h name place known nz (by omega)) fun r hr => ?_
  refine ask (fun _ => h) fun there => ?_
  simp only [Bool.not_eq_true] at there
  obtain ⟨tbl, at_, found⟩ := hr there
  show ((j.SetConstant name _).bind _).ifReturns _
  refine after (setConstant_is j name _ (by omega) (by omega) g0.constants.size) fun r4 ⟨cs, e, small, set⟩ => ?_
  subst e
  -- the rules look at nothing but the other parts of the constant
  have good : ∀ {nm} {m : M}, Good nm (declares E nm) E m → (∀ x, Allegro.constant m x = Allegro.constant j x) → Good nm (declares E nm) E { m with _constants := cs } := fun {nm m} g same => by
    have get : ∀ x, ∃ p, Allegro.constant { m with _constants := cs } x = { Allegro.constant m x with Projections := p } := fun x => by
      rw [same x]
      have := set x
      refine ⟨if x = name then r else (Allegro.constant j x).Projections, ?_⟩
      show Allegro.constant { j with _constants := cs } x = _
      rw [this]; split
      · rename_i e; subst e; rfl
      · rfl
    have T : table { m with _constants := cs } = table m := rfl
    refine ⟨g.some, g.room, g.size, g.first, g.nodes, g.numbers, g.roomNumbers, g.sizeNumbers, g.someFacts, g.roomFacts, g.sizeFacts, g.facts, g.firstFact, g.someRows, g.roomRows, g.sizeRows, g.firstRow, ?_, ⟨small, fun x q => ?_, fun x q => ?_, fun x q => ?_, fun x q => ?_⟩, ?_, LevelFactsOk.grow (T := table m) (m := m) (.refl _) rfl rfl (fun x q => ?_) g.kept⟩
    · cases g.rows with
      | none a b => exact .none a b
      | values a l s b c d e => exact .values a l s b c d e
      | levels a q b c d e =>
        refine .levels a ?_ b c d e
        obtain ⟨p, e⟩ := get (node m m._subject).First
        exact fun z => q (by have := congrArg Constant.Kind e; exact this.symm.trans z)
    · obtain ⟨p, e⟩ := get x; rw [e] at q ⊢; rw [T]; exact g.constants.parameters x q
    · obtain ⟨p, e⟩ := get x; rw [e] at q ⊢; rw [T]; exact g.constants.type x q
    · obtain ⟨p, e⟩ := get x; rw [e] at q; exact g.constants.distinct x q
    · obtain ⟨p, e⟩ := get x; rw [e] at q ⊢; rw [T]; exact g.constants.value x q
    · refine ⟨g.names.type, g.names.zero, g.names.successor, g.names.isTrue, g.names.isFalse, fun x q => ?_, g.names.text⟩
      obtain ⟨p, e⟩ := get x; rw [e] at q ⊢; exact g.names.operation x q
    · obtain ⟨p, e⟩ := get x; rw [e]; exact q
  refine ⟨h.largo, h.environment, h.run, h.someNames, h.roomNames, h.sizeNames, h.named, h.roomPairs, h.sizePairs, h.keptPairs, h.keptNodes, h.keptNumbers, h.keptTerms, h.unread,
    fun nm a => good (h.good nm a) fun _ => rfl, fun nm a => good (m := released j) (h.goodReleased nm a) fun x => constant_same rfl x, h.pairs, fun nm a x q => ?_⟩
  simp only at q ⊢
  rw [set] at q ⊢
  split
  · rename_i e; subst e; exact ⟨(h.shapes nm a x known).all, fun _ => ⟨tbl, found nm a, at_⟩⟩
  · rename_i e; rw [ite_eq_right e] at q; exact h.shapes nm a x q

theorem projectionsAre_joined (h : Joined E j) (name constructor parameters fields : W) (eta : Bool) : (j.ProjectionsAre name constructor parameters fields eta).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.ProjectionsAre
  refine reading (g0.constant _) ?_
  extract_lets v1 next1
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at k
  obtain ⟨known, there⟩ := k
  obtain ⟨ci, all, found⟩ := h.entry known
  obtain ⟨tbl, all', found'⟩ := h.tables known there
  refine after (Machine.tag_is h.largo all) fun t ⟨vs, et⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_false', Bool.or_eq_false_iff, Bool.not_eq_false] at k
  obtain ⟨k, pos, neg, few, neg', few'⟩ := k
  subst k
  have small : parameters.toNat < 2 ^ 24 := small_of (by decide) neg few
  have small' : fields.toNat < 2 ^ 20 := small_of (by decide) neg' few'
  obtain ⟨cvT, caps, rfl⟩ := tag_family et
  refine after (branchAt h all' 2 (by decide) (by inside)) fun q hq => ?_
  refine after (numberAt h (n := tbl.numParams) hq) fun b hb => ?_
  refine ask (fun e1 => ?_) fun _ => h
  refine after (branchAt h all' 3 (by decide) (by inside)) fun q hq => ?_
  refine after (nameAt h (n := tbl.ctor) hq) fun b hb' => ?_
  refine ask (fun e2 => ?_) fun _ => h
  refine after (branchAt h all' 4 (by decide) (by inside)) fun q hq => ?_
  refine after (numberAt h (n := tbl.numFields) hq) fun b hb'' => ?_
  refine ask (fun e3 => ?_) fun _ => h
  refine after (branch1 h all' (by inside)) fun q hq => ?_
  refine after (areParameters_is h _ _ (ns := tbl.levelParams) hq) fun b hp => ?_
  refine ask (fun e4 => ?_) fun _ => h
  have levels : ∀ nm, Agrees j nm → ∀ c, (constant j c).Kind ≠ 0#32 → (constant j c).Levels = (constant j name).Levels → tbl.levelParams = (declares E nm).parameters c := fun nm a c k e => by
    obtain ⟨ls, l, same⟩ := (h.good nm a).constants.parameters c k
    rw [e] at l
    have := ((hp e4).2 nm a).one l
    rw [same] at this
    exact (List.map_inj_right fun _ _ q => Level.param.inj q).mp this
  have finish : (eta = true → ∀ nm, Agrees j nm → caps.eta = true ∧ ∃ ci, E.find? (nm constructor) = some ci ∧ ci.toConstantVal.levelParams = (declares E nm).parameters name) → next1.ifReturns fun r => Joined E r.2 := by
    intro ok
    simp only [next1]
    have hm : (if eta = true then 1#32 else 0#32).toNat < 2 := by cases eta <;> decide
    obtain ⟨p0, p1, p2⟩ := mark_parts (if eta = true then 1#32 else 0#32) fields hm small'
    obtain ⟨q1, q2⟩ := fact_parts 22#32 ((if eta = true then 1#32 else 0#32) ||| fields <<< 1#32) (by decide) (.inl p0)
    refine h.rule fun nm a => say (h.good nm a) _ _ _ _ fun _ => ?_
    rw [show (22#32 ||| ((if eta = true then 1#32 else 0#32) <<< 5#32)) ||| (fields <<< 6#32) = 22#32 ||| (((if eta = true then 1#32 else 0#32) ||| fields <<< 1#32) <<< 5#32) from shifted 22#32 _ fields 1 (by decide)]
    refine .projections (by rw [says_of]; exact q1) small (by rw [number_of, q2, p1]; exact small') ?_
    rw [number_of, q2, p1]
    obtain ⟨ci, _, found2, params, _⟩ := (h.good nm a).constants.type _ known
    cases (found nm a).symm.trans found2
    refine ⟨tbl, cvT, caps, found' nm a, found nm a, params, (hb' e2 nm a).symm, levels nm a name known rfl, hb e1, hb'' e3, fun yes => ok ?_ nm a⟩
    unfold has at yes; rw [p2] at yes
    cases eta with
    | true => rfl
    | false => exact absurd yes (by decide)
  refine ask (fun e5 => ?_) fun e5 => finish fun q => absurd q e5
  refine reading (g0.constant _) ?_
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_false', Bool.not_eq_true'] at k
  obtain ⟨known', same⟩ := k
  refine after (branch1 h all (by inside)) fun q12 h12 => ?_
  have h12 : At (V j) q12 (enc caps) := h12
  refine after (branch0 h h12 (by inside)) fun q13 h13 => ?_
  have h13 : At (V j) q13 (enc caps.eta) := h13
  refine after (Machine.tag_is h.largo h13) fun t14 ⟨vs14, e14⟩ => ?_
  refine ask (fun k => ?_) fun _ => h
  subst k
  refine finish fun _ nm a => ⟨?_, ?_⟩
  · cases z : caps.eta with
    | true => rfl
    | false => rw [z] at e14; injection e14 with q _; simp at q
  · obtain ⟨ci, _, found2, params, _⟩ := (h.good nm a).constants.type _ known'
    exact ⟨ci, found2, by rw [params, ← levels nm a constructor known' (by simpa using (Eq.symm (by simpa using same))), levels nm a name known rfl]⟩

theorem fieldIs_joined (h : Joined E j) (name number type : W) : (j.FieldIs name number type).ifReturns fun r => Joined E r.2 := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.FieldIs
  refine reading (g0.constant _) ?_
  refine ask (fun _ => h) fun k => ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_false] at k
  obtain ⟨known, there, neg, few⟩ := k
  have small : number.toNat < 2 ^ 20 := small_of (by decide) neg few
  obtain ⟨tbl, all, found⟩ := h.tables known there
  refine after (branchAt h all 5 (by decide) (by inside)) fun q hq => ?_
  have hq : At (V j) q (enc tbl.bodies) := hq
  refine after (branch0 h hq (by inside)) fun q' hq' => ?_
  have hq' : At (V j) q' (enc tbl.bodies.toList) := hq'
  refine loop_ifReturns (fun s => ∃ rest : List Expr, At (V j) s.2 (enc rest) ∧ s.1.toNat ≤ number.toNat ∧ rest = tbl.bodies.toList.drop s.1.toNat) ⟨_, hq', by simp, by simp⟩ ?_
  rintro s ⟨rest, a, le, e⟩
  unfold Compiled.Diesis.Rules.Rules.FieldIs.loop1
  extract_lets v1 v2 v3
  refine ask (fun lt => ?_) fun ge => ?_
  · refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
    refine ask (fun _ => h) fun z => ?_
    cases rest with
    | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
    | cons x xs =>
      refine after (branch1 h a (by inside)) fun q2 hq2 => ?_
      have up := next_count (c := s.1) (by omega)
      have := range32 s.1; have := range32 number
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at lt
      refine ⟨xs, hq2, by simp only [up]; omega, ?_⟩
      simp only [up]
      rw [← List.drop_drop, ← e]; rfl
  · have same : s.1.toNat = number.toNat := by
      have := range32 s.1; have := range32 number
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at ge; omega
    refine reading (pairAt_is h _) ?_
    refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
    refine ask (fun _ => h) fun z => ?_
    refine reading (g0.term _) ?_
    refine reading (kind_is _) ?_
    refine reading (isTerm_is _) ?_
    refine ask (fun tk => ?_) fun _ => h
    have tk := of_decide_eq_true tk
    cases rest with
    | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
    | cons x xs =>
      refine after (branch0 h a (by inside)) fun q2 hq2 => ?_
      have hq2 : At (V j) q2 (enc x) := hq2
      refine ask (fun ev => ?_) fun _ => h
      obtain ⟨p1, p2⟩ := fact_parts 23#32 number (by decide) (.inl (by omega))
      refine after (h.rule fun nm a => say (h.good nm a) _ _ _ _ fun _ => .field (b := x) (by rw [says_of]; exact p1) ?_ ?_) fun r hr => hr
      · obtain ⟨y, i, v⟩ := h.pairs nm a type (by intro z; rw [z, g0.first] at tk; simp at tk)
        exact thing_term i tk (ev ▸ v) hq2
      · rw [number_of, p2]
        refine ⟨tbl, found nm a, ?_⟩
        have : tbl.bodies.toList[number.toNat]? = some x := by
          rw [← same, ← List.head?_drop, ← e]; rfl
        rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, this]; rfl
end Allegro
