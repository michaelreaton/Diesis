-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Starting
import Allegro.Begin
import Allegro.LineOfValues
import Allegro.Eta
import Allegro.Levels
import Allegro.OpenEqualities
import Allegro.Binders
import Allegro.Recursors
import Allegro.Projections
import Allegro.StructureShapes
import Allegro.RuleShapes
import Allegro.Structures
import Allegro.Texts
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-!
Every way to use the rules and the interpreter: any calls, in any order, with any numbers. A script wrote this file from the C# source. `ReachedTests.cs` looks at the compiled class and fails if a method is missing here.

These only tell something: NodeCount, FactCount, IsNumber, GetNumber, Tag, Branches, Branch, Cells, Answers, HasNoRule, ValueAtWork, Unread, Used, PairAt, Term, Fact, LevelFact, Constant, NumberOf.
-/

namespace Allegro
variable {E : Env}

/-- What can come of new rules when somebody calls their public methods as they like. A call that throws has no result, and such an object must not be used any more. An array in .NET has fewer than 2^31 places. -/
inductive Reachable : M → Prop
  | new {k} : Compiled.Diesis.Rules.Rules.new = .value k → Reachable k
  | number {j r k a0} : Reachable j → j.Number a0 = .value (r, k) → Reachable k
  | tree {j r k a0 a1} : Reachable j → a1.size < 2 ^ 31 → j.Tree a0 a1 = .value (r, k) → Reachable k
  | tree1 {j r k a0 a1} : Reachable j → j.Tree1 a0 a1 = .value (r, k) → Reachable k
  | tree2 {j r k a0 a1 a2} : Reachable j → j.Tree2 a0 a1 a2 = .value (r, k) → Reachable k
  | part {j r k a0 a1} : Reachable j → j.Part_int_int a0 a1 = .value (r, k) → Reachable k
  | environment {j r k} : Reachable j → j.Environment = .value (r, k) → Reachable k
  | forget {j k} : Reachable j → j.Forget = .value k → Reachable k
  | usePins {j k a0} : Reachable j → j.UsePins a0 = .value k → Reachable k
  | requireStored {j k a0} : Reachable j → a0.size < 2 ^ 31 → j.RequireStored a0 = .value k → Reachable k
  | declare {j r k a0} : Reachable j → j.Declare a0 = .value (r, k) → Reachable k
  | adopt {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} : Reachable j → a8.size < 2 ^ 31 → j.Adopt a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = .value (r, k) → Reachable k
  | skip {j k} : Reachable j → j.Skip = .value k → Reachable k
  | learn {j r k a0 a1 a2 a3} : Reachable j → j.Learn a0 a1 a2 a3 = .value (r, k) → Reachable k
  | addName {j r k a0} : Reachable j → j.AddName a0 = .value (r, k) → Reachable k
  | useName {j k a0} : Reachable j → j.UseName a0 = .value k → Reachable k
  | addText {j r k a0} : Reachable j → j.AddText a0 = .value (r, k) → Reachable k
  | addPair {j r k a0 a1 a2 a3 a4} : Reachable j → j.AddPair a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | keep {j k} : Reachable j → j.Keep = .value k → Reachable k
  | release {j k} : Reachable j → j.Release = .value k → Reachable k
  | addBound {j r k a0} : Reachable j → j.AddBound a0 = .value (r, k) → Reachable k
  | addFree {j r k a0 a1} : Reachable j → j.AddFree a0 a1 = .value (r, k) → Reachable k
  | addSort {j r k a0} : Reachable j → j.AddSort a0 = .value (r, k) → Reachable k
  | addConstant {j r k a0 a1} : Reachable j → j.AddConstant a0 a1 = .value (r, k) → Reachable k
  | addApply {j r k a0 a1} : Reachable j → j.AddApply a0 a1 = .value (r, k) → Reachable k
  | addBinder {j r k a0 a1 a2} : Reachable j → j.AddBinder a0 a1 a2 = .value (r, k) → Reachable k
  | addLet {j r k a0 a1 a2} : Reachable j → j.AddLet a0 a1 a2 = .value (r, k) → Reachable k
  | addProjection {j r k a0 a1 a2} : Reachable j → j.AddProjection a0 a1 a2 = .value (r, k) → Reachable k
  | addNumber {j r k a0} : Reachable j → j.AddNumber a0 = .value (r, k) → Reachable k
  | addNoValues {j r k} : Reachable j → j.AddNoValues = .value (r, k) → Reachable k
  | addValues {j r k a0 a1} : Reachable j → j.AddValues a0 a1 = .value (r, k) → Reachable k
  | addZero {j r k} : Reachable j → j.AddZero = .value (r, k) → Reachable k
  | addParameter {j r k a0} : Reachable j → j.AddParameter a0 = .value (r, k) → Reachable k
  | addSuccessor {j r k a0} : Reachable j → j.AddSuccessor a0 = .value (r, k) → Reachable k
  | addMaximum {j r k a0 a1 a2} : Reachable j → j.AddMaximum a0 a1 a2 = .value (r, k) → Reachable k
  | addNoLevels {j r k} : Reachable j → j.AddNoLevels = .value (r, k) → Reachable k
  | addLevels {j r k a0 a1} : Reachable j → j.AddLevels a0 a1 = .value (r, k) → Reachable k
  | addAssumption {j r k a0 a1 a2} : Reachable j → j.AddAssumption a0 a1 a2 = .value (r, k) → Reachable k
  | beginValues {j r k a0 a1} : Reachable j → j.BeginValues a0 a1 = .value (r, k) → Reachable k
  | beginLevels {j r k a0} : Reachable j → j.BeginLevels a0 = .value (r, k) → Reachable k
  | row {j r k a0 a1 a2 a3 a4 a5} : Reachable j → j.Row a0 a1 a2 a3 a4 a5 = .value (r, k) → Reachable k
  | levelRow {j r k a0 a1 a2 a3 a4} : Reachable j → j.LevelRow a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | ended {j r k a0} : Reachable j → j.End a0 = .value (r, k) → Reachable k
  | keepLevelFact {j r k a0} : Reachable j → j.KeepLevelFact a0 = .value (r, k) → Reachable k
  | inTurn {j r k a0 a1} : Reachable j → j.InTurn a0 a1 = .value (r, k) → Reachable k
  | beta {j r k a0 a1 a2 a3 a4} : Reachable j → j.Beta a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | letValue {j r k a0 a1 a2 a3} : Reachable j → j.LetValue a0 a1 a2 a3 = .value (r, k) → Reachable k
  | applied {j r k a0 a1 a2 a3 a4} : Reachable j → j.Applied a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | unfold {j r k a0 a1 a2 a3} : Reachable j → j.Unfold a0 a1 a2 a3 = .value (r, k) → Reachable k
  | numberOpens {j r k a0 a1 a2} : Reachable j → j.NumberOpens a0 a1 a2 = .value (r, k) → Reachable k
  | textOpens {j r k a0 a1 a2 a3 a4} : Reachable j → j.TextOpens a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | successor {j r k a0 a1 a2 a3} : Reachable j → j.Successor a0 a1 a2 a3 = .value (r, k) → Reachable k
  | compare {j r k a0 a1 a2 a3 a4} : Reachable j → j.Compare a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | calculate {j r k a0 a1 a2 a3} : Reachable j → j.Calculate a0 a1 a2 a3 = .value (r, k) → Reachable k
  | sameNumber {j r k a0 a1} : Reachable j → j.SameNumber a0 a1 = .value (r, k) → Reachable k
  | leaf {j r k a0 a1 a2 a3} : Reachable j → j.Leaf a0 a1 a2 a3 = .value (r, k) → Reachable k
  | isType {j r k a0 a1} : Reachable j → j.IsType a0 a1 = .value (r, k) → Reachable k
  | weaken {j r k a0} : Reachable j → j.Weaken a0 = .value (r, k) → Reachable k
  | beginSpine {j r k a0 a1} : Reachable j → j.BeginSpine a0 a1 = .value (r, k) → Reachable k
  | nextArgument {j r k a0 a1 a2 a3 a4} : Reachable j → j.NextArgument a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | skipArguments {j r k a0 a1 a2} : Reachable j → j.SkipArguments a0 a1 a2 = .value (r, k) → Reachable k
  | endSpine {j r k a0 a1} : Reachable j → j.EndSpine a0 a1 = .value (r, k) → Reachable k
  | openTyped {j r k a0 a1 a2 a3 a4 a5} : Reachable j → j.OpenTyped a0 a1 a2 a3 a4 a5 = .value (r, k) → Reachable k
  | openType {j r k a0 a1 a2 a3} : Reachable j → j.OpenType a0 a1 a2 a3 = .value (r, k) → Reachable k
  | lambdaTyped {j r k a0 a1 a2 a3 a4} : Reachable j → j.LambdaTyped a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | forAllTyped {j r k a0 a1 a2 a3 a4 a5} : Reachable j → j.ForAllTyped a0 a1 a2 a3 a4 a5 = .value (r, k) → Reachable k
  | letTyped {j r k a0 a1 a2 a3 a4 a5 a6} : Reachable j → j.LetTyped a0 a1 a2 a3 a4 a5 a6 = .value (r, k) → Reachable k
  | turnRound {j r k a0} : Reachable j → j.TurnRound a0 = .value (r, k) → Reachable k
  | equalReduced {j r k a0 a1 a2 a3 a4} : Reachable j → j.EqualReduced a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | equalSorts {j r k a0 a1 a2 a3} : Reachable j → j.EqualSorts a0 a1 a2 a3 = .value (r, k) → Reachable k
  | equalLevels {j r k a0 a1 a2 a3 a4} : Reachable j → j.EqualLevels a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | equalConstants {j r k a0 a1 a2} : Reachable j → j.EqualConstants a0 a1 a2 = .value (r, k) → Reachable k
  | equalApplications {j r k a0 a1 a2 a3} : Reachable j → j.EqualApplications a0 a1 a2 a3 = .value (r, k) → Reachable k
  | equalProjections {j r k a0 a1 a2} : Reachable j → j.EqualProjections a0 a1 a2 = .value (r, k) → Reachable k
  | openEqual {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9} : Reachable j → j.OpenEqual a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = .value (r, k) → Reachable k
  | equalBinders {j r k a0 a1 a2 a3 a4 a5} : Reachable j → j.EqualBinders a0 a1 a2 a3 a4 a5 = .value (r, k) → Reachable k
  | equalByEta {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} : Reachable j → j.EqualByEta a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = .value (r, k) → Reachable k
  | equalProofs {j r k a0 a1 a2 a3 a4 a5 a6 a7} : Reachable j → j.EqualProofs a0 a1 a2 a3 a4 a5 a6 a7 = .value (r, k) → Reachable k
  | equalNumbers {j r k a0 a1} : Reachable j → j.EqualNumbers a0 a1 = .value (r, k) → Reachable k
  | equalSuccessors {j r k a0 a1 a2 a3} : Reachable j → j.EqualSuccessors a0 a1 a2 a3 = .value (r, k) → Reachable k
  | zeroIsLeast {j r k a0 a1 a2 a3} : Reachable j → j.ZeroIsLeast a0 a1 a2 a3 = .value (r, k) → Reachable k
  | levelAtMostItself {j r k a0 a1 a2} : Reachable j → j.LevelAtMostItself a0 a1 a2 = .value (r, k) → Reachable k
  | successorAtMost {j r k a0 a1 a2} : Reachable j → j.SuccessorAtMost a0 a1 a2 = .value (r, k) → Reachable k
  | maximumAtMost {j r k a0 a1 a2} : Reachable j → j.MaximumAtMost a0 a1 a2 = .value (r, k) → Reachable k
  | atMostMaximum {j r k a0 a1 a2} : Reachable j → j.AtMostMaximum a0 a1 a2 = .value (r, k) → Reachable k
  | vanishingMaximum {j r k a0 a1 a2} : Reachable j → j.VanishingMaximum a0 a1 a2 = .value (r, k) → Reachable k
  | assumed {j r k a0 a1 a2 a3} : Reachable j → j.Assumed a0 a1 a2 a3 = .value (r, k) → Reachable k
  | atMostByZero {j r k a0 a1} : Reachable j → j.AtMostByZero a0 a1 = .value (r, k) → Reachable k
  | eitherWay {j r k a0 a1} : Reachable j → j.EitherWay a0 a1 = .value (r, k) → Reachable k
  | recursorIs {j r k a0 a1 a2} : Reachable j → j.RecursorIs a0 a1 a2 = .value (r, k) → Reachable k
  | constructorIs {j r k a0 a1 a2 a3} : Reachable j → j.ConstructorIs a0 a1 a2 a3 = .value (r, k) → Reachable k
  | ruleIs {j r k a0 a1 a2 a3 a4 a5 a6} : Reachable j → j.RuleIs a0 a1 a2 a3 a4 a5 a6 = .value (r, k) → Reachable k
  | ruleLevelsAre {j r k a0 a1 a2 a3} : Reachable j → j.RuleLevelsAre a0 a1 a2 a3 = .value (r, k) → Reachable k
  | learnProjections {j r k a0 a1} : Reachable j → j.LearnProjections a0 a1 = .value (r, k) → Reachable k
  | projectionsAre {j r k a0 a1 a2 a3 a4} : Reachable j → j.ProjectionsAre a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | fieldIs {j r k a0 a1 a2} : Reachable j → j.FieldIs a0 a1 a2 = .value (r, k) → Reachable k
  | equalLast {j r k a0 a1 a2 a3} : Reachable j → j.EqualLast a0 a1 a2 a3 = .value (r, k) → Reachable k
  | fits {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10} : Reachable j → j.Fits a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = .value (r, k) → Reachable k
  | recurse {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10} : Reachable j → j.Recurse a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = .value (r, k) → Reachable k
  | becomesConstructor {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9} : Reachable j → j.BecomesConstructor a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = .value (r, k) → Reachable k
  | becomesExpanded {j r k a0 a1 a2 a3 a4 a5 a6} : Reachable j → j.BecomesExpanded a0 a1 a2 a3 a4 a5 a6 = .value (r, k) → Reachable k
  | equalByFields {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8} : Reachable j → j.EqualByFields a0 a1 a2 a3 a4 a5 a6 a7 a8 = .value (r, k) → Reachable k
  | equalUnits {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8} : Reachable j → j.EqualUnits a0 a1 a2 a3 a4 a5 a6 a7 a8 = .value (r, k) → Reachable k
  | project {j r k a0 a1 a2 a3 a4 a5} : Reachable j → j.Project a0 a1 a2 a3 a4 a5 = .value (r, k) → Reachable k
  | projectionTyped {j r k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10} : Reachable j → j.ProjectionTyped a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = .value (r, k) → Reachable k
  | openConstructor {j r k a0 a1} : Reachable j → j.OpenConstructor a0 a1 = .value (r, k) → Reachable k
  | openParameter {j r k a0 a1 a2} : Reachable j → j.OpenParameter a0 a1 a2 = .value (r, k) → Reachable k
  | openFields {j r k a0 a1} : Reachable j → j.OpenFields a0 a1 = .value (r, k) → Reachable k
  | passField {j r k a0 a1 a2 a3 a4} : Reachable j → j.PassField a0 a1 a2 a3 a4 = .value (r, k) → Reachable k
  | givesProof {j r k a0 a1 a2 a3} : Reachable j → j.GivesProof a0 a1 a2 a3 = .value (r, k) → Reachable k

/-- **Whatever has been called, the invariant holds, for some environment that con-leche's check has reached.** -/
theorem reached {j : M} (h : Reachable j) : ∃ E, Joined E j := by
  induction h with
  | new e => exact ⟨_, returned new_joined e⟩
  | number _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (own_joined h (Machine.number_keeps h.largo _)) e⟩
  | tree _ few e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (own_joined h (Machine.tree_keeps h.largo _ _ few)) e⟩
  | tree1 _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (own_joined h (Machine.tree1_keeps h.largo _ _)) e⟩
  | tree2 _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (own_joined h (Machine.tree2_keeps h.largo _ _ _)) e⟩
  | part _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (own_joined h (Machine.part_keeps h.largo _ _)) e⟩
  | environment _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (environment_given h) e⟩
  | forget _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, returned (forget_joined h) e⟩
  | usePins _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, returned (usePins_joined h _) e⟩
  | requireStored _ few e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, returned (requireStored_joined h _ few) e⟩
  | declare _ e ih => obtain ⟨E, h⟩ := ih; obtain ⟨E', h', _⟩ := returned (declare_joined h _) e; exact ⟨E', h'⟩
  | adopt _ few e ih => obtain ⟨E, h⟩ := ih; obtain ⟨E', h', _⟩ := returned (adopt_joined h _ _ _ _ _ _ _ _ _ _ _ _) e; exact ⟨E', h'⟩
  | skip _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, returned (skip_joined h) e⟩
  | learn _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (learn_joined h _ _ _ _) e⟩
  | addName _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (addName_joined h _) e⟩
  | useName _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, returned (useName_joined h _) e⟩
  | addText _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (addText_joined h _) e⟩
  | addPair _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (addPair_joined h _ _ _ _ _) e⟩
  | keep _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, returned (keep_joined h) e⟩
  | release _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, returned (drop_joined h) e⟩
  | addBound _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addBound (h.good nm a) _) e⟩
  | addFree _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addFree (h.good nm a) _ _) e⟩
  | addSort _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addSort (h.good nm a) _) e⟩
  | addConstant _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addConstant (h.good nm a) _ _) e⟩
  | addApply _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addApply (h.good nm a) _ _) e⟩
  | addBinder _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addBinder (h.good nm a) _ _ _) e⟩
  | addLet _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addLet (h.good nm a) _ _ _) e⟩
  | addProjection _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addProjection (h.good nm a) _ _ _) e⟩
  | addNumber _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addNumber (h.good nm a) _) e⟩
  | addNoValues _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addNoValues (h.good nm a)) e⟩
  | addValues _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addValues (h.good nm a) _ _) e⟩
  | addZero _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addZero (h.good nm a)) e⟩
  | addParameter _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addParameter (h.good nm a) _) e⟩
  | addSuccessor _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addSuccessor (h.good nm a) _) e⟩
  | addMaximum _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addMaximum (h.good nm a) _ _ _) e⟩
  | addNoLevels _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addNoLevels (h.good nm a)) e⟩
  | addLevels _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addLevels (h.good nm a) _ _) e⟩
  | addAssumption _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => addAssumption (h.good nm a) _ _ _) e⟩
  | beginValues _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => beginValues_kept (h.good nm a) _ _) e⟩
  | beginLevels _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => beginLevels_kept (h.good nm a) _) e⟩
  | row _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => row_kept (h.good nm a) _ _ _ _ _ _) e⟩
  | levelRow _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => levelRow_kept (h.good nm a) _ _ _ _ _) e⟩
  | ended _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => end_kept (h.good nm a) _) e⟩
  | keepLevelFact _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (keepLevelFact_joined h _) e⟩
  | inTurn _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => inTurn_kept h.wf (h.good nm a) _ _) e⟩
  | beta _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => beta_kept h.wf (h.good nm a) _ _ _ _ _) e⟩
  | letValue _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => letValue_kept h.wf (h.good nm a) _ _ _ _) e⟩
  | applied _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => applied_kept h.wf (h.good nm a) _ _ _ _ _) e⟩
  | unfold _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => unfold_kept h.wf (h.good nm a) _ _ _ _) e⟩
  | numberOpens _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => numberOpens_kept h.wf (h.good nm a) _ _ _) e⟩
  | textOpens _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (textOpens_joined h _ _ _ _ _) e⟩
  | successor _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => successor_kept h.wf (h.good nm a) _ _ _ _) e⟩
  | compare _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => compare_kept h.wf (h.good nm a) _ _ _ _ _) e⟩
  | calculate _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => calculate_kept h.wf (h.good nm a) _ _ _ _) e⟩
  | sameNumber _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => sameNumber_kept (h.good nm a) _ _) e⟩
  | leaf _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => leaf_kept (h.good nm a) _ _ _ _) e⟩
  | isType _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => isType_kept h.wf (h.good nm a) _ _) e⟩
  | weaken _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => weaken_kept (h.good nm a) _) e⟩
  | beginSpine _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => beginSpine_kept h.wf (h.good nm a) _ _) e⟩
  | nextArgument _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => nextArgument_kept h.wf (h.good nm a) _ _ _ _ _) e⟩
  | skipArguments _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => skipArguments_kept (h.good nm a) _ _ _) e⟩
  | endSpine _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => endSpine_kept (h.good nm a) _ _) e⟩
  | openTyped _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => openTyped_kept (h.good nm a) _ _ _ _ _ _) e⟩
  | openType _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => openType_kept (h.good nm a) _ _ _ _) e⟩
  | lambdaTyped _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => lambdaTyped_kept h.wf (h.good nm a) _ _ _ _ _) e⟩
  | forAllTyped _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => forAllTyped_kept h.wf (h.good nm a) _ _ _ _ _ _) e⟩
  | letTyped _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => letTyped_kept h.wf (h.good nm a) _ _ _ _ _ _ _) e⟩
  | turnRound _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => turnRound_kept (h.good nm a) _) e⟩
  | equalReduced _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalReduced_kept (h.good nm a) h.wf _ _ _ _ _) e⟩
  | equalSorts _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalSorts_kept (h.good nm a) _ _ _ _) e⟩
  | equalLevels _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalLevels_kept (h.good nm a) _ _ _ _ _) e⟩
  | equalConstants _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalConstants_kept (h.good nm a) _ _ _) e⟩
  | equalApplications _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalApplications_kept (h.good nm a) _ _ _ _) e⟩
  | equalProjections _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalProjections_kept (h.good nm a) _ _ _) e⟩
  | openEqual _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => openEqual_kept h.wf (h.good nm a) _ _ _ _ _ _ _ _ _ _) e⟩
  | equalBinders _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalBinders_kept h.wf (h.good nm a) _ _ _ _ _ _) e⟩
  | equalByEta _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalByEta_kept h.wf (h.good nm a) _ _ _ _ _ _ _ _ _ _ _ _) e⟩
  | equalProofs _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalProofs_kept (h.good nm a) h.wf _ _ _ _ _ _ _ _) e⟩
  | equalNumbers _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalNumbers_kept (h.good nm a) _ _) e⟩
  | equalSuccessors _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalSuccessors_kept (h.good nm a) _ _ _ _) e⟩
  | zeroIsLeast _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => zeroIsLeast_kept (h.good nm a) _ _ _ _) e⟩
  | levelAtMostItself _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => levelAtMostItself_kept (h.good nm a) _ _ _) e⟩
  | successorAtMost _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => successorAtMost_kept (h.good nm a) _ _ _) e⟩
  | maximumAtMost _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => maximumAtMost_kept (h.good nm a) _ _ _) e⟩
  | atMostMaximum _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => atMostMaximum_kept (h.good nm a) _ _ _) e⟩
  | vanishingMaximum _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => vanishingMaximum_kept (h.good nm a) _ _ _) e⟩
  | assumed _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => assumed_kept (h.good nm a) _ _ _ _) e⟩
  | atMostByZero _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => atMostByZero_kept (h.good nm a) _ _) e⟩
  | eitherWay _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => eitherWay_kept (h.good nm a) _ _) e⟩
  | recursorIs _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (recursorIs_joined h _ _ _) e⟩
  | constructorIs _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (constructorIs_joined h _ _ _ _) e⟩
  | ruleIs _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (ruleIs_joined h _ _ _ _ _ _ _) e⟩
  | ruleLevelsAre _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (ruleLevelsAre_joined h _ _ _ _) e⟩
  | learnProjections _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (learnProjections_joined h _ _) e⟩
  | projectionsAre _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (projectionsAre_joined h _ _ _ _ _) e⟩
  | fieldIs _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (fieldIs_joined h _ _ _) e⟩
  | equalLast _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalLast_kept (h.good nm a) _ _ _ _) e⟩
  | fits _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => fits_kept (h.good nm a) h.wf _ _ _ _ _ _ _ _ _ _ _) e⟩
  | recurse _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => recurse_kept (h.good nm a) h.wf _ _ _ _ _ _ _ _ _ _ _) e⟩
  | becomesConstructor _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => becomesConstructor_kept (h.good nm a) h.wf _ _ _ _ _ _ _ _ _ _) e⟩
  | becomesExpanded _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => becomesExpanded_kept h.wf (h.good nm a) _ _ _ _ _ _ _) e⟩
  | equalByFields _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalByFields_kept h.wf (h.good nm a) _ _ _ _ _ _ _ _ _) e⟩
  | equalUnits _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => equalUnits_kept h.wf (h.good nm a) _ _ _ _ _ _ _ _ _) e⟩
  | project _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => project_kept h.wf (h.good nm a) _ _ _ _ _ _) e⟩
  | projectionTyped _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => projectionTyped_kept h.wf (h.good nm a) _ _ _ _ _ _ _ _ _ _ _) e⟩
  | openConstructor _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => openConstructor_kept (h.good nm a) _ _) e⟩
  | openParameter _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => openParameter_kept (h.good nm a) _ _ _) e⟩
  | openFields _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => openFields_kept (h.good nm a) _ _) e⟩
  | passField _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => passField_kept (h.good nm a) _ _ _ _ _) e⟩
  | givesProof _ e ih => obtain ⟨E, h⟩ := ih; exact ⟨E, answered (h.rule fun nm a => givesProof_kept (h.good nm a) _ _ _ _) e⟩
end Allegro
