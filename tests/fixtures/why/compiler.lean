/-! An unfinished project for the tests of `--why`: a compiler for sums and products. -/
set_option autoImplicit false

inductive Term where
  | num (n : Nat)
  | add (a b : Term)
  | mul (a b : Term)

inductive Instr where
  | push (n : Nat)
  | add
  | mul

noncomputable def eval (t : Term) : Nat := Term.rec id (fun _ _ x y => x + y) (fun _ _ x y => x * y) t

noncomputable def size (t : Term) : Nat := Term.rec (fun _ => 1) (fun _ _ x y => x + y) (fun _ _ x y => x + y) t

noncomputable def step (i : Instr) (s : List Nat) : List Nat :=
  Instr.rec (fun n => n :: s)
    (List.rec [] (fun x r _ => List.rec [] (fun y r _ => (y + x) :: r) r) s)
    (List.rec [] (fun x r _ => List.rec [] (fun y r _ => (y * x) :: r) r) s) i

noncomputable def run (p : List Instr) : List Nat → List Nat := List.rec id (fun i _ r s => r (step i s)) p

noncomputable def compile (t : Term) : List Instr :=
  Term.rec (fun n => [.push n]) (fun _ _ p q => p.append (q.append [.add])) (fun _ _ p q => p.append (q.append [.mul])) t

/-- Not written yet, so whatever is said about it rests on that. -/
noncomputable def simplify : Term → Term := sorryAx _ false

theorem size_pos (t : Term) : 0 < size t := sorryAx _ false

theorem size_ne_zero (t : Term) : size t ≠ 0 := fun h => Nat.lt_irrefl 0 (h ▸ size_pos t)

theorem size_left (a b : Term) : size a < size (.add a b) := Nat.lt_add_of_pos_right (size_pos b)

theorem size_right (a b : Term) : size b < size (.add a b) := Nat.lt_add_of_pos_left (size_pos a)

theorem run_append (p q : List Instr) (s : List Nat) : run (p.append q) s = run q (run p s) := sorryAx _ false

theorem compile_run (t : Term) : (s : List Nat) → run (compile t) s = eval t :: s := by
  induction t with
  | num n => exact fun _ => rfl
  | add a b ha hb =>
    intro s
    refine (run_append _ _ s).trans ((run_append _ _ _).trans ?_)
    show run [.add] (run (compile b) (run (compile a) s)) = _
    rw [ha, hb]; rfl
  | mul a b ha hb =>
    intro s
    refine (run_append _ _ s).trans ((run_append _ _ _).trans ?_)
    show run [.mul] (run (compile b) (run (compile a) s)) = _
    rw [ha, hb]; rfl

theorem compile_correct (t : Term) : run (compile t) [] = [eval t] := compile_run t []

theorem compile_head (t : Term) : (run (compile t) []).head? = some (eval t) := by rw [compile_correct]; rfl

theorem compile_sound (a b : Term) (h : compile a = compile b) : eval a = eval b := by
  have e := (compile_correct a).symm.trans (h ▸ compile_correct b)
  exact List.cons.inj e |>.1

theorem compile_not_nil (t : Term) : compile t ≠ [] := fun h => by
  have e : run [] [] = [eval t] := h ▸ compile_correct t
  exact List.noConfusion rfl (heq_of_eq e)

theorem mul_comm_eval (a b : Term) : eval (.mul a b) = eval (.mul b a) := Nat.mul_comm (eval a) (eval b)

theorem simplify_eval (t : Term) : eval (simplify t) = eval t := sorryAx _ false

theorem simplify_congr (a b : Term) (h : a = b) : simplify a = simplify b := h ▸ rfl

theorem simplify_correct (t : Term) : run (compile (simplify t)) [] = [eval t] := by
  rw [compile_correct, simplify_eval]

/-- Half done: the case that is left also uses `size_pos`. -/
theorem size_two (a b : Term) : 2 ≤ size (.mul a b) :=
  Nat.le_trans (Nat.succ_le_succ (size_pos a)) (sorryAx _ false)

theorem size_three (a b c : Term) : 2 < size (.mul a (.mul b c)) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.add_le_add (size_pos a) (size_two b c))
