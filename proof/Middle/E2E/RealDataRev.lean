import Middle.E2E.RealDataCmd

/-!
# Two more typed programs: the reverse of a list, and the exchange of the components of a pair

* `revL_total`: `List Nat → List Nat` with an accumulator, so the recursion on the list gives a function.
* `swapN_total`: `Nat × Bool → Bool × Nat`.
-/

set_option autoImplicit false

namespace KleeneReal.DataRev
open Lean

/-! ## The reverse of a list -/

/-- The program. -/
noncomputable def revL : List ℕ → List ℕ := fun l =>
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun a => a) (fun x _ r a => r (List.cons x a)) l List.nil

theorem revL_eq (l : List ℕ) : revL l = l.reverse := by
  have h : ∀ (l a : List ℕ), (List.rec (motive := fun _ => List ℕ → List ℕ) (fun a => a) (fun x _ r a => r (List.cons x a)) l : List ℕ → List ℕ) a =
      l.reverse ++ a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons x l ih => intro a; show (List.rec _ _ l : List ℕ → List ℕ) (x :: a) = _; rw [ih]; simp
  show (List.rec _ _ l : List ℕ → List ℕ) List.nil = _
  rw [h, List.append_nil]

#realize rv := revL

abbrev src : List ℕ → Lean.Expr := DTy.srcE (.list .nat)

mutual
/-- The value of the recursor: a function of the accumulator. -/
def V (l : List ℕ) : Lean.Expr := .lam `a (DTy.tyE (.list .nat)) (body l) .default
termination_by (l.length, 1)
/-- Its body. -/
def body : List ℕ → Lean.Expr
  | .nil => .bvar 0
  | .cons x l => .app (V l) (consE DTy.nat.tyE (.lit (.natVal x)) (.bvar 0))
termination_by l => (l.length, 0)
end

theorem V_eq (l : List ℕ) : V l = .lam `a (DTy.tyE (.list .nat)) (body l) .default := by rw [V]
theorem body_nil : body .nil = .bvar 0 := by rw [body]
theorem body_cons (x : ℕ) (l : List ℕ) : body (x :: l) = .app (V l) (consE DTy.nat.tyE (.lit (.natVal x)) (.bvar 0)) := by rw [body]

theorem V_lift (l : List ℕ) : ∀ s d : ℕ, (V l).liftLooseBVars' s d = V l := by
  induction l with
  | nil => intro s d; simp [V_eq, body_nil, Lean.Expr.liftLooseBVars', DTy.tyE]
  | cons x l ih => intro s d; rw [V_eq, body_cons]; simp [Lean.Expr.liftLooseBVars', DTy.tyE, ih]

theorem V_inst (l : List ℕ) : ∀ (a : Lean.Expr) (d : ℕ), (V l).instantiate1' a d = V l := by
  induction l with
  | nil => intro a d; simp [V_eq, body_nil, Lean.Expr.instantiate1', DTy.tyE]
  | cons x l ih => intro a d; rw [V_eq, body_cons]; simp [Lean.Expr.instantiate1', DTy.tyE, ih]

theorem hc : listCtorsOK rv_P = true := by krfl
theorem hT : Runs rv_P DTy.nat.tyE DTy.nat.tyE := .of_eval (n := 10) (by krfl)

theorem src_runs (l : List ℕ) : Runs rv_P (src l) (src l) := listE_runs hc hT (fun k => .lit k) l

theorem V_lam (l : List ℕ) : Runs rv_P (V l) (V l) := by rw [V_eq]; exact .lam _ _ _ _

/-- The body at an accumulator. -/
theorem body_run (l : List ℕ) : ∀ a : List ℕ, Runs rv_P ((body l).instantiate1' (src a)) (src (l.reverse ++ a)) := by
  induction l with
  | nil =>
    intro a
    rw [body_nil]
    show Runs _ ((src a).liftLooseBVars' 0 0) _
    rw [(DTy.srcE_val (.list .nat) a).lift]
    exact src_runs a
  | cons x l ih =>
    intro a
    rw [body_cons]
    show Runs _ (.app ((V l).instantiate1' (src a) 0) (consE _ _ ((src a).liftLooseBVars' 0 0))) _
    rw [V_inst, (DTy.srcE_val (.list .nat) a).lift, List.reverse_cons, List.append_assoc, V_eq]
    exact Runs.beta (src_runs (x :: a)) (ih (x :: a))

/-- **The source semantics computes `revL`**, by induction on the list. -/
theorem revL_run : RunsToD rv_P ``revL (.list .nat) (.list .nat) revL := by
  have hP : listRecB rv_P = true := by krfl
  refine ⟨by krfl, fun l => ⟨src (revL l), ?_, DTy.srcE_val (.list .nat) _⟩, .of_plain rfl, .of_plain rfl⟩
  refine Runs.unfold rfl rfl rfl (src_runs l) ?_
  show Runs _ (.app (.app _ ((src l).liftLooseBVars' 0 0)) (nilE DTy.nat.tyE)) _
  rw [(DTy.srcE_val (.list .nat) l).lift, revL_eq]
  have hb := body_run l .nil
  rw [List.append_nil] at hb
  refine Runs.appOver (n := `a) (A := DTy.tyE (.list .nat)) (bi := .default) (ar := 5) rfl (by krfl) (show 5 < 6 by decide) ?_ (src_runs .nil) hb
  rw [← V_eq]
  refine Runs.listRec hP _ hT _ (fun k => .lit k) (.lam _ _ _ _) (.lam _ _ _ _) (.lam _ _ _ _) (.lam _ _ _ _) V ?_ (fun x l => ?_) l
  · rw [V_eq, body_nil]; exact .lam _ _ _ _
  · refine Runs.beta₃ (.lit x) (src_runs l) (V_lam l) rfl rfl ?_
    show Runs _ (.lam _ _ (.app ((V l).liftLooseBVars' 0 1) _) _) _
    rw [V_lift, V_eq (x :: l), body_cons]
    exact .lam _ _ _ _

/-- **The emitted code of `revL` computes `revL`.** -/
theorem revL_total [PureVeir.Proof.RcMain.Free.LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    EmitsD rv_P rv_out (.list .nat) (.list .nat) revL := rv_code hm hi revL_run

/-! ## Pairs -/

/-- The program. -/
def swapN : ℕ × Bool → Bool × ℕ := fun p => (p.2, p.1)

#realize sw := swapN

theorem swapN_run : RunsToD sw_P ``swapN (.prod .nat .bool) (.prod .bool .nat) swapN := by
  refine ⟨by krfl, fun p => ?_, .of_plain rfl, .of_plain rfl⟩
  obtain ⟨n, b⟩ := p
  cases b
  · exact ⟨_, .of_eval (n := 50) (by krfl), _, _, rfl, rfl, .lit n⟩
  · exact ⟨_, .of_eval (n := 50) (by krfl), _, _, rfl, rfl, .lit n⟩

/-- **The emitted code of `swapN` computes `swapN`**, the exchange of the components of a pair. The output of the eraser does not declare `Nat` and `Bool`;
`sw_out` has their declarations in addition. -/
theorem swapN_total [PureVeir.Proof.RcMain.Free.LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    EmitsD sw_P sw_out (.prod .nat .bool) (.prod .bool .nat) swapN := sw_code hm hi swapN_run

end KleeneReal.DataRev
