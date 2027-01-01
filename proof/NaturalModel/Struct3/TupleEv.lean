import NaturalModel.Struct3.SK.GenRecAll

set_option autoImplicit false

/-!
# Tuples in λ□ without a declared inductive

The tuple of `a₁ … a_k` is `λ sel. sel a₁ … a_k` (`tupV`), its `f`-th component is its application
to `projT k f = λ x₁ … x_k. x_f`. The term `tupF k` applied to `k` arguments evaluates to the tuple
of their values (`ev_tupF`); a tuple applied to `projT k f` evaluates to the `f`-th component
(`ev_tupV_proj`), and so does `□`, to `□` (`ev_box_proj`). The last fact is the reason for this
encoding: a block that is a proposition at some universe levels and a type at others has one
erasure for all of them.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev final_box)
open NaturalModel.Struct3.NatI (csubst_cl)

variable {ρ : RParams}

/-- `λ x₁ … x_k. λ sel. sel x₁ … x_k`. -/
def tupF (k : Nat) : LBTerm :=
  lams k (lams 1 (mkApps (.bvar 0) (List.ofFn fun f : Fin k => .bvar (1 + k - 1 - f))))

/-- `λ sel. sel w₁ … w_k`. -/
def tupV {k : Nat} (ws : Fin k → LBTerm) : LBTerm :=
  lams 1 (mkApps (.bvar 0) (List.ofFn ws))

/-- `λ x₁ … x_k. x_f`. -/
def projT (k f : Nat) : LBTerm := lams k (.bvar (k - 1 - f))

theorem closedn_tupF (k : Nat) : closedn 0 (tupF k) = true := by
  refine closedn_lamsJ k 0 (closedn_lamsJ 1 _ (closedn_mkAppsJ ?_ ?_))
  · simp only [closedn, decide_eq_true_eq]; omega
  · intro a ha
    obtain ⟨f, rfl⟩ := List.mem_ofFn.1 ha
    simp only [closedn, decide_eq_true_eq]; omega

theorem closedn_projT {k : Nat} (f : Fin k) : closedn 0 (projT k f) = true := by
  refine closedn_lamsJ k 0 ?_
  have := f.isLt
  simp only [closedn, decide_eq_true_eq]; omega

/-- A projection is a value. -/
theorem val_projT {k : Nat} (f : Fin k) : Val ρ (projT k f) := by
  refine ⟨?_, closedn_projT f⟩
  cases k with
  | zero => exact f.elim0
  | succ k => exact NaturalModel.SetModel.Real.final_lambda ρ _ _

/-- A tuple of closed terms is a value. -/
theorem val_tupV {k : Nat} {ws : Fin k → LBTerm} (hws : ∀ i, closedn 0 (ws i) = true) :
    Val ρ (tupV ws) := by
  refine ⟨NaturalModel.SetModel.Real.final_lambda ρ _ _, closedn_lamsJ 1 0 (closedn_mkAppsJ ?_ ?_)⟩
  · simp [closedn]
  · intro a ha
    obtain ⟨f, rfl⟩ := List.mem_ofFn.1 ha
    exact TargetLift.closedn_mono _ 0 _ (hws f) (Nat.zero_le _)

/-- Applying `n + 1` binders to evaluating arguments with closed values: a result of the body with
the values substituted is a result of the application. -/
theorem ev_lams_substl : ∀ (n : Nat) (xs vs : Fin (n + 1) → LBTerm), (∀ i, Ev ρ (xs i) (vs i)) →
    (∀ i, closedn 0 (vs i) = true) → ∀ {b r f : LBTerm}, Ev ρ f (lams (n + 1) b) →
      Ev ρ (substl (List.ofFn vs).reverse b) r → Ev ρ (mkApps f (List.ofFn xs)) r
  | 0, xs, vs, hxs, _, b, r, f, hf, hr => by
    simp only [List.ofFn_succ, List.ofFn_zero, mkApps]
    exact Ev.beta hf (hxs 0) hr
  | n + 1, xs, vs, hxs, hvs, b, r, f, hf, hr => by
    rw [List.ofFn_succ, mkApps]
    refine ev_lams_substl n (fun i => xs i.succ) (fun i => vs i.succ) (fun i => hxs _)
      (fun i => hvs _) (b := csubst (vs 0) (n + 1) b) ?_ ?_
    · refine Ev.beta hf (hxs 0) ?_
      rw [csubst_lams, Nat.zero_add]
      exact .atom rfl
    · have hσ : ∀ a ∈ (List.ofFn fun i : Fin (n + 1) => vs i.succ).reverse,
          closedn 0 a = true := by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 ha)
        exact hvs _
      have e := TargetSubst.csubst_substl (hvs 0) _ b hσ
      rw [List.length_reverse, List.length_ofFn] at e
      rw [← e]
      rw [List.ofFn_succ, List.reverse_cons] at hr
      unfold substl at hr ⊢
      rw [List.foldl_append] at hr
      exact hr

/-- **`tupF` applied to arguments evaluates to the tuple of their values.** -/
theorem ev_tupF {k : Nat} {xs ws : Fin k → LBTerm} (hxs : ∀ i, Ev ρ (xs i) (ws i))
    (hws : ∀ i, Val ρ (ws i)) : Ev ρ (mkApps (tupF k) (List.ofFn xs)) (tupV ws) := by
  cases k with
  | zero =>
    simp only [tupF, tupV, lams, List.ofFn_zero, mkApps]
    exact .atom rfl
  | succ k =>
    refine ev_lams_substl k xs ws hxs (fun i => (hws i).2)
      (b := lams 1 (mkApps (.bvar 0) (List.ofFn fun f : Fin (k + 1) => .bvar (1 + (k + 1) - 1 - f))))
      (.atom rfl) ?_
    have e := substl_brG (N := 1) (h := 0) Nat.one_pos (k + 1) ws List.nil (fun i => (hws i).2)
      (by simp)
    simp only [List.append_nil] at e
    rw [e]
    exact .atom rfl

/-- **A component of a tuple.** -/
theorem ev_tupV_proj {k : Nat} {ws : Fin k → LBTerm} (hws : ∀ i, Val ρ (ws i)) (f : Fin k) :
    Ev ρ (.app (tupV ws) (projT k f)) (ws f) := by
  have hp : Ev ρ (projT k f) (projT k f) := (val_projT f).1.1
  refine Ev.beta (val_tupV fun i => (hws i).2).1.1 hp ?_
  have e : csubst (projT k f) 0 (mkApps (.bvar 0) (List.ofFn ws)) =
      mkApps (projT k f) (List.ofFn ws) := by
    rw [csubst_mkAppsG, List.map_congr_left (g := id) fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact csubst_cl (hws i).2 _, List.map_id]
    simp [csubst]
  simp only [lams]
  rw [e]
  exact ev_lams_bvar (ws := List.nil) (by simp) k ws ws (fun i => (hws i).1.1) (fun i => (hws i).2)
    f (hws f).1.1 hp

/-- **A component of `□` is `□`.** -/
theorem ev_box_proj {k : Nat} (f : Fin k) : Ev ρ (.app .box (projT k f)) .box :=
  Ev.box (final_box ρ).1 (val_projT f).1.1

/-- An application may be replaced at its head by a term with at least the same results. -/
theorem ev_mkApps_head : ∀ (as : List LBTerm) {g g' : LBTerm}, (∀ r, Ev ρ g r → Ev ρ g' r) →
    ∀ {r : LBTerm}, Ev ρ (mkApps g as) r → Ev ρ (mkApps g' as) r
  | [], _, _, h, _, hr => h _ hr
  | a :: as, g, g', h, r, hr => by
    have H := NaturalModel.SetModel.Real.evalHyps_holds (ρ := ρ)
    simp only [mkApps] at hr ⊢
    refine ev_mkApps_head as (g := .app g a) (fun s hs => ?_) hr
    obtain ⟨wf, wa, hf, ha, happ⟩ := (H.appSplit _ _ _).1 hs
    exact (H.appSplit _ _ _).2 ⟨wf, wa, h _ hf, ha, happ⟩

/-- **Arguments may be replaced by their values** in an application. -/
theorem ev_mkApps_args : ∀ {k : Nat} {xs ws : Fin k → LBTerm} (_ : ∀ i, Ev ρ (xs i) (ws i))
    (_ : ∀ i, Val ρ (ws i)) {f r : LBTerm}, Ev ρ (mkApps f (List.ofFn ws)) r →
      Ev ρ (mkApps f (List.ofFn xs)) r
  | 0, _, _, _, _, _, _, h => by simpa only [List.ofFn_zero] using h
  | k + 1, xs, ws, hxs, hws, f, r, h => by
    have H := NaturalModel.SetModel.Real.evalHyps_holds (ρ := ρ)
    rw [List.ofFn_succ, mkApps] at h ⊢
    have h' := ev_mkApps_args (xs := fun i => xs i.succ) (ws := fun i => ws i.succ)
      (fun i => hxs _) (fun i => hws _) h
    refine ev_mkApps_head _ (fun s hs => ?_) h'
    obtain ⟨wf, wa, hf, ha, happ⟩ := (H.appSplit _ _ _).1 hs
    obtain rfl := (hws 0).1.2 _ ha
    exact (H.appSplit _ _ _).2 ⟨wf, _, hf, hxs 0, happ⟩

end NaturalModel.Struct3.SK.GP
