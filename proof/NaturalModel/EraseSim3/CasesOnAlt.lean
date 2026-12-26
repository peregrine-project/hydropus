import NaturalModel.EraseSim3.CasesOnMain

/-!
# The alternatives' premise of `erase_sim_casesTop` from the term relation

An alternative `λ fs. body` (`k ≥ 1` binders) translates to `k` Metalean λs;
its erasure is a λ□ value `λ^k. X`, and applied to related field values it computes `X` at
those values. `sd_lamCtx`: related field values form an `SD`-related substitution of
`lamCtx k`. `halt_of_lams`: the premise of `erase_sim_casesTop` for this alternative
follows from `ORelD (lamCtx k) bL` of the body's translations (the term lemma's conclusion on
the branch body).
-/

namespace NaturalModel.EraseSim3

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations}
  {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem lamCtx_length {ℓ : Nat} : ∀ n, (lamCtx (ζ := ζ) ℓ n).length = n
  | 0 => rfl
  | n + 1 => by simp [lamCtx, MLCtx.pushLam, lamCtx_length n]

/-- Related field values form an `SD`-related substitution of `lamCtx k`. -/
theorem sd_lamCtx {Ep : ErParams ζ} {ℓ j k : Nat} {xs ys : List LBTerm}
    (hxy : VRels fl lenv j xs ys) (hxl : xs.length = k) :
    SD fl lenv Ep (lamCtx (ζ := ζ) ℓ k) j xs.reverse ys.reverse := by
  have hyl : ys.length = k := by rw [← hxy.length_eq, hxl]
  have hx : ∀ x ∈ xs, closedn 0 x = true ∧ LBEval fl lenv x x := by
    intro x hx
    obtain ⟨y, h⟩ := forall₂_mem_left hxy x hx
    exact ⟨h.1, h.2.2.1⟩
  have hy := vrels_right hxy
  refine ⟨by simp [lamCtx_length, hxl], fun t ht => hx t (List.mem_reverse.mp ht),
    by simp [hyl], fun t ht => (hy t (List.mem_reverse.mp ht)).1, ?_⟩
  intro i d hi hd
  rw [findB_lamCtx] at hd
  have hik : i < k := by simp [hxl] at hi; exact hi
  simp only [hik, dite_true, Option.some.injEq] at hd
  subst hd
  have hyc : ∀ t ∈ ys.reverse, closedn 0 t = true := fun t ht => (hy t (List.mem_reverse.mp ht)).1
  have he : erG Ep (Metalean.Expr.var (ζ := ζ) (ℓ := ℓ) (n := k) ⟨k - 1 - i, by omega⟩) = .bvar i := by
    show LBTerm.bvar (k - 1 - (k - 1 - i)) = _
    congr 1; omega
  rw [he, substl_bvar _ _ hyc (by simp [hyl]; omega)]
  have hxi : xs.reverse[i] = xs[k - 1 - i]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  have hyi : ys.reverse[i]'(by simp [hyl]; omega) = ys[k - 1 - i]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [hxi, hyi]
  have h := List.forall₂_iff_get.mp hxy
  have hr := h.2 (k - 1 - i) (by omega) (by omega)
  exact cr_of_vrel hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2

/-- **The alternatives' premise of `erase_sim_casesTop`** for an alternative with `k ≥ 1` λs. -/
theorem halt_of_lams {Ep : ErParams ζ} (hc : Ep.Closed) (hcl : LenvClosed lenv)
    (hfl : fl.with_constructor_as_block = false) {k : Nat} (hk : 0 < k) {alt body : Expr}
    (hpeel : peelLams k alt = some body) {bL : LBTerm}
    (IH : ∀ m (_ : m = k) (Γ' : Metalean.Ctx ζ lps.length 0 m) (b' : Metalean.Expr ζ lps.length m),
      TrM E B lps Γ' (lamCtx lps.length m) body b' → ORelD fl lenv Ep (lamCtx lps.length m) bL b')
    {ta : Metalean.Expr ζ lps.length 0} (hta : TrM E B lps .nil List.nil alt ta)
    {altV : LBTerm} (hv : LBEval fl lenv (erG Ep ta) altV) {j : Nat} {xs ys : List LBTerm}
    (hxy : VRels fl lenv j xs ys) (hxl : xs.length = k) :
    CR fl lenv j (substl xs.reverse bL) (mkApps altV ys) := by
  obtain ⟨m, hm, Γ', b', hb', he⟩ := trM_peelLams Ep k 0 hpeel hta
  have hm' : m = k := by omega
  have hO := IH m hm' Γ' b' hb'
  subst hm'
  rw [he] at hv
  have hval : altV = lams m (erG Ep b') := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [lams_succ] at hv ⊢
    exact Test.LBEval.deterministic hv (.atom rfl)
  subst hval
  have hyl : ys.length = m := by rw [← hxy.length_eq, hxl]
  have hy := vrels_right hxy
  have := cr_lamsApp (fl := fl) (lenv := lenv) (j := j) (l := substl xs.reverse bL)
    (X := erG Ep b') (as := ys) hcl hfl (fun y hy' => (hy y hy').1)
    (by intro h; rw [h] at hyl; simp at hyl; omega) (by rw [hyl]; exact erG_closed hc b') (by
      intro vs hvs
      rw [forall₂_vals_eq (fun e he => (hy e he).2) hvs]
      exact hO.2 j xs.reverse ys.reverse (sd_lamCtx hxy hxl))
  rw [hyl] at this
  exact this

/-- **The alternatives' premise for an η-expanded alternative** (one binder):
the branch body erases `e↑ #0`; the alternative's erased translation is a value in zero steps
(a λ, a fixpoint, a constructor or `□`). -/
theorem halt_of_intro {Ep : ErParams ζ} (hc : Ep.Closed) (hE : EpLift Ep)
    {e : Expr} {bL : LBTerm} (hns : ¬ SpecialHead B (e.liftLooseBVars' 0 1))
    (IH : ∀ (Γ' : Metalean.Ctx ζ lps.length 0 1) (b' : Metalean.Expr ζ lps.length 1),
      TrM E B lps Γ' (lamCtx lps.length 1) (.app (e.liftLooseBVars' 0 1) (.bvar 0)) b' →
      ORelD fl lenv Ep (lamCtx lps.length 1) bL b')
    {ta : Metalean.Expr ζ lps.length 0} (hta : TrM E B lps .nil List.nil e ta)
    (h0 : LBEvalN fl lenv (erG Ep ta) (erG Ep ta) 0)
    {altV : LBTerm} (hv : LBEval fl lenv (erG Ep ta) altV) {j : Nat} {xs ys : List LBTerm}
    (hxy : VRels fl lenv j xs ys) (hxl : xs.length = 1) :
    CR fl lenv j (substl xs.reverse bL) (mkApps altV ys) := by
  obtain rfl : altV = erG Ep ta := Test.LBEval.deterministic hv h0.toEval
  have hb : TrM E B lps (Metalean.Ctx.nil.snoc (Metalean.Expr.sort .zero)) (lamCtx lps.length 1)
      (.app (e.liftLooseBVars' 0 1) (.bvar 0)) (.app ta.wk (.var ⟨0, by omega⟩)) := by
    refine .app hns (TrM.weakBV hta) (.bvar ?_)
    rw [findB_lamCtx]; rfl
  have hO := IH _ _ hb
  have hS := hO.2 j xs.reverse ys.reverse (sd_lamCtx hxy hxl)
  obtain ⟨y, rfl⟩ : ∃ y, ys = [y] := by
    have hyl : ys.length = 1 := by rw [← hxy.length_eq, hxl]
    match ys, hyl with
    | [y], _ => exact ⟨y, rfl⟩
  have hcl0 := erG_closed hc ta
  have he : substl ([y].reverse) (erG Ep (Metalean.Expr.app ta.wk (.var ⟨0, by omega⟩))) =
      .app (erG Ep ta) y := by
    show substl [y] (LBTerm.app (erG Ep ta.wk) (.bvar (1 - 1 - 0))) = _
    rw [erG_wk hE, TargetLift.lbLift_closedn 1 _ 0 hcl0, substl_app, substl_closed _ _ hcl0]
    rfl
  rw [he] at hS
  simpa [mkApps] using hS

end NaturalModel.EraseSim3
