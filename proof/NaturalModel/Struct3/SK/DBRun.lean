import NaturalModel.Struct3.SK.DBProg

open Metalean.OldSet

/-!
# A program that uses the field of `D.step`

`tD := D.rec (motive := fun _ _ => B) B.t (fun b d ih => b) (D.step B.f D.base)` at the index `B.f`
in `EBD`. Its erasure applies the λ□ fixpoint `recHD` to `step B.f base`; the minor premise returns
the field, after the recursive call at `base` has run. It evaluates to `construct iidB 0 []`, and
with `adequacy_BD`, `⟦tD⟧ = ⟦B.f⟧` (`accept_tD`). Every hypothesis is discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.DB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)

universe u

/-- `D b` with `b` the last variable. -/
abbrev dLast {n : Nat} : Expr ζBD 0 (n + 1) := .ind ηDD 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)]

/-- The motive `fun (b : B) (_ : D b) => B`. -/
def motD {n : Nat} : Expr ζBD 0 n := .lam (mB ηBD) (.lam dLast (mB ηBD))

/-- The minor premise of `step`: `fun b d ih => b`. -/
def stepMinD {n : Nat} : Expr ζBD 0 n :=
  .lam (mB ηBD) (.lam (mD ηDD (.var (Fin.last n)))
    (.lam (ihD (motD : Expr ζBD 0 n)) (.var ⟨n, by omega⟩)))

/-- The major premise `D.step B.f D.base`. -/
def majD : Expr ζBD 0 0 := mStepD ηDD (mF ηBD) (mBaseD ηDD)

/-- **The program.** -/
def tD : Expr ζBD 0 0 := .recr ηDD 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motD)
  (fun _ => ![mT ηBD, stepMinD]) ![mF ηBD] majD

section Typing
variable {n : Nat} {Γ : Ctx ζBD 0 0 n}

theorem hBD : EBD[Γ] ⊢ mB ηBD : .sort (.succ .zero) := indB_typed hbBD

theorem mB_instD (a : Expr ζBD 0 n) : (mB ηBD : Expr ζBD 0 (n + 1)).inst a = mB ηBD := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem motD_wk : (motD : Expr ζBD 0 n).wk = motD := by
  simp [motD, dLast, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff]

variable (hΓ : EBD[Γ] ⊢ ok)
include hΓ

theorem hdLast : EBD[Γ.snoc (mB ηBD)] ⊢ (dLast : Expr ζBD 0 (n + 1)) : .sort (.succ .zero) := by
  have hv0 : EBD[Γ.snoc (mB ηBD)] ⊢ (.var (Fin.last n) : Expr ζBD 0 (n + 1)) : mB ηBD := by
    refine var_of_get (hΓ.snoc ⟨_, hBD⟩) (Fin.last n) ?_
    simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
  exact indD_typed hdBD hv0

theorem motD_typed : EBD[Γ] ⊢ (motD : Expr ζBD 0 n) : motTyD ηBD ηDD (.succ .zero) := by
  have hin : EBD[Γ.snoc (mB ηBD)] ⊢ (.lam dLast (mB ηBD) : Expr ζBD 0 (n + 1)) :
      .forallE dLast (.sort (.succ .zero)) :=
    .lamDF (hdLast hΓ) .sortDF .sortDF hBD hBD
  exact .lamDF hBD (.forallEDF (hdLast hΓ) .sortDF .sortDF)
    (.forallEDF (hdLast hΓ) .sortDF .sortDF) hin hin

/-- `motD b v ≡ B`. -/
theorem motD_app2 {b v : Expr ζBD 0 n} (hb : EBD[Γ] ⊢ b : mB ηBD) (hv : EBD[Γ] ⊢ v : mD ηDD b) :
    EBD[Γ] ⊢ .app (.app motD b) v ≡ mB ηBD : .sort (.succ .zero) := by
  have hVb : EBD[Γ] ⊢ mD ηDD b : .sort (.succ .zero) := indD_typed hdBD hb
  have e1 : (Expr.lam dLast (mB ηBD) : Expr ζBD 0 (n + 1)).inst b = .lam (mD ηDD b) (mB ηBD) := by
    simp [Expr.inst, Expr.subst, mD, mB, funext_iff]
  have e2 : (Expr.forallE dLast (.sort (.succ .zero)) : Expr ζBD 0 (n + 1)).inst b =
      .forallE (mD ηDD b) (.sort (.succ .zero)) := by
    simp [Expr.inst, Expr.subst, mD, funext_iff]
  have hin : EBD[Γ.snoc (mB ηBD)] ⊢ (.lam dLast (mB ηBD) : Expr ζBD 0 (n + 1)) :
      .forallE dLast (.sort (.succ .zero)) :=
    .lamDF (hdLast hΓ) .sortDF .sortDF hBD hBD
  have hA := Defeq.beta (t := mB ηBD) (e' := .lam dLast (mB ηBD))
    (t' := .forallE dLast (.sort (.succ .zero))) hBD (.forallEDF (hdLast hΓ) .sortDF .sortDF) hin hb
    (by rw [e2]; exact .forallEDF hVb .sortDF .sortDF)
    (by rw [e1, e2]; exact .lamDF hVb .sortDF .sortDF hBD hBD)
  rw [e1, e2] at hA
  have hB := Defeq.appDF (t := mD ηDD b) (t' := .sort (.succ .zero)) hVb .sortDF hA hv
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  have hC := Defeq.beta (t := mD ηDD b) (e' := mB ηBD) (t' := .sort (.succ .zero)) hVb .sortDF hBD hv
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF) (by rw [mB_instD]; exact hBD)
  rw [mB_instD] at hC
  simp only [Expr.inst, Expr.subst] at hB hC
  exact hB.trans hC

theorem stepBodyD_typed : EBD[ΓD3 ηBD ηDD Γ (motD : Expr ζBD 0 n)] ⊢
    (.var ⟨n, by omega⟩ : Expr ζBD 0 (n + 3)) : codD ηDD (motD : Expr ζBD 0 n) := by
  have hm := motD_typed hΓ
  have hΓ3 := hΓD3 hdBD hbBD hΓ hm
  have hb3 := varB3_typed hdBD hbBD hΓ hm
  have hd3 := varD3_typed hdBD hbBD hΓ hm
  have h2 := motD_app2 hΓ3 hb3 (stepD_typed hdBD hbBD hb3 hd3)
  have hcod : codD ηDD (motD : Expr ζBD 0 n) =
      .app (.app motD (.var ⟨n, by omega⟩)) (mStepD ηDD (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩)) := by
    simp only [codD, motD_wk]
  rw [hcod]
  exact .defeqDF h2.symm hb3

theorem stepMinD_typed : EBD[Γ] ⊢ (stepMinD : Expr ζBD 0 n) : stepTyD ηBD ηDD (motD : Expr ζBD 0 n) := by
  have hm := motD_typed hΓ
  have hin3 : EBD[ΓD2 ηBD ηDD Γ] ⊢ (.lam (ihD (motD : Expr ζBD 0 n)) (.var ⟨n, by omega⟩) :
      Expr ζBD 0 (n + 2)) : .forallE (ihD motD) (codD ηDD motD) :=
    .lamDF (ihD_typed hdBD hbBD hΓ hm) (codD_typed hdBD hbBD hΓ hm) (codD_typed hdBD hbBD hΓ hm)
      (stepBodyD_typed hΓ) (stepBodyD_typed hΓ)
  have hin2 : EBD[ΓD1 ηBD Γ] ⊢ (.lam (mD ηDD (.var (Fin.last n)))
      (.lam (ihD (motD : Expr ζBD 0 n)) (.var ⟨n, by omega⟩)) : Expr ζBD 0 (n + 1)) :
      .forallE (mD ηDD (.var (Fin.last n))) (.forallE (ihD motD) (codD ηDD motD)) :=
    .lamDF (hD1 hdBD hbBD hΓ) (piD3_typed hdBD hbBD hΓ hm) (piD3_typed hdBD hbBD hΓ hm) hin3 hin3
  exact .lamDF hBD (piD2_typed hdBD hbBD hΓ hm) (piD2_typed hdBD hbBD hΓ hm) hin2 hin2

end Typing

theorem hFD0 : EBD[(.nil : Ctx ζBD 0 0 0)] ⊢ (mF ηBD : Expr ζBD 0 0) : mB ηBD :=
  ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
    (recFds := Fin.elim0) (is := Fin.elim0) hbBD

theorem hTD0 : EBD[(.nil : Ctx ζBD 0 0 0)] ⊢ (mT ηBD : Expr ζBD 0 0) : mB ηBD :=
  ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
    (recFds := Fin.elim0) (is := Fin.elim0) hbBD

theorem majD_typed : EBD[(.nil : Ctx ζBD 0 0 0)] ⊢ majD : mD ηDD (mF ηBD) :=
  stepD_typed hdBD hbBD hFD0 (baseD_typed hdBD hbBD)

theorem tD_typed : EBD[.nil] ⊢ tD : mB ηBD := by
  have hfull := motD_app2 .nil hFD0 majD_typed
  have hres : EBD[.nil] ⊢ Inductive.motiveResult ((fun _ => motD) 0)
      (![mF ηBD] : Fin 1 → Expr ζBD 0 0) majD : .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero]
    exact hfull.left
  have h := Defeq.recrDF (E := EBD) (Γ := .nil) (η := ηDD) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
    (ms₁ := fun _ => motD) (ms₂ := fun _ => motD) (mins₁ := fun _ => ![mT ηBD, stepMinD])
    (mins₂ := fun _ => ![mT ηBD, stepMinD]) (is₁ := ![mF ηBD]) (is₂ := ![mF ηBD]) (maj₁ := majD)
    (maj₂ := majD)
    (by rw [hdBD]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h))
    (fun p => Fin.elim0 p) ?_ ?_ ?_ majD_typed hres
  · simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero] at h
    exact Defeq.defeqDF hfull h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_D hdBD]
    exact motD_typed .nil
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · refine typed_of_eq (.defeqDF (motD_app2 .nil hFD0 (baseD_typed hdBD hbBD)).symm hTD0) ?_
      exact (caseFnType_baseD hdBD (n := 0) (fun _ => (motD : Expr ζBD 0 0))).symm
    · exact typed_of_eq (stepMinD_typed .nil)
        (caseFnType_stepD hdBD (n := 0) (fun _ => (motD : Expr ζBD 0 0))).symm
    · exact absurd hc (by simp)
  · intro i; fin_cases i; rw [hdBD]
    exact typed_of_eq hFD0 (by nvsimp [mB, Inductive.indexType, Ctx.proj])

/-! ## Uses, erasure, run -/

theorem uses_tD : Uses (canonPf EBD) ABD Ctx.nil tD := by
  unfold tD
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · show Uses _ _ _ (mT ηBD); unfold mT; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · show Uses _ _ _ stepMinD
      unfold stepMinD
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; trivial
    · exact absurd hc (by simp)
  · unfold majD mStepD; rw [Uses]
    refine Or.inr ⟨trivial, fun f => ?_, fun f => ?_⟩
    · fin_cases f
      show Uses _ _ _ (mF ηBD)
      unfold mF; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · fin_cases f
      show Uses _ _ _ (mBaseD ηDD)
      unfold mBaseD; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfD_false {n : Nat} {Γ : Ctx ζBD 0 0 n} {e T : Expr ζBD 0 n} {l : Level 0}
    (hΓ : EBD[Γ] ⊢ ok) (he : EBD[Γ] ⊢ e : T) (hT : EBD[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EBD Γ e = false := by
  simpa using ((canonPf_ok wfBD) _ _ _ _ hΓ he hT).not.2 hl

/-- The erased minor premise of `step`: `λ b d ih. b`. -/
def svD : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon (.bvar 2)))

/-- The erasure of the program. -/
theorem tD_erase : erS EpBD (canonPf EBD) Ctx.nil tD =
    .app (.app (.app recHD (.construct iidB 1 List.nil)) svD)
      (stepV (.construct iidB 0 List.nil) (.construct iidD 0 List.nil)) := by
  have h0 : EBD[(Ctx.nil : Ctx ζBD 0 0 0)] ⊢ ok := .nil
  have hm := motD_typed h0
  have hp := pfD_false h0 tD_typed hBD (by simp)
  have hpT := pfD_false h0 hTD0 hBD (by simp)
  have hpF := pfD_false h0 hFD0 hBD (by simp)
  have hpM := pfD_false h0 majD_typed (indD_typed hdBD hFD0) (by simp)
  have hpB := pfD_false h0 (baseD_typed hdBD hbBD) (indD_typed hdBD hFD0) (by simp)
  have hpN := pfD_false h0 (stepMinD_typed h0) (piD1_typed hdBD hbBD h0 hm)
    (by simp [Level.eval_imax])
  have hΓ1 := hΓD1 hdBD hbBD h0
  have hΓ2 := hΓD2 hdBD hbBD h0
  have hΓ3 := hΓD3 hdBD hbBD h0 hm
  have hin3 : EBD[ΓD2 ηBD ηDD (Ctx.nil : Ctx ζBD 0 0 0)] ⊢
      (.lam (ihD (motD : Expr ζBD 0 0)) (.var ⟨0, by omega⟩) : Expr ζBD 0 2) :
      .forallE (ihD motD) (codD ηDD motD) :=
    .lamDF (ihD_typed hdBD hbBD h0 hm) (codD_typed hdBD hbBD h0 hm) (codD_typed hdBD hbBD h0 hm)
      (stepBodyD_typed h0) (stepBodyD_typed h0)
  have hin2 : EBD[ΓD1 ηBD (Ctx.nil : Ctx ζBD 0 0 0)] ⊢ (.lam (mD ηDD (.var (Fin.last 0)))
      (.lam (ihD (motD : Expr ζBD 0 0)) (.var ⟨0, by omega⟩)) : Expr ζBD 0 1) :
      .forallE (mD ηDD (.var (Fin.last 0))) (.forallE (ihD motD) (codD ηDD motD)) :=
    .lamDF (hD1 hdBD hbBD h0) (piD3_typed hdBD hbBD h0 hm) (piD3_typed hdBD hbBD h0 hm) hin3 hin3
  have hp2 := pfD_false hΓ1 hin2 (piD2_typed hdBD hbBD h0 hm) (by simp [Level.eval_imax])
  have hp3 := pfD_false hΓ2 hin3 (piD3_typed hdBD hbBD h0 hm) (by simp [Level.eval_imax])
  have hpV := pfD_false hΓ3 (stepBodyD_typed h0) (codD_typed hdBD hbBD h0 hm) (by simp)
  unfold tD at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hL : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (dSig.nctors s) =>
      erS EpBD (canonPf EBD) Ctx.nil ((fun _ => ![mT ηBD, stepMinD] : (s : Fin 1) →
        Fin (dSig.nctors s) → Expr ζBD 0 0) s c)) =
      erS EpBD (canonPf EBD) Ctx.nil (mT ηBD) :: erS EpBD (canonPf EBD) Ctx.nil stepMinD ::
        List.nil := by
    simp [List.ofFn_succ]
  have hT' : erS EpBD (canonPf EBD) Ctx.nil (mT ηBD) = .construct iidB 1 List.nil := by
    unfold mT at hpT ⊢; rw [erS, boxIf_of_not hpT]; rfl
  have hF' : erS EpBD (canonPf EBD) Ctx.nil (mF ηBD) = .construct iidB 0 List.nil := by
    unfold mF at hpF ⊢; rw [erS, boxIf_of_not hpF]; rfl
  have hN : erS EpBD (canonPf EBD) Ctx.nil stepMinD = svD := by
    unfold stepMinD at hpN ⊢
    rw [erS_lam, boxIf_of_not hpN, erS_lam, boxIf_of_not hp2, erS_lam, boxIf_of_not hp3, erS_var,
      boxIf_of_not hpV]
    rfl
  have hBs : erS EpBD (canonPf EBD) Ctx.nil (mBaseD ηDD) = .construct iidD 0 List.nil := by
    unfold mBaseD at hpB ⊢; rw [erS, boxIf_of_not hpB]; rfl
  have hM : erS EpBD (canonPf EBD) Ctx.nil majD =
      stepV (.construct iidB 0 List.nil) (.construct iidD 0 List.nil) := by
    unfold majD mStepD at hpM ⊢
    rw [erS, boxIf_of_not hpM]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (![mF ηBD] : Fin 1 → Expr ζBD 0 0) 0 = mF ηBD from rfl,
      show (![mBaseD ηDD] : Fin 1 → Expr ζBD 0 0) 0 = mBaseD ηDD from rfl, hF', hBs]
    rfl
  rw [hL, hT', hN, hM]
  rfl

/-- The erasure evaluates to `construct iidB 0 []`: the fixpoint at `step B.f base` runs the
recursive call at `base` and returns the field. -/
theorem tD_eval : Ev ρD (erS EpBD (canonPf EBD) Ctx.nil tD) (.construct iidB 0 List.nil) := by
  rw [tD_erase]
  have hz : closedn 0 (.construct iidB 1 List.nil) = true := rfl
  have hs : closedn 0 svD = true := rfl
  have hzf : Final ρD (.construct iidB 1 List.nil) := final_ctorB_D 1 (Or.inr rfl)
  have hb0f : Final ρD (.construct iidB 0 List.nil) := final_ctorB_D 0 (Or.inl rfl)
  refine ev_fixD_app hz hs (ev_headD hz hs hzf.1 (.atom rfl)) (ev_stepD hb0f.1 ev_baseD) ?_
  refine ev_fnD_step hz hs hb0f rfl final_baseD rfl ?_
  refine LBEval.beta (na := .anon) (b := .construct iidB 0 List.nil) ?_
    (ev_fixD_app hz hs (.atom rfl) ev_baseD (ev_fnD_base hz hs hzf)) ?_
  · refine LBEval.beta (na := .anon) (b := .lambda .anon (.construct iidB 0 List.nil)) ?_ ev_baseD
      (by simp [csubst]; exact .atom rfl)
    exact LBEval.beta (.atom rfl) hb0f.1 (by simp [csubst]; exact .atom rfl)
  · simp only [csubst]
    exact hb0f.1

/-- **Non-vacuity with an index given by a field**: from the run of the erasure,
`⟦tD⟧ = ⟦B.f⟧` in the assembly tower with codes per block and arguments. The tower is the only
hypothesis. -/
theorem accept_tD {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev ρD (erS EpBD (canonPf EBD) Ctx.nil tD) (.construct iidB 0 List.nil) ∧
      den EBD (NaturalModel.Struct3.BlockKB.MR hm hi ρD) (HBD hm hi) ν0 Ctx.nil tD Fin.elim0 =
        den EBD (NaturalModel.Struct3.BlockKB.MR hm hi ρD) (HBD hm hi) ν0 Ctx.nil (mF ηBD)
          Fin.elim0 := by
  refine ⟨tD_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_BD hm hi tD_typed uses_tD).2 _ tD_eval
  have h1 : c.val = 0 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 0 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.DB
