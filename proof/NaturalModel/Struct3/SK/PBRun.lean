import NaturalModel.Struct3.SK.PBProg

open Metalean.OldSet

/-!
# A program over `VecB B`

`tP := VecB.rec (α := B) (motive := fun _ _ => B) B.f (fun b a v ih => a)
(VecB.cons B.f B.t VecB.nil)` at the index `B.f` in `EBP`. Its erasure applies the λ□ fixpoint
`recHP` to `cons B.f B.t nil`; the minor premise returns the head `a`, after the recursive call at
`nil` has run. It evaluates to `construct iidB 1 []`, and with `adequacy_BP`, `⟦tP⟧ = ⟦B.t⟧`
(`accept_tP`). Every hypothesis is discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.PV

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)

universe u

/-- `VecB B b` with `b` the last variable. -/
abbrev pLast {n : Nat} : Expr ζBP 0 (n + 1) := mP ηPP (mB ηBP) (.var (Fin.last n))

/-- The motive `fun (b : B) (_ : VecB B b) => B`. -/
def motP {n : Nat} : Expr ζBP 0 n := .lam (mB ηBP) (.lam pLast (mB ηBP))

/-- The minor premise of `cons`: `fun b a v ih => a`. -/
def consMinP {n : Nat} : Expr ζBP 0 n :=
  .lam (mB ηBP) (.lam (mB ηBP).wk (.lam (mP ηPP (mB ηBP).wk.wk (.var ⟨n, by omega⟩))
    (.lam (ihP (motP : Expr ζBP 0 n)) (.var ⟨n + 1, by omega⟩))))

/-- The major premise `VecB.cons B.f B.t VecB.nil`. -/
def majP : Expr ζBP 0 0 := mCons ηPP (mB ηBP) (mF ηBP) (mT ηBP) (mNil ηPP (mB ηBP))

/-- **The program.** -/
def tP : Expr ζBP 0 0 := .recr ηPP 0 Fin.elim0 (.succ .zero) ![mB ηBP] (fun _ => motP)
  (fun _ => ![mF ηBP, consMinP]) ![mF ηBP] majP

section Typing
variable {n : Nat} {Γ : Ctx ζBP 0 0 n}

theorem hBP : EBP[Γ] ⊢ mB ηBP : .sort (.succ .zero) := indB_typed hbBP

theorem mB_instP (a : Expr ζBP 0 n) : (mB ηBP : Expr ζBP 0 (n + 1)).inst a = mB ηBP := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem mB_wkP : (mB ηBP : Expr ζBP 0 n).wk = mB ηBP := by
  simp [mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff]

theorem motP_wk : (motP : Expr ζBP 0 n).wk = motP := by
  simp [motP, pLast, mP, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff]

variable (hΓ : EBP[Γ] ⊢ ok)
include hΓ

theorem hpLast : EBP[Γ.snoc (mB ηBP)] ⊢ (pLast : Expr ζBP 0 (n + 1)) : .sort (.succ .zero) := by
  have hv0 : EBP[Γ.snoc (mB ηBP)] ⊢ (.var (Fin.last n) : Expr ζBP 0 (n + 1)) : mB ηBP := by
    refine var_of_get (hΓ.snoc ⟨_, hBP⟩) (Fin.last n) ?_
    simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
  exact indP_typed hpBP hBP hv0

theorem motP_typed : EBP[Γ] ⊢ (motP : Expr ζBP 0 n) : motTyP ηBP ηPP (mB ηBP) (.succ .zero) := by
  have hin : EBP[Γ.snoc (mB ηBP)] ⊢ (.lam pLast (mB ηBP) : Expr ζBP 0 (n + 1)) :
      .forallE pLast (.sort (.succ .zero)) :=
    .lamDF (hpLast hΓ) .sortDF .sortDF hBP hBP
  have h : EBP[Γ] ⊢ (motP : Expr ζBP 0 n) : .forallE (mB ηBP) (.forallE pLast (.sort (.succ .zero))) :=
    .lamDF hBP (.forallEDF (hpLast hΓ) .sortDF .sortDF)
      (.forallEDF (hpLast hΓ) .sortDF .sortDF) hin hin
  refine typed_of_eq h ?_
  simp only [motTyP, pLast, mB_wkP]

/-- `motP b v ≡ B`. -/
theorem motP_app2 {b v : Expr ζBP 0 n} (hb : EBP[Γ] ⊢ b : mB ηBP)
    (hv : EBP[Γ] ⊢ v : mP ηPP (mB ηBP) b) :
    EBP[Γ] ⊢ .app (.app motP b) v ≡ mB ηBP : .sort (.succ .zero) := by
  have hVb : EBP[Γ] ⊢ mP ηPP (mB ηBP) b : .sort (.succ .zero) := indP_typed hpBP hBP hb
  have e1 : (Expr.lam pLast (mB ηBP) : Expr ζBP 0 (n + 1)).inst b =
      .lam (mP ηPP (mB ηBP) b) (mB ηBP) := by
    simp [Expr.inst, Expr.subst, mP, mB, funext_iff]
  have e2 : (Expr.forallE pLast (.sort (.succ .zero)) : Expr ζBP 0 (n + 1)).inst b =
      .forallE (mP ηPP (mB ηBP) b) (.sort (.succ .zero)) := by
    simp [Expr.inst, Expr.subst, mP, mB, funext_iff]
  have hin : EBP[Γ.snoc (mB ηBP)] ⊢ (.lam pLast (mB ηBP) : Expr ζBP 0 (n + 1)) :
      .forallE pLast (.sort (.succ .zero)) :=
    .lamDF (hpLast hΓ) .sortDF .sortDF hBP hBP
  have hA := Defeq.beta (t := mB ηBP) (e' := .lam pLast (mB ηBP))
    (t' := .forallE pLast (.sort (.succ .zero))) hBP (.forallEDF (hpLast hΓ) .sortDF .sortDF) hin hb
    (by rw [e2]; exact .forallEDF hVb .sortDF .sortDF)
    (by rw [e1, e2]; exact .lamDF hVb .sortDF .sortDF hBP hBP)
  rw [e1, e2] at hA
  have hB := Defeq.appDF (t := mP ηPP (mB ηBP) b) (t' := .sort (.succ .zero)) hVb .sortDF hA hv
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  have hC := Defeq.beta (t := mP ηPP (mB ηBP) b) (e' := mB ηBP) (t' := .sort (.succ .zero)) hVb
    .sortDF hBP hv (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
    (by rw [mB_instP]; exact hBP)
  rw [mB_instP] at hC
  simp only [Expr.inst, Expr.subst] at hB hC
  exact hB.trans hC

theorem consBody_typed : EBP[ΓP4 ηBP ηPP Γ (mB ηBP) (motP : Expr ζBP 0 n)] ⊢
    (.var ⟨n + 1, by omega⟩ : Expr ζBP 0 (n + 4)) : codP ηPP (mB ηBP) (motP : Expr ζBP 0 n) := by
  have hm := motP_typed hΓ
  have hΓ4 := hΓP4 hpBP hbBP hΓ hBP hm
  have hb4 := varB4P_typed hpBP hbBP hΓ hBP hm
  have ha4 := varA4P_typed hpBP hbBP hΓ hBP hm
  have hv4 := varV4P_typed hpBP hbBP hΓ hBP hm
  simp only [mB_wkP] at ha4 hv4
  have hc := cons_typed hpBP hbBP hBP hb4 ha4 hv4
  have h2 := motP_app2 hΓ4 hb4 hc
  have hcod : codP ηPP (mB ηBP) (motP : Expr ζBP 0 n) =
      .app (.app motP (.var ⟨n, by omega⟩)) (mCons ηPP (mB ηBP) (.var ⟨n, by omega⟩)
        (.var ⟨n + 1, by omega⟩) (.var ⟨n + 2, by omega⟩)) := by
    simp only [codP, motP_wk, mB_wkP]
  rw [hcod]
  exact .defeqDF h2.symm ha4

theorem consMinP_typed : EBP[Γ] ⊢ (consMinP : Expr ζBP 0 n) :
    consTyP ηBP ηPP (mB ηBP) (motP : Expr ζBP 0 n) := by
  have hm := motP_typed hΓ
  have hin4 : EBP[ΓP3 ηBP ηPP Γ (mB ηBP)] ⊢ (.lam (ihP (motP : Expr ζBP 0 n))
      (.var ⟨n + 1, by omega⟩) : Expr ζBP 0 (n + 3)) :
      .forallE (ihP motP) (codP ηPP (mB ηBP) motP) :=
    .lamDF (ihP_typed hpBP hbBP hΓ hBP hm) (codP_typed hpBP hbBP hΓ hBP hm)
      (codP_typed hpBP hbBP hΓ hBP hm) (consBody_typed hΓ) (consBody_typed hΓ)
  have hin3 : EBP[ΓP2 ηBP Γ (mB ηBP)] ⊢ (.lam (mP ηPP (mB ηBP).wk.wk (.var ⟨n, by omega⟩))
      (.lam (ihP (motP : Expr ζBP 0 n)) (.var ⟨n + 1, by omega⟩)) : Expr ζBP 0 (n + 2)) :
      .forallE (mP ηPP (mB ηBP).wk.wk (.var ⟨n, by omega⟩))
        (.forallE (ihP motP) (codP ηPP (mB ηBP) motP)) :=
    .lamDF (hP2 hpBP hbBP hΓ hBP) (piP4_typed hpBP hbBP hΓ hBP hm)
      (piP4_typed hpBP hbBP hΓ hBP hm) hin4 hin4
  have hin2 : EBP[ΓP1 ηBP Γ] ⊢ (.lam (mB ηBP).wk (.lam (mP ηPP (mB ηBP).wk.wk (.var ⟨n, by omega⟩))
      (.lam (ihP (motP : Expr ζBP 0 n)) (.var ⟨n + 1, by omega⟩))) : Expr ζBP 0 (n + 1)) :
      .forallE (mB ηBP).wk (.forallE (mP ηPP (mB ηBP).wk.wk (.var ⟨n, by omega⟩))
        (.forallE (ihP motP) (codP ηPP (mB ηBP) motP))) :=
    .lamDF (hA1P hbBP hΓ hBP) (piP3_typed hpBP hbBP hΓ hBP hm)
      (piP3_typed hpBP hbBP hΓ hBP hm) hin3 hin3
  exact .lamDF hBP (piP2_typed hpBP hbBP hΓ hBP hm) (piP2_typed hpBP hbBP hΓ hBP hm) hin2 hin2

end Typing

theorem hFP0 : EBP[(.nil : Ctx ζBP 0 0 0)] ⊢ (mF ηBP : Expr ζBP 0 0) : mB ηBP :=
  ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
    (recFds := Fin.elim0) (is := Fin.elim0) hbBP

theorem hTP0 : EBP[(.nil : Ctx ζBP 0 0 0)] ⊢ (mT ηBP : Expr ζBP 0 0) : mB ηBP :=
  ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
    (recFds := Fin.elim0) (is := Fin.elim0) hbBP

theorem nilB_typed : EBP[(.nil : Ctx ζBP 0 0 0)] ⊢ mNil ηPP (mB ηBP) : mP ηPP (mB ηBP) (mF ηBP) :=
  nil_typed hpBP hbBP hBP

theorem majP_typed : EBP[(.nil : Ctx ζBP 0 0 0)] ⊢ majP : mP ηPP (mB ηBP) (mF ηBP) :=
  cons_typed hpBP hbBP hBP hFP0 hTP0 nilB_typed

theorem tP_typed : EBP[.nil] ⊢ tP : mB ηBP := by
  have hfull := motP_app2 .nil hFP0 majP_typed
  have hres : EBP[.nil] ⊢ Inductive.motiveResult ((fun _ => motP) 0)
      (![mF ηBP] : Fin 1 → Expr ζBP 0 0) majP : .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero]
    exact hfull.left
  have h := Defeq.recrDF (E := EBP) (Γ := .nil) (η := ηPP) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := ![mB ηBP]) (ps₂ := ![mB ηBP])
    (ms₁ := fun _ => motP) (ms₂ := fun _ => motP) (mins₁ := fun _ => ![mF ηBP, consMinP])
    (mins₂ := fun _ => ![mF ηBP, consMinP]) (is₁ := ![mF ηBP]) (is₂ := ![mF ηBP]) (maj₁ := majP)
    (maj₂ := majP)
    (by rw [hpBP]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h))
    (paramP hpBP hBP) ?_ ?_ ?_ majP_typed hres
  · simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero] at h
    exact Defeq.defeqDF hfull h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_P hpBP]
    exact motP_typed .nil
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · refine typed_of_eq (.defeqDF (motP_app2 .nil hFP0 nilB_typed).symm hFP0) ?_
      exact (caseFnType_nilP hpBP (n := 0) (mB ηBP) (fun _ => (motP : Expr ζBP 0 0))).symm
    · exact typed_of_eq (consMinP_typed .nil)
        (caseFnType_consP hpBP (n := 0) (mB ηBP) (fun _ => (motP : Expr ζBP 0 0))).symm
    · exact absurd hc (by simp)
  · intro i; fin_cases i; rw [hpBP]
    exact typed_of_eq hFP0 (by nvsimp [mB, Inductive.indexType, Ctx.proj])

/-! ## Uses, erasure, run -/

theorem uses_ctorB (c : Fin 2) : Uses (canonPf EBP) ABP Ctx.nil
    (.ctor ηBP 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζBP 0 0) := by
  rw [Uses]
  exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem uses_tP : Uses (canonPf EBP) ABP Ctx.nil tP := by
  unfold tP
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · exact uses_ctorB 0
    · show Uses _ _ _ consMinP
      unfold consMinP
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; trivial
    · exact absurd hc (by simp)
  · unfold majP mCons; rw [Uses]
    refine Or.inr ⟨trivial, fun f => ?_, fun f => ?_⟩
    · fin_cases f
      · exact uses_ctorB 0
      · exact uses_ctorB 1
    · fin_cases f
      show Uses _ _ _ (mNil ηPP (mB ηBP))
      unfold mNil; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfP_false {n : Nat} {Γ : Ctx ζBP 0 0 n} {e T : Expr ζBP 0 n} {l : Level 0}
    (hΓ : EBP[Γ] ⊢ ok) (he : EBP[Γ] ⊢ e : T) (hT : EBP[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EBP Γ e = false := by
  simpa using ((canonPf_ok wfBP) _ _ _ _ hΓ he hT).not.2 hl

/-- The erased minor premise of `cons`: `λ b a v ih. a`. -/
def svP : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon (.lambda .anon (.bvar 2))))

/-- The erasure of the program. -/
theorem tP_erase : erS EpBP (canonPf EBP) Ctx.nil tP =
    .app (.app (.app recHP (.construct iidB 0 List.nil)) svP)
      (consP (.construct iidB 0 List.nil) (.construct iidB 1 List.nil) (.construct iidP 0 List.nil)) := by
  have h0 : EBP[(Ctx.nil : Ctx ζBP 0 0 0)] ⊢ ok := .nil
  have hm := motP_typed h0
  have hPF : EBP[(Ctx.nil : Ctx ζBP 0 0 0)] ⊢ mP ηPP (mB ηBP) (mF ηBP) : .sort (.succ .zero) :=
    indP_typed hpBP hBP hFP0
  have hp := pfP_false h0 tP_typed hBP (by simp)
  have hpF := pfP_false h0 hFP0 hBP (by simp)
  have hpT := pfP_false h0 hTP0 hBP (by simp)
  have hpM := pfP_false h0 majP_typed hPF (by simp)
  have hpNil := pfP_false h0 nilB_typed hPF (by simp)
  have hpN := pfP_false h0 (consMinP_typed h0) (piP1_typed hpBP hbBP h0 hBP hm)
    (by simp [Level.eval_imax])
  have hΓ1 := hΓP1 hbBP h0 hBP
  have hΓ2 := hΓP2 hbBP h0 hBP
  have hΓ3 := hΓP3 hpBP hbBP h0 hBP
  have hΓ4 := hΓP4 hpBP hbBP h0 hBP hm
  have hin4 : EBP[ΓP3 ηBP ηPP (Ctx.nil : Ctx ζBP 0 0 0) (mB ηBP)] ⊢
      (.lam (ihP (motP : Expr ζBP 0 0)) (.var ⟨1, by omega⟩) : Expr ζBP 0 3) :
      .forallE (ihP motP) (codP ηPP (mB ηBP) motP) :=
    .lamDF (ihP_typed hpBP hbBP h0 hBP hm) (codP_typed hpBP hbBP h0 hBP hm)
      (codP_typed hpBP hbBP h0 hBP hm) (consBody_typed h0) (consBody_typed h0)
  have hin3 : EBP[ΓP2 ηBP (Ctx.nil : Ctx ζBP 0 0 0) (mB ηBP)] ⊢
      (.lam (mP ηPP (mB ηBP).wk.wk (.var ⟨0, by omega⟩))
        (.lam (ihP (motP : Expr ζBP 0 0)) (.var ⟨1, by omega⟩)) : Expr ζBP 0 2) :
      .forallE (mP ηPP (mB ηBP).wk.wk (.var ⟨0, by omega⟩))
        (.forallE (ihP motP) (codP ηPP (mB ηBP) motP)) :=
    .lamDF (hP2 hpBP hbBP h0 hBP) (piP4_typed hpBP hbBP h0 hBP hm)
      (piP4_typed hpBP hbBP h0 hBP hm) hin4 hin4
  have hin2 : EBP[ΓP1 ηBP (Ctx.nil : Ctx ζBP 0 0 0)] ⊢
      (.lam (mB ηBP).wk (.lam (mP ηPP (mB ηBP).wk.wk (.var ⟨0, by omega⟩))
        (.lam (ihP (motP : Expr ζBP 0 0)) (.var ⟨1, by omega⟩))) : Expr ζBP 0 1) :
      .forallE (mB ηBP).wk (.forallE (mP ηPP (mB ηBP).wk.wk (.var ⟨0, by omega⟩))
        (.forallE (ihP motP) (codP ηPP (mB ηBP) motP))) :=
    .lamDF (hA1P hbBP h0 hBP) (piP3_typed hpBP hbBP h0 hBP hm)
      (piP3_typed hpBP hbBP h0 hBP hm) hin3 hin3
  have hp2 := pfP_false hΓ1 hin2 (piP2_typed hpBP hbBP h0 hBP hm) (by simp [Level.eval_imax])
  have hp3 := pfP_false hΓ2 hin3 (piP3_typed hpBP hbBP h0 hBP hm) (by simp [Level.eval_imax])
  have hp4 := pfP_false hΓ3 hin4 (piP4_typed hpBP hbBP h0 hBP hm) (by simp [Level.eval_imax])
  have hpV := pfP_false hΓ4 (consBody_typed h0) (codP_typed hpBP hbBP h0 hBP hm) (by simp)
  unfold tP at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hL : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (pSig.nctors s) =>
      erS EpBP (canonPf EBP) Ctx.nil ((fun _ => ![mF ηBP, consMinP] : (s : Fin 1) →
        Fin (pSig.nctors s) → Expr ζBP 0 0) s c)) =
      erS EpBP (canonPf EBP) Ctx.nil (mF ηBP) :: erS EpBP (canonPf EBP) Ctx.nil consMinP ::
        List.nil := by
    simp [List.ofFn_succ]
  have hF' : erS EpBP (canonPf EBP) Ctx.nil (mF ηBP) = .construct iidB 0 List.nil := by
    unfold mF at hpF ⊢; rw [erS, boxIf_of_not hpF]; rfl
  have hT' : erS EpBP (canonPf EBP) Ctx.nil (mT ηBP) = .construct iidB 1 List.nil := by
    unfold mT at hpT ⊢; rw [erS, boxIf_of_not hpT]; rfl
  have hN : erS EpBP (canonPf EBP) Ctx.nil consMinP = svP := by
    unfold consMinP at hpN ⊢
    rw [erS_lam, boxIf_of_not hpN, erS_lam, boxIf_of_not hp2, erS_lam, boxIf_of_not hp3,
      erS_lam, boxIf_of_not hp4, erS_var, boxIf_of_not hpV]
    rfl
  have hNil' : erS EpBP (canonPf EBP) Ctx.nil (mNil ηPP (mB ηBP)) = .construct iidP 0 List.nil := by
    unfold mNil at hpNil ⊢; rw [erS, boxIf_of_not hpNil]; rfl
  have hM : erS EpBP (canonPf EBP) Ctx.nil majP =
      consP (.construct iidB 0 List.nil) (.construct iidB 1 List.nil) (.construct iidP 0 List.nil) := by
    unfold majP mCons at hpM ⊢
    rw [erS, boxIf_of_not hpM]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (![mF ηBP, mT ηBP] : Fin 2 → Expr ζBP 0 0) 0 = mF ηBP from rfl,
      show (![mF ηBP, mT ηBP] : Fin 2 → Expr ζBP 0 0) (Fin.succ 0) = mT ηBP from rfl,
      show (![mNil ηPP (mB ηBP)] : Fin 1 → Expr ζBP 0 0) 0 = mNil ηPP (mB ηBP) from rfl,
      hF', hT', hNil']
    rfl
  rw [hL, hF', hN, hM]
  rfl

/-- The erasure evaluates to `construct iidB 1 []`: the fixpoint at `cons B.f B.t nil` runs the
recursive call at `nil` and returns the head. -/
theorem tP_eval : Ev ρP (erS EpBP (canonPf EBP) Ctx.nil tP) (.construct iidB 1 List.nil) := by
  rw [tP_erase]
  have hz : closedn 0 (.construct iidB 0 List.nil) = true := rfl
  have hs : closedn 0 svP = true := rfl
  have hb0f : Final ρP (.construct iidB 0 List.nil) := final_ctorB_P 0 (Or.inl rfl)
  have hb1f : Final ρP (.construct iidB 1 List.nil) := final_ctorB_P 1 (Or.inr rfl)
  refine ev_fixP_app hz hs (ev_headP hz hs hb0f.1 (.atom rfl)) (ev_consP hb0f.1 hb1f.1 ev_nilP) ?_
  refine ev_fnP_cons hz hs hb0f rfl hb1f rfl final_nilP rfl ?_
  refine LBEval.beta (na := .anon) (b := .construct iidB 1 List.nil) ?_
    (ev_fixP_app hz hs (.atom rfl) ev_nilP (ev_fnP_nil hz hs hb0f)) ?_
  · refine LBEval.beta (na := .anon) (b := .lambda .anon (.construct iidB 1 List.nil)) ?_ ev_nilP
      (by simp [csubst]; exact .atom rfl)
    refine LBEval.beta (na := .anon) (b := .lambda .anon (.lambda .anon (.bvar 2))) ?_ hb1f.1
      (by simp [csubst]; exact .atom rfl)
    exact LBEval.beta (.atom rfl) hb0f.1 (by simp [csubst]; exact .atom rfl)
  · simp only [csubst]
    exact hb1f.1

/-- **Non-vacuity with a parameter and an index given by a field**: from the run of the erasure,
`⟦tP⟧ = ⟦B.t⟧` in the assembly tower with codes per block and arguments. The tower is the only
hypothesis. -/
theorem accept_tP {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev ρP (erS EpBP (canonPf EBP) Ctx.nil tP) (.construct iidB 1 List.nil) ∧
      den EBP (NaturalModel.Struct3.BlockKB.MR hm hi ρP) (HBP hm hi) ν0 Ctx.nil tP Fin.elim0 =
        den EBP (NaturalModel.Struct3.BlockKB.MR hm hi ρP) (HBP hm hi) ν0 Ctx.nil (mT ηBP)
          Fin.elim0 := by
  refine ⟨tP_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_BP hm hi tP_typed uses_tP).2 _ tP_eval
  have h1 : c.val = 1 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 1 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.PV
