import NaturalModel.Struct3.SK.VBProg

open Metalean.OldSet

/-!
# A program with a recursive field at an index

`tV := V.rec (motive := fun _ _ => B) B.t (fun e ih => ih) (V.step V.base)` at the index `B.t` in
`EBV`. Its erasure applies the λ□ fixpoint `recHV` to `step base`; the recursive call runs the
fixpoint at `base`. It evaluates to `construct iidB 1 []`, and with `adequacy_BV`,
`⟦tV⟧ = ⟦B.t⟧` (`accept_tV`). Every hypothesis is discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.VB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)

universe u

/-- `V b` with `b` the last variable. -/
abbrev vLast {n : Nat} : Expr ζBV 0 (n + 1) := .ind ηVV 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)]

/-- The motive `fun (b : B) (_ : V b) => B`. -/
def motV {n : Nat} : Expr ζBV 0 n := .lam (mB ηBV) (.lam vLast (mB ηBV))

/-- The minor premise of `step`: `fun e ih => ih`. -/
def stepMin {n : Nat} : Expr ζBV 0 n :=
  .lam (mV ηVV (mF ηBV)) (.lam (ihV ηBV (motV : Expr ζBV 0 n)) (.var (Fin.last (n + 1))))

/-- The major premise `V.step V.base`. -/
def majV : Expr ζBV 0 0 := mStep ηVV (mBase ηVV)

/-- **The program.** -/
def tV : Expr ζBV 0 0 := .recr ηVV 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motV)
  (fun _ => ![mT ηBV, stepMin]) ![mT ηBV] majV

section Typing
variable {n : Nat} {Γ : Ctx ζBV 0 0 n}

theorem hBV : EBV[Γ] ⊢ mB ηBV : .sort (.succ .zero) := indB_typed hbBV

theorem mB_instV (a : Expr ζBV 0 n) : (mB ηBV : Expr ζBV 0 (n + 1)).inst a = mB ηBV := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem motV_wk : (motV : Expr ζBV 0 n).wk = motV := by
  simp [motV, vLast, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff]

variable (hΓ : EBV[Γ] ⊢ ok)
include hΓ

theorem hvLast : EBV[Γ.snoc (mB ηBV)] ⊢ (vLast : Expr ζBV 0 (n + 1)) : .sort (.succ .zero) := by
  have hv0 : EBV[Γ.snoc (mB ηBV)] ⊢ (.var (Fin.last n) : Expr ζBV 0 (n + 1)) : mB ηBV := by
    refine var_of_get (hΓ.snoc ⟨_, hBV⟩) (Fin.last n) ?_
    simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
  exact indV_typed hvBV hv0

theorem motV_typed : EBV[Γ] ⊢ (motV : Expr ζBV 0 n) : motTyV ηBV ηVV (.succ .zero) := by
  have hin : EBV[Γ.snoc (mB ηBV)] ⊢ (.lam vLast (mB ηBV) : Expr ζBV 0 (n + 1)) :
      .forallE vLast (.sort (.succ .zero)) :=
    .lamDF (hvLast hΓ) .sortDF .sortDF hBV hBV
  exact .lamDF hBV (.forallEDF (hvLast hΓ) .sortDF .sortDF)
    (.forallEDF (hvLast hΓ) .sortDF .sortDF) hin hin

/-- `motV b v ≡ B`. -/
theorem motV_app2 {b v : Expr ζBV 0 n} (hb : EBV[Γ] ⊢ b : mB ηBV) (hv : EBV[Γ] ⊢ v : mV ηVV b) :
    EBV[Γ] ⊢ .app (.app motV b) v ≡ mB ηBV : .sort (.succ .zero) := by
  have hVb : EBV[Γ] ⊢ mV ηVV b : .sort (.succ .zero) := indV_typed hvBV hb
  have e1 : (Expr.lam vLast (mB ηBV) : Expr ζBV 0 (n + 1)).inst b = .lam (mV ηVV b) (mB ηBV) := by
    simp [Expr.inst, Expr.subst, mV, mB, funext_iff]
  have e2 : (Expr.forallE vLast (.sort (.succ .zero)) : Expr ζBV 0 (n + 1)).inst b =
      .forallE (mV ηVV b) (.sort (.succ .zero)) := by
    simp [Expr.inst, Expr.subst, mV, funext_iff]
  have hin : EBV[Γ.snoc (mB ηBV)] ⊢ (.lam vLast (mB ηBV) : Expr ζBV 0 (n + 1)) :
      .forallE vLast (.sort (.succ .zero)) :=
    .lamDF (hvLast hΓ) .sortDF .sortDF hBV hBV
  have hA := Defeq.beta (t := mB ηBV) (e' := .lam vLast (mB ηBV))
    (t' := .forallE vLast (.sort (.succ .zero))) hBV (.forallEDF (hvLast hΓ) .sortDF .sortDF) hin hb
    (by rw [e2]; exact .forallEDF hVb .sortDF .sortDF)
    (by rw [e1, e2]; exact .lamDF hVb .sortDF .sortDF hBV hBV)
  rw [e1, e2] at hA
  have hB := Defeq.appDF (t := mV ηVV b) (t' := .sort (.succ .zero)) hVb .sortDF hA hv
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  have hC := Defeq.beta (t := mV ηVV b) (e' := mB ηBV) (t' := .sort (.succ .zero)) hVb .sortDF hBV hv
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF) (by rw [mB_instV]; exact hBV)
  rw [mB_instV] at hC
  simp only [Expr.inst, Expr.subst] at hB hC
  exact hB.trans hC

theorem stepBody_typed : EBV[ΓV2 ηBV ηVV Γ (motV : Expr ζBV 0 n)] ⊢
    (.var (Fin.last (n + 1)) : Expr ζBV 0 (n + 2)) : codV ηBV ηVV (motV : Expr ζBV 0 n) := by
  have hm := motV_typed hΓ
  have hΓ2 := hΓV2 hvBV hbBV hΓ hm
  have hvar : EBV[ΓV2 ηBV ηVV Γ (motV : Expr ζBV 0 n)] ⊢ (.var (Fin.last (n + 1)) : Expr ζBV 0 (n + 2)) :
      .app (.app motV (mF ηBV)) (.var (Fin.castSucc (Fin.last n))) := by
    refine var_of_get hΓ2 _ ?_
    simp only [Ctx.get, ihV, motV_wk]
    simp [Expr.wk, Expr.wkFrom, Expr.rename, motV, vLast, mB, mF, funext_iff]
  have hve : EBV[ΓV2 ηBV ηVV Γ (motV : Expr ζBV 0 n)] ⊢
      (.var (Fin.castSucc (Fin.last n)) : Expr ζBV 0 (n + 2)) : mV ηVV (mF ηBV) := by
    refine var_of_get hΓ2 _ ?_
    simp [Ctx.get, mV, mF, Expr.wk, Expr.wkFrom, funext_iff]
  have hFt : EBV[ΓV2 ηBV ηVV Γ (motV : Expr ζBV 0 n)] ⊢ (mF ηBV : Expr ζBV 0 (n + 2)) : mB ηBV :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hbBV
  have hTt : EBV[ΓV2 ηBV ηVV Γ (motV : Expr ζBV 0 n)] ⊢ (mT ηBV : Expr ζBV 0 (n + 2)) : mB ηBV :=
    ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hbBV
  have h1 := motV_app2 hΓ2 hFt hve
  have h2 := motV_app2 hΓ2 hTt (step_typed hvBV hbBV hve)
  have hcod : codV ηBV ηVV (motV : Expr ζBV 0 n) =
      .app (.app motV (mT ηBV)) (mStep ηVV (.var (Fin.castSucc (Fin.last n)))) := by
    simp only [codV, motV_wk]
  rw [hcod]
  exact .defeqDF (h1.trans h2.symm) hvar

theorem stepMin_typed : EBV[Γ] ⊢ (stepMin : Expr ζBV 0 n) :
    .forallE (mV ηVV (mF ηBV)) (.forallE (ihV ηBV (motV : Expr ζBV 0 n)) (codV ηBV ηVV motV)) := by
  have hm := motV_typed hΓ
  have hin : EBV[ΓV1 ηBV ηVV Γ] ⊢ (.lam (ihV ηBV (motV : Expr ζBV 0 n))
      (.var (Fin.last (n + 1))) : Expr ζBV 0 (n + 1)) :
      .forallE (ihV ηBV motV) (codV ηBV ηVV motV) :=
    .lamDF (ihV_typed hvBV hbBV hΓ hm) (codV_typed hvBV hbBV hΓ hm) (codV_typed hvBV hbBV hΓ hm)
      (stepBody_typed hΓ) (stepBody_typed hΓ)
  exact .lamDF (hVF hvBV hbBV hΓ) (piV2_typed hvBV hbBV hΓ hm) (piV2_typed hvBV hbBV hΓ hm) hin hin

end Typing

theorem hTV0 : EBV[(.nil : Ctx ζBV 0 0 0)] ⊢ (mT ηBV : Expr ζBV 0 0) : mB ηBV :=
  ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
    (recFds := Fin.elim0) (is := Fin.elim0) hbBV

theorem majV_typed : EBV[(.nil : Ctx ζBV 0 0 0)] ⊢ majV : mV ηVV (mT ηBV) :=
  step_typed hvBV hbBV (base_typed hvBV hbBV)

theorem tV_typed : EBV[.nil] ⊢ tV : mB ηBV := by
  have hfull := motV_app2 .nil hTV0 majV_typed
  have hres : EBV[.nil] ⊢ Inductive.motiveResult ((fun _ => motV) 0)
      (![mT ηBV] : Fin 1 → Expr ζBV 0 0) majV : .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero]
    exact hfull.left
  have h := Defeq.recrDF (E := EBV) (Γ := .nil) (η := ηVV) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
    (ms₁ := fun _ => motV) (ms₂ := fun _ => motV) (mins₁ := fun _ => ![mT ηBV, stepMin])
    (mins₂ := fun _ => ![mT ηBV, stepMin]) (is₁ := ![mT ηBV]) (is₂ := ![mT ηBV]) (maj₁ := majV)
    (maj₂ := majV)
    (by rw [hvBV]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h))
    (fun p => Fin.elim0 p) ?_ ?_ ?_ majV_typed hres
  · simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero] at h
    exact Defeq.defeqDF hfull h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_V hvBV]
    exact motV_typed .nil
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · refine typed_of_eq (.defeqDF (motV_app2 .nil (ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0)
        (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (is := Fin.elim0) hbBV)
        (base_typed hvBV hbBV)).symm hTV0) ?_
      exact (caseFnType_baseV hvBV (n := 0) (fun _ => (motV : Expr ζBV 0 0))).symm
    · exact typed_of_eq (stepMin_typed .nil)
        (caseFnType_stepV hvBV (n := 0) (fun _ => (motV : Expr ζBV 0 0))).symm
    · exact absurd hc (by simp)
  · intro i; fin_cases i; rw [hvBV]
    exact typed_of_eq hTV0 (by nvsimp [mB, Inductive.indexType, Ctx.proj])

/-! ## Uses, erasure, run -/

theorem uses_tV : Uses (canonPf EBV) ABV Ctx.nil tV := by
  unfold tV
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · show Uses _ _ _ (mT ηBV); unfold mT; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · show Uses _ _ _ stepMin
      unfold stepMin
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; trivial
    · exact absurd hc (by simp)
  · unfold majV mStep; rw [Uses]
    refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
    fin_cases f
    show Uses _ _ _ (mBase ηVV)
    unfold mBase; rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfV_false {n : Nat} {Γ : Ctx ζBV 0 0 n} {e T : Expr ζBV 0 n} {l : Level 0}
    (hΓ : EBV[Γ] ⊢ ok) (he : EBV[Γ] ⊢ e : T) (hT : EBV[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EBV Γ e = false := by
  simpa using ((canonPf_ok wfBV) _ _ _ _ hΓ he hT).not.2 hl

/-- The erased minor premise of `step`: `λ e ih. ih`. -/
def svV : LBTerm := .lambda .anon (.lambda .anon (.bvar 0))

/-- The erasure of the program. -/
theorem tV_erase : erS EpBV (canonPf EBV) Ctx.nil tV =
    .app (.app (.app recHV (.construct iidB 1 List.nil)) svV)
      (.app (.construct iidV 1 List.nil) (.construct iidV 0 List.nil)) := by
  have h0 : EBV[(Ctx.nil : Ctx ζBV 0 0 0)] ⊢ ok := .nil
  have hm := motV_typed h0
  have hp := pfV_false h0 tV_typed hBV (by simp)
  have hpT := pfV_false h0 hTV0 hBV (by simp)
  have hpM := pfV_false h0 majV_typed (indV_typed hvBV hTV0) (by simp)
  have hpB := pfV_false h0 (base_typed hvBV hbBV) (hVF hvBV hbBV h0) (by simp)
  have hpN := pfV_false h0 (stepMin_typed h0) (piV1_typed hvBV hbBV h0 hm)
    (by simp [Level.eval_imax])
  have hΓ1 := hΓV1 hvBV hbBV h0
  have hΓ2 := hΓV2 hvBV hbBV h0 hm
  have hpI := pfV_false hΓ1 (e := .lam (ihV ηBV (motV : Expr ζBV 0 0)) (.var (Fin.last 1)))
    (.lamDF (ihV_typed hvBV hbBV h0 hm) (codV_typed hvBV hbBV h0 hm)
      (codV_typed hvBV hbBV h0 hm) (stepBody_typed h0) (stepBody_typed h0))
    (piV2_typed hvBV hbBV h0 hm) (by simp [Level.eval_imax])
  have hpV := pfV_false hΓ2 (stepBody_typed h0) (codV_typed hvBV hbBV h0 hm) (by simp)
  unfold tV at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hL : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (vSig.nctors s) =>
      erS EpBV (canonPf EBV) Ctx.nil ((fun _ => ![mT ηBV, stepMin] : (s : Fin 1) →
        Fin (vSig.nctors s) → Expr ζBV 0 0) s c)) =
      erS EpBV (canonPf EBV) Ctx.nil (mT ηBV) :: erS EpBV (canonPf EBV) Ctx.nil stepMin ::
        List.nil := by
    simp [List.ofFn_succ]
  have hT' : erS EpBV (canonPf EBV) Ctx.nil (mT ηBV) = .construct iidB 1 List.nil := by
    unfold mT at hpT ⊢; rw [erS, boxIf_of_not hpT]; rfl
  have hN : erS EpBV (canonPf EBV) Ctx.nil stepMin = svV := by
    unfold stepMin at hpN ⊢
    rw [erS_lam, boxIf_of_not hpN, erS_lam, boxIf_of_not hpI, erS_var, boxIf_of_not hpV]
    rfl
  have hBs : erS EpBV (canonPf EBV) Ctx.nil (mBase ηVV) = .construct iidV 0 List.nil := by
    unfold mBase at hpB ⊢; rw [erS, boxIf_of_not hpB]; rfl
  have hM : erS EpBV (canonPf EBV) Ctx.nil majV =
      .app (.construct iidV 1 List.nil) (.construct iidV 0 List.nil) := by
    unfold majV mStep at hpM ⊢
    rw [erS, boxIf_of_not hpM]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (![mBase ηVV] : Fin 1 → Expr ζBV 0 0) 0 = mBase ηVV from rfl, hBs]
    rfl
  rw [hL, hT', hN, hM]
  rfl

/-- The erasure evaluates to `construct iidB 1 []`: the fixpoint at `step base` calls the erased
minor premise with the child and the recursive call, which runs the fixpoint at `base`. -/
theorem tV_eval : Ev ρV (erS EpBV (canonPf EBV) Ctx.nil tV) (.construct iidB 1 List.nil) := by
  rw [tV_erase]
  have hz : closedn 0 (.construct iidB 1 List.nil) = true := rfl
  have hs : closedn 0 svV = true := rfl
  have hzf : Final ρV (.construct iidB 1 List.nil) := final_ctorB_V 1 (Or.inr rfl)
  refine ev_fixV_app hz hs (ev_headV hz hs hzf.1 (.atom rfl)) (ev_step ev_base) ?_
  refine ev_fnV_step hz hs final_base rfl ?_
  refine LBEval.beta (na := .anon) (b := .bvar 0) ?_
    (ev_fixV_app hz hs (.atom rfl) ev_base (ev_fnV_base hz hs hzf)) ?_
  · exact LBEval.beta (.atom rfl) ev_base (by simp [csubst]; exact .atom rfl)
  · simp only [csubst]
    exact hzf.1

/-- **Non-vacuity with a recursive field at an index**: from the run of the erasure,
`⟦tV⟧ = ⟦B.t⟧` in the assembly tower with codes per block and arguments. The tower is the only
hypothesis. -/
theorem accept_tV {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev ρV (erS EpBV (canonPf EBV) Ctx.nil tV) (.construct iidB 1 List.nil) ∧
      den EBV (NaturalModel.Struct3.BlockKB.MR hm hi ρV) (HBV hm hi) ν0 Ctx.nil tV Fin.elim0 =
        den EBV (NaturalModel.Struct3.BlockKB.MR hm hi ρV) (HBV hm hi) ν0 Ctx.nil (mT ηBV)
          Fin.elim0 := by
  refine ⟨tV_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_BV hm hi tV_typed uses_tV).2 _ tV_eval
  have h1 : c.val = 1 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 1 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.VB
