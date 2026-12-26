import NaturalModel.Struct3.SK.ListBProg

open Metalean.OldSet

/-!
# A program with `List.rec`

`tL := List.rec (motive := fun _ => B) B.t (fun a l ih => ih) [B.f]` at the parameter `B`, in
`EBL`. Its erasure applies the λ□ fixpoint `recHL` to `cons`; the minor premise of `cons` returns
the recursive call, which runs the fixpoint at `nil`. It evaluates to `construct iidB 1 []`, and with
`adequacy_BL`, `⟦tL⟧ = ⟦B.t⟧` (`accept_tL`). Every hypothesis is discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.LB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open CaseTrees.Rec (listSig listBlock listT nilT consT listRecD minsL listRecD_typed listVars_typed
  listCtx_ok listCaseTele_eq nilT_typed consT_typed listT_typed)

universe u

/-- The motive `fun _ : List B => B`. -/
def motL {n : Nat} : Expr ζBL 0 n := .lam (listT ηLL (mB ηBL)) (mB ηBL)

/-- The major premise `[B.f]`. -/
def majL : Expr ζBL 0 0 := consT ηLL (mB ηBL) (mF ηBL) (nilT ηLL (mB ηBL))

/-- **The program.** -/
def tL : Expr ζBL 0 0 :=
  listRecD ηLL (.succ .zero) (mB ηBL) motL (mT ηBL) (.var ⟨2, by omega⟩) majL

section Typing
variable {n : Nat} {Γ : Ctx ζBL 0 0 n}

theorem hBL : EBL[Γ] ⊢ mB ηBL : .sort (.succ .zero) := indB_typed hbBL
theorem hLB : EBL[Γ] ⊢ listT ηLL (mB ηBL) : .sort (.succ .zero) := listT_typed hlBL hBL

theorem mB_instL (a : Expr ζBL 0 n) : (mB ηBL : Expr ζBL 0 (n + 1)).inst a = mB ηBL := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem mB_wkL : (mB ηBL : Expr ζBL 0 n).wk = mB ηBL := by
  unfold mB; simp only [Expr.wk, Expr.wkFrom, Expr.rename]; congr 1 <;> funext i <;> exact i.elim0

theorem listTB_wk : (listT ηLL (mB ηBL) : Expr ζBL 0 n).wk = listT ηLL (mB ηBL) := by
  rw [CaseTrees.Rec.listT_wk, mB_wkL]

theorem motL_wk : (motL : Expr ζBL 0 n).wk = motL := by
  simp [motL, Expr.wk, Expr.wkFrom, Expr.rename, mB, listT, funext_iff, Fin.forall_fin_one]

theorem motL_typed : EBL[Γ] ⊢ (motL : Expr ζBL 0 n) :
    .forallE (listT ηLL (mB ηBL)) (.sort (.succ .zero)) :=
  .lamDF hLB .sortDF .sortDF hBL hBL

/-- `motL x ≡ B`. -/
theorem motL_app {x : Expr ζBL 0 n} (hx : EBL[Γ] ⊢ x : listT ηLL (mB ηBL)) :
    EBL[Γ] ⊢ .app motL x ≡ mB ηBL : .sort (.succ .zero) := by
  have h := Defeq.beta (t := listT ηLL (mB ηBL)) (e' := mB ηBL) (t' := .sort (.succ .zero)) hLB
    .sortDF hBL hx (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
    (by rw [mB_instL]; exact hBL)
  rw [mB_instL] at h
  simp only [Expr.inst, Expr.subst] at h
  exact h

end Typing

theorem hzL : EBL[(.nil : Ctx ζBL 0 0 0)] ⊢ mT ηBL : .app motL (nilT ηLL (mB ηBL)) :=
  .defeqDF (motL_app (nilT_typed hlBL hBL)).symm (ctorB_typed (is := Fin.elim0) hbBL)

theorem hsbL : EBL[(.nil : Ctx ζBL 0 0 0) ++ (listBlock : Inductive ζBL listSig).caseTele (n := 0)
      ηLL Fin.elim0 ![mB ηBL] (fun _ => motL) 0 1] ⊢
    (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩ : Expr ζBL 0 (0 + 1 + 1 + 1)) :
    .app (motL : Expr ζBL 0 0).wk.wk.wk (consT ηLL (mB ηBL : Expr ζBL 0 0).wk.wk.wk
      (.var ⟨0, by show 0 < 0 + 1 + 1 + 1; omega⟩) (.var ⟨1, by show 1 < 0 + 1 + 1 + 1; omega⟩)) := by
  obtain ⟨hv0, hv1, hv2⟩ := listVars_typed wfBL hlBL (Γ := .nil) .nil hBL motL_typed
  simp only [motL_wk, mB_wkL] at hv0 hv1 hv2 ⊢
  have hcons := consT_typed hlBL hBL hv0 hv1
  exact .defeqDF ((motL_app hv1).trans (motL_app hcons).symm) hv2

theorem majL_typed : EBL[(.nil : Ctx ζBL 0 0 0)] ⊢ majL : listT ηLL (mB ηBL) :=
  consT_typed hlBL hBL (ctorB_typed (is := Fin.elim0) hbBL) (nilT_typed hlBL hBL)

theorem tL_typed : EBL[.nil] ⊢ tL : mB ηBL :=
  .defeqDF (motL_app majL_typed) (listRecD_typed wfBL hlBL .nil hBL motL_typed hzL hsbL majL_typed)

/-! ## Uses -/

theorem uses_tL : Uses (canonPf EBL) ABL Ctx.nil tL := by
  unfold tL listRecD
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · show Uses _ _ _ (mT ηBL); unfold mT; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · show Uses _ _ _ (Ctx.lam _ _)
      rw [listCaseTele_eq]
      simp only [Ctx.lam, Tele.foldr]
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; trivial
    · exact absurd hc (by simp)
  · unfold majL consT; rw [Uses]
    refine Or.inr ⟨trivial, fun f => ?_, fun f => ?_⟩
    · fin_cases f
      show Uses _ _ _ (mF ηBL); unfold mF; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · fin_cases f
      show Uses _ _ _ (nilT ηLL (mB ηBL)); unfold nilT; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

/-- **Adequacy at `tL`**: its erasure evaluates, and every result is the λ□ constructor of `B`
whose value is `⟦tL⟧`. The tower is the only hypothesis. -/
theorem adequacy_tL {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    (∃ w, Ev ρL (erS EpBL (canonPf EBL) Ctx.nil tL) w) ∧
      ∀ w, Ev ρL (erS EpBL (canonPf EBL) Ctx.nil tL) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBL (NaturalModel.Struct3.BlockKB.MR hm hi ρL) (HBL hm hi) ν0 Ctx.nil tL Fin.elim0 =
          den EBL (NaturalModel.Struct3.BlockKB.MR hm hi ρL) (HBL hm hi) ν0 Ctx.nil
            (.ctor ηBL 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) Fin.elim0 :=
  adequacy_BL hm hi tL_typed uses_tL

/-! ## Erasure and run -/

theorem pfL_false {n : Nat} {Γ : Ctx ζBL 0 0 n} {e T : Expr ζBL 0 n} {l : Level 0}
    (hΓ : EBL[Γ] ⊢ ok) (he : EBL[Γ] ⊢ e : T) (hT : EBL[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EBL Γ e = false := by
  simpa using ((canonPf_ok wfBL) _ _ _ _ hΓ he hT).not.2 hl

/-- The erased minor premise of `cons`: `λ a l ih. ih`. -/
def svL : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon (.bvar 0)))

theorem consMin_eq : (minsL ηLL (mB ηBL) motL (mT ηBL) (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩)
      0 ⟨1, by decide⟩ : Expr ζBL 0 0) =
    .lam (mB ηBL) (.lam (listT ηLL ((mB ηBL).wkN 1)) (.lam (.app ((motL : Expr ζBL 0 0).wkN 2)
      (.var ⟨1, by omega⟩)) (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩))) := by
  show Ctx.lam _ _ = _
  rw [listCaseTele_eq]
  rfl

theorem mB_wkN1 : (mB ηBL : Expr ζBL 0 0).wkN 1 = mB ηBL := by
  simp [Expr.wkN, mB_wkL]

theorem motL_wkN2 : (motL : Expr ζBL 0 0).wkN 2 = motL := by
  simp [Expr.wkN, motL_wk]

/-- The erasure of the program. -/
theorem tL_erase : erS EpBL (canonPf EBL) Ctx.nil tL =
    .app (.app (.app recHL (.construct iidB 1 List.nil)) svL)
      (consV (.construct iidB 0 List.nil) (.construct iidL 0 List.nil)) := by
  have h0 : EBL[(Ctx.nil : Ctx ζBL 0 0 0)] ⊢ ok := .nil
  have hctx := listCtx_ok wfBL hlBL h0 hBL motL_typed
  rw [listCaseTele_eq] at hctx
  obtain ⟨hv0, hv1, hv2⟩ := listVars_typed wfBL hlBL (Γ := .nil) h0 hBL motL_typed
  rw [listCaseTele_eq] at hv0 hv1 hv2
  simp only [motL_wk, mB_wkL] at hv0 hv1 hv2
  have hsb := hsbL
  rw [listCaseTele_eq] at hsb
  simp only [motL_wk, mB_wkL] at hsb
  have hcons := consT_typed hlBL hBL hv0 hv1
  have hC := (motL_app hcons).left
  have hc1 : EBL[(Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)] ⊢ ok := h0.snoc ⟨_, hBL⟩
  have hL : EBL[(Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)] ⊢
      listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1) : .sort (.succ .zero) := by
    rw [mB_wkN1]; exact hLB
  have hc2 := hc1.snoc ⟨_, hL⟩
  have hv1' : EBL[((Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)).snoc
      (listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1))] ⊢ (.var ⟨1, by omega⟩ : Expr ζBL 0 (0 + 1 + 1)) :
      listT ηLL (mB ηBL) := by
    refine EraseProof.Test.NV1.var_of_get hc2 _ ?_
    simp [Ctx.get, mB_wkN1, listTB_wk]
  have hI : EBL[((Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)).snoc
      (listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1))] ⊢
      .app ((motL : Expr ζBL 0 0).wkN 2) (.var ⟨1, by omega⟩) : .sort (.succ .zero) := by
    rw [motL_wkN2]; exact (motL_app hv1').left
  have hpV : canonPf EBL ((((Ctx.nil : Ctx ζBL 0 0 0).snoc (mB ηBL)).snoc
      (listT ηLL ((mB ηBL : Expr ζBL 0 0).wkN 1))).snoc
      (.app ((motL : Expr ζBL 0 0).wkN 2) (.var ⟨1, by omega⟩)))
      (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) = false := pfL_false hctx hsb hC (by simp)
  have inner := Defeq.lamDF hI hC hC hsb hsb
  have hpI := pfL_false hc2 inner (.forallEDF hI hC hC) (by simp [Level.eval_imax])
  have hPiI := Defeq.forallEDF hI hC hC
  have mid := Defeq.lamDF hL hPiI hPiI inner inner
  have hpM := pfL_false hc1 mid (.forallEDF hL hPiI hPiI) (by simp [Level.eval_imax])
  have hPiM := Defeq.forallEDF hL hPiI hPiI
  have outer := Defeq.lamDF hBL hPiM hPiM mid mid
  have hpO := pfL_false h0 outer (.forallEDF hBL hPiM hPiM) (by simp [Level.eval_imax])
  have hN : erS EpBL (canonPf EBL) Ctx.nil
      (minsL ηLL (mB ηBL) motL (mT ηBL) (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) 0
        ⟨1, by decide⟩) = svL := by
    rw [consMin_eq, erS_lam, boxIf_of_not hpO, erS_lam, boxIf_of_not hpM, erS_lam,
      boxIf_of_not hpI, erS_var, boxIf_of_not hpV]
    rfl
  have hp := pfL_false h0 tL_typed hBL (by simp)
  have hpT := pfL_false h0 (e := mT ηBL) (ctorB_typed (is := Fin.elim0) hbBL) hBL (by simp)
  have hpMj := pfL_false h0 majL_typed hLB (by simp)
  have hpF := pfL_false h0 (e := mF ηBL) (ctorB_typed (is := Fin.elim0) hbBL) hBL (by simp)
  have hpNil := pfL_false h0 (nilT_typed hlBL hBL) hLB (by simp)
  have hT' : erS EpBL (canonPf EBL) Ctx.nil (mT ηBL) = .construct iidB 1 List.nil := by
    unfold mT at hpT ⊢; rw [erS, boxIf_of_not hpT]; rfl
  have hF' : erS EpBL (canonPf EBL) Ctx.nil (mF ηBL) = .construct iidB 0 List.nil := by
    unfold mF at hpF ⊢; rw [erS, boxIf_of_not hpF]; rfl
  have hNil : erS EpBL (canonPf EBL) Ctx.nil (nilT ηLL (mB ηBL)) = .construct iidL 0 List.nil := by
    unfold nilT at hpNil ⊢; rw [erS, boxIf_of_not hpNil]; rfl
  have hMj : erS EpBL (canonPf EBL) Ctx.nil majL =
      consV (.construct iidB 0 List.nil) (.construct iidL 0 List.nil) := by
    unfold majL consT at hpMj ⊢
    rw [erS, boxIf_of_not hpMj]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (![mF ηBL] : Fin 1 → Expr ζBL 0 0) 0 = mF ηBL from rfl,
      show (![nilT ηLL (mB ηBL)] : Fin 1 → Expr ζBL 0 0) 0 = nilT ηLL (mB ηBL) from rfl, hF', hNil]
    rfl
  unfold tL listRecD at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hLst : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (listSig.nctors s) =>
      erS EpBL (canonPf EBL) Ctx.nil (minsL ηLL (mB ηBL) motL (mT ηBL)
        (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) s c)) =
      erS EpBL (canonPf EBL) Ctx.nil (mT ηBL) ::
        erS EpBL (canonPf EBL) Ctx.nil (minsL ηLL (mB ηBL) motL (mT ηBL)
          (.var ⟨2, by show 2 < 0 + 1 + 1 + 1; omega⟩) 0 ⟨1, by decide⟩) :: List.nil := by
    simp [List.ofFn_succ]
    rfl
  rw [hLst, hT', hN, hMj]
  rfl

/-- The erasure evaluates to `construct iidB 1 []`: the fixpoint at `cons` applies the erased
minor premise to the head, the tail and the recursive call, which runs the fixpoint at `nil`. -/
theorem tL_eval : Ev ρL (erS EpBL (canonPf EBL) Ctx.nil tL) (.construct iidB 1 List.nil) := by
  rw [tL_erase]
  have hz : closedn 0 (.construct iidB 1 List.nil) = true := rfl
  have hs : closedn 0 svL = true := rfl
  have hzf : Final ρL (.construct iidB 1 List.nil) := final_ctorB_L 1 (Or.inr rfl)
  have hb0f : Final ρL (.construct iidB 0 List.nil) := final_ctorB_L 0 (Or.inl rfl)
  refine ev_fixL_app hz hs (ev_headL hz hs hzf.1 (.atom rfl)) (ev_cons hb0f.1 ev_nil) ?_
  refine ev_fnL_cons hz hs hb0f rfl final_nil rfl ?_
  refine LBEval.beta (na := .anon) (b := .bvar 0) ?_
    (ev_fixL_app hz hs (.atom rfl) ev_nil (ev_fnL_nil hz hs hzf)) ?_
  · refine LBEval.beta (na := .anon) (b := .lambda .anon (.bvar 0)) ?_ ev_nil
      (by simp [csubst]; exact .atom rfl)
    exact LBEval.beta (.atom rfl) hb0f.1 (by simp [csubst]; exact .atom rfl)
  · simp only [csubst]
    exact hzf.1

/-- **Non-vacuity with a recursive block with a parameter**: from the run of the erasure,
`⟦tL⟧ = ⟦B.t⟧` in the assembly tower with codes per block and arguments. The tower is the only
hypothesis. -/
theorem accept_tL {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev ρL (erS EpBL (canonPf EBL) Ctx.nil tL) (.construct iidB 1 List.nil) ∧
      den EBL (NaturalModel.Struct3.BlockKB.MR hm hi ρL) (HBL hm hi) ν0 Ctx.nil tL Fin.elim0 =
        den EBL (NaturalModel.Struct3.BlockKB.MR hm hi ρL) (HBL hm hi) ν0 Ctx.nil (mT ηBL)
          Fin.elim0 := by
  refine ⟨tL_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_tL hm hi).2 _ tL_eval
  have h1 : c.val = 1 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 1 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.LB
