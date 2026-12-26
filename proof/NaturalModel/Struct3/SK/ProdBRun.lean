import NaturalModel.Struct3.SK.ProdBProg
import NaturalModel.Struct3.NatProg

open Metalean.OldSet

/-!
# A program with `Prod` and `B`

`tPB := Prod.rec (motive := fun _ : Prod B B => B) (fun a b => b) (Prod.mk B.f B.t)` in `EPB`. Its
erasure is `(λ a. λ b. b) (p.1) (p.2)` with `p` the λ□ pair `construct iidP 0 [] · B.f · B.t`; it
evaluates to `construct iidB 1 []`. With `adequacy_BPB`, `⟦tPB⟧ = ⟦B.t⟧` (`accept_tPB`). Every
hypothesis is discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.PB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVS (ppSig mPP mPPmk)
open EraseProof.Test.NVQP (prBlock prLevel prBlock_wf mPr_typed mPrmk_typed recAllowedPr prParams)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)

universe u

/-! ## The program -/

/-- `Prod B B`. -/
def PBB {n : Nat} : Expr ζPB 0 n := mPP ηPP .zero .zero (mB ηBB) (mB ηBB)
/-- The motive `fun _ : Prod B B => B`. -/
def motP {n : Nat} : Expr ζPB 0 n := .lam PBB (mB ηBB)
/-- The minor premise `fun a b => b`. -/
def minP : Expr ζPB 0 0 := .lam (mB ηBB) (.lam (mB ηBB) #1)
/-- `Prod.mk B.f B.t`. -/
def mkP {n : Nat} : Expr ζPB 0 n := mPPmk ηPP .zero .zero (mB ηBB) (mB ηBB) (mF ηBB) (mT ηBB)
/-- **The program.** -/
def tPB : Expr ζPB 0 0 := .recr ηPP 0 ![.zero, .zero] (.succ .zero) ![mB ηBB, mB ηBB]
  (fun _ => motP) (fun _ _ => minP) Fin.elim0 mkP

section Typing
variable {n : Nat} {Γ : Ctx ζPB 0 0 n}

theorem hB : EPB[Γ] ⊢ mB ηBB : .sort (.succ .zero) := indB_typed hbPB

theorem PBB_typed : EPB[Γ] ⊢ PBB : .sort (prLevel .zero .zero) := mPr_typed hpPB hB hB

theorem mB_inst (a : Expr ζPB 0 n) : (mB ηBB : Expr ζPB 0 (n + 1)).inst a = mB ηBB := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem motP_beta {a : Expr ζPB 0 n} (ha : EPB[Γ] ⊢ a : PBB) :
    EPB[Γ] ⊢ .app motP a ≡ mB ηBB : .sort (.succ .zero) := by
  have h := Defeq.beta (t := PBB) (e' := mB ηBB) (t' := .sort (.succ .zero)) PBB_typed
    .sortDF hB ha .sortDF (by rw [mB_inst]; exact hB)
  rw [mB_inst] at h
  exact h

theorem motP_typed : EPB[Γ] ⊢ motP : .forallE PBB (.sort (.succ .zero)) :=
  .lamDF PBB_typed .sortDF .sortDF hB hB

theorem mkP_typed : EPB[Γ] ⊢ mkP : PBB :=
  mPrmk_typed hpPB hB hB (ctorB_typed hbPB) (ctorB_typed hbPB)

end Typing

theorem minP_typed : EPB[.nil] ⊢ minP : .forallE (mB ηBB) (.forallE (mB ηBB) (mB ηBB)) := by
  have h1 : EPB[(#t[mB ηBB] : Ctx ζPB 0 0 1)] ⊢ ok := .snoc .nil ⟨_, hB⟩
  have h2 : EPB[(#t[mB ηBB, mB ηBB] : Ctx ζPB 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hB⟩
  have hv : EPB[(#t[mB ηBB, mB ηBB] : Ctx ζPB 0 0 2)] ⊢ #1 : mB ηBB :=
    var_of_get h2 ⟨1, by decide⟩ (by nvsimp [mB])
  have hin : EPB[(#t[mB ηBB] : Ctx ζPB 0 0 1)] ⊢ .lam (mB ηBB) #1 : .forallE (mB ηBB) (mB ηBB) :=
    .lamDF hB hB hB hv hv
  exact .lamDF hB (.forallEDF hB hB hB) (.forallEDF hB hB hB) hin hin

theorem minTyP_defeq :
    EPB[.nil] ⊢ (EPB.get ηPP).block.caseFnType ηPP ![.zero, .zero] ![mB ηBB, mB ηBB]
        (fun _ => motP) 0 0 ≡ .forallE (mB ηBB) (.forallE (mB ηBB) (mB ηBB)) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) := by
  rw [caseFnType_Prod hpPB]
  have h1 : EPB[(#t[mB ηBB] : Ctx ζPB 0 0 1)] ⊢ ok := .snoc .nil ⟨_, hB⟩
  have h2 : EPB[(#t[mB ηBB, mB ηBB] : Ctx ζPB 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hB⟩
  have hv0 : EPB[(#t[mB ηBB, mB ηBB] : Ctx ζPB 0 0 2)] ⊢ #0 : mB ηBB :=
    var_of_get h2 ⟨0, by decide⟩ (by nvsimp [mB])
  have hv1 : EPB[(#t[mB ηBB, mB ηBB] : Ctx ζPB 0 0 2)] ⊢ #1 : mB ηBB :=
    var_of_get h2 ⟨1, by decide⟩ (by nvsimp [mB])
  have hβ := motP_beta (mPrmk_typed hpPB hB hB hv0 hv1)
  have e : (Expr.app (motP : Expr ζPB 0 0).wk.wk (.ctor ηPP 0 0 ![.zero, .zero]
      (fun i => ((![mB ηBB, mB ηBB] : Fin 2 → Expr ζPB 0 0) i).wk.wk)
      ![.var (Fin.castSucc (Fin.last 0)), .var (Fin.last (0 + 1))] Fin.elim0) : Expr ζPB 0 2) =
      .app motP (mPPmk ηPP .zero .zero (mB ηBB) (mB ηBB) #0 #1) := by
    nvsimp [motP, PBB, mPP, mPPmk, mB]
    funext i
    fin_cases i <;>
    · show Expr.rename _ (Expr.ind ηBB 0 Fin.elim0 Fin.elim0 Fin.elim0) =
        Expr.ind ηBB 0 Fin.elim0 Fin.elim0 Fin.elim0
      simp only [Expr.rename]
      congr 1 <;> funext j <;> exact j.elim0
  have hin : EPB[(#t[mB ηBB] : Ctx ζPB 0 0 1)] ⊢ .forallE ((mB ηBB : Expr ζPB 0 0).wk)
      (Expr.app (motP : Expr ζPB 0 0).wk.wk (.ctor ηPP 0 0 ![.zero, .zero]
        (fun i => ((![mB ηBB, mB ηBB] : Fin 2 → Expr ζPB 0 0) i).wk.wk)
        ![.var (Fin.castSucc (Fin.last 0)), .var (Fin.last (0 + 1))] Fin.elim0)) ≡
      .forallE (mB ηBB) (mB ηBB) : .sort (.imax (.succ .zero) (.succ .zero)) := by
    rw [e]
    have hw : ((mB ηBB : Expr ζPB 0 0).wk : Expr ζPB 0 1) = mB ηBB := by nvsimp [mB]
    rw [hw]
    exact .forallEDF hB hβ hβ
  exact .forallEDF hB (by simpa using hin) (by simpa using hin)

theorem motiveType_P {n : Nat} (ls : Fin 2 → Level 0) (ps : Fin 2 → Expr ζPB 0 n) (l : Level 0) :
    (EPB.get ηPP).block.motiveType ηPP ls ps l 0 =
      .forallE (.ind ηPP 0 ls ps Fin.elim0) (.sort l) := by
  rw [hpPB]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

theorem tPB_typed : EPB[.nil] ⊢ tPB : mB ηBB := by
  have hls : (![.zero, .zero] : Fin 2 → Level 0) = ![.zero, .zero] := rfl
  have hmkI : EPB[.nil] ⊢ (mkP : Expr ζPB 0 0) :
      .ind ηPP 0 ![.zero, .zero] ![mB ηBB, mB ηBB] Fin.elim0 := mkP_typed
  have hres : EPB[.nil] ⊢ Inductive.motiveResult ((fun _ => motP) 0) Fin.elim0 (mkP : Expr ζPB 0 0) :
      .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact (motP_beta mkP_typed).left
  have h := Defeq.recrDF (E := EPB) (Γ := .nil) (η := ηPP) (s := 0) (ls := ![.zero, .zero])
    (l := .succ .zero) (ps₁ := ![mB ηBB, mB ηBB]) (ps₂ := ![mB ηBB, mB ηBB])
    (ms₁ := fun _ => motP) (ms₂ := fun _ => motP) (mins₁ := fun _ _ => minP)
    (mins₂ := fun _ _ => minP) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := mkP) (maj₂ := mkP)
    (recAllowedPr hpPB) (prParams hpPB hB hB) ?_ ?_ (fun i => Fin.elim0 i) hmkI hres
  · simp only [Inductive.motiveResult, Expr.apps_zero] at h
    exact Defeq.defeqDF (motP_beta mkP_typed) h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _; rw [motiveType_P]; exact motP_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact .defeqDF minTyP_defeq.symm minP_typed

/-! ## Uses, erasure, run -/

theorem uses_tPB : Uses (canonPf EPB) APB Ctx.nil tPB := by
  unfold tPB
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · show Uses _ _ _ minP
    unfold minP
    rw [Uses]; refine Or.inr ?_
    rw [Uses]; refine Or.inr ?_
    show Uses _ _ _ (Expr.var _); rw [Uses]; trivial
  · unfold mkP mPPmk
    rw [Uses]
    refine Or.inr ⟨trivial, fun f => ?_, fun f => f.elim0⟩
    fin_cases f
    · show Uses _ _ _ (mF ηBB); unfold mF; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · show Uses _ _ _ (mT ηBB); unfold mT; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfPB_false {n : Nat} {Γ : Ctx ζPB 0 0 n} {e T : Expr ζPB 0 n} {l : Level 0}
    (hΓ : EPB[Γ] ⊢ ok) (he : EPB[Γ] ⊢ e : T) (hT : EPB[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EPB Γ e = false := by
  simpa using ((canonPf_ok wfPB) _ _ _ _ hΓ he hT).not.2 hl

theorem erS_ctorBB {c : Fin 2} :
    erS EpPB (canonPf EPB) Ctx.nil (.ctor ηBB 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :
      Expr ζPB 0 0) = .construct iidB c.val List.nil := by
  have hp := pfPB_false (e := (.ctor ηBB 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :
    Expr ζPB 0 0)) (T := mB ηBB) .nil (ctorB_typed hbPB) (indB_typed hbPB) (by simp)
  rw [erS, boxIf_of_not hp]
  simp [EpPB]

/-- The λ□ pair `(B.f, B.t)`. -/
abbrev pFT : LBTerm := pairV (.construct iidB 0 List.nil) (.construct iidB 1 List.nil)

theorem erS_mkP : erS EpPB (canonPf EPB) Ctx.nil (mkP : Expr ζPB 0 0) = pFT := by
  have hp := pfPB_false .nil mkP_typed PBB_typed (by simp [prLevel, Level.eval_max])
  have h0 := erS_ctorBB (c := 0)
  have h1 := erS_ctorBB (c := 1)
  unfold mkP mPPmk at hp ⊢
  rw [erS, boxIf_of_not hp]
  show mkApps (.construct iidP 0 List.nil) (_ ++ _) = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.append_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Fin.succ_zero_eq_one]
  erw [h0, h1]
  rfl

theorem erS_minP : erS EpPB (canonPf EPB) Ctx.nil minP =
    .lambda .anon (.lambda .anon (.bvar 0)) := by
  have h1 : EPB[(#t[mB ηBB] : Ctx ζPB 0 0 1)] ⊢ ok := .snoc .nil ⟨_, hB⟩
  have h2 : EPB[(#t[mB ηBB, mB ηBB] : Ctx ζPB 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hB⟩
  have hv : EPB[(#t[mB ηBB, mB ηBB] : Ctx ζPB 0 0 2)] ⊢ #1 : mB ηBB :=
    var_of_get h2 ⟨1, by decide⟩ (by nvsimp [mB])
  have hin : EPB[(#t[mB ηBB] : Ctx ζPB 0 0 1)] ⊢ .lam (mB ηBB) #1 : .forallE (mB ηBB) (mB ηBB) :=
    .lamDF hB hB hB hv hv
  have hp0 := pfPB_false .nil minP_typed (.forallEDF hB (.forallEDF hB hB hB) (.forallEDF hB hB hB))
    (by simp [Level.eval_imax, Nat.imax])
  have hp1 := pfPB_false h1 hin (.forallEDF hB hB hB) (by simp [Level.eval_imax, Nat.imax])
  have hp2 := pfPB_false h2 hv hB (by simp)
  unfold minP at hp0 ⊢
  rw [erS_lam, boxIf_of_not hp0, erS_lam, boxIf_of_not hp1, erS, boxIf_of_not hp2]
  rfl

/-- The erasure of the program. -/
theorem tPB_erase : erS EpPB (canonPf EPB) Ctx.nil tPB =
    .app (.app (.lambda .anon (.lambda .anon (.bvar 0))) (.proj proj0 pFT)) (.proj proj1 pFT) := by
  have hp := pfPB_false .nil tPB_typed hB (by simp)
  unfold tPB at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hL : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (ppSig.nctors s) =>
      erS EpPB (canonPf EPB) Ctx.nil ((fun _ _ => minP : (s : Fin 1) → Fin (ppSig.nctors s) →
        Expr ζPB 0 0) s c)) = erS EpPB (canonPf EPB) Ctx.nil minP :: List.nil := by
    simp [List.ofFn_succ]
  rw [hL, erS_minP, erS_mkP]
  rfl

theorem final_pFT : Final ρP pFT :=
  final_pair (final_ctorB_P 0 (Or.inl rfl)) (final_ctorB_P 1 (Or.inr rfl))

/-- The erasure of the program evaluates to `construct iidB 1 []`. -/
theorem tPB_eval : Ev ρP (erS EpPB (canonPf EPB) Ctx.nil tPB) (.construct iidB 1 List.nil) := by
  rw [tPB_erase]
  have hF := final_ctorB_P 0 (Or.inl rfl)
  have hT := final_ctorB_P 1 (Or.inr rfl)
  have e0 := ev_proj0 final_pFT.1 hF
  have e1 := ev_proj1 final_pFT.1 hT
  refine LBEval.beta (LBEval.beta (.atom rfl) e0 (.atom rfl)) e1 ?_
  exact hT.1

/-- **Non-vacuity with `Prod` and `B`**: from the run of the erasure, `⟦tPB⟧ = ⟦B.t⟧` in the
assembly tower with codes per block and arguments. The tower is the only hypothesis. -/
theorem accept_tPB {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev ρP (erS EpPB (canonPf EPB) Ctx.nil tPB) (.construct iidB 1 List.nil) ∧
      den EPB (MP hm hi) (HPB hm hi) ν0 Ctx.nil tPB Fin.elim0 =
        den EPB (MP hm hi) (HPB hm hi) ν0 Ctx.nil (mT ηBB) Fin.elim0 := by
  refine ⟨tPB_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_BPB hm hi tPB_typed uses_tPB).2 _ tPB_eval
  have h1 : c.val = 1 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 1 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.PB
