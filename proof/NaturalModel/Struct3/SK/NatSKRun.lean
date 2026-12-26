import NaturalModel.Struct3.SK.NatSKProg
import NaturalModel.LBEvalFuel.MachineSound

open Metalean.OldSet

/-!
# A program with `Nat.rec` over codes per block

`tBN := Nat.rec (motive := fun _ => B) B.t (fun _ ih => ih) 2` in `EBN` (`B`, `Nat`). Its erasure
applies the λ□ fixpoint `recHN` to `2`; the minor premise of `succ` returns the recursive call,
twice. It evaluates to `construct iidB 1 []` (the machine, `rfl`), and with `adequacy_BN`,
`⟦tBN⟧ = ⟦B.t⟧` (`accept_tBN2`). Every hypothesis is discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.NS

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock mN mZ mS indN_typed mN_typed mZ_typed mS_typed motN motN_typed
  recAllowedN)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.NatI (iidN recHN)
open NaturalModel.Struct3.NatK (caseFnType_zeroG caseFnType_succG motiveType_G)

universe u

/-- `fun _ : Nat => B`. -/
def mvNB {n : Nat} : Expr ζBN 0 n := .lam (mN ηNN) (mB ηBN)
/-- `fun n (ih : B) => ih`. -/
def ihB : Expr ζBN 0 0 := .lam (mN ηNN) (.lam (mB ηBN) #1)
/-- The literal `2`. -/
def twoBN {n : Nat} : Expr ζBN 0 n := mS ηNN (mS ηNN (mZ ηNN))
/-- The minor premises. -/
def minsBN : (t : Fin 1) → Fin (nSig.nctors t) → Expr ζBN 0 0 :=
  fun _ c => if c.val = 0 then mT ηBN else ihB

/-- **The program** `Nat.rec (motive := fun _ => B) B.t (fun _ ih => ih) 2`. -/
def tBN : Expr ζBN 0 0 :=
  .recr ηNN 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => mvNB) minsBN Fin.elim0 twoBN

section Input
variable {n : Nat} {Γ : Ctx ζBN 0 0 n}

theorem hBN : EBN[Γ] ⊢ mB ηBN : .sort (.succ .zero) := indB_typed hbBN

theorem mB_instN (a : Expr ζBN 0 n) : (mB ηBN : Expr ζBN 0 (n + 1)).inst a = mB ηBN := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem mvNB_beta {a : Expr ζBN 0 n} (ha : EBN[Γ] ⊢ a : mN ηNN) :
    EBN[Γ] ⊢ .app mvNB a ≡ mB ηBN : .sort (.succ .zero) := by
  have h := Defeq.beta (t := mN ηNN) (e' := mB ηBN) (t' := .sort (.succ .zero)) (mN_typed hnBN)
    .sortDF hBN ha .sortDF (by rw [mB_instN]; exact hBN)
  rw [mB_instN] at h
  exact h

theorem mvNB_typed : EBN[Γ] ⊢ mvNB : motN ηNN (.succ .zero) :=
  .lamDF (mN_typed hnBN) .sortDF .sortDF hBN hBN

theorem twoBN_typed : EBN[Γ] ⊢ twoBN : mN ηNN :=
  mS_typed hnBN (mS_typed hnBN (mZ_typed hnBN))

end Input

theorem minTyBN_defeq :
    EBN[.nil] ⊢ .forallE (mN ηNN) (.forallE (.app mvNB #0) (.app mvNB (mS ηNN #0))) ≡
      .forallE (mN ηNN) (.forallE (mB ηBN) (mB ηBN)) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) := by
  have h1 : EBN[(#t[mN ηNN] : Ctx ζBN 0 0 1)] ⊢ ok := .snoc .nil ⟨_, mN_typed hnBN⟩
  have hv : EBN[(#t[mN ηNN] : Ctx ζBN 0 0 1)] ⊢ #0 : mN ηNN := var_of_get h1 ⟨0, by decide⟩ (by simp [Ctx.get, mN, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  have hβ0 := mvNB_beta hv
  have h2 : EBN[(#t[mN ηNN, .app mvNB #0] : Ctx ζBN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hβ0.left⟩
  have h2' : EBN[(#t[mN ηNN, mB ηBN] : Ctx ζBN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hBN⟩
  have hβ1 : EBN[(#t[mN ηNN, .app mvNB #0] : Ctx ζBN 0 0 2)] ⊢ .app mvNB (mS ηNN #0) ≡ mB ηBN :
      .sort (.succ .zero) :=
    mvNB_beta (mS_typed hnBN (var_of_get h2 ⟨0, by decide⟩ (by simp [Ctx.get, mN, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])))
  have hβ2 : EBN[(#t[mN ηNN, mB ηBN] : Ctx ζBN 0 0 2)] ⊢ .app mvNB (mS ηNN #0) ≡ mB ηBN :
      .sort (.succ .zero) :=
    mvNB_beta (mS_typed hnBN (var_of_get h2' ⟨0, by decide⟩ (by simp [Ctx.get, mN, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])))
  have hin : EBN[(#t[mN ηNN] : Ctx ζBN 0 0 1)] ⊢ .forallE (.app mvNB #0) (.app mvNB (mS ηNN #0)) ≡
      .forallE (mB ηBN) (mB ηBN) : .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF hβ0 hβ1 hβ2
  exact .forallEDF (mN_typed hnBN) hin hin

theorem ihB_typed : EBN[.nil] ⊢ ihB : .forallE (mN ηNN) (.forallE (mB ηBN) (mB ηBN)) := by
  have h1 : EBN[(#t[mN ηNN] : Ctx ζBN 0 0 1)] ⊢ ok := .snoc .nil ⟨_, mN_typed hnBN⟩
  have h2 : EBN[(#t[mN ηNN, mB ηBN] : Ctx ζBN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hBN⟩
  have hv : EBN[(#t[mN ηNN, mB ηBN] : Ctx ζBN 0 0 2)] ⊢ #1 : mB ηBN :=
    var_of_get h2 ⟨1, by decide⟩ (by simp [Ctx.get, mN, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  have hin : EBN[(#t[mN ηNN] : Ctx ζBN 0 0 1)] ⊢ .lam (mB ηBN) #1 : .forallE (mB ηBN) (mB ηBN) :=
    .lamDF hBN hBN hBN hv hv
  exact .lamDF (mN_typed hnBN) (.forallEDF hBN hBN hBN) (.forallEDF hBN hBN hBN) hin hin

theorem hTBN0 : EBN[(.nil : Ctx ζBN 0 0 0)] ⊢ (mT ηBN : Expr ζBN 0 0) : mB ηBN :=
  ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
    (recFds := Fin.elim0) (is := Fin.elim0) hbBN

theorem tBN_typed : EBN[.nil] ⊢ tBN : mB ηBN := by
  have h := Defeq.recrDF (E := EBN) (Γ := .nil) (η := ηNN) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => mvNB)
    (ms₂ := fun _ => mvNB) (mins₁ := minsBN) (mins₂ := minsBN) (is₁ := Fin.elim0)
    (is₂ := Fin.elim0) (maj₁ := twoBN) (maj₂ := twoBN) (recAllowedN hnBN) (fun p => Fin.elim0 p)
    ?_ ?_ (fun i => Fin.elim0 i) twoBN_typed ?_
  · have h' := typed_of_eq h (T' := .app mvNB twoBN) (by
      simp only [Inductive.motiveResult, Expr.apps_zero])
    exact .defeqDF (mvNB_beta twoBN_typed) h'
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_G hnBN]; exact mvNB_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · show EBN[.nil] ⊢ mT ηBN :
        (EBN.get ηNN).block.caseFnType ηNN Fin.elim0 Fin.elim0 (fun _ => mvNB) 0 0
      rw [caseFnType_zeroG hnBN]
      exact .defeqDF (mvNB_beta (mZ_typed hnBN)).symm hTBN0
    · show EBN[.nil] ⊢ ihB :
        (EBN.get ηNN).block.caseFnType ηNN Fin.elim0 Fin.elim0 (fun _ => mvNB) 0 1
      rw [caseFnType_succG hnBN]
      refine typed_of_eq (.defeqDF minTyBN_defeq.symm ihB_typed) ?_
      simp [mvNB, mN, mB, mS, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff, Fin.forall_fin_one]
    · exact absurd hc (by simp)
  · exact .appDF (mN_typed hnBN) .sortDF mvNB_typed twoBN_typed .sortDF

/-! ## Uses, erasure, run -/

theorem uses_tBN : Uses (canonPf EBN) ABN Ctx.nil tBN := by
  unfold tBN
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · fin_cases s; fin_cases c
    · show Uses _ _ _ (mT ηBN); unfold mT; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · show Uses _ _ _ ihB; unfold ihB
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; trivial
  · unfold twoBN mS; rw [Uses]
    refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
    fin_cases f
    show Uses _ _ _ (Expr.ctor ηNN 0 1 _ _ _ _); rw [Uses]
    refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
    fin_cases f
    show Uses _ _ _ (mZ ηNN); unfold mZ; rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfBN_false {n : Nat} {Γ : Ctx ζBN 0 0 n} {e T : Expr ζBN 0 n} {l : Level 0}
    (hΓ : EBN[Γ] ⊢ ok) (he : EBN[Γ] ⊢ e : T) (hT : EBN[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EBN Γ e = false := by
  simpa using ((canonPf_ok wfBN) _ _ _ _ hΓ he hT).not.2 hl

theorem erS_ctorBN0 {n : Nat} {Γ : Ctx ζBN 0 0 n} (hΓ : EBN[Γ] ⊢ ok) :
    erS EpBN (canonPf EBN) Γ (mZ ηNN) = .construct iidN 0 List.nil := by
  have h := pfBN_false hΓ (mZ_typed hnBN) (mN_typed hnBN) (by simp)
  unfold mZ at h ⊢
  rw [erS, boxIf_of_not h]
  rfl

theorem erS_ctorBN1 {n : Nat} {Γ : Ctx ζBN 0 0 n} (hΓ : EBN[Γ] ⊢ ok) {a : Expr ζBN 0 n}
    (ha : EBN[Γ] ⊢ a : mN ηNN) :
    erS EpBN (canonPf EBN) Γ (mS ηNN a) =
      .app (.construct iidN 1 List.nil) (erS EpBN (canonPf EBN) Γ a) := by
  have h := pfBN_false hΓ (mS_typed hnBN ha) (mN_typed hnBN) (by simp)
  unfold mS at h ⊢
  rw [erS, boxIf_of_not h]
  rfl

theorem erS_tBN : erS EpBN (canonPf EBN) .nil tBN =
    .app (.app (.app recHN (.construct iidB 1 List.nil))
      (.lambda .anon (.lambda .anon (.bvar 0))))
      (.app (.construct iidN 1 List.nil) (.app (.construct iidN 1 List.nil)
        (.construct iidN 0 List.nil))) := by
  have hΓ0 : EBN[(Ctx.nil : Ctx ζBN 0 0 0)] ⊢ ok := .nil
  have h0 := pfBN_false hΓ0 tBN_typed hBN (by simp)
  unfold tBN at h0 ⊢
  rw [erS, boxIf_of_not h0]
  have h1 : EBN[(#t[mN ηNN] : Ctx ζBN 0 0 1)] ⊢ ok := .snoc .nil ⟨_, mN_typed hnBN⟩
  have h2 : EBN[(#t[mN ηNN, mB ηBN] : Ctx ζBN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hBN⟩
  have hv : EBN[(#t[mN ηNN, mB ηBN] : Ctx ζBN 0 0 2)] ⊢ #1 : mB ηBN :=
    var_of_get h2 ⟨1, by decide⟩ (by simp [Ctx.get, mN, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  have hPi : EBN[(Ctx.nil : Ctx ζBN 0 0 0)] ⊢ .forallE (mN ηNN) (.forallE (mB ηBN) (mB ηBN)) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (mN_typed hnBN) (.forallEDF hBN hBN hBN) (.forallEDF hBN hBN hBN)
  have hs0 := pfBN_false hΓ0 ihB_typed hPi (by simp [Level.eval_imax, Nat.imax])
  have hin : EBN[(#t[mN ηNN] : Ctx ζBN 0 0 1)] ⊢ .lam (mB ηBN) #1 : .forallE (mB ηBN) (mB ηBN) :=
    .lamDF hBN hBN hBN hv hv
  have hs1 := pfBN_false h1 hin (.forallEDF hBN hBN hBN) (by simp [Level.eval_imax, Nat.imax])
  have hv0 := pfBN_false h2 hv hBN (by simp)
  have hT := pfBN_false hΓ0 hTBN0 hBN (by simp)
  have hih : erS EpBN (canonPf EBN) Ctx.nil ihB = .lambda .anon (.lambda .anon (.bvar 0)) := by
    unfold ihB at hs0 ⊢
    rw [erS_lam, boxIf_of_not hs0, erS_lam, boxIf_of_not hs1, erS_var, boxIf_of_not hv0]
    rfl
  have hmT : erS EpBN (canonPf EBN) Ctx.nil (mT ηBN) = .construct iidB 1 List.nil := by
    unfold mT at hT ⊢; rw [erS, boxIf_of_not hT]; rfl
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    Fin.succ_zero_eq_one]
  show mkApps recHN (erS EpBN (canonPf EBN) Ctx.nil (mT ηBN) :: erS EpBN (canonPf EBN) Ctx.nil ihB ::
    erS EpBN (canonPf EBN) Ctx.nil twoBN :: List.nil) = _
  rw [hmT, hih]
  unfold twoBN
  rw [erS_ctorBN1 hΓ0 (mS_typed hnBN (mZ_typed hnBN)), erS_ctorBN1 hΓ0 (mZ_typed hnBN),
    erS_ctorBN0 hΓ0]
  rfl

/-- The erasure evaluates to `construct iidB 1 []` (checked by the kernel). -/
theorem tBN_eval : Ev (ρNX List.nil) (erS EpBN (canonPf EBN) .nil tBN)
    (.construct iidB 1 List.nil) := by
  rw [erS_tBN]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

/-- **Non-vacuity with `Nat.rec` over codes per block**: from the run of the erasure,
`⟦tBN⟧ = ⟦B.t⟧`. The tower is the only hypothesis. -/
theorem accept_tBN2 {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev (ρNX List.nil) (erS EpBN (canonPf EBN) Ctx.nil tBN) (.construct iidB 1 List.nil) ∧
      den EBN (NaturalModel.Struct3.BlockKB.MR hm hi (ρNX List.nil)) (HBN hm hi) ν0 Ctx.nil tBN
          Fin.elim0 =
        den EBN (NaturalModel.Struct3.BlockKB.MR hm hi (ρNX List.nil)) (HBN hm hi) ν0 Ctx.nil
          (mT ηBN) Fin.elim0 := by
  refine ⟨tBN_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_BN hm hi tBN_typed uses_tBN).2 _ tBN_eval
  have h1 : c.val = 1 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 1 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.NS
