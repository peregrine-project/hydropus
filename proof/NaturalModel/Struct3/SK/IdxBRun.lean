import NaturalModel.Struct3.SK.IdxBProg

open Metalean.OldSet

/-!
# A program with the indexed family `IB`

`tIB := IB.rec (motive := fun (b : B) (_ : IB b) => B) B.f IB.mk` in `EBI` (the major premise at
the index `B.t`). Its erasure is `case (construct iidI 0 []) [construct iidB 0 []]`; it evaluates
to `construct iidB 0 []`, and with `adequacy_BBI`, `⟦tIB⟧ = ⟦B.f⟧` (`accept_tIB`). Every hypothesis
is discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.IB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0)

universe u

/-- The motive `fun (b : B) (_ : IB b) => B`. -/
def motI {n : Nat} : Expr ζBI 0 n := .lam (mB ηBB) (.lam (mI ηII (.var (Fin.last n))) (mB ηBB))

/-- **The program.** -/
def tIB : Expr ζBI 0 0 := .recr ηII 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motI)
  (fun _ _ => mF ηBB) ![mT ηBB] (mK ηII)

section Typing
variable {n : Nat} {Γ : Ctx ζBI 0 0 n}

theorem hB : EBI[Γ] ⊢ mB ηBB : .sort (.succ .zero) := indB_typed hbBI

theorem mB_inst (a : Expr ζBI 0 n) : (mB ηBB : Expr ζBI 0 (n + 1)).inst a = mB ηBB := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem mI_typed {b : Expr ζBI 0 n} (hb : EBI[Γ] ⊢ b : mB ηBB) :
    EBI[Γ] ⊢ mI ηII b : .sort (.succ .zero) := indI_typed hiBI hb

theorem motI_typed (hΓ : EBI[Γ] ⊢ ok) :
    EBI[Γ] ⊢ (motI : Expr ζBI 0 n) :
      .forallE (mB ηBB) (.forallE (mI ηII (.var (Fin.last n))) (.sort (.succ .zero))) := by
  have h1 : EBI[Γ.snoc (mB ηBB)] ⊢ ok := hΓ.snoc ⟨_, hB⟩
  have hv : EBI[Γ.snoc (mB ηBB)] ⊢ .var (Fin.last n) : mB ηBB :=
    var_of_get h1 (Fin.last n) (by nvsimp [mB])
  have hI := mI_typed hv
  have hin : EBI[Γ.snoc (mB ηBB)] ⊢ .lam (mI ηII (.var (Fin.last n))) (mB ηBB) :
      .forallE (mI ηII (.var (Fin.last n))) (.sort (.succ .zero)) :=
    .lamDF hI .sortDF .sortDF hB hB
  exact .lamDF hB (.forallEDF hI .sortDF .sortDF) (.forallEDF hI .sortDF .sortDF) hin hin

end Typing

theorem mI_inst (a : Expr ζBI 0 0) :
    (mI ηII (.var (Fin.last 0)) : Expr ζBI 0 1).inst a = mI ηII a := by
  nvsimp [mI]
  funext i; fin_cases i; rfl

theorem motI_bt : EBI[.nil] ⊢ .app motI (mT ηBB) ≡ .lam (mI ηII (mT ηBB)) (mB ηBB) :
    .forallE (mI ηII (mT ηBB)) (.sort (.succ .zero)) := by
  have h1 : EBI[(Ctx.nil : Ctx ζBI 0 0 0).snoc (mB ηBB)] ⊢ ok := (Tele.Forall.nil).snoc ⟨_, hB⟩
  have hv : EBI[(Ctx.nil : Ctx ζBI 0 0 0).snoc (mB ηBB)] ⊢ .var (Fin.last 0) : mB ηBB :=
    var_of_get h1 (Fin.last 0) (by nvsimp [mB])
  have hI := mI_typed hv
  have hin : EBI[(Ctx.nil : Ctx ζBI 0 0 0).snoc (mB ηBB)] ⊢ .lam (mI ηII (.var (Fin.last 0)))
      (mB ηBB) : .forallE (mI ηII (.var (Fin.last 0))) (.sort (.succ .zero)) :=
    .lamDF hI .sortDF .sortDF hB hB
  have hBt : EBI[(.nil : Ctx ζBI 0 0 0)] ⊢ (mT ηBB : Expr ζBI 0 0) : mB ηBB :=
    ctorB_typed (is := Fin.elim0) hbBI
  have hIt := mI_typed hBt
  have e1 : (Expr.forallE (mI ηII (.var (Fin.last 0))) (.sort (.succ .zero)) :
      Expr ζBI 0 1).inst (mT ηBB) = .forallE (mI ηII (mT ηBB)) (.sort (.succ .zero)) := by
    simp only [Expr.inst, Expr.subst]
    rw [show ((mI ηII (.var (Fin.last 0)) : Expr ζBI 0 1)).subst _ = mI ηII (mT ηBB) from
      mI_inst (mT ηBB)]
  have e2 : (Expr.lam (mI ηII (.var (Fin.last 0))) (mB ηBB) : Expr ζBI 0 1).inst (mT ηBB) =
      .lam (mI ηII (mT ηBB)) (mB ηBB) := by
    simp only [Expr.inst, Expr.subst]
    rw [show ((mI ηII (.var (Fin.last 0)) : Expr ζBI 0 1)).subst _ = mI ηII (mT ηBB) from
      mI_inst (mT ηBB)]
    congr 1
    nvsimp [mB]
  have h := Defeq.beta (t := mB ηBB) (e' := .lam (mI ηII (.var (Fin.last 0))) (mB ηBB))
    (t' := .forallE (mI ηII (.var (Fin.last 0))) (.sort (.succ .zero))) hB
    (.forallEDF hI .sortDF .sortDF) hin hBt (by rw [e1]; exact .forallEDF hIt .sortDF .sortDF)
    (by rw [e2, e1]; exact .lamDF hIt .sortDF .sortDF hB hB)
  rw [e1, e2] at h
  exact h

theorem hBt : EBI[(.nil : Ctx ζBI 0 0 0)] ⊢ (mT ηBB : Expr ζBI 0 0) : mB ηBB :=
  ctorB_typed (is := Fin.elim0) hbBI

theorem hK : EBI[(.nil : Ctx ζBI 0 0 0)] ⊢ (mK ηII : Expr ζBI 0 0) : mI ηII (mT ηBB) :=
  ctorI_typed hiBI hbBI

/-- `motI B.t IB.mk ≡ B`. -/
theorem motI_full : EBI[.nil] ⊢ .app (.app motI (mT ηBB)) (mK ηII) ≡ mB ηBB :
    .sort (.succ .zero) := by
  have hIt := mI_typed hBt
  have h2 := Defeq.appDF hIt .sortDF motI_bt hK .sortDF
  have h3 := Defeq.beta (t := mI ηII (mT ηBB)) (e' := mB ηBB) (t' := .sort (.succ .zero)) hIt
    .sortDF hB hK (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
    (by rw [mB_inst]; exact hB)
  rw [mB_inst] at h3
  simp only [Expr.inst, Expr.subst] at h2 h3
  exact h2.trans h3

theorem motiveType_I {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζBI 0 n) (l : Level 0) :
    (EBI.get ηII).block.motiveType ηII ls ps l 0 =
      .forallE (mB ηBB) (.forallE (.ind ηII 0 ls (fun p => (ps p).wk) ![.var (Fin.last n)])
        (.sort l)) := by
  rw [hiBI]
  nvsimp [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele, mB]
  funext i; fin_cases i; rfl

theorem tIB_typed : EBI[.nil] ⊢ tIB : mB ηBB := by
  have hres : EBI[.nil] ⊢ Inductive.motiveResult ((fun _ => motI) 0)
      (![mT ηBB] : Fin 1 → Expr ζBI 0 0) (mK ηII) : .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero]
    exact motI_full.left
  have h := Defeq.recrDF (E := EBI) (Γ := .nil) (η := ηII) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
    (ms₁ := fun _ => motI) (ms₂ := fun _ => motI) (mins₁ := fun _ _ => mF ηBB)
    (mins₂ := fun _ _ => mF ηBB) (is₁ := ![mT ηBB]) (is₂ := ![mT ηBB]) (maj₁ := mK ηII)
    (maj₂ := mK ηII)
    (by rw [hiBI]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h))
    (fun p => Fin.elim0 p) ?_ ?_ ?_ ?_ hres
  · simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero] at h
    exact Defeq.defeqDF motI_full h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_I]
    exact typed_of_eq (motI_typed .nil) (by nvsimp [mI])
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [caseFnType_I hiBI]
    exact .defeqDF motI_full.symm (ctorB_typed (is := Fin.elim0) hbBI)
  · intro i; fin_cases i; rw [hiBI]
    exact typed_of_eq hBt (by nvsimp [mB, Inductive.indexType, Ctx.proj])
  · exact hK

/-! ## Uses, erasure, run -/

theorem uses_tIB : Uses (canonPf EBI) ABI Ctx.nil tIB := by
  unfold tIB
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · show Uses _ _ _ (mF ηBB); unfold mF; rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · unfold mK; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfBI_false {e T : Expr ζBI 0 0} {l : Level 0} (he : EBI[.nil] ⊢ e : T)
    (hT : EBI[.nil] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) : canonPf EBI Ctx.nil e = false := by
  simpa using ((canonPf_ok wfBI) _ _ _ _ .nil he hT).not.2 hl

/-- The erasure of the program. -/
theorem tIB_erase : erS EpBI (canonPf EBI) Ctx.nil tIB =
    .case (iidI, 0) (.construct iidI 0 List.nil) (brs0 (.construct iidB 0 List.nil :: List.nil)) := by
  have hp := pfBI_false tIB_typed hB (by simp)
  have hpF := pfBI_false (e := mF ηBB) (T := mB ηBB) (ctorB_typed (is := Fin.elim0) hbBI) hB
    (by simp)
  have hpK := pfBI_false hK (mI_typed hBt) (by simp)
  unfold tIB at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hF : erS EpBI (canonPf EBI) Ctx.nil (mF ηBB) = .construct iidB 0 List.nil := by
    unfold mF at hpF ⊢; rw [erS, boxIf_of_not hpF]; rfl
  have hKe : erS EpBI (canonPf EBI) Ctx.nil (mK ηII) = .construct iidI 0 List.nil := by
    unfold mK at hpK ⊢; rw [erS, boxIf_of_not hpK]; rfl
  have hL : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (ibSig.nctors s) =>
      erS EpBI (canonPf EBI) Ctx.nil ((fun _ _ => mF ηBB : (s : Fin 1) → Fin (ibSig.nctors s) →
        Expr ζBI 0 0) s c)) = erS EpBI (canonPf EBI) Ctx.nil (mF ηBB) :: List.nil := by
    simp [List.ofFn_succ]
  rw [hL, hF, hKe]
  rfl

/-- The erasure evaluates to `construct iidB 0 []`. -/
theorem tIB_eval : Ev ρI (erS EpBI (canonPf EBI) Ctx.nil tIB) (.construct iidB 0 List.nil) := by
  rw [tIB_erase]
  exact (ev_case_I ⟨_, rfl, rfl⟩ final_ctorI.1 final_ctorI.2
    (b := .construct iidB 0 List.nil) rfl _).2 (final_ctorB_I 0 (Or.inl rfl)).1

/-- **Non-vacuity with an indexed family**: from the run of the erasure, `⟦tIB⟧ = ⟦B.f⟧` in the
assembly tower with codes per block and arguments. The tower is the only hypothesis. -/
theorem accept_tIB {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev ρI (erS EpBI (canonPf EBI) Ctx.nil tIB) (.construct iidB 0 List.nil) ∧
      den EBI (NaturalModel.Struct3.BlockKB.MR hm hi ρI) (HBI hm hi) ν0 Ctx.nil tIB Fin.elim0 =
        den EBI (NaturalModel.Struct3.BlockKB.MR hm hi ρI) (HBI hm hi) ν0 Ctx.nil (mF ηBB)
          Fin.elim0 := by
  refine ⟨tIB_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_BBI hm hi tIB_typed uses_tIB).2 _ tIB_eval
  have h1 : c.val = 0 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 0 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.IB
