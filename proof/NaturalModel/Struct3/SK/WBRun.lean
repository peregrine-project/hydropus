import NaturalModel.Struct3.SK.WBProg

open Metalean.OldSet

/-!
# A program with the recursive field of positive arity

`tW := W.rec (motive := fun _ => B) B.t (fun f ih => ih B.f) (W.node (fun _ => W.leaf))` in `EBW`.
Its erasure applies the λ□ fixpoint `recHW` to the node; the recursive call goes through the
function field (`ih B.f` is the fixpoint at `(fun _ => leaf) B.f`). It evaluates to
`construct iidB 1 []`, and with `adequacy_BW`, `⟦tW⟧ = ⟦B.t⟧` (`accept_tW`). Every hypothesis is
discharged except the tower.
-/

namespace NaturalModel.Struct3.SK.WB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)

universe u

/-- The motive `fun _ : W => B`. -/
def motW {n : Nat} : Expr ζBW 0 n := .lam (mW ηWW) (mB ηBB)

/-- The minor premise of `node`: `fun f ih => ih B.f`. -/
def nodeMin {n : Nat} : Expr ζBW 0 n :=
  .lam (FTW ηBB ηWW) (.lam (ihTW ηBB (motW : Expr ζBW 0 n)) (.app (.var (Fin.last (n + 1))) (mF ηBB)))

/-- The major premise `W.node (fun _ => W.leaf)`. -/
def majW : Expr ζBW 0 0 := mNd ηWW (.lam (mB ηBB) (mL ηWW))

/-- **The program.** -/
def tW : Expr ζBW 0 0 := .recr ηWW 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motW)
  (fun _ => ![mT ηBB, nodeMin]) Fin.elim0 majW

section Typing
variable {n : Nat} {Γ : Ctx ζBW 0 0 n}

theorem hBW : EBW[Γ] ⊢ mB ηBB : .sort (.succ .zero) := indB_typed hbBW
theorem hWT : EBW[Γ] ⊢ mW ηWW : .sort (.succ .zero) := mW_typed hwBW

theorem mB_instW (a : Expr ζBW 0 n) : (mB ηBB : Expr ζBW 0 (n + 1)).inst a = mB ηBB := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem motW_wk : (motW : Expr ζBW 0 n).wk = motW := by
  simp only [motW, mW, mB, Expr.wk, Expr.wkFrom, Expr.rename]
  congr 1 <;> congr 1 <;> funext i <;> exact i.elim0

theorem motW_typed : EBW[Γ] ⊢ (motW : Expr ζBW 0 n) : .forallE (mW ηWW) (.sort (.succ .zero)) :=
  .lamDF hWT .sortDF .sortDF hBW hBW

/-- `motW a ≡ B`. -/
theorem motW_app {a : Expr ζBW 0 n} (ha : EBW[Γ] ⊢ a : mW ηWW) :
    EBW[Γ] ⊢ .app motW a ≡ mB ηBB : .sort (.succ .zero) := by
  have h := Defeq.beta (t := mW ηWW) (e' := mB ηBB) (t' := .sort (.succ .zero)) hWT .sortDF hBW ha
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF) (by rw [mB_instW]; exact hBW)
  rw [mB_instW] at h
  simp only [Expr.inst, Expr.subst] at h
  exact h

end Typing

section TypingNode
variable {n : Nat} {Γ : Ctx ζBW 0 0 n} (hΓ : EBW[Γ] ⊢ ok)
include hΓ

theorem hmtW : EBW[Γ] ⊢ (motW : Expr ζBW 0 n) : .forallE (mW ηWW) (.sort (.succ .zero)) :=
  motW_typed

theorem varIH_typed : EBW[ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)] ⊢
    (.var (Fin.last (n + 1)) : Expr ζBW 0 (n + 2)) :
      .forallE (mB ηBB) (.app motW (.app (.var ⟨n, by omega⟩) (.var (Fin.last (n + 2))))) := by
  refine var_of_get (hΓW2 hwBW hbBW hΓ (hmtW hΓ)) _ ?_
  nvsimp [Ctx.get, ihTW, motW, mB, mW, Expr.wk, Expr.wkFrom, Expr.rename]
  exact Fin.ext (by simp)

theorem varF2_typed : EBW[ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)] ⊢
    (.var ⟨n, by omega⟩ : Expr ζBW 0 (n + 2)) : FTW ηBB ηWW := by
  refine var_of_get (hΓW2 hwBW hbBW hΓ (hmtW hΓ)) _ ?_
  nvsimp [Ctx.get, ihTW, motW, mB, mW, Expr.wk, Expr.wkFrom, Expr.rename]

theorem varF3_typed : EBW[(ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)).snoc (mB ηBB)] ⊢
    (.var ⟨n, by omega⟩ : Expr ζBW 0 (n + 3)) : FTW ηBB ηWW := by
  refine var_of_get ((hΓW2 hwBW hbBW hΓ (hmtW hΓ)).snoc ⟨_, hBW⟩) _ ?_
  nvsimp [Ctx.get, ihTW, motW, mB, mW, Expr.wk, Expr.wkFrom, Expr.rename]

/-- `motW (f b) : Type` under the binder `b : B`. -/
theorem ihBody_typed : EBW[(ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)).snoc (mB ηBB)] ⊢
    (.app motW (.app (.var ⟨n, by omega⟩) (.var (Fin.last (n + 2)))) : Expr ζBW 0 (n + 3)) :
      .sort (.succ .zero) := by
  have hctx : EBW[(ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)).snoc (mB ηBB)] ⊢ ok :=
    (hΓW2 hwBW hbBW hΓ (hmtW hΓ)).snoc ⟨_, hBW⟩
  have hb : EBW[(ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)).snoc (mB ηBB)] ⊢
      (.var (Fin.last (n + 2)) : Expr ζBW 0 (n + 3)) : mB ηBB := by
    refine var_of_get hctx _ ?_
    nvsimp [Ctx.get, mB, Expr.wk, Expr.wkFrom, Expr.rename]
  have hfb := Defeq.appDF (t := mB ηBB) (t' := mW ηWW) hBW hWT (varF3_typed hΓ) hb
    (by rw [mW_inst]; exact hWT)
  rw [mW_inst] at hfb
  have h := Defeq.appDF (t := mW ηWW) (t' := .sort (.succ .zero)) hWT .sortDF motW_typed hfb
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simp only [Expr.inst, Expr.subst] at h
  exact h

/-- The body `ih B.f` of the minor premise of `node`, at the codomain of the minor's type. -/
theorem nodeBody_typed : EBW[ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)] ⊢
    (.app (.var (Fin.last (n + 1))) (mF ηBB) : Expr ζBW 0 (n + 2)) : codW ηWW (motW : Expr ζBW 0 n) := by
  have hFb : EBW[ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)] ⊢ (mF ηBB : Expr ζBW 0 (n + 2)) : mB ηBB :=
    ctorB_typed (is := Fin.elim0) hbBW
  have e1 : (Expr.app (motW : Expr ζBW 0 (n + 3))
      (.app (.var ⟨n, by omega⟩) (.var (Fin.last (n + 2))))).inst (mF ηBB) =
      .app motW (.app (.var ⟨n, by omega⟩) (mF ηBB)) := by
    nvsimp [motW, mW, mB, mF, Expr.inst, Expr.subst]
  have hfF := Defeq.appDF (t := mB ηBB) (t' := mW ηWW) hBW hWT (varF2_typed hΓ) hFb
    (by rw [mW_inst]; exact hWT)
  rw [mW_inst] at hfF
  have hA := motW_app hfF
  have h0 := Defeq.appDF (t := mB ηBB)
    (t' := .app motW (.app (.var ⟨n, by omega⟩) (.var (Fin.last (n + 2))))) hBW
    (ihBody_typed hΓ) (varIH_typed hΓ) hFb (by rw [e1]; exact hA.left)
  rw [e1] at h0
  have hnd : EBW[ΓW2 ηBB ηWW Γ (motW : Expr ζBW 0 n)] ⊢ (.ctor ηWW 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζBW 0 (n + 2)) : mW ηWW := by
    have h := mNd_typed hwBW hbBW (varF2_typed hΓ)
    have e : (.ctor ηWW 0 1 Fin.elim0 Fin.elim0 Fin.elim0
        (fun _ => .var (Fin.castSucc (Fin.last n))) : Expr ζBW 0 (n + 2)) =
        mNd ηWW (.var ⟨n, by omega⟩) := by
      unfold mNd; congr 1; funext i; fin_cases i; exact congrArg _ (Fin.ext (by simp))
    rw [e]; exact h
  have hB' := motW_app hnd
  have hcod : codW ηWW (motW : Expr ζBW 0 n) = .app motW (.ctor ηWW 0 1 Fin.elim0 Fin.elim0
      Fin.elim0 (fun _ => .var (Fin.castSucc (Fin.last n)))) := by
    simp only [codW, motW_wk]
  rw [hcod]
  exact .defeqDF (hA.trans hB'.symm) h0

theorem nodeMin_typed : EBW[Γ] ⊢ (nodeMin : Expr ζBW 0 n) :
    .forallE (FTW ηBB ηWW) (.forallE (ihTW ηBB (motW : Expr ζBW 0 n)) (codW ηWW motW)) := by
  have hin : EBW[ΓW1 ηBB ηWW Γ] ⊢ (.lam (ihTW ηBB (motW : Expr ζBW 0 n))
      (.app (.var (Fin.last (n + 1))) (mF ηBB)) : Expr ζBW 0 (n + 1)) :
      .forallE (ihTW ηBB motW) (codW ηWW motW) :=
    .lamDF (ihTW_typed hwBW hbBW hΓ (hmtW hΓ)) (codW_typed hwBW hbBW hΓ (hmtW hΓ))
      (codW_typed hwBW hbBW hΓ (hmtW hΓ)) (nodeBody_typed hΓ) (nodeBody_typed hΓ)
  exact .lamDF (FTW_typed hwBW hbBW hΓ) (piW_typed hwBW hbBW hΓ (hmtW hΓ))
    (piW_typed hwBW hbBW hΓ (hmtW hΓ)) hin hin

end TypingNode

theorem gW_typed : EBW[(.nil : Ctx ζBW 0 0 0)] ⊢ (.lam (mB ηBB) (mL ηWW) : Expr ζBW 0 0) :
    FTW ηBB ηWW :=
  .lamDF hBW hWT hWT (mL_typed hwBW) (mL_typed hwBW)

theorem majW_typed : EBW[(.nil : Ctx ζBW 0 0 0)] ⊢ majW : mW ηWW :=
  mNd_typed hwBW hbBW gW_typed

theorem tW_typed : EBW[.nil] ⊢ tW : mB ηBB := by
  have hm := motW_app (Γ := (.nil : Ctx ζBW 0 0 0)) majW_typed
  have hres : EBW[.nil] ⊢ Inductive.motiveResult ((fun _ => motW) 0)
      (Fin.elim0 : Fin 0 → Expr ζBW 0 0) majW : .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact hm.left
  have h := Defeq.recrDF (E := EBW) (Γ := .nil) (η := ηWW) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
    (ms₁ := fun _ => motW) (ms₂ := fun _ => motW) (mins₁ := fun _ => ![mT ηBB, nodeMin])
    (mins₂ := fun _ => ![mT ηBB, nodeMin]) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := majW)
    (maj₂ := majW)
    (by rw [hwBW]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h))
    (fun p => Fin.elim0 p) ?_ ?_ (fun i => Fin.elim0 i) majW_typed hres
  · simp only [Inductive.motiveResult, Expr.apps_zero] at h
    exact Defeq.defeqDF hm h
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_W hwBW]
    exact motW_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · exact typed_of_eq (.defeqDF (motW_app (mL_typed hwBW)).symm
        (ctorB_typed (is := Fin.elim0) hbBW))
        (caseFnType_leafW hwBW (n := 0) (fun _ => (motW : Expr ζBW 0 0))).symm
    · exact typed_of_eq (nodeMin_typed .nil)
        (caseFnType_nodeW hwBW (n := 0) (fun _ => (motW : Expr ζBW 0 0))).symm
    · exact absurd hc (by simp)

/-! ## Uses, erasure, run -/

theorem uses_tW : Uses (canonPf EBW) ABW Ctx.nil tW := by
  unfold tW
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · show Uses _ _ _ (mT ηBB); unfold mT; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · show Uses _ _ _ nodeMin
      unfold nodeMin
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ⟨by rw [Uses]; trivial, ?_⟩
      unfold mF; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · exact absurd hc (by simp)
  · unfold majW mNd; rw [Uses]
    refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
    fin_cases f
    show Uses _ _ _ (.lam (mB ηBB) (mL ηWW))
    rw [Uses]; refine Or.inr ?_
    unfold mL; rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfW_false {n : Nat} {Γ : Ctx ζBW 0 0 n} {e T : Expr ζBW 0 n} {l : Level 0}
    (hΓ : EBW[Γ] ⊢ ok) (he : EBW[Γ] ⊢ e : T) (hT : EBW[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EBW Γ e = false := by
  simpa using ((canonPf_ok wfBW) _ _ _ _ hΓ he hT).not.2 hl

/-- The realizer of the node's field: `λ _. construct iidW 0 []`. -/
def gWv : LBTerm := .lambda .anon (.construct iidW 0 List.nil)
/-- The erased minor premise of `node`: `λ f ih. ih (construct iidB 0 [])`. -/
def svW : LBTerm := .lambda .anon (.lambda .anon (.app (.bvar 0) (.construct iidB 0 List.nil)))

/-- The erasure of the program. -/
theorem tW_erase : erS EpBW (canonPf EBW) Ctx.nil tW =
    .app (.app (.app recHW (.construct iidB 1 List.nil)) svW)
      (.app (.construct iidW 1 List.nil) gWv) := by
  have h0 : EBW[(Ctx.nil : Ctx ζBW 0 0 0)] ⊢ ok := .nil
  have hp := pfW_false h0 tW_typed hBW (by simp)
  have hpT := pfW_false h0 (e := mT ηBB) (ctorB_typed (is := Fin.elim0) hbBW) hBW (by simp)
  have hpM := pfW_false h0 majW_typed hWT (by simp)
  have hpg := pfW_false h0 gW_typed (FTW_typed hwBW hbBW h0) (by simp)
  have h1 : EBW[(Ctx.nil : Ctx ζBW 0 0 0).snoc (mB ηBB)] ⊢ ok := h0.snoc ⟨_, hBW⟩
  have hpL := pfW_false h1 (mL_typed hwBW) hWT (by simp)
  have hpN := pfW_false h0 (nodeMin_typed h0)
    (.forallEDF (FTW_typed hwBW hbBW h0) (piW_typed hwBW hbBW h0 (hmtW h0))
      (piW_typed hwBW hbBW h0 (hmtW h0))) (by simp [Level.eval_imax])
  have hΓ1 := hΓW1 hwBW hbBW h0
  have hΓ2 := hΓW2 hwBW hbBW h0 (hmtW h0)
  have hpI := pfW_false hΓ1 (e := .lam (ihTW ηBB (motW : Expr ζBW 0 0))
      (.app (.var (Fin.last 1)) (mF ηBB)))
    (.lamDF (ihTW_typed hwBW hbBW h0 (hmtW h0)) (codW_typed hwBW hbBW h0 (hmtW h0))
      (codW_typed hwBW hbBW h0 (hmtW h0)) (nodeBody_typed h0) (nodeBody_typed h0))
    (piW_typed hwBW hbBW h0 (hmtW h0)) (by simp [Level.eval_imax])
  have hpA := pfW_false hΓ2 (nodeBody_typed h0) (codW_typed hwBW hbBW h0 (hmtW h0)) (by simp)
  have hpV := pfW_false hΓ2 (varIH_typed h0)
    (.forallEDF hBW (ihBody_typed h0) (ihBody_typed h0)) (by simp [Level.eval_imax])
  have hpF := pfW_false hΓ2 (e := mF ηBB) (ctorB_typed (is := Fin.elim0) hbBW) hBW (by simp)
  unfold tW at hp ⊢
  rw [erS, boxIf_of_not hp]
  have hL : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (wSig.nctors s) =>
      erS EpBW (canonPf EBW) Ctx.nil ((fun _ => ![mT ηBB, nodeMin] : (s : Fin 1) →
        Fin (wSig.nctors s) → Expr ζBW 0 0) s c)) =
      erS EpBW (canonPf EBW) Ctx.nil (mT ηBB) :: erS EpBW (canonPf EBW) Ctx.nil nodeMin ::
        List.nil := by
    simp [List.ofFn_succ]
  have hT' : erS EpBW (canonPf EBW) Ctx.nil (mT ηBB) = .construct iidB 1 List.nil := by
    unfold mT at hpT ⊢; rw [erS, boxIf_of_not hpT]; rfl
  have hFe : erS EpBW (canonPf EBW) (ΓW2 ηBB ηWW Ctx.nil (motW : Expr ζBW 0 0)) (mF ηBB) =
      .construct iidB 0 List.nil := by
    unfold mF at hpF ⊢; rw [erS, boxIf_of_not hpF]; rfl
  have hN : erS EpBW (canonPf EBW) Ctx.nil nodeMin = svW := by
    unfold nodeMin at hpN ⊢
    rw [erS_lam, boxIf_of_not hpN, erS_lam, boxIf_of_not hpI, erS_app, boxIf_of_not hpA, erS_var,
      boxIf_of_not hpV, hFe]
    rfl
  have hLe : erS EpBW (canonPf EBW) ((Ctx.nil : Ctx ζBW 0 0 0).snoc (mB ηBB)) (mL ηWW) =
      .construct iidW 0 List.nil := by
    unfold mL at hpL ⊢; rw [erS, boxIf_of_not hpL]; rfl
  have hG : erS EpBW (canonPf EBW) Ctx.nil (.lam (mB ηBB) (mL ηWW)) = gWv := by
    rw [erS_lam, boxIf_of_not hpg, hLe]; rfl
  have hM : erS EpBW (canonPf EBW) Ctx.nil majW = .app (.construct iidW 1 List.nil) gWv := by
    unfold majW mNd at hpM ⊢
    rw [erS, boxIf_of_not hpM]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [show (![Expr.lam (mB ηBB) (mL ηWW)] : Fin 1 → Expr ζBW 0 0) 0 = .lam (mB ηBB) (mL ηWW) from rfl,
      hG]
    rfl
  rw [hL, hT', hN, hM]
  rfl

/-- The erasure evaluates to `construct iidB 1 []`: the fixpoint at the node calls the erased
minor premise with the field `λ _. leaf` and the induction hypothesis `λ b. fixW (g b)`, which is
applied to `B.f` and runs the fixpoint at `leaf`. -/
theorem tW_eval : Ev ρW (erS EpBW (canonPf EBW) Ctx.nil tW) (.construct iidB 1 List.nil) := by
  rw [tW_erase]
  have hz : closedn 0 (.construct iidB 1 List.nil) = true := rfl
  have hs : closedn 0 svW = true := rfl
  have hzf : Final ρW (.construct iidB 1 List.nil) := final_ctorB_W 1 (Or.inr rfl)
  have hgf : Final ρW gWv := ⟨.atom rfl, fun _ h => Test.LBEval.deterministic h (.atom rfl)⟩
  have hgc : closedn 0 gWv = true := rfl
  have hb0f : Final ρW (.construct iidB 0 List.nil) := final_ctorB_W 0 (Or.inl rfl)
  refine ev_fixW_app hz hs (ev_headW hz hs hzf.1 (.atom rfl)) (ev_node hgf.1) ?_
  refine ev_fnW_node hz hs hgf hgc ?_
  refine LBEval.beta (na := .anon) (b := .app (.bvar 0) (.construct iidB 0 List.nil)) ?_
    (final_ihW hz hs).1 ?_
  · exact LBEval.beta (.atom rfl) hgf.1 (by simp [csubst]; exact .atom rfl)
  · have e : csubst (ihW (.construct iidB 1 List.nil) svW gWv) 0
        (.app (.bvar 0) (.construct iidB 0 List.nil)) =
        .app (ihW (.construct iidB 1 List.nil) svW gWv) (.construct iidB 0 List.nil) := by
      simp [csubst, csubstL]
    rw [e]
    exact ev_ihW hz hs hgc hb0f rfl
      (LBEval.beta (.atom rfl) hb0f.1 (by simp [csubst, gWv]; exact .atom rfl))
      (ev_fnW_leaf hz hs hzf)

/-- **Non-vacuity with a recursive field of positive arity**: from the run of the erasure,
`⟦tW⟧ = ⟦B.t⟧` in the assembly tower with codes per block and arguments. The tower is the only
hypothesis. -/
theorem accept_tW {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    Ev ρW (erS EpBW (canonPf EBW) Ctx.nil tW) (.construct iidB 1 List.nil) ∧
      den EBW (NaturalModel.Struct3.BlockKB.MR hm hi ρW) (HBW hm hi) ν0 Ctx.nil tW Fin.elim0 =
        den EBW (NaturalModel.Struct3.BlockKB.MR hm hi ρW) (HBW hm hi) ν0 Ctx.nil (mT ηBB)
          Fin.elim0 := by
  refine ⟨tW_eval, ?_⟩
  obtain ⟨c, hc, hv⟩ := (adequacy_BW hm hi tW_typed uses_tW).2 _ tW_eval
  have h1 : c.val = 1 := by
    simp only [LBTerm.construct.injEq, true_and, and_true] at hc
    exact hc.symm
  obtain rfl : c = 1 := Fin.ext h1
  exact hv

end NaturalModel.Struct3.SK.WB
