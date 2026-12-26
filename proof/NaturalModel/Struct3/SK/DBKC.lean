import NaturalModel.Struct3.SK.DBK

open Metalean.OldSet

/-!
# The constructors of `D` realised

For `D` declared after a prefix `E₀` (head values `H₀`, the head `ηB₀` of `B` there), in the model
`asmSmallKK W` with a relation family `W` that is `RDt` on the trees of `D` (`hWD'`): `decode_D`,
`real_baseD` (`base` by `construct iidD 0 []`), `real_stepD` (`step b d` by `stepV ⌜b⌝ ⌜d⌝`, the
field realised at `⟦B⟧`, the child at the index `⟦b⟧`). The value of `B` and of `B.f` computed in
the prefix are those of the environment (`hdB`, `htgt0`, true by `rfl` in the instances).
-/

namespace NaturalModel.Struct3.SK.DB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The small types of the tower over `ρD` with the relation family `W`. -/
noncomputable abbrev SKD (W : TreeRelK (MR hm hi ρD) LBTerm) : SmallModelK (MR hm hi ρD) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρD) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρD)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρD) LBTerm}

theorem level_d (us : Fin 0 → ℕ) : (dBlock (ζ := ζ₀) ηB₀).level.eval us = 0 + 1 := rfl

theorem idx_eqD (x : IdxSet (MR hm hi ρD) dSig) : x = ⟨0, x.2⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  rfl

theorem rdt_transfer (hsA : ∀ us pv x, (SKD hm hi W).Small 0
      (Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρD).Obj}
    {x1 x2 : IdxSet (MR hm hi ρD) dSig} (hx : x1 = x2)
    (y1 : (MR hm hi ρD).Elt ⟨1, (SKD hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi ρD).Elt ⟨1, (SKD hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi ρD).enc _ y1 = (MR hm hi ρD).enc _ y2) (w : LBTerm) :
    RDt hm hi ((SKD hm hi W).codeKEquiv (hsA us pv x1) y1) w →
      RDt hm hi ((SKD hm hi W).codeKEquiv (hsA us pv x2) y2) w := by
  subst hx
  obtain rfl := (MR hm hi ρD).enc_inj _ h
  exact id


/-- The target index of `step` is its field. -/
theorem tgt_stepD (us : Fin 0 → ℕ) (pv : Fin 0 → (MR hm hi ρD).Obj)
    (fv : Fin (dSig.ctors 0 1).nfields → (MR hm hi ρD).Obj) :
    Block.tgt E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv 0 1 fv = fun _ => fv ⟨0, Nat.zero_lt_one⟩ := by
  funext i
  fin_cases i
  simp [Block.tgt, den_var]
  rfl

/-- The index of the child of `step` is its field. -/
theorem src_stepD (us : Fin 0 → ℕ) (pv : Fin 0 → (MR hm hi ρD).Obj) (iv : Fin 1 → (MR hm hi ρD).Obj)
    (hc : 1 < 2) (fv : Fin (dSig.ctors 0 ⟨1, hc⟩).nfields → (MR hm hi ρD).Obj)
    (hfv : Block.FieldsOK E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv 0 ⟨1, hc⟩ fv ∧
      Block.tgt E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv 0 ⟨1, hc⟩ fv = iv)
    (p : Block.Pos E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩) :
    (Block.src E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ p).2 =
      fun _ => fv ⟨0, Nat.zero_lt_one⟩ := by
  obtain ⟨⟨f, hf⟩, tv, htv⟩ := p
  obtain rfl : f = 0 := by simp at hf; omega
  funext i
  fin_cases i
  simp [Block.src, den_var]
  rfl

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηD : Head ζ (.inductive dSig)}
  {H : HeadSem ζ (MR hm hi ρD)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρD) H ν0)
  (hd : (E.get ηD).block = dBlock ηB) (hb : (E.get ηB).block = bBlock)
  (hWD' : ∀ us pv xi t v, W E₀ H₀ (dBlock ηB₀) us pv xi t v ↔ RDt hm hi t v)
  (hsA : ∀ us pv x, (SKD hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηD s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv (SKD hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηD 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv (SKD hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρD) H ν0 Γ (mF ηB) γ)
  (hdB : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj},
    den E (MR hm hi ρD) H ν0 Γ (mB ηB) γ =
      den E₀ (MR hm hi ρD) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mB ηB₀) Fin.elim0)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor ηD s c args = mkApps (.construct iidD c List.nil) args)

include hsA hHi in
/-- The value of `D b`, in every context. -/
theorem decode_D {n : Nat} {Γ : Ctx ζ 0 0 n} (b : Expr ζ 0 n) (γ : Fin n → (MR hm hi ρD).Obj)
    {iv : Fin 1 → (MR hm hi ρD).Obj} (hiv : (fun _ => den E (MR hm hi ρD) H ν0 Γ b γ) = iv) :
    (MR hm hi ρD).decode (den E (MR hm hi ρD) H ν0 Γ (mD ηD b) γ) =
      ⟨1, (SKD hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, iv⟩)⟩ := by
  subst hiv
  simp only [mD, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [level_d]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi ρD).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | (funext i; fin_cases i; rfl) | skip

include hE HS hd hb hWD' hsA hHc hHi htgt0 hEpc in
/-- **`base` is realised by `construct iidD 0 []`.** -/
theorem real_baseD {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    Real E H (SR hm hi ρD) Ep (canonPf E) Γ (mBaseD ηD) (mD ηD (mF ηB)) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mBaseD ηD : mD ηD (mF ηB) := baseD_typed hd hb
  have hFt : E[Γ] ⊢ (mF ηB : Expr ζ 0 n) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hT : E[Γ] ⊢ mD ηD (mF ηB) : .sort (.succ .zero) := indD_typed hd hFt
  have hpf : canonPf E Γ (mBaseD ηD) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mBaseD ηD) = .construct iidD 0 List.nil := by
    have hpf' := hpf
    rw [mBaseD] at hpf'
    rw [mBaseD, erS, boxIf_of_not hpf', hEpc]
    simp [mkApps]
  have hval : Val ρD (.construct iidD 0 List.nil) := ⟨final_baseD, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρD hval ?_
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρD) H ν0 Γ (mBaseD ηD) γ =
      Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) 0 0
        Fin.elim0 Fin.elim0 := by
    rw [mBaseD, den_ctor, hHc]
    congr 1 <;> funext i <;> exact i.elim0
  have hne : Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) 0 0
      Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρD).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_d] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) 0
        (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_D hm hi hsA hHi (mF ηB) γ (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0).symm]
  refine (SR hm hi ρD).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWD' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨hval, fun _ => rfl, fun h0 => absurd rfl h0⟩

include hE HS hd hb hWD' hsA hHc hHi hdB hEpc in
/-- **`step b d` is realised by `stepV ⌜b⌝ ⌜d⌝`.** -/
theorem real_stepD {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {b e : Expr ζ 0 n}
    (hbv : E[Γ] ⊢ b : mB ηB) (he : E[Γ] ⊢ e : mD ηD b)
    (ihb : Real E H (SR hm hi ρD) Ep (canonPf E) Γ b (mB ηB))
    (ihe : Real E H (SR hm hi ρD) Ep (canonPf E) Γ e (mD ηD b)) :
    Real E H (SR hm hi ρD) Ep (canonPf E) Γ (mStepD ηD b e) (mD ηD b) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mStepD ηD b e : mD ηD b := stepD_typed hd hb hbv he
  have hT : E[Γ] ⊢ mD ηD b : .sort (.succ .zero) := indD_typed hd hbv
  have hpf : canonPf E Γ (mStepD ηD b e) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mStepD ηD b e) =
      stepV (erS Ep (canonPf E) Γ b) (erS Ep (canonPf E) Γ e) := by
    have hpf' := hpf
    rw [mStepD] at hpf'
    rw [mStepD, erS, boxIf_of_not hpf', hEpc]
    simp [List.ofFn_succ, mkApps, stepV]
  rw [her, stepV, substl_app, substl_app, substl_closed _ _ rfl]
  have CB := ihb γ σ hσ
  obtain ⟨wb, hwb⟩ := CB.1
  obtain ⟨hvb, hrb⟩ := CB.2 wb hwb
  have CE := ihe γ σ hσ
  obtain ⟨we, hwe⟩ := CE.1
  obtain ⟨hve, hre⟩ := CE.2 we hwe
  refine ⟨⟨_, ev_stepD hwb hwe⟩, fun r hr => ?_⟩
  obtain rfl : r = stepV wb we := Test.LBEval.deterministic hr (ev_stepD hwb hwe)
  have hval : Val ρD (stepV wb we) := val_stepD hvb hve
  refine ⟨hval, ?_⟩
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e1 : den E (MR hm hi ρD) H ν0 Γ (mStepD ηD b e) γ =
      Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) 0 1
        (fun _ => den E (MR hm hi ρD) H ν0 Γ b γ) (fun _ => den E (MR hm hi ρD) H ν0 Γ e γ) := by
    rw [mStepD, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) 0 1
      (fun _ => den E (MR hm hi ρD) H ν0 Γ b γ) (fun _ => den E (MR hm hi ρD) H ν0 Γ e γ) ≠ none := by
    intro h0
    have h1 := hy.trans (e1.trans h0)
    rw [(MR hm hi ρD).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e1]
  unfold Block.ctorVal at hne ⊢
  rw [level_d] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 0 1
        (fun _ => den E (MR hm hi ρD) H ν0 Γ b γ) ∧
      Block.RecOK E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) 0
        (fun x => hsA _ _ x) 0 1 (fun _ => den E (MR hm hi ρD) H ν0 Γ b γ)
        (fun _ => den E (MR hm hi ρD) H ν0 Γ e γ) := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_D hm hi hsA hHi b γ (tgt_stepD hm hi (E₀ := E₀) (H₀ := H₀) (ηB₀ := ηB₀) Fin.elim0
    Fin.elim0 (fun _ => den E (MR hm hi ρD) H ν0 Γ b γ)).symm]
  refine (SR hm hi ρD).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWD' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨hval, fun h0 => by simp at h0, fun _ => ⟨wb, we, rfl, hvb, fun i => ?_, fun p => ?_⟩⟩
  · have hrb' := hrb
    rw [hdB] at hrb'
    exact hrb'
  · have hiv : (fun _ => den E (MR hm hi ρD) H ν0 Γ b γ) = (Block.src E₀ (MR hm hi ρD) H₀
        (dBlock ηB₀) Fin.elim0 Fin.elim0 _ _ p).2 := by
      exact (src_stepD hm hi _ _ _ (by decide) _ _ p).symm
    have hre' := hre
    rw [decode_D hm hi hsA hHi b γ hiv] at hre'
    obtain ⟨y1, hy1, hr1⟩ := hre'
    have hr1' : RDt hm hi ((SKD hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0
        ⟨0, (Block.src E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 _ _ p).2⟩) y1) we :=
      (hWD' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 we).1 hr1)
    refine rdt_transfer hm hi hsA (idx_eqD hm hi _).symm y1 _ ?_ we hr1'
    rw [hy1]
    symm
    erw [(MR hm hi ρD).enc_toElt]
    obtain ⟨⟨f, hf⟩, tv, htv⟩ := p
    obtain rfl : f = 0 := by simp at hf; omega
    rfl

end NaturalModel.Struct3.SK.DB
