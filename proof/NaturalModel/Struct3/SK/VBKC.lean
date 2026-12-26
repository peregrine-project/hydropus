import NaturalModel.Struct3.SK.VBK

/-!
# The constructors of `V` realised

For `V` declared after a prefix `E₀` (head values `H₀`, the head `ηB₀` of `B` there), in the model
`asmSmallKK W` with a relation family `W` that is `RVt` on the trees of `V` (`hWV'`): `decode_V`,
`real_baseV` (`base` by `construct iidV 0 []`), `real_stepV` (`step e` by `construct iidV 1 [] · ⌜e⌝`).
The target indices of the prefix are the values of `B.f`, `B.t` in the environment (`htgt0`,
`htgt1`, true by `rfl` in the instances).
-/

namespace NaturalModel.Struct3.SK.VB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The small types of the tower over `ρV` with the relation family `W`. -/
noncomputable abbrev SKV (W : TreeRelK (MR hm hi ρV) LBTerm) : SmallModelK (MR hm hi ρV) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρV) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρV) LBTerm}

theorem level_v (us : Fin 0 → ℕ) : (vBlock (ζ := ζ₀) ηB₀).level.eval us = 0 + 1 := rfl

theorem idx_eqV (x : IdxSet (MR hm hi ρV) vSig) : x = ⟨0, x.2⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  rfl

theorem rvt_transfer (hsA : ∀ us pv x, (SKV hm hi W).Small 0
      (Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρV).Obj}
    {x1 x2 : IdxSet (MR hm hi ρV) vSig} (hx : x1 = x2)
    (y1 : (MR hm hi ρV).Elt ⟨1, (SKV hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi ρV).Elt ⟨1, (SKV hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi ρV).enc _ y1 = (MR hm hi ρV).enc _ y2) (w : LBTerm) :
    RVt hm hi ((SKV hm hi W).codeKEquiv (hsA us pv x1) y1) w →
      RVt hm hi ((SKV hm hi W).codeKEquiv (hsA us pv x2) y2) w := by
  subst hx
  obtain rfl := (MR hm hi ρV).enc_inj _ h
  exact id

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηV : Head ζ (.inductive vSig)}
  {H : HeadSem ζ (MR hm hi ρV)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρV) H ν0)
  (hv : (E.get ηV).block = vBlock ηB) (hb : (E.get ηB).block = bBlock)
  (hWV' : ∀ us pv xi t v, W E₀ H₀ (vBlock ηB₀) us pv xi t v ↔ RVt hm hi t v)
  (hsA : ∀ us pv x, (SKV hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηV s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv (SKV hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηV 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv (SKV hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ)
  (htgt1 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv 0 1 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mT ηB) γ)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor ηV s c args = mkApps (.construct iidV c List.nil) args)

include hsA hHi in
/-- The value of `V b`, in every context. -/
theorem decode_V {n : Nat} {Γ : Ctx ζ 0 0 n} (b : Expr ζ 0 n) (γ : Fin n → (MR hm hi ρV).Obj)
    {iv : Fin 1 → (MR hm hi ρV).Obj} (hiv : (fun _ => den E (MR hm hi ρV) H ν0 Γ b γ) = iv) :
    (MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ (mV ηV b) γ) =
      ⟨1, (SKV hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, iv⟩)⟩ := by
  subst hiv
  simp only [mV, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [level_v]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi ρV).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | (funext i; fin_cases i; rfl) | skip

include hE HS hv hb hWV' hsA hHc hHi htgt0 hEpc in
/-- **`base` is realised by `construct iidV 0 []`.** -/
theorem real_baseV {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    Real E H (SR hm hi ρV) Ep (canonPf E) Γ (mBase ηV) (mV ηV (mF ηB)) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mBase ηV : mV ηV (mF ηB) := base_typed hv hb
  have hFt : E[Γ] ⊢ (mF ηB : Expr ζ 0 n) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hT : E[Γ] ⊢ mV ηV (mF ηB) : .sort (.succ .zero) := indV_typed hv hFt
  have hpf : canonPf E Γ (mBase ηV) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mBase ηV) = .construct iidV 0 List.nil := by
    have hpf' := hpf
    rw [mBase] at hpf'
    rw [mBase, erS, boxIf_of_not hpf', hEpc]
    simp [mkApps]
  have hval : Val ρV (.construct iidV 0 List.nil) := ⟨final_base, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρV hval ?_
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρV) H ν0 Γ (mBase ηV) γ =
      Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) 0 0
        Fin.elim0 Fin.elim0 := by
    rw [mBase, den_ctor, hHc]
    congr 1 <;> funext i <;> exact i.elim0
  have hne : Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) 0 0
      Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρV).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_v] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) 0
        (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_V hm hi hsA hHi (mF ηB) γ (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0).symm]
  refine (SR hm hi ρV).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWV' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨hval, fun _ => rfl, fun h0 => absurd rfl h0⟩

include hE HS hv hb hWV' hsA hHc hHi htgt0 htgt1 hEpc in
/-- **`step e` is realised by `construct iidV 1 [] · ⌜e⌝`.** -/
theorem real_stepV {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e : Expr ζ 0 n}
    (he : E[Γ] ⊢ e : mV ηV (mF ηB))
    (ihe : Real E H (SR hm hi ρV) Ep (canonPf E) Γ e (mV ηV (mF ηB))) :
    Real E H (SR hm hi ρV) Ep (canonPf E) Γ (mStep ηV e) (mV ηV (mT ηB)) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mStep ηV e : mV ηV (mT ηB) := step_typed hv hb he
  have hTt : E[Γ] ⊢ (mT ηB : Expr ζ 0 n) : mB ηB :=
    ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hT : E[Γ] ⊢ mV ηV (mT ηB) : .sort (.succ .zero) := indV_typed hv hTt
  have hpf : canonPf E Γ (mStep ηV e) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mStep ηV e) =
      .app (.construct iidV 1 List.nil) (erS Ep (canonPf E) Γ e) := by
    have hpf' := hpf
    rw [mStep] at hpf'
    rw [mStep, erS, boxIf_of_not hpf', hEpc]
    simp [List.ofFn_succ, mkApps]
  rw [her, substl_app, substl_closed _ _ rfl]
  have CE := ihe γ σ hσ
  obtain ⟨we, hwe⟩ := CE.1
  obtain ⟨hve, hre⟩ := CE.2 we hwe
  refine ⟨⟨_, ev_step hwe⟩, fun r hr => ?_⟩
  obtain rfl : r = .app (.construct iidV 1 List.nil) we :=
    Test.LBEval.deterministic hr (ev_step hwe)
  have hval : Val ρV (.app (.construct iidV 1 List.nil) we) :=
    ⟨final_step hve.1, by simp [closedn, closednL, hve.2]⟩
  refine ⟨hval, ?_⟩
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e1 : den E (MR hm hi ρV) H ν0 Γ (mStep ηV e) γ =
      Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) 0 1
        Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ e γ) := by
    rw [mStep, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) 0 1
      Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ e γ) ≠ none := by
    intro h0
    have h1 := hy.trans (e1.trans h0)
    rw [(MR hm hi ρV).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e1]
  unfold Block.ctorVal at hne ⊢
  rw [level_v] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 0 1 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) 0
        (fun x => hsA _ _ x) 0 1 Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ e γ) := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_V hm hi hsA hHi (mT ηB) γ (htgt1 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0).symm]
  refine (SR hm hi ρV).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWV' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨hval, fun h0 => by simp at h0, fun _ => ⟨we, rfl, fun p => ?_⟩⟩
  obtain ⟨⟨f, hf⟩, tv, htv⟩ := p
  obtain rfl : f = 0 := by simp at hf; omega
  obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
  have hiv : (fun _ => den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ) = (Block.src E₀ (MR hm hi ρV) H₀
      (vBlock ηB₀) Fin.elim0 Fin.elim0 _ _ ⟨⟨0, hf⟩, Fin.elim0, htv⟩).2 := by
    rw [← htgt0 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0]
    funext i
    fin_cases i
    simp only [Block.src, Block.tgt, vBlock, mF, den_ctor]
    congr 1 <;> funext j <;> exact j.elim0
  have hre' := hre
  rw [decode_V hm hi hsA hHi (mF ηB) γ hiv] at hre'
  obtain ⟨y1, hy1, hr1⟩ := hre'
  have hr1' : RVt hm hi ((SKV hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0
      ⟨0, (Block.src E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 _ _
        ⟨⟨0, hf⟩, Fin.elim0, htv⟩).2⟩) y1) we :=
    (hWV' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 we).1 hr1)
  refine rvt_transfer hm hi hsA (idx_eqV hm hi _).symm y1 _ ?_ we hr1'
  rw [hy1]
  exact ((MR hm hi ρV).enc_toElt _).symm

end NaturalModel.Struct3.SK.VB
