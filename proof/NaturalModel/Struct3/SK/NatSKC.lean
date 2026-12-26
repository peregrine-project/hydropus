import NaturalModel.Struct3.SK.NatSK

/-!
# The constructors of `Nat` realised in the model of `SK/`

For `Nat` declared after a prefix `E₀` (head values `H₀`), in the model `asmSmallKK W` with a
relation family `W` that is `RNt` on the trees of `Nat` (`hWN'`): `decode_N`, `real_zeroN`
(`zero` is realised by `construct iidN 0 []`), `real_succN` (`succ t` by `sucV ⌜t⌝`).
-/

namespace NaturalModel.Struct3.SK.NS

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.NatI (iidN)
open NaturalModel.Struct3.NatK (lenvNB)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  {X : GlobalDeclarations}

/-- The small types of the tower over `(ρNX X)` with the relation family `W`. -/
noncomputable abbrev SKN (W : TreeRelK (MR hm hi (ρNX X)) LBTerm) : SmallModelK (MR hm hi (ρNX X)) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} (ρNX X)) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρNX X))}
  {W : TreeRelK (MR hm hi (ρNX X)) LBTerm}

theorem level_n (us : Fin 0 → ℕ) : (nBlock (ζ := ζ₀)).level.eval us = 0 + 1 := rfl

theorem rnt_transfer (hsA : ∀ us pv x, (SKN hm hi W).Small 0
      (Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi (ρNX X)).Obj}
    {x1 x2 : IdxSet (MR hm hi (ρNX X)) nSig} (hx : x1 = x2)
    (y1 : (MR hm hi (ρNX X)).Elt ⟨1, (SKN hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi (ρNX X)).Elt ⟨1, (SKN hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi (ρNX X)).enc _ y1 = (MR hm hi (ρNX X)).enc _ y2) (w : LBTerm) :
    RNt hm hi ((SKN hm hi W).codeKEquiv (hsA us pv x1) y1) w →
      RNt hm hi ((SKN hm hi W).codeKEquiv (hsA us pv x2) y2) w := by
  subst hx
  obtain rfl := (MR hm hi (ρNX X)).enc_inj _ h
  exact id

theorem idx_eqN (x : IdxSet (MR hm hi (ρNX X)) nSig) : x = ⟨0, Fin.elim0⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  congr
  funext i; exact i.elim0

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)}
  {H : HeadSem ζ (MR hm hi (ρNX X))} (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρNX X)) H ν0)
  (hn : (E.get ηN).block = nBlock)
  (hWN' : ∀ us pv xi t v, W E₀ H₀ nBlock us pv xi t v ↔ RNt hm hi t v)
  (hsA : ∀ us pv x, (SKN hm hi W).Small 0 (Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηN s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv (SKN hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηN 0 us pv iv =
    Block.indVal E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv (SKN hm hi W) 0 iv)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor ηN s c args = mkApps (.construct iidN c List.nil) args)

include hsA hHi in
/-- The value of `Nat`, in every context. -/
theorem decode_N {n : Nat} {Γ : Ctx ζ 0 0 n} (γ : Fin n → (MR hm hi (ρNX X)).Obj)
    (iv : Fin 0 → (MR hm hi (ρNX X)).Obj) :
    (MR hm hi (ρNX X)).decode (den E (MR hm hi (ρNX X)) H ν0 Γ (mN ηN) γ) =
      ⟨1, (SKN hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, iv⟩)⟩ := by
  simp only [mN, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [level_n]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi (ρNX X)).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | skip

include hE HS hn hWN' hsA hHc hHi hEpc in
/-- **`zero` is realised by `construct iidN 0 []`.** -/
theorem real_zeroN {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    Real E H (SR hm hi (ρNX X)) Ep (canonPf E) Γ (mZ ηN) (mN ηN) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mZ ηN : mN ηN := mZ_typed hn
  have hT : E[Γ] ⊢ mN ηN : .sort (.succ .zero) := indN_typed hn
  have hpf : canonPf E Γ (mZ ηN) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mZ ηN) = .construct iidN 0 List.nil := by
    have hpf' := hpf
    rw [mZ] at hpf'
    rw [mZ, erS, boxIf_of_not hpf', hEpc]
    simp [mkApps]
  have hv : Val (ρNX X) (.construct iidN 0 List.nil) := ⟨final_c0, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val (ρNX X) hv ?_
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi (ρNX X)) H ν0 Γ (mZ ηN) γ =
      Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) 0 0
        Fin.elim0 Fin.elim0 := by
    rw [mZ, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  have hne : Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) 0 0
      Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi (ρNX X)).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_n] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
        (SKN hm hi W) 0 (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_N hm hi hsA hHi γ (Block.tgt E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 0 0
    Fin.elim0)]
  refine (SR hm hi (ρNX X)).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWN' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨hv, fun _ => rfl, fun h0 => absurd rfl h0⟩

include hE HS hn hWN' hsA hHc hHi hEpc in
/-- **`succ t` is realised by `sucV ⌜t⌝`.** -/
theorem real_succN {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    (hty : E[Γ] ⊢ mS ηN t : mN ηN)
    (iht : Real E H (SR hm hi (ρNX X)) Ep (canonPf E) Γ t (mN ηN)) :
    Real E H (SR hm hi (ρNX X)) Ep (canonPf E) Γ (mS ηN t) (mN ηN) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hT : E[Γ] ⊢ mN ηN : .sort (.succ .zero) := indN_typed hn
  have hpf : canonPf E Γ (mS ηN t) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mS ηN t) = sucV (erS Ep (canonPf E) Γ t) := by
    have hpf' := hpf
    rw [mS] at hpf'
    rw [mS, erS, boxIf_of_not hpf', hEpc]
    simp [List.ofFn_succ, mkApps, sucV]
  have hsub : ∀ y : LBTerm, substl σ (sucV y) = sucV (substl σ y) := by
    intro y
    simp only [sucV, substl_app]
    rw [substl_closed _ _ rfl]
  rw [her, hsub]
  have CT := iht γ σ hσ
  obtain ⟨wt, hwt⟩ := CT.1
  obtain ⟨hvt, hrt⟩ := CT.2 wt hwt
  refine ⟨⟨_, ev_c1 hwt⟩, fun r hr => ?_⟩
  obtain rfl : r = sucV wt := Test.LBEval.deterministic hr (ev_c1 hwt)
  refine ⟨val_suc hvt, ?_⟩
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi (ρNX X)) H ν0 Γ (mS ηN t) γ =
      Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) 0 1
        Fin.elim0 (fun _ => den E (MR hm hi (ρNX X)) H ν0 Γ t γ) := by
    rw [mS, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) 0 1
      Fin.elim0 (fun _ => den E (MR hm hi (ρNX X)) H ν0 Γ t γ) ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi (ρNX X)).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_n] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 0 1 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
        (SKN hm hi W) 0 (fun x => hsA _ _ x) 0 1 Fin.elim0
        (fun _ => den E (MR hm hi (ρNX X)) H ν0 Γ t γ) := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_N hm hi hsA hHi γ (Block.tgt E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 0 1
    Fin.elim0)]
  refine (SR hm hi (ρNX X)).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWN' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨val_suc hvt, fun h0 => by simp at h0, fun _ => ⟨wt, rfl, fun p => ?_⟩⟩
  rw [decode_N hm hi hsA hHi γ Fin.elim0] at hrt
  obtain ⟨y1, hy1, hr1⟩ := hrt
  have hr1' : RNt hm hi ((SKN hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩) y1) wt :=
    (hWN' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 wt).1 hr1)
  refine rnt_transfer hm hi hsA (idx_eqN hm hi _).symm y1 _ ?_ wt hr1'
  rw [hy1]
  erw [StructModel.enc_toElt]
  rcases p with ⟨f, tv, htv⟩
  fin_cases f
  rfl

end NaturalModel.Struct3.SK.NS
