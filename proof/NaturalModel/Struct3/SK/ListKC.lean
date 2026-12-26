import NaturalModel.Struct3.SK.ListK

/-!
# The constructors of `List` realised

For `List` declared after a prefix `E₀` (head values `H₀`), in the model `asmSmallKK W` with a
relation family `W` that is `RLt` on the trees of `List` (`hWL'`): `decode_L`, `real_nilL`
(`nil` is realised by `construct iidL 0 []`), `real_consL` (`cons a t` by `consV ⌜a⌝ ⌜t⌝`; the
head is realised at the parameter value, the child by the realizer of `t`).
-/

namespace NaturalModel.Struct3.SK.LB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open CaseTrees.Rec (listSig listBlock listT nilT consT nilT_typed consT_typed listT_typed)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The small types of the tower over `ρL` with the relation family `W`. -/
noncomputable abbrev SKL (W : TreeRelK (MR hm hi ρL) LBTerm) : SmallModelK (MR hm hi ρL) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρL) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρL)}
  {W : TreeRelK (MR hm hi ρL) LBTerm}

theorem level_l (us : Fin 0 → ℕ) : (listBlock (ζ := ζ₀)).level.eval us = 0 + 1 := rfl

theorem rlt_transfer (hsA : ∀ us pv x, (SKL hm hi W).Small 0
      (Block.Tree E₀ (MR hm hi ρL) H₀ listBlock us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρL).Obj}
    {x1 x2 : IdxSet (MR hm hi ρL) listSig} (hx : x1 = x2)
    (y1 : (MR hm hi ρL).Elt ⟨1, (SKL hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi ρL).Elt ⟨1, (SKL hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi ρL).enc _ y1 = (MR hm hi ρL).enc _ y2) (w : LBTerm) :
    RLt hm hi ((SKL hm hi W).codeKEquiv (hsA us pv x1) y1) w →
      RLt hm hi ((SKL hm hi W).codeKEquiv (hsA us pv x2) y2) w := by
  subst hx
  obtain rfl := (MR hm hi ρL).enc_inj _ h
  exact id

variable {ζ : Sigs} {E : Env ζ} {ηL : Head ζ (.inductive listSig)}
  {H : HeadSem ζ (MR hm hi ρL)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρL) H ν0)
  (hl : (E.get ηL).block = listBlock)
  (hWL' : ∀ us pv xi t v, W E₀ H₀ listBlock us pv xi t v ↔ RLt hm hi t v)
  (hsA : ∀ us pv x, (SKL hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρL) H₀ listBlock us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηL s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock us pv (SKL hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηL 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρL) H₀ listBlock us pv (SKL hm hi W) 0 iv)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor ηL s c args = mkApps (.construct iidL c List.nil) args)

include hsA hHi in
/-- The value of `List A`, in every context. -/
theorem decode_L {n : Nat} {Γ : Ctx ζ 0 0 n} (A : Expr ζ 0 n) (γ : Fin n → (MR hm hi ρL).Obj)
    (iv : Fin 0 → (MR hm hi ρL).Obj) :
    (MR hm hi ρL).decode (den E (MR hm hi ρL) H ν0 Γ (listT ηL A) γ) =
      ⟨1, (SKL hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) ⟨0, iv⟩)⟩ := by
  have e : (Fin.elim0 : Fin 0 → (MR hm hi ρL).Obj) = iv := funext fun i => i.elim0
  simp only [listT, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [level_l]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi ρL).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | (funext i; fin_cases i; rfl) | skip

include hE HS hl hWL' hsA hHc hHi hEpc in
/-- **`nil` is realised by `construct iidL 0 []`.** -/
theorem real_nilL {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A A' : Expr ζ 0 n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hty : E[Γ] ⊢ nilT ηL A' : listT ηL A)
    (hAA : ∀ γ, CtxVal E (MR hm hi ρL) H ν0 Γ γ →
      den E (MR hm hi ρL) H ν0 Γ A' γ = den E (MR hm hi ρL) H ν0 Γ A γ) :
    Real E H (SR hm hi ρL) Ep (canonPf E) Γ (nilT ηL A') (listT ηL A) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hT : E[Γ] ⊢ listT ηL A : .sort (.succ .zero) := listT_typed hl hA
  have hpf : canonPf E Γ (nilT ηL A') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (nilT ηL A') = .construct iidL 0 List.nil := by
    have hpf' := hpf
    rw [nilT] at hpf'
    rw [nilT, erS, boxIf_of_not hpf', hEpc]
    simp [mkApps]
  have hv : Val ρL (.construct iidL 0 List.nil) := ⟨final_nil, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρL hv ?_
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρL) H ν0 Γ (nilT ηL A') γ =
      Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) 0 0 Fin.elim0 Fin.elim0 := by
    rw [nilT, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; fin_cases i; exact hAA γ hγ
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  have hne : Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
      (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) 0 0 Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρL).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_l] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0 (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ)
        (SKL hm hi W) 0 (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_L hm hi hsA hHi A γ (Block.tgt E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
    (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) 0 0 Fin.elim0)]
  refine (SR hm hi ρL).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWL' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨hv, fun _ => rfl, fun h0 => absurd rfl h0⟩

theorem idx_eqL (x : IdxSet (MR hm hi ρL) listSig) : x = ⟨0, Fin.elim0⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  congr
  funext i; exact i.elim0

include hE HS hl hWL' hsA hHc hHi hEpc in
/-- **`cons a t` is realised by `consV ⌜a⌝ ⌜t⌝`**: the head at the parameter value, the child by
the realizer of `t`. -/
theorem real_consL {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A A' a t : Expr ζ 0 n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hty : E[Γ] ⊢ consT ηL A' a t : listT ηL A)
    (hAA : ∀ γ, CtxVal E (MR hm hi ρL) H ν0 Γ γ →
      den E (MR hm hi ρL) H ν0 Γ A' γ = den E (MR hm hi ρL) H ν0 Γ A γ)
    (iha : Real E H (SR hm hi ρL) Ep (canonPf E) Γ a A)
    (iht : Real E H (SR hm hi ρL) Ep (canonPf E) Γ t (listT ηL A)) :
    Real E H (SR hm hi ρL) Ep (canonPf E) Γ (consT ηL A' a t) (listT ηL A) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hT : E[Γ] ⊢ listT ηL A : .sort (.succ .zero) := listT_typed hl hA
  have hpf : canonPf E Γ (consT ηL A' a t) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (consT ηL A' a t) =
      consV (erS Ep (canonPf E) Γ a) (erS Ep (canonPf E) Γ t) := by
    have hpf' := hpf
    rw [consT] at hpf'
    rw [consT, erS, boxIf_of_not hpf', hEpc]
    simp [List.ofFn_succ, mkApps, consV]
  have hsub : ∀ x y : LBTerm, substl σ (consV x y) = consV (substl σ x) (substl σ y) := by
    intro x y
    simp only [consV, substl_app]
    rw [substl_closed _ _ rfl]
  rw [her, hsub]
  have CA := iha γ σ hσ
  have CT := iht γ σ hσ
  obtain ⟨wa, hwa⟩ := CA.1
  obtain ⟨wt, hwt⟩ := CT.1
  obtain ⟨hva, hra⟩ := CA.2 wa hwa
  obtain ⟨hvt, hrt⟩ := CT.2 wt hwt
  refine ⟨⟨_, ev_cons hwa hwt⟩, fun r hr => ?_⟩
  obtain rfl : r = consV wa wt := Test.LBEval.deterministic hr (ev_cons hwa hwt)
  refine ⟨val_cons hva hvt, ?_⟩
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρL) H ν0 Γ (consT ηL A' a t) γ =
      Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) 0 1
        (fun _ => den E (MR hm hi ρL) H ν0 Γ a γ) (fun _ => den E (MR hm hi ρL) H ν0 Γ t γ) := by
    rw [consT, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; fin_cases i; exact hAA γ hγ
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
      (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) (SKL hm hi W) 0 1
      (fun _ => den E (MR hm hi ρL) H ν0 Γ a γ) (fun _ => den E (MR hm hi ρL) H ν0 Γ t γ) ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρL).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_l] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) 0 1 (fun _ => den E (MR hm hi ρL) H ν0 Γ a γ) ∧
      Block.RecOK E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0 (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ)
        (SKL hm hi W) 0 (fun x => hsA _ _ x) 0 1 (fun _ => den E (MR hm hi ρL) H ν0 Γ a γ)
        (fun _ => den E (MR hm hi ρL) H ν0 Γ t γ) := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_L hm hi hsA hHi A γ (Block.tgt E₀ (MR hm hi ρL) H₀ listBlock Fin.elim0
    (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) 0 1 (fun _ => den E (MR hm hi ρL) H ν0 Γ a γ))]
  refine (SR hm hi ρL).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWL' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨val_cons hva hvt, fun h0 => by simp at h0, fun _ => ⟨wa, wt, rfl, hva, fun i => ?_,
    fun p => ?_⟩⟩
  · exact hra
  · rw [decode_L hm hi hsA hHi A γ Fin.elim0] at hrt
    obtain ⟨y1, hy1, hr1⟩ := hrt
    have hr1' : RLt hm hi ((SKL hm hi W).codeKEquiv (hsA Fin.elim0
        (fun _ => den E (MR hm hi ρL) H ν0 Γ A γ) ⟨0, Fin.elim0⟩) y1) wt :=
      (hWL' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 wt).1 hr1)
    refine rlt_transfer hm hi hsA (idx_eqL hm hi _).symm y1 _ ?_ wt hr1'
    rw [hy1]
    exact ((MR hm hi ρL).enc_toElt _).symm

end NaturalModel.Struct3.SK.LB
