import NaturalModel.Struct3.SK.VNK

open Metalean.OldSet

/-!
# The constructors of `Vec` realised

For `Vec` declared after a prefix `E₀` (head values `H₀`, the head `ηN₀` of `Nat` there), in the
model `asmSmallKK W` with a relation family `W` that is `RVnt` on the trees of `Vec` (`hWV'`):
`decode_V`, `real_nilV` (`nil` by `construct iidV 0 []`), `real_consVn` (`cons k a v` by
`consVn ⌜k⌝ ⌜a⌝ ⌜v⌝`: the field `k` at `⟦Nat⟧`, the field `a` at the parameter value, the child at
the index `⟦k⟧`, the target at the index `⟦k + 1⟧`). The values of `Nat`, of `zero` and of `succ`
computed in the prefix are those of the environment (`hdN`, `htgt0`, `hdS`, true by `rfl` in the
instances).
-/

namespace NaturalModel.Struct3.SK.VN

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The small types of the tower over `ρV` with the relation family `W`. -/
noncomputable abbrev SKVn (W : TreeRelK (MR hm hi ρV) LBTerm) : SmallModelK (MR hm hi ρV) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρV) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηN₀ : Head ζ₀ (.inductive nSig)}
  {W : TreeRelK (MR hm hi ρV) LBTerm}

theorem level_vn (us : Fin 0 → ℕ) : (vnBlock (ζ := ζ₀) ηN₀).level.eval us = 0 + 1 := rfl

theorem idx_eqV (x : IdxSet (MR hm hi ρV) vnSig) : x = ⟨0, x.2⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  rfl

theorem rvnt_transfer (hsA : ∀ us pv x, (SKVn hm hi W).Small 0
      (Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρV).Obj}
    {x1 x2 : IdxSet (MR hm hi ρV) vnSig} (hx : x1 = x2)
    (y1 : (MR hm hi ρV).Elt ⟨1, (SKVn hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi ρV).Elt ⟨1, (SKVn hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi ρV).enc _ y1 = (MR hm hi ρV).enc _ y2) (w : LBTerm) :
    RVnt hm hi ((SKVn hm hi W).codeKEquiv (hsA us pv x1) y1) w →
      RVnt hm hi ((SKVn hm hi W).codeKEquiv (hsA us pv x2) y2) w := by
  subst hx
  obtain rfl := (MR hm hi ρV).enc_inj _ h
  exact id

/-- The target index of `cons` is `succ` of its field `k`, computed in the prefix. -/
theorem tgt_consV (us : Fin 0 → ℕ) (pv : Fin 1 → (MR hm hi ρV).Obj)
    (fv : Fin (vnSig.ctors 0 1).nfields → (MR hm hi ρV).Obj) :
    Block.tgt E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv 0 1 fv =
      fun _ => H₀.ctor ηN₀ 0 1 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => fv ⟨0, by decide⟩) := by
  funext i
  fin_cases i
  simp only [Block.tgt, mS, den_ctor]
  congr 1
  · funext j; exact j.elim0
  · funext j; exact j.elim0
  · funext j; exact j.elim0
  · funext j; fin_cases j; simp [den_var]; rfl

/-- The index of the child of `cons` is its field `b`. -/
theorem src_consV (us : Fin 0 → ℕ) (pv : Fin 1 → (MR hm hi ρV).Obj) (iv : Fin 1 → (MR hm hi ρV).Obj)
    (hc : 1 < 2) (fv : Fin (vnSig.ctors 0 ⟨1, hc⟩).nfields → (MR hm hi ρV).Obj)
    (hfv : Block.FieldsOK E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv 0 ⟨1, hc⟩ fv ∧
      Block.tgt E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv 0 ⟨1, hc⟩ fv = iv)
    (p : Block.Pos E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩) :
    (Block.src E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ p).2 =
      fun _ => fv ⟨0, by simp⟩ := by
  obtain ⟨⟨f, hf⟩, tv, htv⟩ := p
  obtain rfl : f = 0 := by simp at hf; omega
  funext i
  fin_cases i
  simp [Block.src, den_var]
  rfl

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)} {ηV : Head ζ (.inductive vnSig)}
  {H : HeadSem ζ (MR hm hi ρV)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρV) H ν0)
  (hp : (E.get ηV).block = vnBlock ηN) (hn : (E.get ηN).block = nBlock)
  (hWV' : ∀ us pv xi t v, W E₀ H₀ (vnBlock ηN₀) us pv xi t v ↔ RVnt hm hi t v)
  (hsA : ∀ us pv x, (SKVn hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηV s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv (SKVn hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηV 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv (SKVn hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mZ ηN) γ)
  (hdS : ∀ rv, H.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0 rv =
    H₀.ctor ηN₀ 0 1 Fin.elim0 Fin.elim0 Fin.elim0 rv)
  (hdN : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj},
    den E (MR hm hi ρV) H ν0 Γ (mN ηN) γ =
      den E₀ (MR hm hi ρV) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mN ηN₀) Fin.elim0)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor ηV s c args = mkApps (.construct iidV c List.nil) args)

include hsA hHi in
/-- The value of `VecB A b`, in every context. -/
theorem decode_V {n : Nat} {Γ : Ctx ζ 0 0 n} (A b : Expr ζ 0 n) (γ : Fin n → (MR hm hi ρV).Obj)
    {iv : Fin 1 → (MR hm hi ρV).Obj} (hiv : (fun _ => den E (MR hm hi ρV) H ν0 Γ b γ) = iv) :
    (MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ (mV ηV A b) γ) =
      ⟨1, (SKVn hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) ⟨0, iv⟩)⟩ := by
  subst hiv
  simp only [mV, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [level_vn]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi ρV).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | (funext i; fin_cases i; rfl) | skip

include hE HS hp hn hWV' hsA hHc hHi htgt0 hEpc in
/-- **`nil` is realised by `construct iidV 0 []`.** -/
theorem real_nilV {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A : Expr ζ 0 n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    Real E H (SR hm hi ρV) Ep (canonPf E) Γ (mVNil ηV A) (mV ηV A (mZ ηN)) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mVNil ηV A : mV ηV A (mZ ηN) := nil_typed hp hn hA
  have hFt : E[Γ] ⊢ (mZ ηN : Expr ζ 0 n) : mN ηN := mZ_typed hn
  have hT : E[Γ] ⊢ mV ηV A (mZ ηN) : .sort (.succ .zero) := indV_typed hp hA hFt
  have hpf : canonPf E Γ (mVNil ηV A) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mVNil ηV A) = .construct iidV 0 List.nil := by
    have hpf' := hpf
    rw [mVNil] at hpf'
    rw [mVNil, erS, boxIf_of_not hpf', hEpc]
    simp [mkApps]
  have hval : Val ρV (.construct iidV 0 List.nil) := ⟨final_nilV, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρV hval ?_
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρV) H ν0 Γ (mVNil ηV A) γ =
      Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) 0 0 Fin.elim0 Fin.elim0 := by
    rw [mVNil, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  have hne : Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
      (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) 0 0 Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρV).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_vn] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) 0
        (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_V hm hi hsA hHi A (mZ ηN) γ (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 _).symm]
  refine (SR hm hi ρV).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWV' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨hval, fun _ => rfl, fun h0 => absurd rfl h0⟩

include hE HS hp hn hWV' hsA hHc hHi hdS hdN hEpc in
/-- **`cons k a v` is realised by `consVn ⌜k⌝ ⌜a⌝ ⌜v⌝`.** -/
theorem real_consVn {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A b a v : Expr ζ 0 n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hbv : E[Γ] ⊢ b : mN ηN) (ha : E[Γ] ⊢ a : A)
    (hv : E[Γ] ⊢ v : mV ηV A b)
    (ihb : Real E H (SR hm hi ρV) Ep (canonPf E) Γ b (mN ηN))
    (iha : Real E H (SR hm hi ρV) Ep (canonPf E) Γ a A)
    (ihv : Real E H (SR hm hi ρV) Ep (canonPf E) Γ v (mV ηV A b)) :
    Real E H (SR hm hi ρV) Ep (canonPf E) Γ (mVCons ηV A b a v) (mV ηV A (mS ηN b)) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mVCons ηV A b a v : mV ηV A (mS ηN b) := cons_typed hp hn hA hbv ha hv
  have hT : E[Γ] ⊢ mV ηV A (mS ηN b) : .sort (.succ .zero) := indV_typed hp hA (mS_typed hn hbv)
  have hpf : canonPf E Γ (mVCons ηV A b a v) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mVCons ηV A b a v) =
      consVn (erS Ep (canonPf E) Γ b) (erS Ep (canonPf E) Γ a) (erS Ep (canonPf E) Γ v) := by
    have hpf' := hpf
    rw [mVCons] at hpf'
    rw [mVCons, erS, boxIf_of_not hpf', hEpc]
    simp [List.ofFn_succ, mkApps, consVn]
  rw [her, consVn, substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  have CB := ihb γ σ hσ
  obtain ⟨wb, hwb⟩ := CB.1
  obtain ⟨hvb, hrb⟩ := CB.2 wb hwb
  have CA := iha γ σ hσ
  obtain ⟨wa, hwa⟩ := CA.1
  obtain ⟨hva, hra⟩ := CA.2 wa hwa
  have CV := ihv γ σ hσ
  obtain ⟨wv, hwv⟩ := CV.1
  obtain ⟨hvv, hrv⟩ := CV.2 wv hwv
  refine ⟨⟨_, ev_consV hwb hwa hwv⟩, fun r hr => ?_⟩
  obtain rfl : r = consVn wb wa wv := Test.LBEval.deterministic hr (ev_consV hwb hwa hwv)
  have hval : Val ρV (consVn wb wa wv) := val_consV hvb hva hvv
  refine ⟨hval, ?_⟩
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  set fv : Fin (vnSig.ctors 0 1).nfields → (MR hm hi ρV).Obj :=
    fun i => den E (MR hm hi ρV) H ν0 Γ ((![b, a] : Fin 2 → Expr ζ 0 n) i) γ with hfvdef
  have e1 : den E (MR hm hi ρV) H ν0 Γ (mVCons ηV A b a v) γ =
      Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) 0 1 fv
        (fun _ => den E (MR hm hi ρV) H ν0 Γ v γ) := by
    rw [mVCons, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
      (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) 0 1 fv
      (fun _ => den E (MR hm hi ρV) H ν0 Γ v γ) ≠ none := by
    intro h0
    have h1 := hy.trans (e1.trans h0)
    rw [(MR hm hi ρV).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e1]
  unfold Block.ctorVal at hne ⊢
  rw [level_vn] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) 0 1 fv ∧
      Block.RecOK E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) 0
        (fun x => hsA _ _ x) 0 1 fv (fun _ => den E (MR hm hi ρV) H ν0 Γ v γ) := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_V hm hi hsA hHi A (mS ηN b) γ ((tgt_consV hm hi (E₀ := E₀) (H₀ := H₀) (ηN₀ := ηN₀)
    Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) fv).trans (by
      funext i
      rw [mS, den_ctor]
      have e : H.ctor ηN 0 1 (fun i => Level.eval ν0 (Fin.elim0 i))
          (fun p => den E (MR hm hi ρV) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ)
          (fun f => den E (MR hm hi ρV) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) f) γ)
          (fun f => den E (MR hm hi ρV) H ν0 Γ ((![b] : Fin 1 → Expr ζ 0 n) f) γ) =
          H.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0
            (fun _ => den E (MR hm hi ρV) H ν0 Γ b γ) := by
        congr 1 <;> funext j <;> first | exact j.elim0 | (fin_cases j; rfl)
      rw [e, hdS]
      rfl)).symm]
  refine (SR hm hi ρV).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWV' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨hval, fun h0 => by simp at h0, fun _ => ⟨wb, wa, wv, rfl, hvb, hva, ?_, hra, fun p => ?_⟩⟩
  · have hrb' := hrb
    rw [hdN] at hrb'
    exact hrb'
  · have hiv : (fun _ => den E (MR hm hi ρV) H ν0 Γ b γ) = (Block.src E₀ (MR hm hi ρV) H₀
        (vnBlock ηN₀) Fin.elim0 _ _ _ p).2 :=
      Eq.trans (by funext; simp [hfvdef]) (src_consV hm hi _ _ _ (by decide) _ _ p).symm
    have hrv' := hrv
    rw [decode_V hm hi hsA hHi A b γ hiv] at hrv'
    obtain ⟨y1, hy1, hr1⟩ := hrv'
    have hr1' : RVnt hm hi ((SKVn hm hi W).codeKEquiv (hsA Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
        ⟨0, (Block.src E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0 _ _ _ p).2⟩) y1) wv :=
      (hWV' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 wv).1 hr1)
    refine rvnt_transfer hm hi hsA (idx_eqV hm hi _).symm y1 _ ?_ wv hr1'
    rw [hy1]
    symm
    erw [(MR hm hi ρV).enc_toElt]
    obtain ⟨⟨f, hf⟩, tv, htv⟩ := p
    obtain rfl : f = 0 := by simp at hf; omega
    rfl

end NaturalModel.Struct3.SK.VN
