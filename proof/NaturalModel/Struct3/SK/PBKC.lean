import NaturalModel.Struct3.SK.PBK

open Metalean.OldSet

/-!
# The constructors of `VecB` realised

For `VecB` declared after a prefix `E₀` (head values `H₀`, the head `ηB₀` of `B` there), in the
model `asmSmallKK W` with a relation family `W` that is `RPt` on the trees of `VecB` (`hWP'`):
`decode_P`, `real_nilP` (`nil` by `construct iidP 0 []`), `real_consP` (`cons b a v` by
`consP ⌜b⌝ ⌜a⌝ ⌜v⌝`: the field `b` at `⟦B⟧`, the field `a` at the parameter value, the child at the
index `⟦b⟧`). The values of `B` and of `B.f` computed in the prefix are those of the environment
(`hdB`, `htgt0`, true by `rfl` in the instances).
-/

namespace NaturalModel.Struct3.SK.PV

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The small types of the tower over `ρP` with the relation family `W`. -/
noncomputable abbrev SKP (W : TreeRelK (MR hm hi ρP) LBTerm) : SmallModelK (MR hm hi ρP) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρP)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρP) LBTerm}

theorem level_p (us : Fin 0 → ℕ) : (pBlock (ζ := ζ₀) ηB₀).level.eval us = 0 + 1 := rfl

theorem idx_eqP (x : IdxSet (MR hm hi ρP) pSig) : x = ⟨0, x.2⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  rfl

theorem rpt_transfer (hsA : ∀ us pv x, (SKP hm hi W).Small 0
      (Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρP).Obj}
    {x1 x2 : IdxSet (MR hm hi ρP) pSig} (hx : x1 = x2)
    (y1 : (MR hm hi ρP).Elt ⟨1, (SKP hm hi W).codeK (hsA us pv x1)⟩)
    (y2 : (MR hm hi ρP).Elt ⟨1, (SKP hm hi W).codeK (hsA us pv x2)⟩)
    (h : (MR hm hi ρP).enc _ y1 = (MR hm hi ρP).enc _ y2) (w : LBTerm) :
    RPt hm hi ((SKP hm hi W).codeKEquiv (hsA us pv x1) y1) w →
      RPt hm hi ((SKP hm hi W).codeKEquiv (hsA us pv x2) y2) w := by
  subst hx
  obtain rfl := (MR hm hi ρP).enc_inj _ h
  exact id

/-- The target index of `cons` is its field `b`. -/
theorem tgt_consP (us : Fin 0 → ℕ) (pv : Fin 1 → (MR hm hi ρP).Obj)
    (fv : Fin (pSig.ctors 0 1).nfields → (MR hm hi ρP).Obj) :
    Block.tgt E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv 0 1 fv =
      fun _ => fv ⟨0, by decide⟩ := by
  funext i
  fin_cases i
  simp [Block.tgt, den_var]
  rfl

/-- The index of the child of `cons` is its field `b`. -/
theorem src_consP (us : Fin 0 → ℕ) (pv : Fin 1 → (MR hm hi ρP).Obj) (iv : Fin 1 → (MR hm hi ρP).Obj)
    (hc : 1 < 2) (fv : Fin (pSig.ctors 0 ⟨1, hc⟩).nfields → (MR hm hi ρP).Obj)
    (hfv : Block.FieldsOK E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv 0 ⟨1, hc⟩ fv ∧
      Block.tgt E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv 0 ⟨1, hc⟩ fv = iv)
    (p : Block.Pos E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩) :
    (Block.src E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv ⟨0, iv⟩ ⟨⟨1, hc⟩, fv, hfv⟩ p).2 =
      fun _ => fv ⟨0, by simp⟩ := by
  obtain ⟨⟨f, hf⟩, tv, htv⟩ := p
  obtain rfl : f = 0 := by simp at hf; omega
  funext i
  fin_cases i
  simp [Block.src, den_var]
  rfl

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηP : Head ζ (.inductive pSig)}
  {H : HeadSem ζ (MR hm hi ρP)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρP) H ν0)
  (hp : (E.get ηP).block = pBlock ηB) (hb : (E.get ηB).block = bBlock)
  (hWP' : ∀ us pv xi t v, W E₀ H₀ (pBlock ηB₀) us pv xi t v ↔ RPt hm hi t v)
  (hsA : ∀ us pv x, (SKP hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv x))
  (hHc : ∀ s c us pv fv rv, H.ctor ηP s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv (SKP hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηP 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv (SKP hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρP) H ν0 Γ (mF ηB) γ)
  (hdB : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj},
    den E (MR hm hi ρP) H ν0 Γ (mB ηB) γ =
      den E₀ (MR hm hi ρP) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mB ηB₀) Fin.elim0)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor ηP s c args = mkApps (.construct iidP c List.nil) args)

include hsA hHi in
/-- The value of `VecB A b`, in every context. -/
theorem decode_P {n : Nat} {Γ : Ctx ζ 0 0 n} (A b : Expr ζ 0 n) (γ : Fin n → (MR hm hi ρP).Obj)
    {iv : Fin 1 → (MR hm hi ρP).Obj} (hiv : (fun _ => den E (MR hm hi ρP) H ν0 Γ b γ) = iv) :
    (MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 Γ (mP ηP A b) γ) =
      ⟨1, (SKP hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) ⟨0, iv⟩)⟩ := by
  subst hiv
  simp only [mP, den_ind]
  rw [hHi]
  unfold Block.indVal
  rw [level_p]
  dsimp only
  rw [dif_pos (hsA _ _ _), (MR hm hi ρP).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | (funext i; fin_cases i; rfl) | skip

include hE HS hp hb hWP' hsA hHc hHi htgt0 hEpc in
/-- **`nil` is realised by `construct iidP 0 []`.** -/
theorem real_nilP {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A : Expr ζ 0 n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    Real E H (SR hm hi ρP) Ep (canonPf E) Γ (mNil ηP A) (mP ηP A (mF ηB)) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mNil ηP A : mP ηP A (mF ηB) := nil_typed hp hb hA
  have hFt : E[Γ] ⊢ (mF ηB : Expr ζ 0 n) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hT : E[Γ] ⊢ mP ηP A (mF ηB) : .sort (.succ .zero) := indP_typed hp hA hFt
  have hpf : canonPf E Γ (mNil ηP A) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mNil ηP A) = .construct iidP 0 List.nil := by
    have hpf' := hpf
    rw [mNil] at hpf'
    rw [mNil, erS, boxIf_of_not hpf', hEpc]
    simp [mkApps]
  have hval : Val ρP (.construct iidP 0 List.nil) := ⟨final_nilP, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρP hval ?_
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have e : den E (MR hm hi ρP) H ν0 Γ (mNil ηP A) γ =
      Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) 0 0 Fin.elim0 Fin.elim0 := by
    rw [mNil, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  have hne : Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
      (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) 0 0 Fin.elim0 Fin.elim0 ≠ none := by
    intro h0
    have h1 := hy.trans (e.trans h0)
    rw [(MR hm hi ρP).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e]
  unfold Block.ctorVal at hne ⊢
  rw [level_p] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) 0 0 Fin.elim0 ∧
      Block.RecOK E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) 0
        (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0 := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_P hm hi hsA hHi A (mF ηB) γ (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 _).symm]
  refine (SR hm hi ρP).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWP' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  exact ⟨hval, fun _ => rfl, fun h0 => absurd rfl h0⟩

include hE HS hp hb hWP' hsA hHc hHi hdB hEpc in
/-- **`cons b a v` is realised by `consP ⌜b⌝ ⌜a⌝ ⌜v⌝`.** -/
theorem real_consP {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A b a v : Expr ζ 0 n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hbv : E[Γ] ⊢ b : mB ηB) (ha : E[Γ] ⊢ a : A)
    (hv : E[Γ] ⊢ v : mP ηP A b)
    (ihb : Real E H (SR hm hi ρP) Ep (canonPf E) Γ b (mB ηB))
    (iha : Real E H (SR hm hi ρP) Ep (canonPf E) Γ a A)
    (ihv : Real E H (SR hm hi ρP) Ep (canonPf E) Γ v (mP ηP A b)) :
    Real E H (SR hm hi ρP) Ep (canonPf E) Γ (mCons ηP A b a v) (mP ηP A b) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ mCons ηP A b a v : mP ηP A b := cons_typed hp hb hA hbv ha hv
  have hT : E[Γ] ⊢ mP ηP A b : .sort (.succ .zero) := indP_typed hp hA hbv
  have hpf : canonPf E Γ (mCons ηP A b a v) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (mCons ηP A b a v) =
      consP (erS Ep (canonPf E) Γ b) (erS Ep (canonPf E) Γ a) (erS Ep (canonPf E) Γ v) := by
    have hpf' := hpf
    rw [mCons] at hpf'
    rw [mCons, erS, boxIf_of_not hpf', hEpc]
    simp [List.ofFn_succ, mkApps, consP]
  rw [her, consP, substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  have CB := ihb γ σ hσ
  obtain ⟨wb, hwb⟩ := CB.1
  obtain ⟨hvb, hrb⟩ := CB.2 wb hwb
  have CA := iha γ σ hσ
  obtain ⟨wa, hwa⟩ := CA.1
  obtain ⟨hva, hra⟩ := CA.2 wa hwa
  have CV := ihv γ σ hσ
  obtain ⟨wv, hwv⟩ := CV.1
  obtain ⟨hvv, hrv⟩ := CV.2 wv hwv
  refine ⟨⟨_, ev_consP hwb hwa hwv⟩, fun r hr => ?_⟩
  obtain rfl : r = consP wb wa wv := Test.LBEval.deterministic hr (ev_consP hwb hwa hwv)
  have hval : Val ρP (consP wb wa wv) := val_consP hvb hva hvv
  refine ⟨hval, ?_⟩
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  set fv : Fin (pSig.ctors 0 1).nfields → (MR hm hi ρP).Obj :=
    fun i => den E (MR hm hi ρP) H ν0 Γ ((![b, a] : Fin 2 → Expr ζ 0 n) i) γ with hfvdef
  have e1 : den E (MR hm hi ρP) H ν0 Γ (mCons ηP A b a v) γ =
      Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) 0 1 fv
        (fun _ => den E (MR hm hi ρP) H ν0 Γ v γ) := by
    rw [mCons, den_ctor, hHc]
    congr 1
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i; rfl
  have hne : Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
      (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) 0 1 fv
      (fun _ => den E (MR hm hi ρP) H ν0 Γ v γ) ≠ none := by
    intro h0
    have h1 := hy.trans (e1.trans h0)
    rw [(MR hm hi ρP).enc_ne_zero (by rw [decode_of_typ hE HS hΓ hT hγ]; simp)] at h1
    simp at h1
  rw [e1]
  unfold Block.ctorVal at hne ⊢
  rw [level_p] at hne ⊢
  dsimp only at hne ⊢
  rw [dif_pos (hsA _ _)] at hne ⊢
  have h : Block.FieldsOK E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) 0 1 fv ∧
      Block.RecOK E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) 0
        (fun x => hsA _ _ x) 0 1 fv (fun _ => den E (MR hm hi ρP) H ν0 Γ v γ) := by
    by_contra hc
    rw [dif_neg hc] at hne
    exact hne rfl
  rw [dif_pos h]
  rw [decode_P hm hi hsA hHi A b γ (tgt_consP hm hi (E₀ := E₀) (H₀ := H₀) (ηB₀ := ηB₀) Fin.elim0
    (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) fv).symm]
  refine (SR hm hi ρP).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2 ((hWP' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine ⟨hval, fun h0 => by simp at h0, fun _ => ⟨wb, wa, wv, rfl, hvb, hva, ?_, hra, fun p => ?_⟩⟩
  · have hrb' := hrb
    rw [hdB] at hrb'
    exact hrb'
  · have hiv : (fun _ => den E (MR hm hi ρP) H ν0 Γ b γ) = (Block.src E₀ (MR hm hi ρP) H₀
        (pBlock ηB₀) Fin.elim0 _ _ _ p).2 :=
      Eq.trans (by funext; simp [hfvdef]) (src_consP hm hi _ _ _ (by decide) _ _ p).symm
    have hrv' := hrv
    rw [decode_P hm hi hsA hHi A b γ hiv] at hrv'
    obtain ⟨y1, hy1, hr1⟩ := hrv'
    have hr1' : RPt hm hi ((SKP hm hi W).codeKEquiv (hsA Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
        ⟨0, (Block.src E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0 _ _ _ p).2⟩) y1) wv :=
      (hWP' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y1 wv).1 hr1)
    refine rpt_transfer hm hi hsA (idx_eqP hm hi _).symm y1 _ ?_ wv hr1'
    rw [hy1]
    symm
    erw [(MR hm hi ρP).enc_toElt]
    obtain ⟨⟨f, hf⟩, tv, htv⟩ := p
    obtain rfl : f = 0 := by simp at hf; omega
    rfl

end NaturalModel.Struct3.SK.PV
