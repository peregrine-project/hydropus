import NaturalModel.Struct3.SK.VNInj
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Struct3.SK.NatSKProg
import NaturalModel.Struct3.SK.PBProg

/-!
# `B`, `Nat` and `Vec (α : Type) : Nat → Type` in one model

The environment `EBNV`: `B`, `Nat`, then `Vec` over the head of `Nat`. The assembly tower over the
λ□ environment `lenvNB ++ XV` with the small types `asmSmallKK WVK`: `WVK` realises the trees of
`Vec` by `RVnt`, those of `Nat` by `RNt` and those of `B` by the enumeration relation.

* `mBNV`, `HSBNV`: a model of `EBNV`;
* `OCBNV`: `OpenCases` with the constructors and recursors of the three blocks allowed (`real_nilV`,
  `real_consVn`, `real_recrVn`, `real_zeroN`, `real_succN`, `real_recrN`, `real_ctorBK`,
  `real_recrBK`). The right side of the rule for `cons` relates the recursive fields of the two
  sides only through `succ b₁ ≡ succ b₂` (from the index of the type); the model's injectivity of
  `succ` (`ctorVal_succ_inj`) equates the values of `b₁` and `b₂` (`den_succ_inj`), so the realizer
  of the recursive field moves between the two types (`real_of_den_eq`);
* `adequacy_BNV`: every closed term of type `B` whose kept nodes are constructors and recursors of
  the three blocks has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.VN

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB)
open NaturalModel.Struct3.NatI (iidN recHN)
open NaturalModel.Struct3.SK.NS (ρNX RNt hWN real_zeroN real_succN real_recrN final_ctorB_X
  hcaseBX SKN)

universe u

/-- `succ` respects conversion. -/
theorem mS_congr {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive nSig)} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hn : (E.get η).block = nBlock) {a b : Expr ζ ℓ n}
    (hab : E[Γ] ⊢ a ≡ b : mN η) : E[Γ] ⊢ mS η a ≡ mS η b : mN η := by
  have hd := Defeq.ctorDF (E := E) (Γ := Γ) (η := η) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := ![a]) (recFds₂ := ![b])
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := ![.succ .zero])
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f)
    (fun f => by
      rw [hn]; fin_cases f
      show E[Γ] ⊢ a ≡ b : _
      convert hab using 1
      show Expr.ind η 0 _ _ _ = mN η
      simp only [mN]; congr 1; funext i; exact i.elim0)
    (fun f => Fin.elim0 f)
    (fun f => by
      rw [hn]; fin_cases f
      convert (indN_typed (Γ := Γ) (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
        (is := Fin.elim0) hn) using 2 <;>
        first | rfl | (show Expr.ind η 0 _ _ _ = _; congr 1; funext i; exact i.elim0))
    (Defeq.indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))
  convert hd using 2 <;> first | rfl | (simp only [mN]; congr 1; funext i; exact i.elim0)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The environment and its model -/

abbrev ζBN0 : Sigs := ζB.snoc (.inductive nSig)
def EBN0 : Env ζBN0 := EB.snoc (.inductive nBlock)
abbrev ζBNV : Sigs := ζBN0.snoc (.inductive vnSig)
def EBNV : Env ζBNV := EBN0.snoc (.inductive (vnBlock .here))
abbrev ηVV : Head ζBNV (.inductive vnSig) := .here
abbrev ηNV : Head ζBNV (.inductive nSig) := .there .here
abbrev ηBV : Head ζBNV (.inductive bSig) := .there (.there .here)

theorem hn1 : (EBN0.get .here).block = nBlock := by simp! [EBN0, Env.get, Entry.block]
theorem hvBNV : (EBNV.get ηVV).block = vnBlock ηNV := by simp! [EBNV, Env.get, Entry.block]
theorem hnBNV : (EBNV.get ηNV).block = nBlock := by simp! [EBNV, EBN0, Env.get, Entry.block]
theorem hbBNV : (EBNV.get ηBV).block = bBlock := by
  simp! [EBNV, EBN0, EB, Env.get, Entry.block]
theorem wfBN0 : EnvWF EBN0 := .snoc wfB (.inductive (nBlock_wf _))
theorem wfBNV : EnvWF EBNV := .snoc wfBN0 (.inductive (vnBlock_wf hn1))

noncomputable abbrev SVn' : SmallModelK (MR hm hi ρV) := SKVn hm hi (WVK hm hi)

noncomputable abbrev IndV : IndInterp (MR hm hi ρV) := structInterpK (SVn' hm hi)

noncomputable def HBNV1 : HeadSem ζB (MR hm hi ρV) :=
  (HeadSem.trivial .nil (MR hm hi ρV)).snoc (sig := .inductive bSig)
    ((IndV hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρV)) bBlock)

noncomputable def HBNV2 : HeadSem ζBN0 (MR hm hi ρV) :=
  (HBNV1 hm hi).snoc (sig := .inductive nSig) ((IndV hm hi).sem EB (HBNV1 hm hi) nBlock)

/-- The head values of `EBNV`. -/
noncomputable def HBNV : HeadSem ζBNV (MR hm hi ρV) :=
  (HBNV2 hm hi).snoc (sig := .inductive vnSig) ((IndV hm hi).sem EBN0 (HBNV2 hm hi) (vnBlock .here))

theorem mBNV1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρV))
    (IndV hm hi) EB (HBNV1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBNV2 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρV))
    (IndV hm hi) EBN0 (HBNV2 hm hi) :=
  (mBNV1 hm hi).ind

theorem mBNV : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρV))
    (IndV hm hi) EBNV (HBNV hm hi) :=
  (mBNV2 hm hi).ind

theorem HSBNV : HeadSound EBNV (MR hm hi ρV) (HBNV hm hi) ν0 :=
  headSound_of_ok wfBNV ((mBNV hm hi).ok wfBNV) ν0

theorem HSBNV1 (us : Param 0 → ℕ) : HeadSound EB (MR hm hi ρV) (HBNV1 hm hi) us :=
  headSound_of_ok wfB ((mBNV1 hm hi).ok wfB) us

theorem HSBNV2 (us : Param 0 → ℕ) : HeadSound EBN0 (MR hm hi ρV) (HBNV2 hm hi) us :=
  headSound_of_ok wfBN0 ((mBNV2 hm hi).ok wfBN0) us

theorem hsAN' : ∀ us pv x, (SVn' hm hi).Small 0
    (Block.Tree EB (MR hm hi ρV) (HBNV1 hm hi) nBlock us pv x) :=
  fun us pv x => small_tree_of_wf (SVn' hm hi) wfB (nBlock_wf _)
    (headSound_of_ok wfB ((mBNV1 hm hi).ok wfB) us) rfl pv x

theorem hsAV : ∀ us pv x, (SVn' hm hi).Small 0
    (Block.Tree EBN0 (MR hm hi ρV) (HBNV2 hm hi) (vnBlock .here) us pv x) :=
  fun us pv x => small_tree_of_wf (SVn' hm hi) wfBN0 (vnBlock_wf hn1)
    (headSound_of_ok wfBN0 ((mBNV2 hm hi).ok wfBN0) us) rfl pv x

/-- The target index of `Vec.nil` in the prefix is the value of `Nat.zero` in `EBNV`. -/
theorem htgtV0 {n : Nat} {Γ : Ctx ζBNV 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} (us : Fin 0 → ℕ)
    (pv : Fin 1 → (MR hm hi ρV).Obj) :
    Block.tgt EBN0 (MR hm hi ρV) (HBNV2 hm hi) (vnBlock .here) us pv 0 0 Fin.elim0 =
      fun _ => den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ (mZ ηNV) γ := by
  funext i
  simp only [Block.tgt, mZ, den_ctor]
  show (HBNV2 hm hi).ctor Head.here 0 0 _ _ _ _ = (HBNV2 hm hi).ctor Head.here 0 0 _ _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- The value of `Nat` in the prefix is its value in `EBNV`. -/
theorem hNdenV {n : Nat} {Γ : Ctx ζBNV 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} :
    den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ (mN ηNV) γ =
      den EBN0 (MR hm hi ρV) (HBNV2 hm hi) Fin.elim0 (Ctx.nil : Ctx ζBN0 0 0 0) (mN .here)
        Fin.elim0 := by
  simp only [mN, den_ind]
  show (HBNV2 hm hi).ind Head.here 0 _ _ _ = (HBNV2 hm hi).ind Head.here 0 _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- The erasure of the heads of `EBNV`. -/
def EpBNV : ErParams ζBNV where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidV c List.nil) args
    | .there .here => mkApps (.construct iidN c List.nil) args
    | .there (.there _) => .construct iidB c args
  recr η _ ms m := match η with
    | .here => mkApps recHVn (ms ++ m :: List.nil)
    | .there .here => mkApps recHN (ms ++ m :: List.nil)
    | .there (.there _) => .case (iidB, 0) m (brs0 ms)

theorem hcBNV : EpBNV.Closed where
  cst _ := rfl
  ctor η _ _ _ args h := by
    cases η with
    | here => exact NatI.closedn_mkApps' rfl h
    | there η =>
      cases η with
      | here => exact NatI.closedn_mkApps' rfl h
      | there _ => exact NV0.closednL_of args h
  recr η _ _ ms m hms hm := by
    cases η with
    | here =>
      exact NatI.closedn_mkApps' (TargetLift.closedn_mono _ 0 _ rfl (Nat.zero_le _))
        (fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact hms a h
          · rw [List.mem_singleton] at h; exact h ▸ hm)
    | there η =>
      cases η with
      | here =>
        exact NatI.closedn_mkApps' (TargetLift.closedn_mono _ 0 _ rfl (Nat.zero_le _))
          (fun a ha => by
            rcases List.mem_append.mp ha with h | h
            · exact hms a h
            · rw [List.mem_singleton] at h; exact h ▸ hm)
      | there _ =>
        simp only [EpBNV, closedn, Bool.and_eq_true]
        exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursors of the three blocks outside proofs. -/
def ABNV : Allow ζBNV := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- `Real` along an equality of the values of the types at every valuation. -/
theorem real_of_den_eq {n : Nat} {Γ : Ctx ζBNV 0 0 n} {e T₁ T₂ : Expr ζBNV 0 n}
    (h : ∀ γ, CtxVal EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ γ →
      den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ T₁ γ = den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ T₂ γ)
    (hr : Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ e T₁) :
    Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ e T₂ := by
  intro γ σ hσ
  have C := hr γ σ hσ
  rw [h γ (rctx_ctxVal hσ)] at C
  exact C

/-- **`succ` is injective on values**: convertible `succ b₁`, `succ b₂` have equal `b₁`, `b₂` at
every valuation. -/
theorem den_succ_inj {n : Nat} {Γ : Ctx ζBNV 0 0 n} (hΓ : EBNV[Γ] ⊢ ok) {b₁ b₂ : Expr ζBNV 0 n}
    (hb₁ : EBNV[Γ] ⊢ b₁ : mN ηNV) (hb₂ : EBNV[Γ] ⊢ b₂ : mN ηNV) {t : Expr ζBNV 0 n}
    (h : EBNV[Γ] ⊢ (![mS ηNV b₁] : Fin 1 → Expr ζBNV 0 n) 0 ≡
      (![mS ηNV b₂] : Fin 1 → Expr ζBNV 0 n) 0 : t)
    (γ : Fin n → (MR hm hi ρV).Obj) (hγ : CtxVal EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ γ) :
    den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ b₁ γ = den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ b₂ γ := by
  have e := (snd wfBNV (HSBNV hm hi) hΓ h hγ).1
  have hv : ∀ b : Expr ζBNV 0 n, den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ (mS ηNV b) γ =
      Block.ctorVal EB (MR hm hi ρV) (HBNV1 hm hi) nBlock Fin.elim0 Fin.elim0 (SVn' hm hi) 0 1
        Fin.elim0 (fun _ => den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ b γ) := by
    intro b
    simp only [mS, den_ctor]
    change Block.ctorVal EB (MR hm hi ρV) (HBNV1 hm hi) nBlock _ _ (SVn' hm hi) 0 1 _ _ = _
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; fin_cases i; rfl
  have hne : ∀ b : Expr ζBNV 0 n, EBNV[Γ] ⊢ b : mN ηNV →
      Block.ctorVal EB (MR hm hi ρV) (HBNV1 hm hi) nBlock Fin.elim0 Fin.elim0 (SVn' hm hi) 0 1
        Fin.elim0 (fun _ => den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ b γ) ≠ none := by
    intro b hb h0
    have hT : EBNV[Γ] ⊢ mN ηNV : .sort (.succ .zero) := indN_typed hnBNV
    obtain ⟨y, hy⟩ := (snd wfBNV (HSBNV hm hi) hΓ (mS_typed hnBNV hb) hγ).2
    have h1 := hy.trans ((hv b).trans h0)
    rw [(MR hm hi ρV).enc_ne_zero (by rw [decode_of_typ wfBNV (HSBNV hm hi) hΓ hT hγ]; simp)] at h1
    simp at h1
  simp only [Matrix.cons_val_fin_one] at e
  rw [hv, hv] at e
  exact ctorVal_succ_inj Fin.elim0 Fin.elim0 (hne b₁ hb₁) (hne b₂ hb₂) e

/-- `Real` along a conversion of types. -/
theorem real_convTV {n : Nat} {Γ : Ctx ζBNV 0 0 n} (hΓ : EBNV[Γ] ⊢ ok) {e T₁ T₂ : Expr ζBNV 0 n}
    (hT : EBNV[Γ] ⊢ T₁ ≡ T₂ typ)
    (h : Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ e T₁) :
    Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ e T₂ := by
  induction hT with
  | single h' => obtain ⟨u, h'⟩ := h'; exact real_conv wfBNV (HSBNV hm hi) hΓ h' h
  | tail _ h' ih => obtain ⟨u, h'⟩ := h'; exact real_conv wfBNV (HSBNV hm hi) hΓ h' ih

/-- The type of the first field of `cons` is `B`. -/
theorem hF0_V {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBNV 0 n)
    (fds : Fin (vnSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBNV 0 n) :
    (((EBNV.get ηVV).block.ctors 0 ⟨0 + 1, hc⟩).ordinary ⟨0, by simp⟩).type{(Fin.elim0 : Fin 0 → Level 0)}.subst
      (Fin.append ps fun previous : Fin 0 => fds (previous.castLE (by simp))) = mN ηNV := by
  rw [hvBNV]
  nvsimp [mN, Expr.instL, Expr.subst]

/-- The type of the second field of `cons` is the parameter. -/
theorem hF1_V {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBNV 0 n)
    (fds : Fin (vnSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBNV 0 n) :
    (((EBNV.get ηVV).block.ctors 0 ⟨0 + 1, hc⟩).ordinary ⟨1, by simp⟩).type{(Fin.elim0 : Fin 0 → Level 0)}.subst
      (Fin.append ps fun previous : Fin 1 => fds (previous.castLE (by simp))) = ps 0 := by
  rw [hvBNV]
  nvsimp [Expr.instL, Expr.subst, Fin.append]
  rfl

/-- The type of the recursive field of `cons` is `VecB A b`, `b` the first field. -/
theorem hR_V {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBNV 0 n)
    (fds : Fin (vnSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBNV 0 n) :
    (((EBNV.get ηVV).block.ctors 0 ⟨0 + 1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType
      ηVV Fin.elim0 ps (Fin.append ps fds) = mV ηVV (ps 0) (fds ⟨0, by simp⟩) := by
  rw [hvBNV]
  nvsimp [mV, Ctx.pi, Tele.foldr, RecField.instantiatedType,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
    InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Fin.append,
    Subst.liftN]
  constructor

/-- `VecB` respects conversion of its parameter and its index. -/
theorem mV_congr {n : Nat} {Γ : Ctx ζBNV 0 0 n} {A A' x y : Expr ζBNV 0 n}
    (hAA : EBNV[Γ] ⊢ A ≡ A' : .sort (.succ .zero)) (hxy : EBNV[Γ] ⊢ x ≡ y : mN ηNV) :
    EBNV[Γ] ⊢ mV ηVV A x ≡ mV ηVV A' y : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := EBNV) (Γ := Γ) (η := ηVV) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A']) (is₁ := ![x]) (is₂ := ![y])
    (fun p => by
      fin_cases p; rw [hvBNV]
      rw [paramType_V]
      exact hAA)
    (fun i => by
      fin_cases i; rw [hvBNV]
      have e : (mN ηNV : Expr ζBNV 0 n) =
          (vnBlock ηNV).indexType Fin.elim0 0 ![A] ![x] ⟨0, Nat.zero_lt_one⟩ := by
        nvsimp [mN, Inductive.indexType, Ctx.proj]
      exact e ▸ hxy)
  rw [hvBNV] at h
  simpa [mV] using h

/-- **`OpenCases` for `EBNV`.** -/
theorem OCBNV : OpenCases EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) ABNV where
  const ht _ := oc_const_none wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd
    cases η with
    | here =>
      intro hΓ
      obtain rfl : s = 0 := Subsingleton.elim _ _
      obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
      obtain ⟨A₁, rfl⟩ : ∃ A, ps₁ = ![A] := ⟨ps₁ 0, funext fun i => by fin_cases i; rfl⟩
      obtain ⟨A₂, rfl⟩ : ∃ A, ps₂ = ![A] := ⟨ps₂ 0, funext fun i => by fin_cases i; rfl⟩
      have hAA : EBNV[Γ] ⊢ A₁ ≡ A₂ : .sort (.succ .zero) := by
        have h := hpsd 0
        rw [hvBNV, paramType_V] at h
        exact h
      have hA₁ := hAA.left
      have hA₂ := hAA.right
      obtain ⟨c, hc⟩ := c
      rcases c with _ | _ | c
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₂ = Fin.elim0 := funext fun i => i.elim0
        have e : ((EBNV.get ηVV).block.ctors 0 ⟨0, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            ![A₁] Fin.elim0 = ![mZ ηNV] := tgt_eqV0 hvBNV A₁
        rw [e]
        have hFt : EBNV[Γ] ⊢ (mZ ηNV : Expr ζBNV 0 n) : mN ηNV :=
          mZ_typed hnBNV
        have RN : ∀ {A : Expr ζBNV 0 n}, EBNV[Γ] ⊢ A : .sort (.succ .zero) →
            Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ (mVNil ηVV A)
              (mV ηVV A (mZ ηNV)) := fun hA =>
          real_nilV hm hi (W := WVK hm hi) (hE := wfBNV) (HS := HSBNV hm hi) (hp := hvBNV)
            (hn := hnBNV) (hWV' := hWV hm hi EBN0 (HBNV2 hm hi) Head.here) (hsA := hsAV hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (htgt0 := fun us pv => htgtV0 hm hi us pv) (hEpc := fun _ _ _ => rfl) hΓ hA
        exact ⟨fun _ => RN hA₁, fun _ => real_convTV hm hi hΓ
          (TypeEq.ofDefEq (mV_congr hAA.symm hFt)) (RN hA₂)⟩
      · obtain ⟨b₁, a₁, rfl⟩ : ∃ b a, fds₁ = ![b, a] :=
          ⟨fds₁ ⟨0, by simp⟩, fds₁ ⟨1, by simp⟩, funext fun i => by fin_cases i <;> rfl⟩
        obtain ⟨b₂, a₂, rfl⟩ : ∃ b a, fds₂ = ![b, a] :=
          ⟨fds₂ ⟨0, by simp⟩, fds₂ ⟨1, by simp⟩, funext fun i => by fin_cases i <;> rfl⟩
        obtain ⟨v₁, rfl⟩ : ∃ v, recFds₁ = ![v] :=
          ⟨recFds₁ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        obtain ⟨v₂, rfl⟩ : ∃ v, recFds₂ = ![v] :=
          ⟨recFds₂ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        have e : ((EBNV.get ηVV).block.ctors 0 ⟨0 + 1, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            ![A₁] ![b₁, a₁] = ![mS ηNV b₁] := tgt_eqV1 hvBNV A₁ b₁ a₁
        rw [e] at hd ⊢
        have ihb := ihfds ⟨0, by simp⟩ hΓ
        rw [hF0_V hc ![A₁] ![b₁, a₁]] at ihb
        have iha := ihfds ⟨1, by simp⟩ hΓ
        rw [hF1_V hc ![A₁] ![b₁, a₁]] at iha
        have ihr := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hR_V hc ![A₁] ![b₁, a₁]] at ihr
        -- the arguments of a typed `cons`, and the conversion of its type
        have hinv : ∀ {A b a v : Expr ζBNV 0 n}, EBNV[Γ] ⊢ A ≡ A₁ : .sort (.succ .zero) →
            EBNV[Γ] ⊢ (.ctor ηVV 0 ⟨0 + 1, hc⟩ Fin.elim0 ![A] ![b, a] ![v] : Expr ζBNV 0 n) :
              .ind ηVV 0 Fin.elim0 ![A₁] ![mS ηNV b₁] →
            EBNV[Γ] ⊢ b : mN ηNV ∧ EBNV[Γ] ⊢ a : A ∧ EBNV[Γ] ⊢ v : mV ηVV A b ∧
              EBNV[Γ] ⊢ mV ηVV A₁ (mS ηNV b₁) ≡ mV ηVV A (mS ηNV b) typ := by
          intro A b a v hAA' h
          obtain ⟨ps', fds', recFds', hp', hf, hr, -, hT⟩ := Defeq.ctor_inv h
          have hp0 := hp' 0
          rw [hvBNV, paramType_V] at hp0
          have hp0' : EBNV[Γ] ⊢ ps' 0 ≡ A : .sort (.succ .zero) := hp0
          have hf0 := hf ⟨0, by simp⟩
          rw [hF0_V hc ps' fds'] at hf0
          have hf1 := hf ⟨1, by simp⟩
          rw [hF1_V hc ps' fds'] at hf1
          have hr0 := hr ⟨0, Nat.zero_lt_one⟩
          rw [hR_V hc ps' fds'] at hr0
          have hPc := mV_congr hp0' hf0
          refine ⟨hf0.right, .defeqDF hp0' hf1.right, .defeqDF hPc hr0.right, ?_⟩
          obtain ⟨b', a', rfl⟩ : ∃ b a, fds' = ![b, a] :=
            ⟨fds' ⟨0, by simp⟩, fds' ⟨1, by simp⟩, funext fun i => by fin_cases i <;> rfl⟩
          obtain ⟨A', rfl⟩ : ∃ A, ps' = ![A] := ⟨ps' 0, funext fun i => by fin_cases i; rfl⟩
          have e' : ((EBNV.get ηVV).block.ctors 0 ⟨0 + 1, hc⟩).targetIndex (ℓ := 0) (n := n)
              Fin.elim0 ![A'] ![b', a'] = ![mS ηNV b'] := tgt_eqV1 hvBNV A' b' a'
          have hT' : EBNV[Γ] ⊢ (.ind ηVV 0 Fin.elim0 ![A₁] ![mS ηNV b₁] : Expr ζBNV 0 n) ≡
              mV ηVV A' (mS ηNV b') typ := by
            have := hT
            simp only [e'] at this
            exact this
          exact hT'.trans (TypeEq.ofDefEq (mV_congr hp0' (mS_congr hnBNV hf0)))
        obtain ⟨hb₁, ha₁, hv₁, -⟩ := hinv hAA.left hd.left
        obtain ⟨hb₂, ha₂, hv₂, hT₂⟩ := hinv hAA.symm hd.right
        have RS : ∀ {A b a v : Expr ζBNV 0 n}, EBNV[Γ] ⊢ A : .sort (.succ .zero) →
            EBNV[Γ] ⊢ b : mN ηNV → EBNV[Γ] ⊢ a : A → EBNV[Γ] ⊢ v : mV ηVV A b →
            Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ b (mN ηNV) →
            Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ a A →
            Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ v (mV ηVV A b) →
            Real EBNV (HBNV hm hi) (SR hm hi ρV) EpBNV (canonPf EBNV) Γ (mVCons ηVV A b a v)
              (mV ηVV A (mS ηNV b)) := fun hA hbv ha hv ihb iha ihv =>
          real_consVn hm hi (W := WVK hm hi) (hE := wfBNV) (HS := HSBNV hm hi) (hp := hvBNV)
            (hn := hnBNV) (hWV' := hWV hm hi EBN0 (HBNV2 hm hi) Head.here) (hsA := hsAV hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (hdS := fun _ => rfl) (hdN := hNdenV hm hi) (hEpc := fun _ _ _ => rfl) hΓ hA hbv ha hv
            ihb iha ihv
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> unfold Uses at hu <;>
          rcases hu with hp | ⟨-, hufds, hurec⟩
        · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.left hp
        · exact RS hA₁ hb₁ ha₁ hv₁ (ihb.1 (hufds ⟨0, by simp⟩)) (iha.1 (hufds ⟨1, by simp⟩))
            (ihr.1 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.right hp
        · -- the index of the recursive field: `succ b₁ ≡ succ b₂` and injectivity in the model
          have hdef := TypeEq.toDefeq wfBNV hΓ (indV_typed hvBNV hA₁ (mS_typed hnBNV hb₁)) hT₂
          obtain ⟨-, -, hidx⟩ := Defeq.ind_inj (η := ηVV) (s := 0) (ls₁ := Fin.elim0)
            (ls₂ := Fin.elim0) (ps₁ := ![A₁]) (ps₂ := ![A₂]) (is₁ := ![mS ηNV b₁])
            (is₂ := ![mS ηNV b₂]) wfBNV hΓ (by simpa [mV] using hdef)
          have hSS := hidx 0
          have hden : ∀ γ, CtxVal EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ γ →
              den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ (mV ηVV A₁ b₁) γ =
                den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Γ (mV ηVV A₂ b₂) γ := by
            intro γ hγ
            have eb := den_succ_inj hm hi hΓ hb₁ hb₂ hSS γ hγ
            have ea := (snd wfBNV (HSBNV hm hi) hΓ hAA hγ).1
            simp only [mV, den_ind]
            congr 1
            · funext p; fin_cases p; exact ea
            · funext i; fin_cases i; exact eb
          exact real_convTV hm hi hΓ hT₂.symm (RS hA₂ hb₂ ha₂ hv₂ (ihb.2 (hufds ⟨0, by simp⟩))
            (real_convTV hm hi hΓ (TypeEq.ofDefEq hAA) (iha.2 (hufds ⟨1, by simp⟩)))
            (real_of_den_eq hm hi hden (ihr.2 (hurec ⟨0, Nat.zero_lt_one⟩))))
      · exact absurd hc (by simp)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        obtain rfl : s = 0 := Subsingleton.elim _ _
        obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : ps₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : ps₂ = Fin.elim0 := funext fun i => i.elim0
        have hI : ∀ (tgt : Fin 0 → Expr ζBNV 0 n),
            (.ind ηNV 0 Fin.elim0 Fin.elim0 tgt : Expr ζBNV 0 n) = mN ηNV := by
          intro tgt; unfold mN; congr 1; funext i; exact i.elim0
        obtain ⟨c, hc⟩ := c
        rcases c with _ | _ | c
        · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
          obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
          obtain rfl : recFds₁ = Fin.elim0 := funext fun i => i.elim0
          obtain rfl : recFds₂ = Fin.elim0 := funext fun i => i.elim0
          rw [hI]
          have R := real_zeroN hm hi (W := WVK hm hi) wfBNV (HSBNV hm hi) hnBNV
            (hWNV hm hi EB (HBNV1 hm hi)) (hsAN' hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (Ep := EpBNV) (fun _ _ _ => rfl) hΓ
          exact ⟨fun _ => R, fun _ => R⟩
        · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
          obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
          have e : ∀ r : Fin 1 → Expr ζBNV 0 n, (.ctor ηNV 0 ⟨1, hc⟩ Fin.elim0 Fin.elim0 Fin.elim0 r :
              Expr ζBNV 0 n) = mS ηNV (r 0) := by
            intro r; unfold mS; congr 1; funext i; fin_cases i; rfl
          have hT : (((EBNV.get ηNV).block.ctors 0 ⟨1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType ηNV
              Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζBNV 0 n)) =
              mN ηNV := by
            rw [hnBNV]
            simp! [RecField.instantiatedType, RecField.instantiatedIndices,
              RecField.instantiatedTelescope, Ctx.pi, mN]
          have hd' := hd
          rw [hI, e recFds₁, e recFds₂] at hd'
          rw [hI, e recFds₁, e recFds₂]
          have ih := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
          rw [hT] at ih
          refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [mS, Uses] at hu <;>
            rcases hu with hp | ⟨-, -, hurec⟩
          · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd'.left hp
          · exact real_succN hm hi (W := WVK hm hi) wfBNV (HSBNV hm hi) hnBNV
              (hWNV hm hi EB (HBNV1 hm hi)) (hsAN' hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
              (Ep := EpBNV) (fun _ _ _ => rfl) hΓ hd'.left (ih.1 (hurec ⟨0, Nat.zero_lt_one⟩))
          · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd'.right hp
          · exact real_succN hm hi (W := WVK hm hi) wfBNV (HSBNV hm hi) hnBNV
              (hWNV hm hi EB (HBNV1 hm hi)) (hsAN' hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
              (Ep := EpBNV) (fun _ _ _ => rfl) hΓ hd'.right (ih.2 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact absurd hc (by simp)
      | there η =>
        cases η with
        | here =>
          exact fun hΓ => by
            obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
            exact ⟨fun _ => BSK.real_ctorBK hm hi ρV (W := WVK hm hi) wfBNV (HSBNV hm hi) hbBNV
                (hWBV hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_X (fun _ _ => rfl),
              fun _ => BSK.real_ctorBK hm hi ρV (W := WVK hm hi) wfBNV (HSBNV hm hi) hbBNV
                (hWBV hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_X (fun _ _ => rfl)⟩
        | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | here =>
      intro hΓ
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, humins, humaj⟩
      · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.left hp
      · exact real_recrVn hm hi (W := WVK hm hi) (E₀ := EBN0) (H₀ := HBNV2 hm hi) (ηN₀ := Head.here)
          (hsA := hsAV hm hi) (hE₀ := wfBN0) (hn₀ := hn1) (HS₀ := HSBNV2 hm hi)
          (hWV' := hWV hm hi EBN0 (HBNV2 hm hi) Head.here) (hE := wfBNV) (HS := HSBNV hm hi)
          (hp := hvBNV) (hn := hnBNV) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtV0 hm hi us pv) (hdN := hNdenV hm hi) (hdS := fun _ => rfl)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBNV) (hEpr := fun _ _ _ => rfl) hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hres.left hd.left (fun s c => (hmins s c).left)
          hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.right hp
      · exact real_recrVn hm hi (W := WVK hm hi) (E₀ := EBN0) (H₀ := HBNV2 hm hi) (ηN₀ := Head.here)
          (hsA := hsAV hm hi) (hE₀ := wfBN0) (hn₀ := hn1) (HS₀ := HSBNV2 hm hi)
          (hWV' := hWV hm hi EBN0 (HBNV2 hm hi) Head.here) (hE := wfBNV) (HS := HSBNV hm hi)
          (hp := hvBNV) (hn := hnBNV) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtV0 hm hi us pv) (hdN := hNdenV hm hi) (hdS := fun _ => rfl)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBNV) (hEpr := fun _ _ _ => rfl) hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hres.left hd.symm (fun s c => (hmins s c).symm)
          hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.left hp
        · exact real_recrN hm hi hnBNV (hsAN' hm hi) wfB (HSBNV1 hm hi) (hWNV hm hi EB (HBNV1 hm hi))
            wfBNV (HSBNV hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBNV) (fun _ _ _ => rfl) hΓ
            (fun s => (hms s).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.right hp
        · exact real_recrN hm hi hnBNV (hsAN' hm hi) wfB (HSBNV1 hm hi) (hWNV hm hi EB (HBNV1 hm hi))
            wfBNV (HSBNV hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBNV) (fun _ _ _ => rfl) hΓ
            (fun s => (hms s).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η =>
        cases η with
        | here =>
          intro hΓ
          refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
            rcases hu with hp | ⟨-, humins, humaj⟩
          · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.left hp
          · exact BSK.real_recrBK hm hi ρV (W := WVK hm hi) wfBNV (HSBNV hm hi) hbBNV (hWBV hm hi _ _)
              (fun _ _ _ _ _ _ => rfl) hcaseBX (fun _ _ _ => rfl)
              hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
              (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
              (fun s c => (hmins s c).left) hmaj.left
              (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
          · exact real_pf wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hΓ hd.right hp
          · exact BSK.real_recrBK hm hi ρV (W := WVK hm hi) wfBNV (HSBNV hm hi) hbBNV (hWBV hm hi _ _)
              (fun _ _ _ _ _ _ => rfl) hcaseBX (fun _ _ _ => rfl)
              hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
              (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
              (fun s c => (hmins s c).symm) hmaj.symm
              (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
        | there η => exact nomatch η

/-- **Adequacy for `B` next to `Nat` and `Vec`.** -/
theorem adequacy_BNV {t : Expr ζBNV 0 0} (hty : EBNV[.nil] ⊢ t : mB ηBV)
    (hu : Uses (canonPf EBNV) ABNV Ctx.nil t) :
    (∃ w, Ev ρV (erS EpBNV (canonPf EBNV) Ctx.nil t) w) ∧
      ∀ w, Ev ρV (erS EpBNV (canonPf EBNV) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBNV (MR hm hi ρV) (HBNV hm hi) ν0 Ctx.nil (.ctor ηBV 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBNV (HSBNV hm hi) (canonPf_ok wfBNV) hcBNV (OCBNV hm hi) hty)
    .nil).1 hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBNV[(Ctx.nil : Ctx ζBNV 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρV (W := WVK hm hi) wfBNV (HSBNV hm hi) hbBNV
    (hWBV hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρV).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.VN
