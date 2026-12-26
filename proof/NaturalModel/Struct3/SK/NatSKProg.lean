import NaturalModel.Struct3.SK.NatSKRec
import NaturalModel.Struct3.NatBProg

/-!
# `B` and `Nat` in one model of `SK/`

The environment `EBN`: `B`, then `Nat`. The assembly tower over the λ□ environment `lenvNB` with
the small types `asmSmallKK WNK`: `WNK` realises the trees of `Nat` by `RNt` and those of `B` by
the enumeration relation.

* `mBN`, `HSBN`: a model of `EBN`;
* `OCBN`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_zeroN`,
  `real_succN`, `real_recrN`, and `real_ctorBK`, `real_recrBK`);
* `adequacy_BN`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `Nat` has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.NS

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB ηB1)
open NaturalModel.Struct3.NatI (iidN recHN)
open NaturalModel.Struct3.NatK (lenvNB)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The environment and its model -/

abbrev ζBN : Sigs := ζB.snoc (.inductive nSig)
def EBN : Env ζBN := EB.snoc (.inductive nBlock)
abbrev ηBN : Head ζBN (.inductive bSig) := .there .here
abbrev ηNN : Head ζBN (.inductive nSig) := .here

theorem hbBN : (EBN.get ηBN).block = bBlock := by simp! [EBN, EB, Env.get, Entry.block]
theorem hnBN : (EBN.get ηNN).block = nBlock := by simp! [EBN, Env.get, Entry.block]
theorem wfBN : EnvWF EBN := .snoc wfB (.inductive (nBlock_wf _))

noncomputable abbrev SN : SmallModelK (MR hm hi (ρNX List.nil)) := SKN hm hi (WNK (X := List.nil) hm hi)

noncomputable abbrev IndN : IndInterp (MR hm hi (ρNX List.nil)) := structInterpK (SN hm hi)

noncomputable def HBN1 : HeadSem ζB (MR hm hi (ρNX List.nil)) :=
  (HeadSem.trivial .nil (MR hm hi (ρNX List.nil))).snoc (sig := .inductive bSig)
    ((IndN hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi (ρNX List.nil))) bBlock)

/-- The head values of `EBN`. -/
noncomputable def HBN : HeadSem ζBN (MR hm hi (ρNX List.nil)) :=
  (HBN1 hm hi).snoc (sig := .inductive nSig) ((IndN hm hi).sem EB (HBN1 hm hi) nBlock)

theorem mBN1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} (ρNX List.nil)))
    (IndN hm hi) EB (HBN1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBN : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} (ρNX List.nil)))
    (IndN hm hi) EBN (HBN hm hi) :=
  (mBN1 hm hi).ind

theorem HSBN : HeadSound EBN (MR hm hi (ρNX List.nil)) (HBN hm hi) ν0 :=
  headSound_of_ok wfBN ((mBN hm hi).ok wfBN) ν0

theorem HSBN1 (us : Param 0 → ℕ) : HeadSound EB (MR hm hi (ρNX List.nil)) (HBN1 hm hi) us :=
  headSound_of_ok wfB ((mBN1 hm hi).ok wfB) us

theorem hsAN : ∀ us pv x, (SN hm hi).Small 0
    (Block.Tree EB (MR hm hi (ρNX List.nil)) (HBN1 hm hi) nBlock us pv x) :=
  fun us pv x => small_tree_of_wf (SN hm hi) wfB (nBlock_wf _)
    (headSound_of_ok wfB ((mBN1 hm hi).ok wfB) us) rfl pv x

/-- The erasure of the heads of `EBN`. -/
def EpBN : ErParams ζBN where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidN c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => mkApps recHN (ms ++ m :: List.nil)
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcBN : EpBN.Closed where
  cst _ := rfl
  ctor η _ _ _ args h := by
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
    | there _ =>
      simp only [EpBN, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursors of both blocks outside proofs. -/
def ABN : Allow ζBN := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- **`OpenCases` for `EBN`.** -/
theorem OCBN : OpenCases EBN (HBN hm hi) (SR hm hi (ρNX List.nil)) EpBN (canonPf EBN) ABN where
  const ht _ := oc_const_none wfBN (HSBN hm hi) (canonPf_ok wfBN) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBN (HSBN hm hi) (canonPf_ok wfBN) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBN (HSBN hm hi) (canonPf_ok wfBN) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBN (HSBN hm hi) (canonPf_ok wfBN) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ ihrec _ _ _
    cases η with
    | here =>
      intro hΓ
      obtain rfl : s = 0 := Subsingleton.elim _ _
      obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : ps₁ = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : ps₂ = Fin.elim0 := funext fun i => i.elim0
      have hI : ∀ (tgt : Fin 0 → Expr ζBN 0 n),
          (.ind ηNN 0 Fin.elim0 Fin.elim0 tgt : Expr ζBN 0 n) = mN ηNN := by
        intro tgt; unfold mN; congr 1; funext i; exact i.elim0
      obtain ⟨c, hc⟩ := c
      rcases c with _ | _ | c
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₂ = Fin.elim0 := funext fun i => i.elim0
        rw [hI]
        have R := real_zeroN hm hi (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hnBN
          (hWN hm hi EB (HBN1 hm hi)) (hsAN hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (Ep := EpBN) (fun _ _ _ => rfl) hΓ
        exact ⟨fun _ => R, fun _ => R⟩
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        have e : ∀ r : Fin 1 → Expr ζBN 0 n, (.ctor ηNN 0 ⟨1, hc⟩ Fin.elim0 Fin.elim0 Fin.elim0 r :
            Expr ζBN 0 n) = mS ηNN (r 0) := by
          intro r; unfold mS; congr 1; funext i; fin_cases i; rfl
        have hT : (((EBN.get ηNN).block.ctors 0 ⟨1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType ηNN
            Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζBN 0 n)) =
            mN ηNN := by
          rw [hnBN]
          simp! [RecField.instantiatedType, RecField.instantiatedIndices,
            RecField.instantiatedTelescope, Ctx.pi, mN]
        have hd' := hd
        rw [hI, e recFds₁, e recFds₂] at hd'
        rw [hI, e recFds₁, e recFds₂]
        have ih := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hT] at ih
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [mS, Uses] at hu <;>
          rcases hu with hp | ⟨-, -, hurec⟩
        · exact real_pf wfBN (HSBN hm hi) (canonPf_ok wfBN) hΓ hd'.left hp
        · exact real_succN hm hi (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hnBN
            (hWN hm hi EB (HBN1 hm hi)) (hsAN hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (Ep := EpBN) (fun _ _ _ => rfl) hΓ hd'.left (ih.1 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact real_pf wfBN (HSBN hm hi) (canonPf_ok wfBN) hΓ hd'.right hp
        · exact real_succN hm hi (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hnBN
            (hWN hm hi EB (HBN1 hm hi)) (hsAN hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (Ep := EpBN) (fun _ _ _ => rfl) hΓ hd'.right (ih.2 (hurec ⟨0, Nat.zero_lt_one⟩))
      · exact absurd hc (by simp)
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi (ρNX List.nil) (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hbBN
              (hWBN hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_X (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi (ρNX List.nil) (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hbBN
              (hWBN hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_X (fun _ _ => rfl)⟩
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
      · exact real_pf wfBN (HSBN hm hi) (canonPf_ok wfBN) hΓ hd.left hp
      · exact real_recrN hm hi hnBN (hsAN hm hi) wfB (HSBN1 hm hi) (hWN hm hi EB (HBN1 hm hi))
          wfBN (HSBN hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBN) (fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left
          (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBN (HSBN hm hi) (canonPf_ok wfBN) hΓ hd.right hp
      · exact real_recrN hm hi hnBN (hsAN hm hi) wfB (HSBN1 hm hi) (hWN hm hi EB (HBN1 hm hi))
          wfBN (HSBN hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBN) (fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm
          (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBN (HSBN hm hi) (canonPf_ok wfBN) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi (ρNX List.nil) (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hbBN (hWBN hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBX (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBN (HSBN hm hi) (canonPf_ok wfBN) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi (ρNX List.nil) (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hbBN (hWBN hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBX (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `Nat`** in the model of `SK/`. -/
theorem adequacy_BN {t : Expr ζBN 0 0} (hty : EBN[.nil] ⊢ t : mB ηBN)
    (hu : Uses (canonPf EBN) ABN Ctx.nil t) :
    (∃ w, Ev (ρNX List.nil) (erS EpBN (canonPf EBN) Ctx.nil t) w) ∧
      ∀ w, Ev (ρNX List.nil) (erS EpBN (canonPf EBN) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBN (MR hm hi (ρNX List.nil)) (HBN hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBN (MR hm hi (ρNX List.nil)) (HBN hm hi) ν0 Ctx.nil (.ctor ηBN 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBN (HSBN hm hi) (canonPf_ok wfBN) hcBN (OCBN hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBN[(Ctx.nil : Ctx ζBN 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi (ρNX List.nil) (W := WNK (X := List.nil) hm hi) wfBN (HSBN hm hi) hbBN
    (hWBN hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi (ρNX List.nil)).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.NS
