import NaturalModel.Struct3.SK.ListRecK

/-!
# `B` and `List (α : Type)` in one model

The environment `EBL`: `B`, then `List`. The assembly tower over the λ□ environment `lenvL` with the
small types `asmSmallKK WLB`: `WLB` realises the trees of `List` by `RLt` (at the parameter value)
and those of `B` by the enumeration relation.

* `mBL`, `HSBL`: a model of `EBL`;
* `OCBL`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_nilL`,
  `real_consL`, `real_recrL`, and `real_ctorBK`, `real_recrBK`);
* `adequacy_BL`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `List` has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.LB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB ηB1)
open CaseTrees.Rec (listSig listBlock listT nilT consT listParamType recField_listT listT_fold)

universe u

theorem final_ctorB_L (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρL (.construct iidB c List.nil) := by
  have ha : LBEval ρL.fl ρL.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_case_L {ind : InductiveId} {d : LBTerm} {c : Nat}
    (hlook : ∃ x, ctorIsPropParsDecl lenvL ind c = some (false, 0, x) ∧ x.nargs = 0)
    (hd : Ev ρL d (.construct ind c List.nil))
    (hdet : ∀ w, Ev ρL d w → w = .construct ind c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρL (.case (ind, 0) d (brs0 ms)) r ↔ Ev ρL b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρL = LBEval ρL.fl ρL.lenv from rfl] at hd hdet ⊢
  constructor
  · intro h
    cases h with
    | iota _ hdisc hcp hbr' _ _ hres =>
      have e := hdet _ hdisc
      obtain ⟨hargs, hhead⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
        (t := .construct ind c List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ e
      subst hargs
      cases hhead
      rw [hbr] at hbr'
      cases hbr'
      simpa [iotaRed, substl] using hres
    | iotaBlock hfl => exact absurd hfl (by simp [ρL, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    obtain ⟨x, hx, hn⟩ := hlook
    exact LBEval.iota (args := List.nil) rfl hd hx hbr (by simp [hn]) rfl
      (by simpa [iotaRed, substl] using h)

theorem hcaseBL : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) →
    Ev ρL d (.construct iidB c List.nil) →
    (∀ w, Ev ρL d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
    ms[c]? = some b → ∀ r, (Ev ρL (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρL b r) := by
  intro d c hc hd hdet ms b hb r
  rcases hc with rfl | rfl
  · exact ev_case_L ⟨_, rfl, rfl⟩ hd hdet hb r
  · exact ev_case_L ⟨_, rfl, rfl⟩ hd hdet hb r

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The environment and its model -/

abbrev ζBL : Sigs := ζB.snoc (.inductive listSig)
def EBL : Env ζBL := EB.snoc (.inductive listBlock)
abbrev ηBL : Head ζBL (.inductive bSig) := .there .here
abbrev ηLL : Head ζBL (.inductive listSig) := .here

@[simp] theorem listBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (@listBlock ζ₁).map pre = @listBlock ζ₂ := by
  dsimp [Inductive.map]
  congr
  funext s c
  fin_cases s; fin_cases c
  · dsimp [Ctor.map]
    congr <;> funext i <;> exact Fin.elim0 i
  · dsimp [Ctor.map]
    congr
    all_goals first
      | rfl
      | (funext i; exact Fin.elim0 i)
      | (funext f; fin_cases f; first | rfl | (dsimp [RecField.map]; congr; funext i; exact Fin.elim0 i))

theorem hbBL : (EBL.get ηBL).block = bBlock := by simp! [EBL, EB, Env.get, Entry.block]
theorem hlBL : (EBL.get ηLL).block = listBlock := by simp! [EBL, Env.get, Entry.block]
theorem wfBL : EnvWF EBL := .snoc wfB (.inductive (listBlock_wf _))

noncomputable abbrev SL : SmallModelK (MR hm hi ρL) := SKL hm hi (WLB hm hi)

noncomputable abbrev IndL : IndInterp (MR hm hi ρL) := structInterpK (SL hm hi)

noncomputable def HBL1 : HeadSem ζB (MR hm hi ρL) :=
  (HeadSem.trivial .nil (MR hm hi ρL)).snoc (sig := .inductive bSig)
    ((IndL hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρL)) bBlock)

/-- The head values of `EBL`. -/
noncomputable def HBL : HeadSem ζBL (MR hm hi ρL) :=
  (HBL1 hm hi).snoc (sig := .inductive listSig) ((IndL hm hi).sem EB (HBL1 hm hi) listBlock)

theorem mBL1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρL))
    (IndL hm hi) EB (HBL1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBL : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρL))
    (IndL hm hi) EBL (HBL hm hi) :=
  (mBL1 hm hi).ind

theorem HSBL : HeadSound EBL (MR hm hi ρL) (HBL hm hi) ν0 :=
  headSound_of_ok wfBL ((mBL hm hi).ok wfBL) ν0

theorem HSBL1 (us : Param 0 → ℕ) : HeadSound EB (MR hm hi ρL) (HBL1 hm hi) us :=
  headSound_of_ok wfB ((mBL1 hm hi).ok wfB) us

theorem hsAL : ∀ us pv x, (SL hm hi).Small 0
    (Block.Tree EB (MR hm hi ρL) (HBL1 hm hi) listBlock us pv x) :=
  fun us pv x => small_tree_of_wf (SL hm hi) wfB (listBlock_wf _)
    (headSound_of_ok wfB ((mBL1 hm hi).ok wfB) us) rfl pv x

/-- The erasure of the heads of `EBL`. -/
def EpBL : ErParams ζBL where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidL c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => mkApps recHL (ms ++ m :: List.nil)
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcBL : EpBL.Closed where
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
      simp only [EpBL, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursors of both blocks outside proofs. -/
def ABL : Allow ζBL := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

theorem hF_L {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBL 0 n)
    (fds : Fin (listSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBL 0 n)
    (f : Fin (listSig.ctors 0 ⟨0 + 1, hc⟩).nfields) :
    (((EBL.get ηLL).block.ctors 0 ⟨0 + 1, hc⟩).ordinary f).type{(Fin.elim0 : Fin 0 → Level 0)}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)) = ps 0 := by
  rw [hlBL]
  obtain ⟨f, hf⟩ := f
  obtain rfl : f = 0 := by simp at hf; omega
  simp [Expr.subst]

theorem hR_L {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBL 0 n)
    (σ : Subst ζBL 0 (listSig.nparams + (listSig.ctors 0 1).nfields) n) :
    (((EBL.get ηLL).block.ctors 0 ⟨0 + 1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType
      ηLL Fin.elim0 ps σ = listT ηLL (ps 0) := by
  rw [hlBL]
  exact recField_listT (ηL := ηLL) Fin.elim0 ps σ 0

/-- **`OpenCases` for `EBL`.** -/
theorem OCBL : OpenCases EBL (HBL hm hi) (SR hm hi ρL) EpBL (canonPf EBL) ABL where
  const ht _ := oc_const_none wfBL (HSBL hm hi) (canonPf_ok wfBL) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBL (HSBL hm hi) (canonPf_ok wfBL) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBL (HSBL hm hi) (canonPf_ok wfBL) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBL (HSBL hm hi) (canonPf_ok wfBL) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd
    cases η with
    | here =>
      intro hΓ
      obtain rfl : s = 0 := Subsingleton.elim _ _
      obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
      have hA : EBL[Γ] ⊢ ps₁ 0 : .sort (.succ .zero) := by
        have h := (hpsd 0).left; rw [hlBL, listParamType] at h; exact h
      have hAA : ∀ γ, CtxVal EBL (MR hm hi ρL) (HBL hm hi) ν0 Γ γ →
          den EBL (MR hm hi ρL) (HBL hm hi) ν0 Γ (ps₂ 0) γ =
            den EBL (MR hm hi ρL) (HBL hm hi) ν0 Γ (ps₁ 0) γ :=
        fun γ hγ => (snd wfBL (HSBL hm hi) hΓ (hpsd 0) hγ).1.symm
      obtain ⟨c, hc⟩ := c
      have hT : ∀ (tgt : Fin 0 → Expr ζBL 0 n), (.ind ηLL 0 Fin.elim0 ps₁ tgt : Expr ζBL 0 n) =
          listT ηLL (ps₁ 0) := fun tgt => listT_fold Fin.elim0 ps₁ tgt
      rcases c with _ | _ | c
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₂ = Fin.elim0 := funext fun i => i.elim0
        have e : ∀ ps : Fin 1 → Expr ζBL 0 n, (.ctor ηLL 0 ⟨0, hc⟩ Fin.elim0 ps Fin.elim0 Fin.elim0 :
            Expr ζBL 0 n) = nilT ηLL (ps 0) := by
          intro ps; unfold nilT; congr 1; funext i; fin_cases i; rfl
        have hd' := hd
        rw [hT, e ps₁, e ps₂] at hd'
        rw [hT, e ps₁, e ps₂]
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · exact real_nilL hm hi (W := WLB hm hi) wfBL (HSBL hm hi) hlBL
            (hWL hm hi EB (HBL1 hm hi)) (hsAL hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (Ep := EpBL) (fun _ _ _ => rfl) hΓ hA hd'.left (fun _ _ => rfl)
        · exact real_nilL hm hi (W := WLB hm hi) wfBL (HSBL hm hi) hlBL
            (hWL hm hi EB (HBL1 hm hi)) (hsAL hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (Ep := EpBL) (fun _ _ _ => rfl) hΓ hA hd'.right hAA
      · have e : ∀ (ps : Fin 1 → Expr ζBL 0 n) (fds recFds : Fin 1 → Expr ζBL 0 n),
            (.ctor ηLL 0 ⟨0 + 1, hc⟩ Fin.elim0 ps fds recFds : Expr ζBL 0 n) =
            consT ηLL (ps 0) (fds 0) (recFds 0) := by
          intro ps fds recFds
          unfold consT; congr 1 <;> funext i <;> fin_cases i <;> rfl
        have hd' := hd
        rw [hT, e ps₁ fds₁ recFds₁, e ps₂ fds₂ recFds₂] at hd'
        rw [hT, e ps₁ fds₁ recFds₁, e ps₂ fds₂ recFds₂]
        have ihf := ihfds ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hF_L hc ps₁ fds₁ ⟨0, Nat.zero_lt_one⟩] at ihf
        have ihr := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hR_L hc ps₁] at ihr
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [consT, Uses] at hu <;>
          rcases hu with hp | ⟨-, hufds, hurec⟩
        · exact real_pf wfBL (HSBL hm hi) (canonPf_ok wfBL) hΓ hd'.left hp
        · exact real_consL hm hi (W := WLB hm hi) wfBL (HSBL hm hi) hlBL
            (hWL hm hi EB (HBL1 hm hi)) (hsAL hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (Ep := EpBL) (fun _ _ _ => rfl) hΓ hA hd'.left (fun _ _ => rfl)
            (ihf.1 (hufds ⟨0, Nat.zero_lt_one⟩)) (ihr.1 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact real_pf wfBL (HSBL hm hi) (canonPf_ok wfBL) hΓ hd'.right hp
        · exact real_consL hm hi (W := WLB hm hi) wfBL (HSBL hm hi) hlBL
            (hWL hm hi EB (HBL1 hm hi)) (hsAL hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (Ep := EpBL) (fun _ _ _ => rfl) hΓ hA hd'.right hAA
            (ihf.2 (hufds ⟨0, Nat.zero_lt_one⟩)) (ihr.2 (hurec ⟨0, Nat.zero_lt_one⟩))
      · exact absurd hc (by simp)
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρL (W := WLB hm hi) wfBL (HSBL hm hi) hbBL
              (hWBL hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_L (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρL (W := WLB hm hi) wfBL (HSBL hm hi) hbBL
              (hWBL hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_L (fun _ _ => rfl)⟩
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
      · exact real_pf wfBL (HSBL hm hi) (canonPf_ok wfBL) hΓ hd.left hp
      · exact real_recrL hlBL hm hi (hsAL hm hi) wfB (HSBL1 hm hi) (hWL hm hi EB (HBL1 hm hi))
          wfBL (HSBL hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBL) (fun _ _ _ => rfl) hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left
          (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBL (HSBL hm hi) (canonPf_ok wfBL) hΓ hd.right hp
      · exact real_recrL hlBL hm hi (hsAL hm hi) wfB (HSBL1 hm hi) (hWL hm hi EB (HBL1 hm hi))
          wfBL (HSBL hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBL) (fun _ _ _ => rfl) hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm
          (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBL (HSBL hm hi) (canonPf_ok wfBL) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρL (W := WLB hm hi) wfBL (HSBL hm hi) hbBL (hWBL hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBL (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBL (HSBL hm hi) (canonPf_ok wfBL) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρL (W := WLB hm hi) wfBL (HSBL hm hi) hbBL (hWBL hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBL (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `List`.** -/
theorem adequacy_BL {t : Expr ζBL 0 0} (hty : EBL[.nil] ⊢ t : mB ηBL)
    (hu : Uses (canonPf EBL) ABL Ctx.nil t) :
    (∃ w, Ev ρL (erS EpBL (canonPf EBL) Ctx.nil t) w) ∧
      ∀ w, Ev ρL (erS EpBL (canonPf EBL) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBL (MR hm hi ρL) (HBL hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBL (MR hm hi ρL) (HBL hm hi) ν0 Ctx.nil (.ctor ηBL 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBL (HSBL hm hi) (canonPf_ok wfBL) hcBL (OCBL hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBL[(Ctx.nil : Ctx ζBL 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρL (W := WLB hm hi) wfBL (HSBL hm hi) hbBL
    (hWBL hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρL).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.LB
