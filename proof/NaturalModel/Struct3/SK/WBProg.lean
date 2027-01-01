import NaturalModel.Struct3.SK.WRecK
import NaturalModel.Struct3.SK.IdxBProg

/-!
# `B` and `W | leaf | node (f : B → W)` in one model

The environment `EBW`: `B`, then `W` (`wBlock`, a recursive field of arity one). The assembly tower
over the λ□ environment `lenvW` with the small types `asmSmallKK WWB`: `WWB` realises the trees of
`W` by `RWt` (functions on realizers of `B` at `node`) and those of `B` by the enumeration relation.

* `mBW`, `HSBW`: a model of `EBW`;
* `OCBW`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_leafW`,
  `real_nodeW`, `real_recrW`, and `real_ctorBK`, `real_recrBK`);
* `adequacy_BW`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `W` has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.WB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB ηB1)

universe u

/-! ## λ□ -/

theorem final_ctorB_W (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρW (.construct iidB c List.nil) := by
  have ha : LBEval ρW.fl ρW.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_case_W {ind : InductiveId} {d : LBTerm} {c : Nat}
    (hlook : ∃ x, ctorIsPropParsDecl lenvW ind c = some (false, 0, x) ∧ x.nargs = 0)
    (hd : Ev ρW d (.construct ind c List.nil))
    (hdet : ∀ w, Ev ρW d w → w = .construct ind c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρW (.case (ind, 0) d (brs0 ms)) r ↔ Ev ρW b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρW = LBEval ρW.fl ρW.lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρW, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    obtain ⟨x, hx, hn⟩ := hlook
    exact LBEval.iota (args := List.nil) rfl hd hx hbr (by simp [hn]) rfl
      (by simpa [iotaRed, substl] using h)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The environment and its model -/

abbrev ζBW : Sigs := ζB.snoc (.inductive wSig)
def EBW : Env ζBW := EB.snoc (.inductive (wBlock Head.here))
abbrev ηBB : Head ζBW (.inductive bSig) := .there .here
abbrev ηWW : Head ζBW (.inductive wSig) := .here

theorem hbBW : (EBW.get ηBB).block = bBlock := by simp! [EBW, EB, Env.get, Entry.block]
theorem hwBW : (EBW.get ηWW).block = wBlock ηBB := by simp! [EBW, Env.get, Entry.block]
theorem wfBW : EnvWF EBW := .snoc wfB (.inductive (wBlock_wf hbB))

noncomputable abbrev SW : SmallModelK (MR hm hi ρW) := SKW hm hi (WWB hm hi)

noncomputable abbrev IndW : IndInterp (MR hm hi ρW) := structInterpK (SW hm hi)

noncomputable def HBW1 : HeadSem ζB (MR hm hi ρW) :=
  (HeadSem.trivial .nil (MR hm hi ρW)).snoc (sig := .inductive bSig)
    ((IndW hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρW)) bBlock)

/-- The head values of `EBW`. -/
noncomputable def HBW : HeadSem ζBW (MR hm hi ρW) :=
  (HBW1 hm hi).snoc (sig := .inductive wSig) ((IndW hm hi).sem EB (HBW1 hm hi) (wBlock Head.here))

theorem mBW1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρW))
    (IndW hm hi) EB (HBW1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBW : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρW))
    (IndW hm hi) EBW (HBW hm hi) :=
  (mBW1 hm hi).ind

theorem HSBW : HeadSound EBW (MR hm hi ρW) (HBW hm hi) ν0 :=
  headSound_of_ok wfBW ((mBW hm hi).ok wfBW) ν0

theorem HSBW1 (us : Param 0 → ℕ) : HeadSound EB (MR hm hi ρW) (HBW1 hm hi) us :=
  headSound_of_ok wfB ((mBW1 hm hi).ok wfB) us

theorem hsAW : ∀ us pv x, (SW hm hi).Small 0
    (Block.Tree EB (MR hm hi ρW) (HBW1 hm hi) (wBlock Head.here) us pv x) :=
  fun us pv x => small_tree_of_wf (SW hm hi) wfB (wBlock_wf hbB)
    (headSound_of_ok wfB ((mBW1 hm hi).ok wfB) us) rfl pv x

/-- The erasure of the heads of `EBW`. -/
def EpBW : ErParams ζBW where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidW c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => mkApps recHW (ms ++ m :: List.nil)
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcBW : EpBW.Closed where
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
      simp only [EpBW, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursors of both blocks outside proofs. -/
def ABW : Allow ζBW := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

theorem recType_W {n : Nat} (hc : 0 + 1 < 2) :
    (((EBW.get ηWW).block.ctors 0 ⟨0 + 1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType ηWW
      Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζBW 0 n) (Fin.append Fin.elim0 Fin.elim0) =
      .forallE (mB ηBB) (mW ηWW) := by
  rw [hwBW]
  nvsimp [mB, mW, Ctx.pi, Tele.foldr, RecField.instantiatedType, RecField.instantiatedTelescope,
    RecField.instantiatedIndices, Ctx.substN, Ctx.instL, InstLevel.inst, Expr.instL, Expr.subst,
    Expr.rename, Expr.wkN, funext_iff]

theorem levelW_ne {n : Nat} {Γ : Ctx ζBW 0 0 n} {l : Level 0} {ls : Fin 0 → Level 0}
    (hΓ : EBW[Γ] ⊢ ok) (hTs : EBW[Γ] ⊢ .sort l ≡ .sort (EBW.get ηWW).block.level{ls} typ) :
    l.eval ν0 ≠ 0 := by
  rw [TypeEq.sort_inj wfBW hΓ hTs, hwBW]
  simp

theorem hcaseBW : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) →
    Ev ρW d (.construct iidB c List.nil) →
    (∀ w, Ev ρW d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
    ms[c]? = some b → ∀ r, (Ev ρW (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρW b r) := by
  intro d c hc hd hdet ms b hb r
  rcases hc with rfl | rfl
  · exact ev_case_W ⟨_, rfl, rfl⟩ hd hdet hb r
  · exact ev_case_W ⟨_, rfl, rfl⟩ hd hdet hb r

/-- **`OpenCases` for `EBW`.** -/
theorem OCBW : OpenCases EBW (HBW hm hi) (SR hm hi ρW) EpBW (canonPf EBW) ABW where
  const ht _ := oc_const_none wfBW (HSBW hm hi) (canonPf_ok wfBW) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBW (HSBW hm hi) (canonPf_ok wfBW) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBW (HSBW hm hi) (canonPf_ok wfBW) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBW (HSBW hm hi) (canonPf_ok wfBW) (fun _ h => h)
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
      obtain ⟨c, hc⟩ := c
      rcases c with _ | _ | c
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₂ = Fin.elim0 := funext fun i => i.elim0
        have hT : (.ind ηWW 0 Fin.elim0 Fin.elim0
            (((EBW.get ηWW).block.ctors 0 ⟨0, hc⟩).targetIndex Fin.elim0 Fin.elim0 Fin.elim0) :
            Expr ζBW 0 n) = mW ηWW := by
          simp only [mW]; congr 1; funext i; exact i.elim0
        rw [hT]
        have R := real_leafW hm hi (W := WWB hm hi) wfBW (HSBW hm hi) hwBW hbBW
          (hWW hm hi EB (HBW1 hm hi) Head.here) (hsAW hm hi) (fun _ _ _ _ _ _ => rfl)
          (fun _ _ _ => rfl) (Ep := EpBW) (fun _ _ _ => rfl) hΓ
        exact ⟨fun _ => R, fun _ => R⟩
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        have e : ∀ r : Fin 1 → Expr ζBW 0 n, (.ctor ηWW 0 ⟨1, hc⟩ Fin.elim0 Fin.elim0 Fin.elim0 r :
            Expr ζBW 0 n) = mNd ηWW (r ⟨0, Nat.zero_lt_one⟩) := by
          intro r
          unfold mNd
          congr 1
          funext i
          fin_cases i
          rfl
        have hT : (.ind ηWW 0 Fin.elim0 Fin.elim0
            (((EBW.get ηWW).block.ctors 0 ⟨1, hc⟩).targetIndex Fin.elim0 Fin.elim0 Fin.elim0) :
            Expr ζBW 0 n) = mW ηWW := by
          simp only [mW]; congr 1; funext i; exact i.elim0
        have hd' := hd
        rw [hT, e recFds₁, e recFds₂] at hd'
        rw [hT, e recFds₁, e recFds₂]
        have ih := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [recType_W hc] at ih
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [mNd, Uses] at hu <;>
          rcases hu with hp | ⟨-, -, hurec⟩
        · exact real_pf wfBW (HSBW hm hi) (canonPf_ok wfBW) hΓ hd'.left hp
        · exact real_nodeW hm hi (W := WWB hm hi) wfBW (HSBW hm hi) hwBW hbBW
            (hWW hm hi EB (HBW1 hm hi) Head.here) (hsAW hm hi) (fun _ _ _ _ _ _ => rfl)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (Ep := EpBW) (fun _ _ _ => rfl) hΓ hd'.left
            (ih.1 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact real_pf wfBW (HSBW hm hi) (canonPf_ok wfBW) hΓ hd'.right hp
        · exact real_nodeW hm hi (W := WWB hm hi) wfBW (HSBW hm hi) hwBW hbBW
            (hWW hm hi EB (HBW1 hm hi) Head.here) (hsAW hm hi) (fun _ _ _ _ _ _ => rfl)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (Ep := EpBW) (fun _ _ _ => rfl) hΓ hd'.right
            (ih.2 (hurec ⟨0, Nat.zero_lt_one⟩))
      · exact absurd hc (by simp)
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρW (W := WWB hm hi) wfBW (HSBW hm hi) hbBW
              (hWBW hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_W (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρW (W := WWB hm hi) wfBW (HSBW hm hi) hbBW
              (hWBW hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_W (fun _ _ => rfl)⟩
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
      · exact real_pf wfBW (HSBW hm hi) (canonPf_ok wfBW) hΓ hd.left hp
      · exact real_recrW hwBW hm hi (hsAW hm hi) wfB (wBlock_wf hbB) (HSBW1 hm hi)
          (hWW hm hi EB (HBW1 hm hi) Head.here) wfBW (HSBW hm hi) hbBW
          (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBW) (fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left
          (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBW (HSBW hm hi) (canonPf_ok wfBW) hΓ hd.right hp
      · exact real_recrW hwBW hm hi (hsAW hm hi) wfB (wBlock_wf hbB) (HSBW1 hm hi)
          (hWW hm hi EB (HBW1 hm hi) Head.here) wfBW (HSBW hm hi) hbBW
          (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) (Ep := EpBW) (fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm
          (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBW (HSBW hm hi) (canonPf_ok wfBW) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρW (W := WWB hm hi) wfBW (HSBW hm hi) hbBW (hWBW hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBW (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBW (HSBW hm hi) (canonPf_ok wfBW) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρW (W := WWB hm hi) wfBW (HSBW hm hi) hbBW (hWBW hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBW (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `W`.** -/
theorem adequacy_BW {t : Expr ζBW 0 0} (hty : EBW[.nil] ⊢ t : mB ηBB)
    (hu : Uses (canonPf EBW) ABW Ctx.nil t) :
    (∃ w, Ev ρW (erS EpBW (canonPf EBW) Ctx.nil t) w) ∧
      ∀ w, Ev ρW (erS EpBW (canonPf EBW) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBW (MR hm hi ρW) (HBW hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBW (MR hm hi ρW) (HBW hm hi) ν0 Ctx.nil (.ctor ηBB 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBW (HSBW hm hi) (canonPf_ok wfBW) hcBW (OCBW hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBW[(Ctx.nil : Ctx ζBW 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρW (W := WWB hm hi) wfBW (HSBW hm hi) hbBW
    (hWBW hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρW).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.WB
