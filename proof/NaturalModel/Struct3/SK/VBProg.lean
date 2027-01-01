import NaturalModel.Struct3.SK.VRecK
import MetaleanExt.Compat.Typing.Inversion

/-!
# `B` and `V : B → Type` in one model

The environment `EBV`: `B`, then `V` over the head of `B`. The assembly tower over the λ□ environment
`lenvV` with the small types `asmSmallKK WVB`: `WVB` realises the trees of `V` by `RVt` and those of
`B` by the enumeration relation.

* `mBV`, `HSBV`: a model of `EBV`;
* `OCBV`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_baseV`,
  `real_stepV`, `real_recrV`, and `real_ctorBK`, `real_recrBK`);
* `adequacy_BV`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `V` has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.VB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB)

universe u

theorem final_ctorB_V (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρV (.construct iidB c List.nil) := by
  have ha : LBEval ρV.fl ρV.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_case_V {ind : InductiveId} {d : LBTerm} {c : Nat}
    (hlook : ∃ x, ctorIsPropParsDecl lenvV ind c = some (false, 0, x) ∧ x.nargs = 0)
    (hd : Ev ρV d (.construct ind c List.nil))
    (hdet : ∀ w, Ev ρV d w → w = .construct ind c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρV (.case (ind, 0) d (brs0 ms)) r ↔ Ev ρV b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρV = LBEval ρV.fl ρV.lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρV, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    obtain ⟨x, hx, hn⟩ := hlook
    exact LBEval.iota (args := List.nil) rfl hd hx hbr (by simp [hn]) rfl
      (by simpa [iotaRed, substl] using h)

theorem hcaseBV : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) →
    Ev ρV d (.construct iidB c List.nil) →
    (∀ w, Ev ρV d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
    ms[c]? = some b → ∀ r, (Ev ρV (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρV b r) := by
  intro d c hc hd hdet ms b hb r
  rcases hc with rfl | rfl
  · exact ev_case_V ⟨_, rfl, rfl⟩ hd hdet hb r
  · exact ev_case_V ⟨_, rfl, rfl⟩ hd hdet hb r

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The environment and its model -/

abbrev ζBV : Sigs := ζB.snoc (.inductive vSig)
def EBV : Env ζBV := EB.snoc (.inductive (vBlock IB.ηB1))
abbrev ηBV : Head ζBV (.inductive bSig) := .there .here
abbrev ηVV : Head ζBV (.inductive vSig) := .here

theorem hbBV : (EBV.get ηBV).block = bBlock := by simp! [EBV, EB, Env.get, Entry.block]
theorem hvBV : (EBV.get ηVV).block = vBlock ηBV := by simp! [EBV, Env.get, Entry.block]
theorem wfBV : EnvWF EBV := .snoc wfB (.inductive (vBlock_wf hbB))

noncomputable abbrev SV : SmallModelK (MR hm hi ρV) := SKV hm hi (WVB hm hi)

noncomputable abbrev IndV : IndInterp (MR hm hi ρV) := structInterpK (SV hm hi)

noncomputable def HBV1 : HeadSem ζB (MR hm hi ρV) :=
  (HeadSem.trivial .nil (MR hm hi ρV)).snoc (sig := .inductive bSig)
    ((IndV hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρV)) bBlock)

/-- The head values of `EBV`. -/
noncomputable def HBV : HeadSem ζBV (MR hm hi ρV) :=
  (HBV1 hm hi).snoc (sig := .inductive vSig) ((IndV hm hi).sem EB (HBV1 hm hi) (vBlock IB.ηB1))

theorem mBV1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρV))
    (IndV hm hi) EB (HBV1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBV : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρV))
    (IndV hm hi) EBV (HBV hm hi) :=
  (mBV1 hm hi).ind

theorem HSBV : HeadSound EBV (MR hm hi ρV) (HBV hm hi) ν0 :=
  headSound_of_ok wfBV ((mBV hm hi).ok wfBV) ν0

theorem HSBV1 (us : Param 0 → ℕ) : HeadSound EB (MR hm hi ρV) (HBV1 hm hi) us :=
  headSound_of_ok wfB ((mBV1 hm hi).ok wfB) us

theorem hsAV : ∀ us pv x, (SV hm hi).Small 0
    (Block.Tree EB (MR hm hi ρV) (HBV1 hm hi) (vBlock IB.ηB1) us pv x) :=
  fun us pv x => small_tree_of_wf (SV hm hi) wfB (vBlock_wf hbB)
    (headSound_of_ok wfB ((mBV1 hm hi).ok wfB) us) rfl pv x

/-- The target index of `V.base` in the prefix is the value of `B.f` in `EBV`. -/
theorem htgtV0 {n : Nat} {Γ : Ctx ζBV 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} (us : Fin 0 → ℕ)
    (pv : Fin 0 → (MR hm hi ρV).Obj) :
    Block.tgt EB (MR hm hi ρV) (HBV1 hm hi) (vBlock IB.ηB1) us pv 0 0 Fin.elim0 =
      fun _ => den EBV (MR hm hi ρV) (HBV hm hi) ν0 Γ (mF ηBV) γ := by
  funext i
  simp only [Block.tgt, mF, den_ctor]
  show (HBV1 hm hi).ctor Head.here 0 0 _ _ _ _ = (HBV1 hm hi).ctor Head.here 0 0 _ _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- The target index of `V.step` in the prefix is the value of `B.t` in `EBV`. -/
theorem htgtV1 {n : Nat} {Γ : Ctx ζBV 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} (us : Fin 0 → ℕ)
    (pv : Fin 0 → (MR hm hi ρV).Obj) :
    Block.tgt EB (MR hm hi ρV) (HBV1 hm hi) (vBlock IB.ηB1) us pv 0 1 Fin.elim0 =
      fun _ => den EBV (MR hm hi ρV) (HBV hm hi) ν0 Γ (mT ηBV) γ := by
  funext i
  simp only [Block.tgt, mT, den_ctor]
  show (HBV1 hm hi).ctor Head.here 0 1 _ _ _ _ = (HBV1 hm hi).ctor Head.here 0 1 _ _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- The erasure of the heads of `EBV`. -/
def EpBV : ErParams ζBV where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidV c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => mkApps recHV (ms ++ m :: List.nil)
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcBV : EpBV.Closed where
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
      simp only [EpBV, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursors of both blocks outside proofs. -/
def ABV : Allow ζBV := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- The type of the recursive field of `V.step` is `V B.f`. -/
theorem hR_V {n : Nat} (hc : 1 < 2) (ps : Fin 0 → Expr ζBV 0 n)
    (σ : Subst ζBV 0 (vSig.nparams + (vSig.ctors 0 ⟨1, hc⟩).nfields) n) :
    (((EBV.get ηVV).block.ctors 0 ⟨1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType
      ηVV Fin.elim0 ps σ = mV ηVV (mF ηBV) := by
  rw [hvBV]
  nvsimp [mV, mF, Ctx.pi, Tele.foldr, RecField.instantiatedType,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
    InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff]

/-- **`OpenCases` for `EBV`.** -/
theorem OCBV : OpenCases EBV (HBV hm hi) (SR hm hi ρV) EpBV (canonPf EBV) ABV where
  const ht _ := oc_const_none wfBV (HSBV hm hi) (canonPf_ok wfBV) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBV (HSBV hm hi) (canonPf_ok wfBV) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBV (HSBV hm hi) (canonPf_ok wfBV) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBV (HSBV hm hi) (canonPf_ok wfBV) (fun _ h => h)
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
        have e : ((EBV.get ηVV).block.ctors 0 ⟨0, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            Fin.elim0 Fin.elim0 = ![mF ηBV] := tgt_eqV0 hvBV
        rw [e]
        have R : Real EBV (HBV hm hi) (SR hm hi ρV) EpBV (canonPf EBV) Γ (mBase ηVV)
            (mV ηVV (mF ηBV)) :=
          real_baseV hm hi (W := WVB hm hi) (hE := wfBV) (HS := HSBV hm hi) (hv := hvBV)
            (hb := hbBV) (hWV' := hWV hm hi EB (HBV1 hm hi) IB.ηB1) (hsA := hsAV hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (htgt0 := fun us pv => htgtV0 hm hi us pv) (hEpc := fun _ _ _ => rfl) hΓ
        exact ⟨fun _ => R, fun _ => R⟩
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        have e : ((EBV.get ηVV).block.ctors 0 ⟨0 + 1, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            Fin.elim0 Fin.elim0 = ![mT ηBV] := tgt_eqV1 hvBV
        rw [e] at hd ⊢
        obtain ⟨e₁, rfl⟩ : ∃ e₁, recFds₁ = ![e₁] :=
          ⟨recFds₁ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        obtain ⟨e₂, rfl⟩ : ∃ e₂, recFds₂ = ![e₂] :=
          ⟨recFds₂ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        have ihr := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hR_V hc] at ihr
        have hty : ∀ {e : Expr ζBV 0 n},
            EBV[Γ] ⊢ (.ctor ηVV 0 ⟨0 + 1, hc⟩ Fin.elim0 Fin.elim0 Fin.elim0 ![e] : Expr ζBV 0 n) :
              .ind ηVV 0 Fin.elim0 Fin.elim0 ![mT ηBV] → EBV[Γ] ⊢ e : mV ηVV (mF ηBV) := by
          intro e h
          obtain ⟨ps', fds', recFds', -, -, hr, -, -⟩ := Defeq.ctor_inv h
          have := (hr ⟨0, Nat.zero_lt_one⟩).right
          rw [hR_V hc] at this
          exact this
        have h1 : EBV[Γ] ⊢ e₁ : mV ηVV (mF ηBV) := hty hd.left
        have h2 : EBV[Γ] ⊢ e₂ : mV ηVV (mF ηBV) := hty hd.right
        have RS : ∀ {e : Expr ζBV 0 n}, EBV[Γ] ⊢ e : mV ηVV (mF ηBV) →
            Real EBV (HBV hm hi) (SR hm hi ρV) EpBV (canonPf EBV) Γ e (mV ηVV (mF ηBV)) →
            Real EBV (HBV hm hi) (SR hm hi ρV) EpBV (canonPf EBV) Γ (mStep ηVV e)
              (mV ηVV (mT ηBV)) := fun he ihe =>
          real_stepV hm hi (W := WVB hm hi) (hE := wfBV) (HS := HSBV hm hi) (hv := hvBV)
            (hb := hbBV) (hWV' := hWV hm hi EB (HBV1 hm hi) IB.ηB1) (hsA := hsAV hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (htgt0 := fun us pv => htgtV0 hm hi us pv) (htgt1 := fun us pv => htgtV1 hm hi us pv)
            (hEpc := fun _ _ _ => rfl) hΓ he ihe
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> unfold Uses at hu <;>
          rcases hu with hp | ⟨-, -, hurec⟩
        · exact real_pf wfBV (HSBV hm hi) (canonPf_ok wfBV) hΓ hd.left hp
        · exact RS h1 (ihr.1 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact real_pf wfBV (HSBV hm hi) (canonPf_ok wfBV) hΓ hd.right hp
        · exact RS h2 (ihr.2 (hurec ⟨0, Nat.zero_lt_one⟩))
      · exact absurd hc (by simp)
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρV (W := WVB hm hi) wfBV (HSBV hm hi) hbBV
              (hWBV hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_V (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρV (W := WVB hm hi) wfBV (HSBV hm hi) hbBV
              (hWBV hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_V (fun _ _ => rfl)⟩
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
      · exact real_pf wfBV (HSBV hm hi) (canonPf_ok wfBV) hΓ hd.left hp
      · exact real_recrV hm hi (W := WVB hm hi) (E₀ := EB) (H₀ := HBV1 hm hi) (ηB₀ := IB.ηB1)
          (hsA := hsAV hm hi) (hE₀ := wfB) (hb₀ := hbB) (HS₀ := HSBV1 hm hi)
          (hWV' := hWV hm hi EB (HBV1 hm hi) IB.ηB1) (hE := wfBV) (HS := HSBV hm hi)
          (hv := hvBV) (hb := hbBV) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtV0 hm hi us pv) (htgt1 := fun us pv => htgtV1 hm hi us pv)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBV) (hEpr := fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hres.left hd.left (fun s c => (hmins s c).left)
          hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBV (HSBV hm hi) (canonPf_ok wfBV) hΓ hd.right hp
      · exact real_recrV hm hi (W := WVB hm hi) (E₀ := EB) (H₀ := HBV1 hm hi) (ηB₀ := IB.ηB1)
          (hsA := hsAV hm hi) (hE₀ := wfB) (hb₀ := hbB) (HS₀ := HSBV1 hm hi)
          (hWV' := hWV hm hi EB (HBV1 hm hi) IB.ηB1) (hE := wfBV) (HS := HSBV hm hi)
          (hv := hvBV) (hb := hbBV) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtV0 hm hi us pv) (htgt1 := fun us pv => htgtV1 hm hi us pv)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBV) (hEpr := fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hres.left hd.symm (fun s c => (hmins s c).symm)
          hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBV (HSBV hm hi) (canonPf_ok wfBV) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρV (W := WVB hm hi) wfBV (HSBV hm hi) hbBV (hWBV hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBV (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBV (HSBV hm hi) (canonPf_ok wfBV) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρV (W := WVB hm hi) wfBV (HSBV hm hi) hbBV (hWBV hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBV (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `V`.** -/
theorem adequacy_BV {t : Expr ζBV 0 0} (hty : EBV[.nil] ⊢ t : mB ηBV)
    (hu : Uses (canonPf EBV) ABV Ctx.nil t) :
    (∃ w, Ev ρV (erS EpBV (canonPf EBV) Ctx.nil t) w) ∧
      ∀ w, Ev ρV (erS EpBV (canonPf EBV) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBV (MR hm hi ρV) (HBV hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBV (MR hm hi ρV) (HBV hm hi) ν0 Ctx.nil (.ctor ηBV 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBV (HSBV hm hi) (canonPf_ok wfBV) hcBV (OCBV hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBV[(Ctx.nil : Ctx ζBV 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρV (W := WVB hm hi) wfBV (HSBV hm hi) hbBV
    (hWBV hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρV).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.VB
