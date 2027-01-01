import NaturalModel.Struct3.SK.DRecK
import MetaleanExt.Compat.Typing.Inversion

/-!
# `B` and `D : B → Type` in one model

The environment `EBD`: `B`, then `D` over the head of `B`. The assembly tower over the λ□ environment
`lenvD` with the small types `asmSmallKK WDB`: `WDB` realises the trees of `D` by `RDt` and those of
`B` by the enumeration relation.

* `mBD`, `HSBD`: a model of `EBD`;
* `OCBD`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_baseD`,
  `real_stepD`, `real_recrD`, and `real_ctorBK`, `real_recrBK`);
* `adequacy_BD`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `D` has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.DB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB)

universe u

theorem final_ctorB_D (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρD (.construct iidB c List.nil) := by
  have ha : LBEval ρD.fl ρD.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_case_D {ind : InductiveId} {d : LBTerm} {c : Nat}
    (hlook : ∃ x, ctorIsPropParsDecl lenvD ind c = some (false, 0, x) ∧ x.nargs = 0)
    (hd : Ev ρD d (.construct ind c List.nil))
    (hdet : ∀ w, Ev ρD d w → w = .construct ind c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρD (.case (ind, 0) d (brs0 ms)) r ↔ Ev ρD b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρD = LBEval ρD.fl ρD.lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρD, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    obtain ⟨x, hx, hn⟩ := hlook
    exact LBEval.iota (args := List.nil) rfl hd hx hbr (by simp [hn]) rfl
      (by simpa [iotaRed, substl] using h)

theorem hcaseBD : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) →
    Ev ρD d (.construct iidB c List.nil) →
    (∀ w, Ev ρD d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
    ms[c]? = some b → ∀ r, (Ev ρD (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρD b r) := by
  intro d c hc hd hdet ms b hb r
  rcases hc with rfl | rfl
  · exact ev_case_D ⟨_, rfl, rfl⟩ hd hdet hb r
  · exact ev_case_D ⟨_, rfl, rfl⟩ hd hdet hb r

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The environment and its model -/

abbrev ζBD : Sigs := ζB.snoc (.inductive dSig)
def EBD : Env ζBD := EB.snoc (.inductive (dBlock IB.ηB1))
abbrev ηBD : Head ζBD (.inductive bSig) := .there .here
abbrev ηDD : Head ζBD (.inductive dSig) := .here

theorem hbBD : (EBD.get ηBD).block = bBlock := by simp! [EBD, EB, Env.get, Entry.block]
theorem hdBD : (EBD.get ηDD).block = dBlock ηBD := by simp! [EBD, Env.get, Entry.block]
theorem wfBD : EnvWF EBD := .snoc wfB (.inductive (dBlock_wf hbB))

noncomputable abbrev SD : SmallModelK (MR hm hi ρD) := SKD hm hi (WDB hm hi)

noncomputable abbrev IndD : IndInterp (MR hm hi ρD) := structInterpK (SD hm hi)

noncomputable def HBD1 : HeadSem ζB (MR hm hi ρD) :=
  (HeadSem.trivial .nil (MR hm hi ρD)).snoc (sig := .inductive bSig)
    ((IndD hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρD)) bBlock)

/-- The head values of `EBD`. -/
noncomputable def HBD : HeadSem ζBD (MR hm hi ρD) :=
  (HBD1 hm hi).snoc (sig := .inductive dSig) ((IndD hm hi).sem EB (HBD1 hm hi) (dBlock IB.ηB1))

theorem mBD1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρD))
    (IndD hm hi) EB (HBD1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBD : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρD))
    (IndD hm hi) EBD (HBD hm hi) :=
  (mBD1 hm hi).ind

theorem HSBD : HeadSound EBD (MR hm hi ρD) (HBD hm hi) ν0 :=
  headSound_of_ok wfBD ((mBD hm hi).ok wfBD) ν0

theorem HSBD1 (us : Param 0 → ℕ) : HeadSound EB (MR hm hi ρD) (HBD1 hm hi) us :=
  headSound_of_ok wfB ((mBD1 hm hi).ok wfB) us

theorem hsAD : ∀ us pv x, (SD hm hi).Small 0
    (Block.Tree EB (MR hm hi ρD) (HBD1 hm hi) (dBlock IB.ηB1) us pv x) :=
  fun us pv x => small_tree_of_wf (SD hm hi) wfB (dBlock_wf hbB)
    (headSound_of_ok wfB ((mBD1 hm hi).ok wfB) us) rfl pv x

/-- The target index of `D.base` in the prefix is the value of `B.f` in `EBD`. -/
theorem htgtD0 {n : Nat} {Γ : Ctx ζBD 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj} (us : Fin 0 → ℕ)
    (pv : Fin 0 → (MR hm hi ρD).Obj) :
    Block.tgt EB (MR hm hi ρD) (HBD1 hm hi) (dBlock IB.ηB1) us pv 0 0 Fin.elim0 =
      fun _ => den EBD (MR hm hi ρD) (HBD hm hi) ν0 Γ (mF ηBD) γ := by
  funext i
  simp only [Block.tgt, mF, den_ctor]
  show (HBD1 hm hi).ctor Head.here 0 0 _ _ _ _ = (HBD1 hm hi).ctor Head.here 0 0 _ _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- The value of `B` in the prefix is its value in `EBD`. -/
theorem hBden {n : Nat} {Γ : Ctx ζBD 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj} :
    den EBD (MR hm hi ρD) (HBD hm hi) ν0 Γ (mB ηBD) γ =
      den EB (MR hm hi ρD) (HBD1 hm hi) Fin.elim0 (Ctx.nil : Ctx ζB 0 0 0) (mB IB.ηB1) Fin.elim0 := by
  simp only [mB, den_ind]
  show (HBD1 hm hi).ind Head.here 0 _ _ _ = (HBD1 hm hi).ind Head.here 0 _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- `Real` along a conversion of types. -/
theorem real_convT {n : Nat} {Γ : Ctx ζBD 0 0 n} (hΓ : EBD[Γ] ⊢ ok) {e T₁ T₂ : Expr ζBD 0 n}
    (hT : EBD[Γ] ⊢ T₁ ≡ T₂ typ)
    (h : Real EBD (HBD hm hi) (SR hm hi ρD) EpBD (canonPf EBD) Γ e T₁) :
    Real EBD (HBD hm hi) (SR hm hi ρD) EpBD (canonPf EBD) Γ e T₂ := by
  induction hT with
  | single h' => obtain ⟨u, h'⟩ := h'; exact real_conv wfBD (HSBD hm hi) hΓ h' h
  | tail _ h' ih => obtain ⟨u, h'⟩ := h'; exact real_conv wfBD (HSBD hm hi) hΓ h' ih

/-- The erasure of the heads of `EBD`. -/
def EpBD : ErParams ζBD where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidD c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => mkApps recHD (ms ++ m :: List.nil)
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcBD : EpBD.Closed where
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
      simp only [EpBD, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursors of both blocks outside proofs. -/
def ABD : Allow ζBD := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- The type of the field of `D.step` is `B`. -/
theorem hF_D {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 0 → Expr ζBD 0 n)
    (fds : Fin (dSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBD 0 n)
    (f : Fin (dSig.ctors 0 ⟨0 + 1, hc⟩).nfields) :
    (((EBD.get ηDD).block.ctors 0 ⟨0 + 1, hc⟩).ordinary f).type{(Fin.elim0 : Fin 0 → Level 0)}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)) = mB ηBD := by
  rw [hdBD]
  obtain ⟨f, hf⟩ := f
  obtain rfl : f = 0 := by simp at hf; omega
  nvsimp [mB, Expr.instL, Expr.subst]

/-- The type of the recursive field of `D.step` is `D b`, `b` the field. -/
theorem hR_D {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 0 → Expr ζBD 0 n)
    (fds : Fin (dSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBD 0 n) :
    (((EBD.get ηDD).block.ctors 0 ⟨0 + 1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType
      ηDD Fin.elim0 ps (Fin.append ps fds) = mD ηDD (fds ⟨0, Nat.zero_lt_one⟩) := by
  rw [hdBD]
  nvsimp [mD, Ctx.pi, Tele.foldr, RecField.instantiatedType,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
    InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Fin.append,
    Subst.liftN]
  rfl

/-- `D` respects conversion of its index. -/
theorem mD_congr {n : Nat} {Γ : Ctx ζBD 0 0 n} {x y : Expr ζBD 0 n}
    (hxy : EBD[Γ] ⊢ x ≡ y : mB ηBD) : EBD[Γ] ⊢ mD ηDD x ≡ mD ηDD y : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := EBD) (Γ := Γ) (η := ηDD) (s := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := ![x]) (is₂ := ![y]) (fun p => Fin.elim0 p)
    (fun i => by
      fin_cases i; rw [hdBD]
      have e : (mB ηBD : Expr ζBD 0 n) =
          (dBlock ηBD).indexType Fin.elim0 0 Fin.elim0 ![x] ⟨0, Nat.zero_lt_one⟩ := by
        nvsimp [mB, Inductive.indexType, Ctx.proj]
      exact e ▸ hxy)
  rw [hdBD] at h
  simpa [mD] using h

/-- **`OpenCases` for `EBD`.** -/
theorem OCBD : OpenCases EBD (HBD hm hi) (SR hm hi ρD) EpBD (canonPf EBD) ABD where
  const ht _ := oc_const_none wfBD (HSBD hm hi) (canonPf_ok wfBD) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBD (HSBD hm hi) (canonPf_ok wfBD) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBD (HSBD hm hi) (canonPf_ok wfBD) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBD (HSBD hm hi) (canonPf_ok wfBD) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ _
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
        have e : ((EBD.get ηDD).block.ctors 0 ⟨0, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            Fin.elim0 Fin.elim0 = ![mF ηBD] := tgt_eqD0 hdBD
        rw [e]
        have R : Real EBD (HBD hm hi) (SR hm hi ρD) EpBD (canonPf EBD) Γ (mBaseD ηDD)
            (mD ηDD (mF ηBD)) :=
          real_baseD hm hi (W := WDB hm hi) (hE := wfBD) (HS := HSBD hm hi) (hd := hdBD)
            (hb := hbBD) (hWD' := hWD hm hi EB (HBD1 hm hi) IB.ηB1) (hsA := hsAD hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (htgt0 := fun us pv => htgtD0 hm hi us pv) (hEpc := fun _ _ _ => rfl) hΓ
        exact ⟨fun _ => R, fun _ => R⟩
      · obtain ⟨b₁, rfl⟩ : ∃ b, fds₁ = ![b] :=
          ⟨fds₁ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        obtain ⟨b₂, rfl⟩ : ∃ b, fds₂ = ![b] :=
          ⟨fds₂ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        obtain ⟨e₁, rfl⟩ : ∃ e₁, recFds₁ = ![e₁] :=
          ⟨recFds₁ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        obtain ⟨e₂, rfl⟩ : ∃ e₂, recFds₂ = ![e₂] :=
          ⟨recFds₂ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        have e : ((EBD.get ηDD).block.ctors 0 ⟨0 + 1, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            Fin.elim0 ![b₁] = ![b₁] := tgt_eqD1 hdBD b₁
        rw [e] at hd ⊢
        have ihf := ihfds ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hF_D hc Fin.elim0 ![b₁] ⟨0, Nat.zero_lt_one⟩] at ihf
        have ihr := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hR_D hc Fin.elim0 ![b₁]] at ihr
        -- the arguments of a typed `step`, and the conversion of its index
        have hinv : ∀ {b e : Expr ζBD 0 n},
            EBD[Γ] ⊢ (.ctor ηDD 0 ⟨0 + 1, hc⟩ Fin.elim0 Fin.elim0 ![b] ![e] : Expr ζBD 0 n) :
              .ind ηDD 0 Fin.elim0 Fin.elim0 ![b₁] →
            EBD[Γ] ⊢ b : mB ηBD ∧ EBD[Γ] ⊢ e : mD ηDD b ∧ EBD[Γ] ⊢ mD ηDD b₁ ≡ mD ηDD b typ := by
          intro b e h
          obtain ⟨ps', fds', recFds', -, hf, hr, -, hT⟩ := Defeq.ctor_inv h
          have hf0 := hf ⟨0, Nat.zero_lt_one⟩
          rw [hF_D hc ps' fds' ⟨0, Nat.zero_lt_one⟩] at hf0
          have hr0 := hr ⟨0, Nat.zero_lt_one⟩
          rw [hR_D hc ps' fds'] at hr0
          have hDc := mD_congr hf0
          refine ⟨hf0.right, .defeqDF hDc hr0.right, ?_⟩
          have e' : ((EBD.get ηDD).block.ctors 0 ⟨0 + 1, hc⟩).targetIndex (ℓ := 0) (n := n)
              Fin.elim0 ps' fds' = ![fds' ⟨0, Nat.zero_lt_one⟩] := by
            obtain rfl : ps' = Fin.elim0 := funext fun i => i.elim0
            obtain ⟨b', rfl⟩ : ∃ b', fds' = ![b'] :=
              ⟨fds' ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
            exact tgt_eqD1 hdBD b'
          have hT' : EBD[Γ] ⊢ (.ind ηDD 0 Fin.elim0 Fin.elim0 ![b₁] : Expr ζBD 0 n) ≡
              mD ηDD (fds' ⟨0, Nat.zero_lt_one⟩) typ := by
            have := hT
            simp only [e'] at this
            obtain rfl : ps' = Fin.elim0 := funext fun i => i.elim0
            exact this
          exact hT'.trans (TypeEq.ofDefEq hDc)
        obtain ⟨hb₁, he₁, -⟩ := hinv hd.left
        obtain ⟨hb₂, he₂, hT₂⟩ := hinv hd.right
        have RS : ∀ {b e : Expr ζBD 0 n}, EBD[Γ] ⊢ b : mB ηBD → EBD[Γ] ⊢ e : mD ηDD b →
            Real EBD (HBD hm hi) (SR hm hi ρD) EpBD (canonPf EBD) Γ b (mB ηBD) →
            Real EBD (HBD hm hi) (SR hm hi ρD) EpBD (canonPf EBD) Γ e (mD ηDD b) →
            Real EBD (HBD hm hi) (SR hm hi ρD) EpBD (canonPf EBD) Γ (mStepD ηDD b e)
              (mD ηDD b) := fun hbv he ihb ihe =>
          real_stepD hm hi (W := WDB hm hi) (hE := wfBD) (HS := HSBD hm hi) (hd := hdBD)
            (hb := hbBD) (hWD' := hWD hm hi EB (HBD1 hm hi) IB.ηB1) (hsA := hsAD hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (hdB := hBden hm hi) (hEpc := fun _ _ _ => rfl) hΓ hbv he ihb ihe
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> unfold Uses at hu <;>
          rcases hu with hp | ⟨-, hufds, hurec⟩
        · exact real_pf wfBD (HSBD hm hi) (canonPf_ok wfBD) hΓ hd.left hp
        · exact RS hb₁ he₁ (ihf.1 (hufds ⟨0, Nat.zero_lt_one⟩)) (ihr.1 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact real_pf wfBD (HSBD hm hi) (canonPf_ok wfBD) hΓ hd.right hp
        · exact real_convT hm hi hΓ hT₂.symm (RS hb₂ he₂ (ihf.2 (hufds ⟨0, Nat.zero_lt_one⟩))
            (real_convT hm hi hΓ hT₂ (ihr.2 (hurec ⟨0, Nat.zero_lt_one⟩))))
      · exact absurd hc (by simp)
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρD (W := WDB hm hi) wfBD (HSBD hm hi) hbBD
              (hWBD hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_D (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρD (W := WDB hm hi) wfBD (HSBD hm hi) hbBD
              (hWBD hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_D (fun _ _ => rfl)⟩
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
      · exact real_pf wfBD (HSBD hm hi) (canonPf_ok wfBD) hΓ hd.left hp
      · exact real_recrD hm hi (W := WDB hm hi) (E₀ := EB) (H₀ := HBD1 hm hi) (ηB₀ := IB.ηB1)
          (hsA := hsAD hm hi) (hE₀ := wfB) (hb₀ := hbB) (HS₀ := HSBD1 hm hi)
          (hWD' := hWD hm hi EB (HBD1 hm hi) IB.ηB1) (hE := wfBD) (HS := HSBD hm hi)
          (hd := hdBD) (hb := hbBD) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtD0 hm hi us pv) (hdB := hBden hm hi)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBD) (hEpr := fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hres.left hd.left (fun s c => (hmins s c).left)
          hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBD (HSBD hm hi) (canonPf_ok wfBD) hΓ hd.right hp
      · exact real_recrD hm hi (W := WDB hm hi) (E₀ := EB) (H₀ := HBD1 hm hi) (ηB₀ := IB.ηB1)
          (hsA := hsAD hm hi) (hE₀ := wfB) (hb₀ := hbB) (HS₀ := HSBD1 hm hi)
          (hWD' := hWD hm hi EB (HBD1 hm hi) IB.ηB1) (hE := wfBD) (HS := HSBD hm hi)
          (hd := hdBD) (hb := hbBD) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtD0 hm hi us pv) (hdB := hBden hm hi)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBD) (hEpr := fun _ _ _ => rfl) hΓ
          (fun s => (hms s).left) hres.left hd.symm (fun s c => (hmins s c).symm)
          hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBD (HSBD hm hi) (canonPf_ok wfBD) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρD (W := WDB hm hi) wfBD (HSBD hm hi) hbBD (hWBD hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBD (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBD (HSBD hm hi) (canonPf_ok wfBD) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρD (W := WDB hm hi) wfBD (HSBD hm hi) hbBD (hWBD hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBD (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `D`.** -/
theorem adequacy_BD {t : Expr ζBD 0 0} (hty : EBD[.nil] ⊢ t : mB ηBD)
    (hu : Uses (canonPf EBD) ABD Ctx.nil t) :
    (∃ w, Ev ρD (erS EpBD (canonPf EBD) Ctx.nil t) w) ∧
      ∀ w, Ev ρD (erS EpBD (canonPf EBD) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBD (MR hm hi ρD) (HBD hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBD (MR hm hi ρD) (HBD hm hi) ν0 Ctx.nil (.ctor ηBD 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBD (HSBD hm hi) (canonPf_ok wfBD) hcBD (OCBD hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBD[(Ctx.nil : Ctx ζBD 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρD (W := WDB hm hi) wfBD (HSBD hm hi) hbBD
    (hWBD hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρD).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.DB
