import NaturalModel.Struct3.SK.PRecK
import MetaleanExt.Compat.Typing.Inversion

/-!
# `B` and `VecB (α : Type) : B → Type` in one model

The environment `EBP`: `B`, then `VecB` over the head of `B`. The assembly tower over the λ□
environment `lenvP` with the small types `asmSmallKK WPB`: `WPB` realises the trees of `VecB` by
`RPt` (at the parameter value) and those of `B` by the enumeration relation.

* `mBP`, `HSBP`: a model of `EBP`;
* `OCBP`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_nilP`,
  `real_consP`, `real_recrP`, and `real_ctorBK`, `real_recrBK`);
* `adequacy_BP`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `VecB` has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.PV

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB)

universe u

theorem final_ctorB_P (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρP (.construct iidB c List.nil) := by
  have ha : LBEval ρP.fl ρP.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_case_P {ind : InductiveId} {d : LBTerm} {c : Nat}
    (hlook : ∃ x, ctorIsPropParsDecl lenvP ind c = some (false, 0, x) ∧ x.nargs = 0)
    (hd : Ev ρP d (.construct ind c List.nil))
    (hdet : ∀ w, Ev ρP d w → w = .construct ind c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρP (.case (ind, 0) d (brs0 ms)) r ↔ Ev ρP b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρP = LBEval ρP.fl ρP.lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρP, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    obtain ⟨x, hx, hn⟩ := hlook
    exact LBEval.iota (args := List.nil) rfl hd hx hbr (by simp [hn]) rfl
      (by simpa [iotaRed, substl] using h)

theorem hcaseBP : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) →
    Ev ρP d (.construct iidB c List.nil) →
    (∀ w, Ev ρP d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
    ms[c]? = some b → ∀ r, (Ev ρP (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρP b r) := by
  intro d c hc hd hdet ms b hb r
  rcases hc with rfl | rfl
  · exact ev_case_P ⟨_, rfl, rfl⟩ hd hdet hb r
  · exact ev_case_P ⟨_, rfl, rfl⟩ hd hdet hb r

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The environment and its model -/

abbrev ζBP : Sigs := ζB.snoc (.inductive pSig)
def EBP : Env ζBP := EB.snoc (.inductive (pBlock IB.ηB1))
abbrev ηBP : Head ζBP (.inductive bSig) := .there .here
abbrev ηPP : Head ζBP (.inductive pSig) := .here

theorem hbBP : (EBP.get ηBP).block = bBlock := by simp! [EBP, EB, Env.get, Entry.block]
theorem hpBP : (EBP.get ηPP).block = pBlock ηBP := by simp! [EBP, Env.get, Entry.block]
theorem wfBP : EnvWF EBP := .snoc wfB (.inductive (pBlock_wf hbB))

noncomputable abbrev SP : SmallModelK (MR hm hi ρP) := SKP hm hi (WPB hm hi)

noncomputable abbrev IndP : IndInterp (MR hm hi ρP) := structInterpK (SP hm hi)

noncomputable def HBP1 : HeadSem ζB (MR hm hi ρP) :=
  (HeadSem.trivial .nil (MR hm hi ρP)).snoc (sig := .inductive bSig)
    ((IndP hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρP)) bBlock)

/-- The head values of `EBP`. -/
noncomputable def HBP : HeadSem ζBP (MR hm hi ρP) :=
  (HBP1 hm hi).snoc (sig := .inductive pSig) ((IndP hm hi).sem EB (HBP1 hm hi) (pBlock IB.ηB1))

theorem mBP1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP))
    (IndP hm hi) EB (HBP1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBP : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP))
    (IndP hm hi) EBP (HBP hm hi) :=
  (mBP1 hm hi).ind

theorem HSBP : HeadSound EBP (MR hm hi ρP) (HBP hm hi) ν0 :=
  headSound_of_ok wfBP ((mBP hm hi).ok wfBP) ν0

theorem HSBP1 (us : Param 0 → ℕ) : HeadSound EB (MR hm hi ρP) (HBP1 hm hi) us :=
  headSound_of_ok wfB ((mBP1 hm hi).ok wfB) us

theorem hsAP : ∀ us pv x, (SP hm hi).Small 0
    (Block.Tree EB (MR hm hi ρP) (HBP1 hm hi) (pBlock IB.ηB1) us pv x) :=
  fun us pv x => small_tree_of_wf (SP hm hi) wfB (pBlock_wf hbB)
    (headSound_of_ok wfB ((mBP1 hm hi).ok wfB) us) rfl pv x

/-- The target index of `VecB.nil` in the prefix is the value of `B.f` in `EBP`. -/
theorem htgtP0 {n : Nat} {Γ : Ctx ζBP 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj} (us : Fin 0 → ℕ)
    (pv : Fin 1 → (MR hm hi ρP).Obj) :
    Block.tgt EB (MR hm hi ρP) (HBP1 hm hi) (pBlock IB.ηB1) us pv 0 0 Fin.elim0 =
      fun _ => den EBP (MR hm hi ρP) (HBP hm hi) ν0 Γ (mF ηBP) γ := by
  funext i
  simp only [Block.tgt, mF, den_ctor]
  show (HBP1 hm hi).ctor Head.here 0 0 _ _ _ _ = (HBP1 hm hi).ctor Head.here 0 0 _ _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- The value of `B` in the prefix is its value in `EBP`. -/
theorem hBdenP {n : Nat} {Γ : Ctx ζBP 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj} :
    den EBP (MR hm hi ρP) (HBP hm hi) ν0 Γ (mB ηBP) γ =
      den EB (MR hm hi ρP) (HBP1 hm hi) Fin.elim0 (Ctx.nil : Ctx ζB 0 0 0) (mB IB.ηB1) Fin.elim0 := by
  simp only [mB, den_ind]
  show (HBP1 hm hi).ind Head.here 0 _ _ _ = (HBP1 hm hi).ind Head.here 0 _ _ _
  congr 1 <;> funext i <;> exact i.elim0

/-- `Real` along a conversion of types. -/
theorem real_convTP {n : Nat} {Γ : Ctx ζBP 0 0 n} (hΓ : EBP[Γ] ⊢ ok) {e T₁ T₂ : Expr ζBP 0 n}
    (hT : EBP[Γ] ⊢ T₁ ≡ T₂ typ)
    (h : Real EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) Γ e T₁) :
    Real EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) Γ e T₂ := by
  induction hT with
  | single h' => obtain ⟨u, h'⟩ := h'; exact real_conv wfBP (HSBP hm hi) hΓ h' h
  | tail _ h' ih => obtain ⟨u, h'⟩ := h'; exact real_conv wfBP (HSBP hm hi) hΓ h' ih

/-- The erasure of the heads of `EBP`. -/
def EpBP : ErParams ζBP where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidP c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => mkApps recHP (ms ++ m :: List.nil)
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcBP : EpBP.Closed where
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
      simp only [EpBP, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursors of both blocks outside proofs. -/
def ABP : Allow ζBP := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- The type of the first field of `cons` is `B`. -/
theorem hF0_P {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBP 0 n)
    (fds : Fin (pSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBP 0 n) :
    (((EBP.get ηPP).block.ctors 0 ⟨0 + 1, hc⟩).ordinary ⟨0, by simp⟩).type{(Fin.elim0 : Fin 0 → Level 0)}.subst
      (Fin.append ps fun previous : Fin 0 => fds (previous.castLE (by simp))) = mB ηBP := by
  rw [hpBP]
  nvsimp [mB, Expr.instL, Expr.subst]

/-- The type of the second field of `cons` is the parameter. -/
theorem hF1_P {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBP 0 n)
    (fds : Fin (pSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBP 0 n) :
    (((EBP.get ηPP).block.ctors 0 ⟨0 + 1, hc⟩).ordinary ⟨1, by simp⟩).type{(Fin.elim0 : Fin 0 → Level 0)}.subst
      (Fin.append ps fun previous : Fin 1 => fds (previous.castLE (by simp))) = ps 0 := by
  rw [hpBP]
  nvsimp [Expr.instL, Expr.subst, Fin.append]
  rfl

/-- The type of the recursive field of `cons` is `VecB A b`, `b` the first field. -/
theorem hR_P {n : Nat} (hc : 0 + 1 < 2) (ps : Fin 1 → Expr ζBP 0 n)
    (fds : Fin (pSig.ctors 0 ⟨0 + 1, hc⟩).nfields → Expr ζBP 0 n) :
    (((EBP.get ηPP).block.ctors 0 ⟨0 + 1, hc⟩).recursive ⟨0, Nat.zero_lt_one⟩).instantiatedType
      ηPP Fin.elim0 ps (Fin.append ps fds) = mP ηPP (ps 0) (fds ⟨0, by simp⟩) := by
  rw [hpBP]
  nvsimp [mP, Ctx.pi, Tele.foldr, RecField.instantiatedType,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
    InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Fin.append,
    Subst.liftN]
  constructor

/-- `VecB` respects conversion of its parameter and its index. -/
theorem mP_congr {n : Nat} {Γ : Ctx ζBP 0 0 n} {A A' x y : Expr ζBP 0 n}
    (hAA : EBP[Γ] ⊢ A ≡ A' : .sort (.succ .zero)) (hxy : EBP[Γ] ⊢ x ≡ y : mB ηBP) :
    EBP[Γ] ⊢ mP ηPP A x ≡ mP ηPP A' y : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := EBP) (Γ := Γ) (η := ηPP) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A']) (is₁ := ![x]) (is₂ := ![y])
    (fun p => by
      fin_cases p; rw [hpBP]
      rw [paramType_P]
      exact hAA)
    (fun i => by
      fin_cases i; rw [hpBP]
      have e : (mB ηBP : Expr ζBP 0 n) =
          (pBlock ηBP).indexType Fin.elim0 0 ![A] ![x] ⟨0, Nat.zero_lt_one⟩ := by
        nvsimp [mB, Inductive.indexType, Ctx.proj]
      exact e ▸ hxy)
  rw [hpBP] at h
  simpa [mP] using h

/-- **`OpenCases` for `EBP`.** -/
theorem OCBP : OpenCases EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) ABP where
  const ht _ := oc_const_none wfBP (HSBP hm hi) (canonPf_ok wfBP) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBP (HSBP hm hi) (canonPf_ok wfBP) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBP (HSBP hm hi) (canonPf_ok wfBP) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBP (HSBP hm hi) (canonPf_ok wfBP) (fun _ h => h)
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
      have hAA : EBP[Γ] ⊢ A₁ ≡ A₂ : .sort (.succ .zero) := by
        have h := hpsd 0
        rw [hpBP, paramType_P] at h
        exact h
      have hA₁ := hAA.left
      have hA₂ := hAA.right
      obtain ⟨c, hc⟩ := c
      rcases c with _ | _ | c
      · obtain rfl : fds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : fds₂ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : recFds₂ = Fin.elim0 := funext fun i => i.elim0
        have e : ((EBP.get ηPP).block.ctors 0 ⟨0, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            ![A₁] Fin.elim0 = ![mF ηBP] := tgt_eqP0 hpBP A₁
        rw [e]
        have hFt : EBP[Γ] ⊢ (mF ηBP : Expr ζBP 0 n) : mB ηBP :=
          ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
            (recFds := Fin.elim0) (is := Fin.elim0) hbBP
        have RN : ∀ {A : Expr ζBP 0 n}, EBP[Γ] ⊢ A : .sort (.succ .zero) →
            Real EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) Γ (mNil ηPP A)
              (mP ηPP A (mF ηBP)) := fun hA =>
          real_nilP hm hi (W := WPB hm hi) (hE := wfBP) (HS := HSBP hm hi) (hp := hpBP)
            (hb := hbBP) (hWP' := hWP hm hi EB (HBP1 hm hi) IB.ηB1) (hsA := hsAP hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (htgt0 := fun us pv => htgtP0 hm hi us pv) (hEpc := fun _ _ _ => rfl) hΓ hA
        exact ⟨fun _ => RN hA₁, fun _ => real_convTP hm hi hΓ
          (TypeEq.ofDefEq (mP_congr hAA.symm hFt)) (RN hA₂)⟩
      · obtain ⟨b₁, a₁, rfl⟩ : ∃ b a, fds₁ = ![b, a] :=
          ⟨fds₁ ⟨0, by simp⟩, fds₁ ⟨1, by simp⟩, funext fun i => by fin_cases i <;> rfl⟩
        obtain ⟨b₂, a₂, rfl⟩ : ∃ b a, fds₂ = ![b, a] :=
          ⟨fds₂ ⟨0, by simp⟩, fds₂ ⟨1, by simp⟩, funext fun i => by fin_cases i <;> rfl⟩
        obtain ⟨v₁, rfl⟩ : ∃ v, recFds₁ = ![v] :=
          ⟨recFds₁ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        obtain ⟨v₂, rfl⟩ : ∃ v, recFds₂ = ![v] :=
          ⟨recFds₂ ⟨0, Nat.zero_lt_one⟩, funext fun i => by fin_cases i; rfl⟩
        have e : ((EBP.get ηPP).block.ctors 0 ⟨0 + 1, hc⟩).targetIndex (ℓ := 0) (n := n) Fin.elim0
            ![A₁] ![b₁, a₁] = ![b₁] := tgt_eqP1 hpBP A₁ b₁ a₁
        rw [e] at hd ⊢
        have ihb := ihfds ⟨0, by simp⟩ hΓ
        rw [hF0_P hc ![A₁] ![b₁, a₁]] at ihb
        have iha := ihfds ⟨1, by simp⟩ hΓ
        rw [hF1_P hc ![A₁] ![b₁, a₁]] at iha
        have ihr := ihrec ⟨0, Nat.zero_lt_one⟩ hΓ
        rw [hR_P hc ![A₁] ![b₁, a₁]] at ihr
        -- the arguments of a typed `cons`, and the conversion of its type
        have hinv : ∀ {A b a v : Expr ζBP 0 n}, EBP[Γ] ⊢ A ≡ A₁ : .sort (.succ .zero) →
            EBP[Γ] ⊢ (.ctor ηPP 0 ⟨0 + 1, hc⟩ Fin.elim0 ![A] ![b, a] ![v] : Expr ζBP 0 n) :
              .ind ηPP 0 Fin.elim0 ![A₁] ![b₁] →
            EBP[Γ] ⊢ b : mB ηBP ∧ EBP[Γ] ⊢ a : A ∧ EBP[Γ] ⊢ v : mP ηPP A b ∧
              EBP[Γ] ⊢ mP ηPP A₁ b₁ ≡ mP ηPP A b typ := by
          intro A b a v hAA' h
          obtain ⟨ps', fds', recFds', hp', hf, hr, -, hT⟩ := Defeq.ctor_inv h
          have hp0 := hp' 0
          rw [hpBP, paramType_P] at hp0
          have hp0' : EBP[Γ] ⊢ ps' 0 ≡ A : .sort (.succ .zero) := hp0
          have hf0 := hf ⟨0, by simp⟩
          rw [hF0_P hc ps' fds'] at hf0
          have hf1 := hf ⟨1, by simp⟩
          rw [hF1_P hc ps' fds'] at hf1
          have hr0 := hr ⟨0, Nat.zero_lt_one⟩
          rw [hR_P hc ps' fds'] at hr0
          have hPc := mP_congr hp0' hf0
          refine ⟨hf0.right, .defeqDF hp0' hf1.right, .defeqDF hPc hr0.right, ?_⟩
          obtain ⟨b', a', rfl⟩ : ∃ b a, fds' = ![b, a] :=
            ⟨fds' ⟨0, by simp⟩, fds' ⟨1, by simp⟩, funext fun i => by fin_cases i <;> rfl⟩
          obtain ⟨A', rfl⟩ : ∃ A, ps' = ![A] := ⟨ps' 0, funext fun i => by fin_cases i; rfl⟩
          have e' : ((EBP.get ηPP).block.ctors 0 ⟨0 + 1, hc⟩).targetIndex (ℓ := 0) (n := n)
              Fin.elim0 ![A'] ![b', a'] = ![b'] := tgt_eqP1 hpBP A' b' a'
          have hT' : EBP[Γ] ⊢ (.ind ηPP 0 Fin.elim0 ![A₁] ![b₁] : Expr ζBP 0 n) ≡
              mP ηPP A' b' typ := by
            have := hT
            simp only [e'] at this
            exact this
          exact hT'.trans (TypeEq.ofDefEq hPc)
        obtain ⟨hb₁, ha₁, hv₁, -⟩ := hinv hAA.left hd.left
        obtain ⟨hb₂, ha₂, hv₂, hT₂⟩ := hinv hAA.symm hd.right
        have RS : ∀ {A b a v : Expr ζBP 0 n}, EBP[Γ] ⊢ A : .sort (.succ .zero) →
            EBP[Γ] ⊢ b : mB ηBP → EBP[Γ] ⊢ a : A → EBP[Γ] ⊢ v : mP ηPP A b →
            Real EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) Γ b (mB ηBP) →
            Real EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) Γ a A →
            Real EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) Γ v (mP ηPP A b) →
            Real EBP (HBP hm hi) (SR hm hi ρP) EpBP (canonPf EBP) Γ (mCons ηPP A b a v)
              (mP ηPP A b) := fun hA hbv ha hv ihb iha ihv =>
          real_consP hm hi (W := WPB hm hi) (hE := wfBP) (HS := HSBP hm hi) (hp := hpBP)
            (hb := hbBP) (hWP' := hWP hm hi EB (HBP1 hm hi) IB.ηB1) (hsA := hsAP hm hi)
            (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
            (hdB := hBdenP hm hi) (hEpc := fun _ _ _ => rfl) hΓ hA hbv ha hv ihb iha ihv
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> unfold Uses at hu <;>
          rcases hu with hp | ⟨-, hufds, hurec⟩
        · exact real_pf wfBP (HSBP hm hi) (canonPf_ok wfBP) hΓ hd.left hp
        · exact RS hA₁ hb₁ ha₁ hv₁ (ihb.1 (hufds ⟨0, by simp⟩)) (iha.1 (hufds ⟨1, by simp⟩))
            (ihr.1 (hurec ⟨0, Nat.zero_lt_one⟩))
        · exact real_pf wfBP (HSBP hm hi) (canonPf_ok wfBP) hΓ hd.right hp
        · exact real_convTP hm hi hΓ hT₂.symm (RS hA₂ hb₂ ha₂ hv₂ (ihb.2 (hufds ⟨0, by simp⟩))
            (real_convTP hm hi hΓ (TypeEq.ofDefEq hAA) (iha.2 (hufds ⟨1, by simp⟩)))
            (real_convTP hm hi hΓ hT₂ (ihr.2 (hurec ⟨0, Nat.zero_lt_one⟩))))
      · exact absurd hc (by simp)
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρP (W := WPB hm hi) wfBP (HSBP hm hi) hbBP
              (hWBP hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_P (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρP (W := WPB hm hi) wfBP (HSBP hm hi) hbBP
              (hWBP hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_P (fun _ _ => rfl)⟩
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
      · exact real_pf wfBP (HSBP hm hi) (canonPf_ok wfBP) hΓ hd.left hp
      · exact real_recrP hm hi (W := WPB hm hi) (E₀ := EB) (H₀ := HBP1 hm hi) (ηB₀ := IB.ηB1)
          (hsA := hsAP hm hi) (hE₀ := wfB) (hb₀ := hbB) (HS₀ := HSBP1 hm hi)
          (hWP' := hWP hm hi EB (HBP1 hm hi) IB.ηB1) (hE := wfBP) (HS := HSBP hm hi)
          (hp := hpBP) (hb := hbBP) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtP0 hm hi us pv) (hdB := hBdenP hm hi)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBP) (hEpr := fun _ _ _ => rfl) hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hres.left hd.left (fun s c => (hmins s c).left)
          hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBP (HSBP hm hi) (canonPf_ok wfBP) hΓ hd.right hp
      · exact real_recrP hm hi (W := WPB hm hi) (E₀ := EB) (H₀ := HBP1 hm hi) (ηB₀ := IB.ηB1)
          (hsA := hsAP hm hi) (hE₀ := wfB) (hb₀ := hbB) (HS₀ := HSBP1 hm hi)
          (hWP' := hWP hm hi EB (HBP1 hm hi) IB.ηB1) (hE := wfBP) (HS := HSBP hm hi)
          (hp := hpBP) (hb := hbBP) (hHc := fun _ _ _ _ _ _ => rfl) (hHi := fun _ _ _ => rfl)
          (htgt0 := fun us pv => htgtP0 hm hi us pv) (hdB := hBdenP hm hi)
          (hHr := fun _ _ _ _ _ _ _ => rfl) (Ep := EpBP) (hEpr := fun _ _ _ => rfl) hΓ
          (fun p => (hps p).left) (fun s => (hms s).left) hres.left hd.symm (fun s c => (hmins s c).symm)
          hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBP (HSBP hm hi) (canonPf_ok wfBP) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρP (W := WPB hm hi) wfBP (HSBP hm hi) hbBP (hWBP hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBP (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBP (HSBP hm hi) (canonPf_ok wfBP) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρP (W := WPB hm hi) wfBP (HSBP hm hi) hbBP (hWBP hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcaseBP (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `VecB`.** -/
theorem adequacy_BP {t : Expr ζBP 0 0} (hty : EBP[.nil] ⊢ t : mB ηBP)
    (hu : Uses (canonPf EBP) ABP Ctx.nil t) :
    (∃ w, Ev ρP (erS EpBP (canonPf EBP) Ctx.nil t) w) ∧
      ∀ w, Ev ρP (erS EpBP (canonPf EBP) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBP (MR hm hi ρP) (HBP hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBP (MR hm hi ρP) (HBP hm hi) ν0 Ctx.nil (.ctor ηBP 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBP (HSBP hm hi) (canonPf_ok wfBP) hcBP (OCBP hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBP[(Ctx.nil : Ctx ζBP 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρP (W := WPB hm hi) wfBP (HSBP hm hi) hbBP
    (hWBP hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρP).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.PV
