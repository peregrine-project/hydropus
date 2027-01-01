import Middle.E2E.RealRunsData
import Middle.E2E.RealData

/-!
# The result of the end theorem is unique

* `word_inj`: the word of an element of a type of data determines the element.
* `cval_inj`: a returned reference represents at most one element. So the last clause of `ComputesD` fixes `f x`, for a run that succeeds.
* `sub_agree`: for a subtype, the predicate of the source and the Lean predicate agree, if the check has typed the constants and the source decides the
  Lean predicate.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

namespace KleeneReal
open EraseProof LcnfProof.PassB
open Lean (Name)
open Veir (MemoryState)
open PureVeir.Proof (RObj)

/-- **The word determines the element**, for each type of data. -/
theorem word_inj {ids : Name → InductiveId} : ∀ {X : Type} (a : DTy X) (x y : X), a.word ids x = a.word ids y → x = y
  | _, .nat, x, y, h => by
    simp only [DTy.word, DTy.ev] at h
    induction x generalizing y with
    | zero => cases y with
      | zero => rfl
      | succ y => simp [natEV, img, E2E.toPV_ctor, ctorInfo] at h
    | succ x ih => cases y with
      | zero => simp [natEV, img, E2E.toPV_ctor, ctorInfo] at h
      | succ y =>
        simp [natEV, img, E2E.toPV_ctor] at h
        rw [ih y h]
  | _, .bool, x, y, h => by
    cases x <;> cases y <;> simp [DTy.word, DTy.ev, img, E2E.toPV_ctor, ctorInfo] at h ⊢
  | _, .list a, x, y, h => by
    have iha := word_inj (ids := ids) a
    simp only [DTy.word, DTy.ev] at h iha
    induction x generalizing y with
    | nil => cases y with
      | nil => rfl
      | cons b l => simp [listEV, img, E2E.toPV_ctor, ctorInfo] at h
    | cons b l ih => cases y with
      | nil => simp [listEV, img, E2E.toPV_ctor, ctorInfo] at h
      | cons c l' =>
        simp [listEV, img, E2E.toPV_ctor] at h
        rw [iha _ _ h.1, ih _ h.2]
  | _, .prod a b, x, y, h => by
    simp [DTy.word, DTy.ev, img, E2E.toPV_ctor] at h
    exact Prod.ext (word_inj a _ _ h.1) (word_inj b _ _ h.2)
  | _, .sub a _ _ _, x, y, h => by
    simp [DTy.word, DTy.ev, img, E2E.toPV_ctor] at h
    exact Subtype.ext (word_inj a _ _ h)

section
variable {R : PureVeir.Proof.RtCtx} [PureVeir.Proof.NoKinds R] {m : MemoryState} {ids : Name → InductiveId} {Y : Type}

/-- A reference represents at most one list, if it does so for the elements. -/
theorem list_robj_inj (i : InductiveId) (e : Y → LcnfProof.LBEnv.EVal)
    (he : ∀ (x y : Y) (p : ℕ), RObj R m (E2E.toPV (img (e x))) p → RObj R m (E2E.toPV (img (e y))) p → x = y) :
    ∀ (x y : List Y) (p : ℕ), RObj R m (E2E.toPV (img (listEV i e x))) p → RObj R m (E2E.toPV (img (listEV i e y))) p → x = y
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons c l', p, h1, h2 => by
    simp only [listEV, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
    simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields] at h1 h2
    exact absurd (PureVeir.Proof.PtrAt.unique h1.1.1 h2.1.1) (by decide)
  | .cons c l', .nil, p, h1, h2 => by
    simp only [listEV, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
    simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields] at h1 h2
    exact absurd (PureVeir.Proof.PtrAt.unique h1.1.1 h2.1.1) (by decide)
  | .cons b l, .cons c l', p, h1, h2 => by
    simp only [listEV, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
    simp [ctorInfo, PureVeir.Proof.RFields.eq_1, PureVeir.Proof.RFields.eq_2] at h1 h2
    obtain ⟨-, -, ⟨-, ⟨q, hq, ho⟩, ⟨r, hr, hs⟩⟩, -⟩ := h1
    obtain ⟨-, -, ⟨-, ⟨q', hq', ho'⟩, ⟨r', hr', hs'⟩⟩, -⟩ := h2
    obtain rfl := hq.unique hq'
    obtain rfl := hr.unique hr'
    rw [he _ _ _ ho ho', list_robj_inj i e he _ _ _ hs hs']

/-- A reference of the memory represents at most one element. -/
theorem robj_inj : ∀ {X : Type} (a : DTy X) (x y : X) (p : ℕ), RObj R m (a.word ids x) p → RObj R m (a.word ids y) p → x = y
  | _, .nat, x, y, p, h1, h2 => by
    simp only [DTy.word, DTy.ev] at h1 h2
    induction x generalizing y p with
    | zero => cases y with
      | zero => rfl
      | succ y =>
        simp only [natEV, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
        simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields, PureVeir.Compiler.boxWord] at h1 h2
        omega
    | succ x ih => cases y with
      | zero =>
        simp only [natEV, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
        simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields, PureVeir.Compiler.boxWord] at h1 h2
        omega
      | succ y =>
        simp only [natEV, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
        simp [ctorInfo, PureVeir.Proof.RFields.eq_1, PureVeir.Proof.RFields.eq_2] at h1 h2
        obtain ⟨-, -, ⟨q, hq, ho⟩, -⟩ := h1
        obtain ⟨-, -, ⟨q', hq', ho'⟩, -⟩ := h2
        obtain rfl := hq.unique hq'
        rw [ih _ _ ho ho']
  | _, .bool, x, y, p, h1, h2 => by
    cases x <;> cases y <;> first | rfl | (
      simp only [DTy.word, DTy.ev, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
      simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields, PureVeir.Compiler.boxWord] at h1 h2
      omega)
  | _, .list a, x, y, p, h1, h2 => list_robj_inj _ _ (robj_inj a) x y p h1 h2
  | _, .prod a b, x, y, p, h1, h2 => by
    simp only [DTy.word, DTy.ev, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
    simp [ctorInfo, PureVeir.Proof.RFields.eq_1, PureVeir.Proof.RFields.eq_2] at h1 h2
    obtain ⟨-, -, ⟨-, -, ⟨q, hq, ho⟩, ⟨r, hr, hs⟩⟩, -⟩ := h1
    obtain ⟨-, -, ⟨-, -, ⟨q', hq', ho'⟩, ⟨r', hr', hs'⟩⟩, -⟩ := h2
    obtain rfl := hq.unique hq'
    obtain rfl := hr.unique hr'
    exact Prod.ext (robj_inj a _ _ _ ho ho') (robj_inj b _ _ _ hs hs')
  | _, .sub a _ _ _, x, y, p, h1, h2 => by
    simp only [DTy.word, DTy.ev, img, E2E.toPV_ctor, PureVeir.Proof.RObj_ctorN] at h1 h2
    simp [ctorInfo, PureVeir.Proof.RFields.eq_1, PureVeir.Proof.RFields.eq_2] at h1 h2
    obtain ⟨-, -, ⟨-, -, ⟨q, hq, ho⟩, -⟩, -⟩ := h1
    obtain ⟨-, -, ⟨-, -, ⟨q', hq', ho'⟩, -⟩, -⟩ := h2
    obtain rfl := hq.unique hq'
    exact Subtype.ext (robj_inj a _ _ _ ho ho')
end

section
open PureVeir.WeakForm (CVal CW)
open PureVeir.Proof.RcMain.Free (LiveB NumM)

/-- **A returned reference represents at most one element**: the last clause of `ComputesD` fixes `f x`, for a run that succeeds. -/
theorem cval_inj [NumM] [LiveB] {ds : List (Lean.Compiler.LCNF.Decl .impure)} {Cs : List Name} {w : CW} {p : ℕ} {ids : Name → InductiveId} {X : Type}
    (a : DTy X) (x y : X) (hx : CVal ds Cs w (a.word ids x) p) (hy : CVal ds Cs w (a.word ids y) p) : x = y := robj_inj a x y p hx.2.2 hy.2.2
end

section
open NaturalModel.E4.Gen Metalean
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- **The predicate of the source and `Q` agree** in the environment, if the check has typed the constants (`At`) and `dec` decides `Q` (`Dec`): the
source proves the predicate at `y` if `Q y`, and refutes it if not. -/
theorem sub_agree (hE : EnvWF E) {ids : Name → InductiveId} (N : NaturalModel.E4.Names ζ) {X : Type} (a : DTy X) (s : SubSpec) (Q : X → Prop) (x0)
    (h : (DTy.sub a s Q x0).Hd ζ) (hat : (DTy.sub a s Q x0).At ids E B h) (hd : (DTy.sub a s Q x0).Dec ids E h) (y : X) :
    (Q y → ∃ q, E[.nil] ⊢ q : .app h.2.2.p ((a.data ids h.2.1).lit y)) ∧
      (¬ Q y → ∃ q, E[.nil] ⊢ q : .forallE (.app h.2.2.p ((a.data ids h.2.1).lit y)) falsum) :=
  have hl := (a.typed hE N h.2.1 hat.2.1 hd.1).2 y
  ⟨fun hy => ⟨_, sub_yes hat.2.2.yes_ty hl (hd.2.1 y hy)⟩, fun hy => sub_no hat.2.2.no_ty hl (hd.2.2 y hy)⟩
end

end KleeneReal
