import Middle.E2E.RealCode
import NaturalModel.Er.Gen.KleeneNat

/-!
# Codes of the assembly model at finite types, and trees of constructors as first-order data

* `code`, `elEquiv`: the code of a finite type over types of data with one realizer for each element; its elements are the Lean elements.
* `comp_code`: `Comp` of the assembly model at this code is Kleene realizability of the Lean element.
* `Tree`: trees of declared constructors. `foData`, `foData_exact`: `FoData` for each type of such trees, with no bound on their size.
* `natEV`, `natTree`, `natWord`: the numerals.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final)
open NaturalModel.Struct3 NaturalModel.E4

namespace KleeneReal
universe u
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.E4.Gen
open LcnfProof.LBEnv LcnfProof.PassB
open Lean (ConstantInfo)

variable {ι : Type}

/-! ## Codes -/

/-- A Lean type of data with one realizer `box x` for each element, as a code: the carrier is the set of the numerals of the realizers. -/
noncomputable def dataCode {X : Type} (box : X → LBTerm) : AU.{u} 1 where
  car := ⟨Lam.sep fun z => ∃ x, z = tset (box x), ZFSet.sep_mem_type (Lam_mem_type 0)⟩
  rel z w := z.1 = tset w

theorem mem_dataCode {X : Type} {box : X → LBTerm} {a : ZFSet.{u}} : a ∈ (dataCode.{u} box).car.1 ↔ a ∈ Lam ∧ ∃ x, a = tset (box x) := by
  exact ZFSet.mem_sep (p := fun z => ∃ x, z = tset (box x)) (x := Lam) (y := a)

noncomputable def dataEquiv {X : Type} {box : X → LBTerm} (hb : ∀ x y, box x = box y → x = y) : AEl (dataCode.{u} box) ≃ X where
  toFun z := (mem_dataCode.1 z.2).2.choose
  invFun x := ⟨tset (box x), mem_dataCode.2 ⟨tset_mem_Lam _, x, rfl⟩⟩
  left_inv z := Subtype.ext (mem_dataCode.1 z.2).2.choose_spec.symm
  right_inv x := by
    have h := (mem_dataCode.1 (show tset (box x) ∈ (dataCode.{u} box).car.1 from mem_dataCode.2 ⟨tset_mem_Lam _, x, rfl⟩)).2.choose_spec
    exact (hb _ _ (tset_injective h)).symm

theorem dataCode_rel {X : Type} {box : X → LBTerm} (hb : ∀ x y, box x = box y → x = y) (z : AEl (dataCode.{u} box)) (w : LBTerm) :
    (dataCode box).rel z w ↔ w = box (dataEquiv hb z) := by
  have h : z.1 = tset (box (dataEquiv hb z)) := (mem_dataCode.1 z.2).2.choose_spec
  show z.1 = tset w ↔ _
  rw [h]
  exact ⟨fun h => (tset_injective h).symm, fun h => by rw [h]⟩

/-- The level of the code. -/
def lvl : STy ι → Nat
  | .data _ => 1
  | .arr σ τ => Nat.imax (lvl σ) (lvl τ)

/-- **The code of a finite type.** -/
noncomputable def code (ρ : RParams) {X : ι → Type} (box : ∀ i, X i → LBTerm) : (σ : STy ι) → AU.{u} (lvl σ)
  | .data i => dataCode (box i)
  | .arr σ τ => api ρ (code ρ box σ) fun _ => code ρ box τ

section
variable {ρ : RParams} {X : ι → Type} {box : ∀ i, X i → LBTerm} (hb : ∀ i x y, box i x = box i y → x = y)

/-- **The elements of the code are the Lean elements.** -/
noncomputable def elEquiv : (σ : STy ι) → AEl (code.{u} ρ box σ) ≃ σ.El X
  | .data i => dataEquiv (hb i)
  | .arr σ τ => (spiEquiv (code ρ box σ).car fun _ => (code ρ box τ).car).trans ((elEquiv σ).arrowCongr (elEquiv τ))

/-- The relation of the code is that of the Lean element. -/
theorem code_rel : ∀ (σ : STy ι) (z : AEl (code.{u} ρ box σ)) (w : LBTerm),
    (code ρ box σ).rel z w ↔ Rz ρ (fun i x w => w = box i x) σ (elEquiv hb σ z) w
  | .data i, z, w => dataCode_rel (hb i) z w
  | .arr σ τ, z, w => by
    have key : ∀ (x : AEl (code.{u} ρ box σ)) t, NaturalModel.Asm.Comp ρ (code ρ box τ) (spiEquiv _ (fun _ => (code ρ box τ).car) z x) t ↔
        CompR ρ (Rz ρ (fun i x w => w = box i x) τ (elEquiv hb (.arr σ τ) z (elEquiv hb σ x))) t := by
      intro x t
      have e : elEquiv hb (.arr σ τ) z (elEquiv hb σ x) = elEquiv hb τ (spiEquiv _ (fun _ => (code ρ box τ).car) z x) := by
        show elEquiv hb τ (spiEquiv _ (fun _ => (code ρ box τ).car) z ((elEquiv hb σ).symm (elEquiv hb σ x))) = _
        rw [Equiv.symm_apply_apply]
      rw [e]
      refine and_congr Iff.rfl (forall_congr' fun r => imp_congr_right fun _ => ?_)
      rw [code_rel τ]
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    show (_ ∧ _ ∧ ∀ x vx, _ → _ → _ → NaturalModel.Asm.Comp ρ _ _ _) ↔ (_ ∧ _) ∧ ∀ x v, _ → _ → CompR ρ _ _
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun x v hv hx => ?_⟩
      obtain ⟨x, rfl⟩ := (elEquiv.{u} (ρ := ρ) hb σ).surjective x
      exact (key x _).1 (h3 x v hv.1 hv.2 ((code_rel σ x v).2 hx))
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun x v hv hv' hx => (key x _).2 (h3 _ v ⟨hv, hv'⟩ ((code_rel σ x v).1 hx))⟩

/-- **`Comp` at the code is realizability of the Lean element.** -/
theorem comp_code {σ : STy ι} {f : σ.El X} {t : LBTerm} :
    NaturalModel.Asm.Comp ρ (code.{u} ρ box σ) ((elEquiv hb σ).symm f) t ↔ CompR ρ (Rz ρ (fun i x w => w = box i x) σ f) t := by
  refine and_congr Iff.rfl (forall_congr' fun r => imp_congr_right fun _ => ?_)
  rw [code_rel hb, Equiv.apply_symm_apply]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

end

/-! ## First-order data for the passes, for each type of constructor trees -/

/-- The λpure value of a tree. -/
def img : EVal → LcnfProof.Impure.IVal
  | .con ind c vs => .ctor (ctorInfo ind c vs.length) (vs.map img) .nil
  | _ => .pap boxName .nil

/-- A tree of declared constructors with all fields and parameters, and `□`. One condition for each constructor of the type, so for an
inductive type it is a finite computed check (`natTree` below); no bound on the number of constructors or the size of the tree. -/
inductive Tree (lenv : GlobalDeclarations) : EVal → Prop
  | box : Tree lenv .box
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} {mib oib cb} : lookupCtor lenv ind c = some (mib, oib, cb) →
      vs.length = mib.npars + cb.nargs → (∀ v ∈ vs, Tree lenv v) → Tree lenv (.con ind c vs)

theorem Tree.fo {lenv : GlobalDeclarations} {v : EVal} (h : Tree lenv v) : FOVal v := by
  induction h with
  | box => exact .box
  | con _ _ _ ih => exact .con ih

theorem Tree.rep {lenv : GlobalDeclarations} {O} {v : EVal} (h : Tree lenv v) : W lenv O v (img v) := by
  induction h with
  | box => simp only [img]; exact .box
  | con h1 h2 _ ih =>
    rw [img]
    refine .con h1 h2 ?_
    clear h2
    generalize hv : (_ : List EVal) = vs at ih
    clear hv
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact ih

/-- **A tree of declared constructors is a value.** So `final` of `FoData` needs no run. -/
theorem Tree.val {ρ : RParams} (hfl : ρ.fl = defaultFlags) {v : EVal} (h : Tree ρ.lenv v) : Val ρ (rbE v) := by
  induction h with
  | box => exact val_box ρ
  | @con ind c vs mib oib cb h1 h2 _ ih =>
    have hv : ∀ w ∈ rbEL vs, Val ρ w := by
      rw [rbEL_eq_map]
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      exact ih v hv
    have hs : ∀ {l : List LBTerm}, (∀ w ∈ l, Val ρ w) → List.Forall₂ (fun a v => Ev ρ a v) l l := fun hl =>
      List.forall₂_same.2 fun w hw => (hl w hw).1.1
    have hl : (rbEL vs).length = mib.npars + cb.nargs := by rw [rbEL_eq_map, List.length_map, h2]
    have hp : ∀ w ∈ (rbEL vs).take mib.npars, Val ρ w := fun w hw => hv w (List.mem_of_mem_take hw)
    have hd : ∀ w ∈ (rbEL vs).drop mib.npars, Val ρ w := fun w hw => hv w (List.mem_of_mem_drop hw)
    have k := (ev_ctorTerm hfl (nm := ⟨ind, c, mib.npars, List.range cb.nargs⟩) (b := oib.propositional) (cd := cb)
      (by unfold ctorIsPropParsDecl; rw [h1]; rfl) (by simp) (hs hp) hp (by simp [hl]) (hs hd) hd).2
    have e : (List.range cb.nargs).map (fun i => ((rbEL vs).drop mib.npars).getD i .box) = (rbEL vs).drop mib.npars := by
      refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    unfold ctorTerm at k
    simp only [e, List.take_append_drop] at k
    exact k

/-- **First-order data** at the code of a type of data. -/
noncomputable def foData {ρ : RParams} {out : PassBOut} {X : Type} (ev : X → EVal) (hb : ∀ x y, rbE (ev x) = rbE (ev y) → x = y)
    (hf : ∀ x, Final ρ (rbE (ev x))) (ht : ∀ x, Tree ρ.lenv (ev x)) : RealCode.FoData ρ out (dataCode.{u} fun x => rbE (ev x)) where
  val z := ev (dataEquiv hb z)
  img z := img (ev (dataEquiv hb z))
  fo _ := (ht _).fo
  real z := (dataCode_rel hb z _).2 rfl
  final _ := hf _
  rep _ := (ht _).rep

theorem foData_exact {ρ : RParams} {out : PassBOut} {X : Type} {ev : X → EVal} (hb : ∀ x y, rbE (ev x) = rbE (ev y) → x = y)
    (hf : ∀ x, Final ρ (rbE (ev x))) (ht : ∀ x, Tree ρ.lenv (ev x)) : (foData (out := out) ev hb hf ht).Exact :=
  fun z t h => (dataCode_rel hb z t).1 h.1

/-! ## The numerals -/

/-- The numeral as a λ□env value. -/
def natEV (i : InductiveId) : ℕ → EVal
  | 0 => .con i 0 .nil
  | k + 1 => .con i 1 (natEV i k :: .nil)

theorem rbE_natEV (i : InductiveId) : ∀ k, rbE (natEV i k) = numLB i k
  | 0 => rfl
  | k + 1 => by simp [natEV, rbE, rbEL, mkApps, numLB, rbE_natEV i k]

/-- The check that the constructors of `i` are those of `Nat`: two lookups, for all numerals. -/
def natCtorsB (lenv : GlobalDeclarations) (i : InductiveId) : Bool := match lookupCtor lenv i 0, lookupCtor lenv i 1 with
  | some (m, _, c), some (m', _, c') => m.npars + c.nargs == 0 && m'.npars + c'.nargs == 1
  | _, _ => false

theorem natTree {lenv : GlobalDeclarations} {i : InductiveId} (h : natCtorsB lenv i = true) : ∀ k, Tree lenv (natEV i k) := by
  unfold natCtorsB at h
  split at h
  case h_2 => cases h
  rename_i h0 h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  intro k
  induction k with
  | zero => exact .con h0 (by simp [h.1]) (by simp)
  | succ k ih => exact .con h1 (by simp [h.2]) (by simpa using ih)

/-- The numerals are values. -/
theorem num_val {ρ : RParams} (hfl : ρ.fl = defaultFlags) {i : InductiveId} (h : natCtorsB ρ.lenv i = true) (k : ℕ) : Val ρ (numLB i k) := by
  rw [← rbE_natEV]
  exact (natTree h k).val hfl

/-- **The word of a number**: a chain of `k` constructors `Nat.succ` over `Nat.zero`, as the runtime represents a value of an inductive type. It is
no machine word. -/
def natWord (i : InductiveId) (k : ℕ) : PureVeir.Impure.IVal := E2E.toPV (img (natEV i k))

end KleeneReal
