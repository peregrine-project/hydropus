import Asm.Nat.Realise
import NaturalModel.AsmModel

/-!
# The assembly model over `LBEvalD R`

`asmModelR ρ R : LeanModel` is a variant of `asmModel ρ` (`NaturalModel/AsmModel.lean`): the same
codes `AU`, universes, `Σ`, truncation, equality, quotients and finite enumerations, with the
evaluation of `Π`-realizers and of W-type children taken in `LBEvalD R ρ.fl ρ.lenv` (λ□ with the
axioms realised by `R`, deterministic) in place of `LBEval ρ.fl ρ.lenv`:
`apiR`, `WRelR`, `aWR` replace `api`, `WRel`, `aW`.

Without realised axioms it is `asmModel` (`asmModelR_none`, for flags without constructor
blocks, the flags of the pipeline, and the evaluation `LBEval` in `ρ`): on programs without `Nat` axioms nothing changes.

`snat : SU 1` is the set-model code of `ℕ` (the von Neumann numerals, as `sfin` for `Fin n`), and
`anat : AU 1` the code of `Nat` of the block: `n` is realised by `enc n` only.
-/

open ZFSet NaturalModel.SetModel NaturalModel.Asm EraseProof LcnfProof.Sim
open NaturalModel.SetModel.Real (RParams Ev Final)

attribute [local instance 2000] Classical.allZFSetDefinable

namespace AsmNat

universe u

variable (ρ : RParams) (R : Realizer)

/-- Evaluation of the variant. -/
def EvR (t w : LBTerm) : Prop := LBEvalD R ρ.fl ρ.lenv t w

/-- Final values of the variant. -/
def FinalR (v : LBTerm) : Prop := EvR ρ R v v ∧ ∀ w, EvR ρ R v w → w = v

/-- `Comp` of the variant. -/
def CompR {ℓ : Nat} (c : AU.{u} ℓ) (x : AEl c) (t : LBTerm) : Prop :=
  (∃ w, EvR ρ R t w) ∧ ∀ w, EvR ρ R t w → FinalR ρ R w ∧ closedn 0 w = true ∧ c.rel x w

/-- `Π`-codes of the variant (Kleene realizability over `LBEvalD R`). -/
noncomputable def apiR {ℓ ℓ' : Nat} (A : AU.{u} ℓ) (B : AEl A → AU.{u} ℓ') :
    AU.{u} (Nat.imax ℓ ℓ') where
  car := spi A.car fun x => (B x).car
  rel f v := FinalR ρ R v ∧ closedn 0 v = true ∧ ∀ x vx, FinalR ρ R vx → closedn 0 vx = true →
    A.rel x vx → CompR ρ R (B x) (spiEquiv A.car (fun x => (B x).car) f x) (.app v vx)

/-- The W-type relation of the variant. -/
inductive WRelR {k : Nat} (P : APoly.{u} k) : (i : AEl P.I) → SEl (sW (carP P) i) → LBTerm → Prop
  | sup {i : AEl P.I} {a : AEl (P.A i)}
      (f : (b : AEl (P.B i a)) → SEl (sW (carP P) (P.src i a b))) (va vk : LBTerm)
      (ha : (P.A i).rel a va)
      (hex : ∀ b vb, (P.B i a).rel b vb → ∃ w, EvR ρ R (.app vk vb) w)
      (hk : ∀ b vb, (P.B i a).rel b vb → ∀ w, EvR ρ R (.app vk vb) w →
        WRelR P (P.src i a b) (f b) w) :
      WRelR P i (ssup (carP P) a f) (ρ.nodeV va vk)

/-- W-type codes of the variant. -/
noncomputable def aWR {k : Nat} (P : APoly.{u} k) (i : AEl P.I) : AU.{u} (k + 1) :=
  ⟨sW (carP P) i, WRelR ρ R P i⟩

/-- **The assembly model over `LBEvalD R`.** -/
noncomputable def asmModelR : NaturalModel.LeanModel.{u + 1} where
  U := AU.{u}
  El A := AEl A
  univ := auniv
  univEquiv := VEquiv
  pi := apiR ρ R
  piEquiv A B := spiEquiv A.car fun x => (B x).car
  sig := asig ρ
  sigEquiv A B := ssigEquiv A.car fun x => (B x).car
  prop_subsingleton p := sprop_subsingleton p.car
  trunc := atrunc
  trunc_iff A := strunc_iff A.car
  eq := aeq
  eq_iff A := seq_iff A.car
  quot := aquot
  quotEquiv A r := squotEquiv A.car fun a b => (r a b).car
  fin := afin
  finEquiv := sfinEquiv
  W := aWR ρ R
  sup P := ssup (carP P)
  sup_good P := ssup_good (carP P)

/-! ## Without realised axioms: `asmModel` -/

section None

variable (hb : ρ.fl.with_constructor_as_block = false) (hpl : NaturalModel.SetModel.Real.Plain ρ)
include hb hpl

theorem evR_none (t w : LBTerm) : EvR ρ (fun _ => none) t w ↔ Ev ρ t w := by
  rw [hpl.ev]; exact LBEvalD.iff_LBEval hb

theorem finalR_none (v : LBTerm) : FinalR ρ (fun _ => none) v ↔ Final ρ v := by
  simp only [FinalR, Final, evR_none ρ hb hpl]

theorem compR_none {ℓ : Nat} (c : AU.{u} ℓ) (x : AEl c) (t : LBTerm) :
    CompR ρ (fun _ => none) c x t ↔ Comp ρ c x t := by
  simp only [CompR, Comp, evR_none ρ hb hpl, finalR_none ρ hb hpl]

theorem apiR_none {ℓ ℓ' : Nat} (A : AU.{u} ℓ) (B : AEl A → AU.{u} ℓ') :
    apiR ρ (fun _ => none) A B = api ρ A B := by
  unfold apiR api
  congr 1
  funext f v
  simp only [finalR_none ρ hb hpl, compR_none ρ hb hpl]

theorem wrelR_none_iff {k : Nat} (P : APoly.{u} k) (i : AEl P.I) (x : SEl (sW (carP P) i))
    (v : LBTerm) : WRelR ρ (fun _ => none) P i x v ↔ WRel ρ P i x v := by
  constructor
  · intro h
    induction h with
    | sup f va vk ha hex _ ih =>
      exact .sup f va vk ha (fun b vb hb' => by
        obtain ⟨w, hw⟩ := hex b vb hb'
        exact ⟨w, (evR_none ρ hb hpl _ _).mp hw⟩)
        (fun b vb hb' w hw => ih b vb hb' w ((evR_none ρ hb hpl _ _).mpr hw))
  · intro h
    induction h with
    | sup f va vk ha hex _ ih =>
      exact .sup f va vk ha (fun b vb hb' => by
        obtain ⟨w, hw⟩ := hex b vb hb'
        exact ⟨w, (evR_none ρ hb hpl _ _).mpr hw⟩)
        (fun b vb hb' w hw => ih b vb hb' w ((evR_none ρ hb hpl _ _).mp hw))

theorem aWR_none {k : Nat} (P : APoly.{u} k) (i : AEl P.I) :
    aWR ρ (fun _ => none) P i = aW ρ P i := by
  unfold aWR aW
  congr 1
  funext x v
  exact propext (wrelR_none_iff ρ hb hpl P i x v)

/-- **Relation to `asmModel`**: with no realised axiom (a program without `Nat` axioms), the
variant is `asmModel`. -/
theorem asmModelR_none : asmModelR.{u} ρ (fun _ => none) = asmModel ρ := by
  unfold asmModelR asmModel
  congr
  · funext ℓ ℓ' A B
    exact apiR_none ρ hb hpl A B
  · funext k P i
    exact aWR_none ρ hb hpl P i

end None

/-! ## The code of `Nat` -/

/-- The set-model code of `ℕ`: the set of the numerals. -/
noncomputable def snat : SU.{u} 1 :=
  ⟨range fun i : Nat => NaturalModel.SetModel.numeral.{u} i, by
    refine range_mem_type ?_ fun i => numeral_mem_type 0 i
    refine lt_of_le_of_lt ?_ (Cardinal.inaccessible_isInaccessible.{u} 0).aleph0_lt
    have : Countable (Shrink.{u} Nat) := Countable.of_equiv Nat (equivShrink.{u} Nat)
    exact Cardinal.mk_le_aleph0⟩

/-- The code of `ℕ` decodes to `ℕ`. -/
noncomputable def snatEquiv : SEl (snat.{u}) ≃ Nat where
  toFun x := Classical.choose (mem_range.mp x.2)
  invFun i := ⟨NaturalModel.SetModel.numeral i, mem_range_self (f := fun i : Nat => NaturalModel.SetModel.numeral.{u} i) i⟩
  left_inv x := Subtype.ext (Classical.choose_spec (mem_range.mp x.2))
  right_inv i := NaturalModel.SetModel.numeral_injective (Classical.choose_spec (mem_range.mp (mem_range_self
    (f := fun i : Nat => NaturalModel.SetModel.numeral.{u} i) i)))

/-- **The code of `Nat` in the block**: `n` is realised by `enc n` only. -/
noncomputable def anat : AU.{u} 1 := ⟨snat, fun x v => v = enc (snatEquiv x)⟩

/-- The element `n` of `anat`. -/
noncomputable def natEl (n : Nat) : AEl anat.{u} := snatEquiv.symm n

theorem anat_rel (n : Nat) (v : LBTerm) : anat.{u}.rel (natEl n) v ↔ v = enc n := by
  simp [anat, natEl]

/-- Realisers of `Nat` are final and closed. -/
theorem anat_final {x : AEl anat.{u}} {v : LBTerm} (h : anat.rel x v) :
    FinalR ρ R v ∧ closedn 0 v = true := by
  cases h
  exact ⟨⟨enc_evalD _, fun w hw => enc_evalD_inv hw⟩, enc_closed0 _⟩

end AsmNat
