import NaturalModel.Struct3.SK.VB

/-!
# `V : B → Type` in the assembly tower

The λ□ environment `lenvV` (declaring `V` and `B`), the relation of the trees of `V` (`RVt`, by
recursion on the tree: `base` by `construct iidV 0 []`, `step e` by `construct iidV 1 [] · w` with `w`
realising the child), the relation family `WVB`, and the constructors realised (`real_baseV`,
`real_stepV`).
-/

namespace NaturalModel.Struct3.SK.VB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)

universe u

/-! ## λ□ -/

def iidV : InductiveId := ⟨mutualBlockKername [`V], 0⟩

def bodyV : OneInductiveBody :=
  { name := toString `V, propositional := false,
    ctors := [⟨toString `V.base, 0⟩, ⟨toString `V.step, 1⟩], projs := [] }

def lenvV : GlobalDeclarations :=
  (mutualBlockKername [`V], .inductiveDecl ⟨.finite, 0, [bodyV]⟩) :: NV0.lenvB

def ρV : RParams := ⟨defaultFlags, lenvV, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_step : lookupCtor lenvV iidV 1 =
    some (⟨.finite, 0, [bodyV]⟩, bodyV, ⟨toString `V.step, 1⟩) := rfl

theorem ev_base : Ev ρV (.construct iidV 0 List.nil) (.construct iidV 0 List.nil) := .atom rfl

theorem final_base : Final ρV (.construct iidV 0 List.nil) :=
  ⟨ev_base, fun _ hw => Test.LBEval.deterministic hw ev_base⟩

theorem ev_step {a w : LBTerm} (h : Ev ρV a w) :
    Ev ρV (.app (.construct iidV 1 List.nil) a) (.app (.construct iidV 1 List.nil) w) :=
  LBEval.construct (args := List.nil) rfl lookup_step (.atom rfl) (by decide) h

theorem final_step {w : LBTerm} (hw : Final ρV w) :
    Final ρV (.app (.construct iidV 1 List.nil) w) :=
  ⟨ev_step hw.1, fun _ hr => Test.LBEval.deterministic hr (ev_step hw.1)⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation -/

/-- **The relation of a tree of `V`**: `base` by `construct iidV 0 []`, `step` by
`construct iidV 1 [] · w` with `w` realising the child. -/
def RVt {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρV)} {ηB : Head ζ (.inductive bSig)}
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρV).Obj} :
    {x : IdxSet (MR hm hi ρV) vSig} → Block.Tree E (MR hm hi ρV) H (vBlock ηB) us pv x →
      LBTerm → Prop
  | _, .sup _ a ch, v => Val ρV v ∧ (a.1.val = 0 → v = .construct iidV 0 List.nil) ∧
      (a.1.val ≠ 0 → ∃ w, v = .app (.construct iidV 1 List.nil) w ∧
        ∀ p : Block.Pos E (MR hm hi ρV) H (vBlock ηB) us pv _ a, RVt (ch p) w)

theorem rvt_val {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρV)} {ηB : Head ζ (.inductive bSig)}
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρV).Obj} {x : IdxSet (MR hm hi ρV) vSig}
    (t : Block.Tree E (MR hm hi ρV) H (vBlock ηB) us pv x) {v : LBTerm} (h : RVt hm hi t v) :
    Val ρV v := by
  cases t with
  | sup x a ch => exact h.1

/-- A tree with its block and arguments. -/
abbrev PackV {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρV)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρV).Obj, Σ x : IdxSet (MR hm hi ρV) ι,
      Block.Tree E (MR hm hi ρV) H I us pv x

/-- The number of indices of the first sort. -/
def ni0 (ι : IndSig) : ℕ := if h : 0 < ι.nsorts then ι.nindices ⟨0, h⟩ else 0

/-- **The relation family**: `RVt` on the trees of `vBlock ηB`, the enumeration relation on `B`. -/
def WVB : TreeRelK (MR hm hi ρV) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρV v ∧
    (∀ (ηB : Head ζ (.inductive bSig)) (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρV).Obj)
      (x' : IdxSet (MR hm hi ρV) vSig) (t' : Block.Tree E (MR hm hi ρV) H (vBlock ηB) us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackV hm hi E H) = ⟨vSig, vBlock ηB, us', pv', x', t'⟩ →
        RVt hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρV).Obj) (x' : IdxSet (MR hm hi ρV) bSig)
      (t' : Block.Tree E (MR hm hi ρV) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackV hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWV {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρV))
    (ηB₀ : Head ζ₀ (.inductive bSig)) :
    ∀ us pv xi t v, WVB hm hi E₀ H₀ (vBlock ηB₀) us pv xi t v ↔ RVt hm hi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.1 ηB₀ us pv xi t rfl
  · intro h
    have hv := rvt_val hm hi t h
    refine ⟨hv, fun ηB' us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨e1, e⟩ := e
      obtain rfl : ηB₀ = ηB' := by
        have := congrArg (fun I : Inductive ζ₀ vSig => I.indices 0) e1
        simpa [vBlock, mB] using this
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => ni0 p.1) e
      simp [ni0] at this

theorem hWBV {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρV)) :
    ∀ us pv xi t v, WVB hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρV iidB (DB hm hi ρV E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackV hm hi E₀ H₀ => ni0 p.1) e
      simp [ni0] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

end NaturalModel.Struct3.SK.VB
