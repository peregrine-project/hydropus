import NaturalModel.Struct3.SK.DB

open Metalean.OldSet

/-!
# `D : B → Type` in the assembly tower

The λ□ environment `lenvD` (declaring `D` and `B`), the relation of the trees of `D` (`RDt`, by
recursion on the tree: `base` by `construct iidD 0 []`, `step b d` by
`construct iidD 1 [] · vb · vd` with `vb` realising the field `b` at `⟦B⟧` and `vd` realising the
child), and the relation family `WDB`.
-/

namespace NaturalModel.Struct3.SK.DB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)

universe u

/-! ## λ□ -/

def iidD : InductiveId := ⟨mutualBlockKername [`D], 0⟩

def bodyD : OneInductiveBody :=
  { name := toString `D, propositional := false,
    ctors := [⟨toString `D.base, 0⟩, ⟨toString `D.step, 2⟩], projs := [] }

def lenvD : GlobalDeclarations :=
  (mutualBlockKername [`D], .inductiveDecl ⟨.finite, 0, [bodyD]⟩) :: NV0.lenvB

def ρD : RParams := ⟨defaultFlags, lenvD, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_stepD : lookupCtor lenvD iidD 1 =
    some (⟨.finite, 0, [bodyD]⟩, bodyD, ⟨toString `D.step, 2⟩) := rfl

theorem ev_baseD : Ev ρD (.construct iidD 0 List.nil) (.construct iidD 0 List.nil) := .atom rfl

theorem final_baseD : Final ρD (.construct iidD 0 List.nil) :=
  ⟨ev_baseD, fun _ hw => Test.LBEval.deterministic hw ev_baseD⟩

/-- The λ□ value of `step` applied to two values. -/
def stepV (a b : LBTerm) : LBTerm := .app (.app (.construct iidD 1 List.nil) a) b

theorem ev_stepD {a b wa wb : LBTerm} (ha : Ev ρD a wa) (hb : Ev ρD b wb) :
    Ev ρD (stepV a b) (stepV wa wb) :=
  LBEval.construct (args := wa :: List.nil) rfl lookup_stepD
    (LBEval.construct (args := List.nil) rfl lookup_stepD (.atom rfl) (by decide) ha)
    (by simp) hb

theorem final_stepD {wa wb : LBTerm} (ha : Final ρD wa) (hb : Final ρD wb) :
    Final ρD (stepV wa wb) :=
  ⟨ev_stepD ha.1 hb.1, fun _ hr => Test.LBEval.deterministic hr (ev_stepD ha.1 hb.1)⟩

theorem val_stepD {wa wb : LBTerm} (ha : Val ρD wa) (hb : Val ρD wb) : Val ρD (stepV wa wb) :=
  ⟨final_stepD ha.1 hb.1, by
    simp only [stepV, closedn, Bool.and_eq_true]; exact ⟨⟨rfl, ha.2⟩, hb.2⟩⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation -/

/-- **The relation of a tree of `D`**: `base` by `construct iidD 0 []`, `step` by `stepV vb vd`
with `vb` realising the field at `⟦B⟧` and `vd` realising the child. -/
def RDt {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρD)} {ηB : Head ζ (.inductive bSig)}
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρD).Obj} :
    {x : IdxSet (MR hm hi ρD) dSig} → Block.Tree E (MR hm hi ρD) H (dBlock ηB) us pv x →
      LBTerm → Prop
  | _, .sup _ a ch, v => Val ρD v ∧ (a.1.val = 0 → v = .construct iidD 0 List.nil) ∧
      (a.1.val ≠ 0 → ∃ vb vd, v = stepV vb vd ∧ Val ρD vb ∧
        (∀ i, (SR hm hi ρD).RelO ((MR hm hi ρD).decode
          (den E (MR hm hi ρD) H us (Ctx.nil : Ctx ζ 0 0 0) (mB ηB) Fin.elim0)) (a.2.1 i) vb) ∧
        ∀ p : Block.Pos E (MR hm hi ρD) H (dBlock ηB) us pv _ a, RDt (ch p) vd)

theorem rdt_val {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρD)} {ηB : Head ζ (.inductive bSig)}
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρD).Obj} {x : IdxSet (MR hm hi ρD) dSig}
    (t : Block.Tree E (MR hm hi ρD) H (dBlock ηB) us pv x) {v : LBTerm} (h : RDt hm hi t v) :
    Val ρD v := by
  cases t with
  | sup x a ch => exact h.1

/-- A tree with its block and arguments. -/
abbrev PackD {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρD)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρD).Obj, Σ x : IdxSet (MR hm hi ρD) ι,
      Block.Tree E (MR hm hi ρD) H I us pv x

/-- The number of indices of the first sort. -/
def ni0D (ι : IndSig) : ℕ := if h : 0 < ι.nsorts then ι.nindices ⟨0, h⟩ else 0

/-- **The relation family**: `RDt` on the trees of `dBlock ηB`, the enumeration relation on `B`. -/
def WDB : TreeRelK (MR hm hi ρD) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρD v ∧
    (∀ (ηB : Head ζ (.inductive bSig)) (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρD).Obj)
      (x' : IdxSet (MR hm hi ρD) dSig) (t' : Block.Tree E (MR hm hi ρD) H (dBlock ηB) us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackD hm hi E H) = ⟨dSig, dBlock ηB, us', pv', x', t'⟩ →
        RDt hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρD).Obj) (x' : IdxSet (MR hm hi ρD) bSig)
      (t' : Block.Tree E (MR hm hi ρD) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackD hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWD {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρD))
    (ηB₀ : Head ζ₀ (.inductive bSig)) :
    ∀ us pv xi t v, WDB hm hi E₀ H₀ (dBlock ηB₀) us pv xi t v ↔ RDt hm hi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.1 ηB₀ us pv xi t rfl
  · intro h
    have hv := rdt_val hm hi t h
    refine ⟨hv, fun ηB' us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨e1, e⟩ := e
      obtain rfl : ηB₀ = ηB' := by
        have := congrArg (fun I : Inductive ζ₀ dSig => I.indices 0) e1
        simpa [dBlock, mB] using this
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackD hm hi E₀ H₀ => ni0D p.1) e
      simp [ni0D] at this

theorem hWBD {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρD)) :
    ∀ us pv xi t v, WDB hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρD iidB (DB hm hi ρD E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackD hm hi E₀ H₀ => ni0D p.1) e
      simp [ni0D] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

end NaturalModel.Struct3.SK.DB
