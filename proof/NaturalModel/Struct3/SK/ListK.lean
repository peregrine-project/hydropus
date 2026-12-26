import NaturalModel.Struct3.SK.WBRun
import CaseTrees.Rec.ListRec

open Metalean.OldSet

/-!
# `List (α : Type)` in the assembly tower with codes per block and arguments

A recursive block with a parameter: `CaseTrees.Rec.listBlock`. The λ□ environment `lenvL` declares
`List` and `B`. The relation of a tree (`RLt`, by recursion on the tree, at the parameter value
`pv 0 = ⟦α⟧`): `nil` is realised by `construct iidL 0 []`, `cons a t` by
`construct iidL 1 [] · va · vt` with `va` realising `a` at `⟦α⟧` and `vt` realising the child.
`WLB`: `RLt` on the trees of `List`, the enumeration relation on those of `B`.
-/

namespace NaturalModel.Struct3.SK.LB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open CaseTrees.Rec (listSig listBlock listT nilT consT)

universe u

theorem listBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (listBlock (ζ := ζ)) :=
  ⟨.snoc .nil ⟨_, trivial, .sortDF⟩, fun _ => .nil, fun s c => by
    fin_cases s; fin_cases c
    · exact ⟨fun f => f.elim0, fun f => f.elim0, fun i => i.elim0⟩
    · refine ⟨fun f => ?_, fun f => ?_, fun i => i.elim0⟩
      · fin_cases f; exact ⟨.var .sortDF, Or.inr fun ν => by simp [Nat.imax]⟩
      · fin_cases f; exact ⟨.nil, fun i => i.elim0⟩⟩

/-! ## λ□ -/

def iidL : InductiveId := ⟨mutualBlockKername [`List], 0⟩

def bodyL : OneInductiveBody :=
  { name := toString `List, propositional := false,
    ctors := [⟨toString `List.nil, 0⟩, ⟨toString `List.cons, 2⟩], projs := [] }

def lenvL : GlobalDeclarations :=
  (mutualBlockKername [`List], .inductiveDecl ⟨.finite, 0, [bodyL]⟩) :: NV0.lenvB

def ρL : RParams := ⟨defaultFlags, lenvL, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_cons : lookupCtor lenvL iidL 1 =
    some (⟨.finite, 0, [bodyL]⟩, bodyL, ⟨toString `List.cons, 2⟩) := rfl

theorem ev_nil : Ev ρL (.construct iidL 0 List.nil) (.construct iidL 0 List.nil) := .atom rfl

theorem final_nil : Final ρL (.construct iidL 0 List.nil) :=
  ⟨ev_nil, fun _ hw => Test.LBEval.deterministic hw ev_nil⟩

/-- The λ□ value of `cons` applied to two values. -/
def consV (a b : LBTerm) : LBTerm := .app (.app (.construct iidL 1 List.nil) a) b

theorem ev_cons {a b wa wb : LBTerm} (ha : Ev ρL a wa) (hb : Ev ρL b wb) :
    Ev ρL (consV a b) (consV wa wb) :=
  LBEval.construct (args := wa :: List.nil) rfl lookup_cons
    (LBEval.construct (args := List.nil) rfl lookup_cons (.atom rfl) (by decide) ha)
    (by simp [bodyL]) hb

theorem final_cons {wa wb : LBTerm} (ha : Final ρL wa) (hb : Final ρL wb) :
    Final ρL (consV wa wb) :=
  ⟨ev_cons ha.1 hb.1, fun _ hr => Test.LBEval.deterministic hr (ev_cons ha.1 hb.1)⟩

theorem val_cons {wa wb : LBTerm} (ha : Val ρL wa) (hb : Val ρL wb) : Val ρL (consV wa wb) :=
  ⟨final_cons ha.1 hb.1, by simp only [consV, closedn, Bool.and_eq_true]; exact ⟨⟨rfl, ha.2⟩, hb.2⟩⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation of the trees of `List` -/

/-- **The relation of a tree of `List`** at the parameter values `pv`: `nil` is realised by
`construct iidL 0 []`, `cons` by `consV va vt` with `va` realising the head at `pv 0` and `vt`
realising the child. -/
def RLt {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρL)} {us : Fin 0 → ℕ}
    {pv : Fin 1 → (MR hm hi ρL).Obj} :
    {x : IdxSet (MR hm hi ρL) listSig} → Block.Tree E (MR hm hi ρL) H listBlock us pv x →
      LBTerm → Prop
  | _, .sup _ a ch, v => Val ρL v ∧ (a.1.val = 0 → v = .construct iidL 0 List.nil) ∧
      (a.1.val ≠ 0 → ∃ va vt, v = consV va vt ∧ Val ρL va ∧
        (∀ i, (SR hm hi ρL).RelO ((MR hm hi ρL).decode (pv 0)) (a.2.1 i) va) ∧
        ∀ p : Block.Pos E (MR hm hi ρL) H listBlock us pv _ a, RLt (ch p) vt)

/-- A tree with its block and arguments. -/
abbrev PackL {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρL)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρL).Obj, Σ x : IdxSet (MR hm hi ρL) ι,
      Block.Tree E (MR hm hi ρL) H I us pv x

/-- The number of fields of the second constructor of the first sort. -/
def nf01 (ι : IndSig) : ℕ :=
  if h : 0 < ι.nsorts then (if h' : 1 < ι.nctors ⟨0, h⟩ then (ι.ctors ⟨0, h⟩ ⟨1, h'⟩).nfields
    else 0) else 0

/-- **The relation family**: `RLt` on the trees of `List`, the enumeration relation on `B`. -/
def WLB : TreeRelK (MR hm hi ρL) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρL v ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 1 → (MR hm hi ρL).Obj)
      (x' : IdxSet (MR hm hi ρL) listSig) (t' : Block.Tree E (MR hm hi ρL) H listBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackL hm hi E H) = ⟨listSig, listBlock, us', pv', x', t'⟩ →
        RLt hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρL).Obj) (x' : IdxSet (MR hm hi ρL) bSig)
      (t' : Block.Tree E (MR hm hi ρL) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackL hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWL {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρL)) :
    ∀ us pv xi t v, WLB hm hi E₀ H₀ listBlock us pv xi t v ↔ RLt hm hi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.1 us pv xi t rfl
  · intro h
    have hv : Val ρL v := by
      cases t with
      | sup x a ch => exact h.1
    refine ⟨hv, fun us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackL hm hi E₀ H₀ => nf01 p.1) e
      simp [nf01] at this

theorem hWBL {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρL)) :
    ∀ us pv xi t v, WLB hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρL iidB (DB hm hi ρL E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackL hm hi E₀ H₀ => nf01 p.1) e
      simp [nf01] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

end NaturalModel.Struct3.SK.LB
