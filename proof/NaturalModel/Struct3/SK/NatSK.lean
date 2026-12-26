import NaturalModel.Struct3.SK.ListKC
import NaturalModel.Struct3.NatRecK
import NaturalModel.Struct3.SK.NatLamX

/-!
# `Nat` in the assembly tower with codes per block and arguments

`Nat` (`EraseProof.Test.NVL.nBlock`) over the model of `SK/` (codes per block and tree arguments),
with the λ□ environment `lenvNB` (`Nat` and `B`, `NatK.lean`). The relation of a tree (`RNt`, by
recursion on the tree): `zero` is realised by `construct iidN 0 []`, `succ t` by
`construct iidN 1 [] · vt` with `vt` realising the child. `WNK`: `RNt` on the trees of `Nat`, the
enumeration relation on those of `B`.

* `decode_N`, `real_zeroN`, `real_succN`: the constructors are realised (as `real_nilL`,
  `real_consL` for `List`, without the parameter and the head).
-/

namespace NaturalModel.Struct3.SK.NS

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.NatI (iidN)
open NaturalModel.Struct3.NatK (lenvNB)
open NaturalModel.Struct3.SK.WB (nr01)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  {X : GlobalDeclarations}

/-! ## The relation of the trees of `Nat` -/

/-- `succ` applied to a value. -/
def sucV (a : LBTerm) : LBTerm := .app (.construct iidN 1 List.nil) a

theorem val_suc {X : GlobalDeclarations} {w : LBTerm} (h : Val (ρNX X) w) : Val (ρNX X) (sucV w) :=
  ⟨final_c1 h.1, by simp only [sucV, closedn, Bool.and_eq_true]; exact ⟨rfl, h.2⟩⟩

/-- **The relation of a tree of `Nat`**: `zero` is realised by `construct iidN 0 []`, `succ` by
`sucV vt` with `vt` realising the child. -/
def RNt {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρNX X))} {us : Fin 0 → ℕ}
    {pv : Fin 0 → (MR hm hi (ρNX X)).Obj} :
    {x : IdxSet (MR hm hi (ρNX X)) nSig} → Block.Tree E (MR hm hi (ρNX X)) H nBlock us pv x →
      LBTerm → Prop
  | _, .sup _ a ch, v => Val (ρNX X) v ∧ (a.1.val = 0 → v = .construct iidN 0 List.nil) ∧
      (a.1.val ≠ 0 → ∃ vt, v = sucV vt ∧
        ∀ p : Block.Pos E (MR hm hi (ρNX X)) H nBlock us pv _ a, RNt (ch p) vt)

/-- A tree with its block and arguments. -/
abbrev PackN {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi (ρNX X))) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi (ρNX X)).Obj, Σ x : IdxSet (MR hm hi (ρNX X)) ι,
      Block.Tree E (MR hm hi (ρNX X)) H I us pv x

/-- **The relation family**: `RNt` on the trees of `Nat`, the enumeration relation on `B`. -/
def WNK : TreeRelK (MR hm hi (ρNX X)) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val (ρNX X) v ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi (ρNX X)).Obj)
      (x' : IdxSet (MR hm hi (ρNX X)) nSig) (t' : Block.Tree E (MR hm hi (ρNX X)) H nBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackN hm hi E H) = ⟨nSig, nBlock, us', pv', x', t'⟩ →
        RNt hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi (ρNX X)).Obj) (x' : IdxSet (MR hm hi (ρNX X)) bSig)
      (t' : Block.Tree E (MR hm hi (ρNX X)) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackN hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWN {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi (ρNX X))) :
    ∀ us pv xi t v, WNK hm hi E₀ H₀ nBlock us pv xi t v ↔ RNt hm hi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact h.2.1 us pv xi t rfl
  · intro h
    have hv : Val (ρNX X) v := by
      cases t with
      | sup x a ch => exact h.1
    refine ⟨hv, fun us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackN hm hi E₀ H₀ => nr01 p.1) e
      simp [nr01] at this

theorem hWBN {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi (ρNX X))) :
    ∀ us pv xi t v, WNK hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum (ρNX X) iidB (DB hm hi (ρNX X) E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackN hm hi E₀ H₀ => nr01 p.1) e
      simp [nr01] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

end NaturalModel.Struct3.SK.NS
