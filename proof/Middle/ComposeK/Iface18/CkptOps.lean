import EraseProof.Machine.Iface2.OpTypes
import EraseProof.MachineEnv.Assembly
import Middle.ComposeK.Iface18.CkptGen

/-!
# The checks of the operations on the last literal

* `DecAt`: the three tests of `decOpB` at a comparison, in a run each; `OpsAt`: the checks of the operations, in a run each;
* `kernelOpsB_of_opsAt`: `kernelOpsB` from `OpsAt`;
* `EnvAt`: the checks of the environment.

The modules with these checks (`Env*/{Ops,Dec,Rest}`) import this file. It does not import the compiler.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv
open EraseProof.ProgModel.Gen Pipeline.Spec
open Metalean (EnvWF Env Sigs)

namespace Middle.ComposeK.Iface18

/-- `decOpB` at the comparison `o`, with the test `f` in place of its three. -/
def decPart {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (o : DecOp)
    (f : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → ι = Metalean.Nat.sig → Bool) :
    Bool :=
  (B o.op).isNone || (decNPB E B &&
    match B ``Nat with
    | some (.ind (ι := ι) ηN s) =>
      match natSig? ι with
      | some ⟨h⟩ => s.val == 0 && f ηN h
      | none => false
    | _ => false)

/-- The three tests of `decOpB` at `o`, in a run each. -/
structure DecAt {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (o : DecOp) : Prop where
  prop : decPart E B o (fun ηN h => typedB 300 300 E hE B (pDec o.op) (tyP3 ηN h)) = true
  pf : decPart E B o (fun ηN h => typedB 300 300 E hE B (hDec o.op) (tyP3 ηN h)) = true
  eqn : decPart E B o (fun ηN _ => eqnB 300 300 E hE B ηN o.op) = true

/-- The checks of the operations, in a run each. -/
structure OpsAt {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Prop where
  all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone) = true
  ble : bleEqB 300 E hE B = true
  add : addEqB 300 E hE B = true
  beq : beqEqB 300 E hE B = true
  sub : subEqB 300 E hE B = true
  mul : mulEqB 300 E hE B = true
  shl : shlEqB 300 E hE B = true
  rest : (powEqB 300 E hE B && DivGo.divEqB 300 E hE B && shrEqB 300 E hE B &&
    ModGo.modEqB 300 E hE B && GcdFix.gcdEqB 300 E hE B && BitFix.bitEqB 300 E hE B ``Nat.land and &&
    BitFix.bitEqB 300 E hE B ``Nat.lor or && BitFix.bitEqB 300 E hE B ``Nat.xor bne) = true
  dec : ∀ o ∈ decOps, DecAt E hE B o

theorem decOpB_of_parts {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ o ∈ decOps, DecAt E hE B o) : decOpB 300 300 E hE B = true := by
  unfold decOpB
  rw [List.all_eq_true]
  intro o ho
  obtain ⟨h1, h2, h3⟩ := h o ho
  unfold decPart at h1 h2 h3
  by_cases hn : (B o.op).isNone = true
  · rw [hn]; rfl
  · rw [Bool.eq_false_iff.2 hn, Bool.false_or, Bool.and_eq_true] at h1 h2 h3 ⊢
    refine ⟨h1.1, ?_⟩
    replace h1 := h1.2
    replace h2 := h2.2
    replace h3 := h3.2
    generalize B ``Nat = b at h1 h2 h3 ⊢
    split at h1
    · rename_i ι ηN s
      generalize hx : natSig? ι = x at h1 h2 h3 ⊢
      cases x with
      | none => cases h1
      | some p =>
        obtain ⟨hp⟩ := p
        simp only [hx, Bool.and_eq_true] at h1 h2 h3 ⊢
        exact ⟨⟨⟨h1.1, h1.2⟩, h2.2⟩, h3.2⟩
    · cases h1

theorem kernelOpsB_of_opsAt {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ} (h : OpsAt E hE B) :
    kernelOpsB 300 E hE B = true := by
  have hr := h.rest
  simp only [Bool.and_eq_true] at hr
  simp only [kernelOpsB, moreEqB, Bool.and_eq_true, h.ble, h.add, h.beq, h.sub, h.mul, h.shl, hr,
    decOpB_of_parts h.dec, h.all, and_self]

/-- The checks of the environment. -/
structure EnvAt (s : FrontSrc) (L : CLit) (hE : EnvWF L.E) : Prop where
  sigma : (machineSigmaB s.view s.cfg s.P && natBindsB L.B && boolBindsB L.B && boolNPB L.E L.B) = true
  ops : OpsAt L.E hE L.B
  fo : foChecksB 300 L.E hE L.B = true
  types : EraseProof.Machine.Iface2.opTypesB 300 L.E hE L.B = true

end Middle.ComposeK.Iface18
