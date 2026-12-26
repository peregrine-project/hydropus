import EraseProof.Spec
import Metalean.Checker.Acceleration.Literal

/-!
# Kernel-reducible tests of Metalean's `Nat.sig` and `Bool.sig`

Metalean derives `DecidableEq IndSig`; its instance compares the function-valued fields
(`nindices`, `nctors`, `ctors`) and does not reduce in the kernel, so a check that decides
`ι = Nat.sig` by it is not evaluated by `decide +kernel` (it is by compiled code).
`natSig? ι` and `boolSig? ι` compare the fields at their finitely many arguments and return the
equation as a proof.

Counterpart: none.
-/

open Metalean (IndSig CtorSig)

namespace EraseProof.MachineEnv

/-- A constructor signature without fields. -/
def ctor00? (c : CtorSig 1) : Option (PLift (c = Metalean.Nat.zero.sig)) :=
  match c with
  | ⟨0, 0, ra, rt⟩ => some ⟨by
      have h1 : ra = ![] := funext fun i => i.elim0
      have h2 : rt = ![] := funext fun i => i.elim0
      subst h1 h2
      rfl⟩
  | _ => none

/-- The signature of `Nat.succ`: one recursive field of arity `0`. -/
def ctorSucc? (c : CtorSig 1) : Option (PLift (c = Metalean.Nat.succ.sig)) :=
  match c with
  | ⟨0, 1, ra, rt⟩ =>
    if h : ra 0 = 0 then some ⟨by
      have h1 : ra = ![0] := funext fun i => by
        have : i = 0 := Fin.ext (by omega)
        subst this
        exact h
      have h2 : rt = ![0] := funext fun i => Subsingleton.elim _ _
      subst h1 h2
      rfl⟩
    else none
  | _ => none

/-- **`ι = Nat.sig`**, decided by the fields. -/
def natSig? (ι : IndSig) : Option (PLift (ι = Metalean.Nat.sig)) :=
  match ι with
  | ⟨0, 0, 1, ni, nc, cs⟩ =>
    if hi : ni 0 = 0 then
      if hc : nc 0 = 2 then
        match ctor00? (cs 0 (Fin.cast hc.symm 0)), ctorSucc? (cs 0 (Fin.cast hc.symm 1)) with
        | some ⟨h0⟩, some ⟨h1⟩ => some ⟨by
            have e1 : ni = fun _ => 0 := funext fun s => by
              have : s = 0 := Fin.ext (by omega)
              subst this
              exact hi
            have e2 : nc = fun _ => 2 := funext fun s => by
              have : s = 0 := Fin.ext (by omega)
              subst this
              exact hc
            subst e1 e2
            refine congrArg (IndSig.mk 0 0 1 (fun _ => 0) (fun _ => 2))
              (funext fun s => funext fun c => ?_)
            obtain rfl : s = 0 := Subsingleton.elim _ _
            match c with
            | ⟨0, _⟩ => exact h0
            | ⟨1, _⟩ => exact h1
            | ⟨k + 2, hk⟩ => exact absurd hk (by simp)⟩
        | _, _ => none
      else none
    else none
  | _ => none

/-- **`ι = Bool.sig`**, decided by the fields. -/
def boolSig? (ι : IndSig) : Option (PLift (ι = Metalean.Bool.sig)) :=
  match ι with
  | ⟨0, 0, 1, ni, nc, cs⟩ =>
    if hi : ni 0 = 0 then
      if hc : nc 0 = 2 then
        match ctor00? (cs 0 (Fin.cast hc.symm 0)), ctor00? (cs 0 (Fin.cast hc.symm 1)) with
        | some ⟨h0⟩, some ⟨h1⟩ => some ⟨by
            have e1 : ni = fun _ => 0 := funext fun s => by
              have : s = 0 := Fin.ext (by omega)
              subst this
              exact hi
            have e2 : nc = fun _ => 2 := funext fun s => by
              have : s = 0 := Fin.ext (by omega)
              subst this
              exact hc
            subst e1 e2
            refine congrArg (IndSig.mk 0 0 1 (fun _ => 0) (fun _ => 2))
              (funext fun s => funext fun c => ?_)
            obtain rfl : s = 0 := Subsingleton.elim _ _
            match c with
            | ⟨0, _⟩ => exact h0
            | ⟨1, _⟩ => exact h1
            | ⟨k + 2, hk⟩ => exact absurd hk (by simp)⟩
        | _, _ => none
      else none
    else none
  | _ => none

/-! ## Heads by position -/

theorem position_lt {ζ : Metalean.Sigs} {sig : Metalean.Sig} (η : Metalean.Head ζ sig) :
    η.position < ζ.length := by
  induction η with
  | here => simp [Metalean.Head.position, Metalean.Sigs.length]
  | there η ih => simp only [Metalean.Head.position, Metalean.Sigs.length]; omega

/-- Two heads at the same position are equal (their signatures too). -/
theorem position_inj {ζ : Metalean.Sigs} {s₁ s₂ : Metalean.Sig} (η₁ : Metalean.Head ζ s₁)
    (η₂ : Metalean.Head ζ s₂) (h : η₁.position = η₂.position) : s₁ = s₂ ∧ HEq η₁ η₂ := by
  induction η₁ with
  | here =>
    cases η₂ with
    | here => exact ⟨rfl, HEq.rfl⟩
    | there η =>
      have := position_lt η
      simp only [Metalean.Head.position] at h
      omega
  | there η₁ ih =>
    cases η₂ with
    | here =>
      have := position_lt η₁
      simp only [Metalean.Head.position] at h
      omega
    | there η =>
      obtain ⟨rfl, he⟩ := ih η h
      cases he
      exact ⟨rfl, HEq.rfl⟩

end EraseProof.MachineEnv
