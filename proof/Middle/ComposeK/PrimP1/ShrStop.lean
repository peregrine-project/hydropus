import Middle.ComposeK.PrimP1.CompEq
import Middle.ComposeK.PrimP1.GcdEntry

/-!
# `Nat.shiftRight` with `Nat.div` opaque

`shrEqB` compares `x >>> (n + 1)` with `(x >>> n) / 2` and unfolds `Nat.div`, which needs more than 25 GB in the kernel
at a program that declares both. `shrEqSB st` is the same check with the constants at `st` opaque, as `divJS` is for
`Nat.div` (`DivModStop.lean`); the equation holds for every `st`, since a result of the checker carries its derivation.

Counterpart: `EraseProof.MachineEnv.opEqAt_shr_of_B`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Ctx Sigs Env Expr)
open EraseProof.MachineEnv
open Middle.Prim.Eq (defeqS stopOf ok_of_defeqS)
open Middle.Prim.Comp (okK)

namespace Middle.Prim

variable {ζ : Sigs} {E : Env ζ} {kind kind' : ConstKind}

/-- The three equations of `ShrSchemas`, with the constants at `st` opaque. -/
def shrSchemasS (st : List Nat) (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl nl' : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηD : Head ζ (.const kind' nl'))
    (hD : nl' = 0) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  defeqS st k hE (okK k hE (natG ηN hN) 1) (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (.var 0) &&
  defeqS st k hE (okK k hE (natG ηN hN) 2) (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
    (opG ηD hD (opG ηOp hO (.var 0) (.var 1)) (twoG ηN hN)) &&
  defeqS st k hE (okK k hE (natG ηN hN) 2) (natG ηN hN) (opG ηD hD (.var 0) (.var 1))
    (opG ηD hD (.var 0) (.var 1))

theorem shrSchemas_of_S {st : List Nat} {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηD : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : shrSchemasS st k hE ηN rfl ηD rfl ηOp rfl = true) : ShrSchemas E ηN ηD ηOp := by
  simp only [shrSchemasS, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 := (ok_of_defeqS h0).2
  have d1 := (ok_of_defeqS h1).2
  have d2 := (ok_of_defeqS h2).2
  simp only [natG_eq, zeroG_eq, succG_eq, opG_eq, twoG_eq] at d0 d1 d2
  exact ⟨d0, d1, d2⟩

/-- `shrEqB` with the constants at `st` opaque. -/
def shrEqSB (st : List Nat) (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.shiftRight, B ``Nat, B ``Nat.div with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.const (nl := nl₂) ηD) =>
    if h : nl = 0 then
      if h₂ : nl₂ = 0 then
        match natSig? ι with
        | some ⟨h1⟩ => s.val == 0 && shrSchemasS st k hE ηN h1 ηD h₂ ηOp h
        | none => false
      else false
    else false
  | _, _, _ => false

/-- **The equation of `Nat.shiftRight`** from the check with opaque constants. -/
theorem opEqAt_shr_of_SB {st : List Nat} {k : Nat} {hE : EnvWF E} {B : Binds ζ} (h : shrEqSB st k E hE B = true)
    (hdiv : OpEqAt E B ``Nat.div opDiv) : OpEqAt E B ``Nat.shiftRight opShiftRight := by
  unfold shrEqSB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s kind₂ nl₂ ηD hb hN hD
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i hnl₂
        subst hnl₂
        split at h
        · rename_i h1 _
          subst h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hs, hc⟩ := h
          have e : s = 0 := Fin.ext hs
          subst e
          exact opEqAt_nat hb hN rfl (fun _ _ => rfl) (natOpEq_shr (shrSchemas_of_S hc)
            (natOpEq_of_opEqAt hdiv hD hN rfl (fun _ _ => rfl)))
        · cases h
      · cases h
    · cases h
  · cases h

/-- `Nat.shiftRight`, with some constants opaque in its check. -/
def shrSplitE : OpEntry := ⟨opShiftRight, [opDiv],
  fun E hE B => ∃ st, shrEqSB st 300 E hE B = true,
  fun h hd => h.elim fun _ h => opEqAt_shr_of_SB h (hd opDiv (by simp))⟩

end Middle.Prim
