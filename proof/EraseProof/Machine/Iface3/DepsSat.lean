import Middle.InstSpec.Redirect
import EraseProof.Machine.Trav.M.NoLimbsT
import EraseProof.Machine.Iface3.SatSubst
import EraseProof.Machine.NV.Progs

/-!
# Guarded fixpoints in the stored bodies that the dependency relation reaches

`ErasesDepsMR` relates a λ□ constant to a stored body by two rules: `const` (an erasure
`ErasesDeclMR` of a declaration) and `natRec` (the body `natRecMachineBody`). In both cases
the fixpoints of the body are guarded (`wfix0_of_erasesDepsMR_const`, from
`Trav.M.wfix0_of_erasesDeclM` and `wfix0_natRecMachineBody`), in every environment. This is the field
`lenvWfix` of `WfLB` at the entries of the λ□ environment that the relation reaches from a constant;
entries that the relation does not reach are not covered.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N Pipeline.Spec

namespace EraseProof.Machine.Iface3

/-- The body of the λ□ constant `Nat.rec` of the `.machine` erasure is saturated (kernel).
Counterpart: none. -/
theorem satT_natRecMachineBody (bid : InductiveId) :
    satT (Erasure.natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid) = true := by
  rfl

/-- The fixpoints of the body of the λ□ constant `Nat.rec` of the `.machine` erasure are guarded
(kernel). Counterpart: none. -/
theorem wfix0_natRecMachineBody (bid : InductiveId) :
    LcnfProof.LBEnv.G0.wfix
      (Erasure.natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid) = true := by
  rfl

/-- **The stored body of a λ□ constant reached by `ErasesDepsMR` has guarded fixpoints** (the field
`lenvWfix` of `WfLB` at that entry). Counterpart: none. -/
theorem wfix0_of_erasesDepsMR_const {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {σ : EvalEnv} {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody} {b : LBTerm}
    (h : EraseProof.Machine.ErasesDepsMR E B σ lenv (.const kn))
    (hl : lookupConst lenv kn = some cb) (hb : cb.cst_body = some b) :
    LcnfProof.LBEnv.G0.wfix b = true := by
  cases h with
  | const _ hl' hd _ _ =>
    rw [hl] at hl'
    cases hl'
    exact EraseProof.Machine.Trav.M.wfix0_of_erasesDeclM hd.toM hb
  | natRec hl' _ _ _ _ =>
    rw [hl] at hl'
    cases hl'
    cases hb
    exact wfix0_natRecMachineBody _

/-- Every collected declaration named by a realised operation (`natOpOf`) is axiomatized by the
erasure configuration. Counterpart: none. -/
def RealisedAx (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Prop :=
  ∀ ci ∈ decls, (natOpOf (toKername ci.name)).isSome = true → axiomatized view cfg ci = true

/-- **A realised operation reached by `ErasesDepsMR` has no stored body** (the field `axNoBody` of
`WfLB` at that entry), under `RealisedAx`. Counterpart: none. -/
theorem axNoBody_of_erasesDepsMR_const {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    (hax : RealisedAx view cfg decls)
    (h : EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv (.const kn))
    (hn : (natOpOf kn).isSome = true) (hl : lookupConst lenv kn = some cb) :
    cb.cst_body = none := by
  cases h with
  | const hf hl' hd _ _ =>
    rw [hl] at hl'
    cases hl'
    obtain ⟨hm, hname⟩ := findDecl_eq_some hf
    have ha := hax _ hm (by rw [hname]; exact hn)
    unfold EraseProof.Machine.ErasesDeclMR at hd
    split at hd
    · exact hd
    · rcases hd with ⟨-, hnone⟩ | ⟨hf', -⟩ | ⟨hf', -⟩
      · exact hnone
      · exact absurd ha (by simp [evalEnvOf] at hf'; simp [hf'])
      · exact absurd ha (by simp [evalEnvOf] at hf'; simp [hf'])
  | natRec =>
    exact absurd hn (by decide)

section
open EraseProof.Machine.NV EraseProof.MachineEnv Middle.FrontProg.Inst Middle.FrontProg.Closed EraseProof.Test

end

end EraseProof.Machine.Iface3
