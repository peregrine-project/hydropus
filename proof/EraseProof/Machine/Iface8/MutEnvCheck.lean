import EraseProof.Machine.CollectMProof
import EraseProof.Machine.Trav.M.Mutual
import EraseProof.Machine.Iface8.DeclsCheck

/-!
# The mutual-environment conditions from the closure facts, the front facts and the fragment parts

The conditions on the environment of the mutual declarations (the bundles' field `hM`, with a set
`X` of exempted names and a fragment test `Q`) have five parts:
`KernameInj decls` (a closure fact of `collectDepsMachine_spec`), `PreDefsOK` of the program
(`FrontHyp`), the constants of the compiled pre-definitions in the closure (`preConsts`), and the
fragment parts `preRead`, `readQ`. `collectDepsMachine_spec` gives `preConsts` at the
declarations the configuration does not axiomatize; `preAxB` checks that no axiomatized
declaration of the closure has a compiled pre-definition. `mutEnvMR_of`: the conditions from these
and the fragment parts.

On the closures of `Nat.ble 1 2` and `k1ops 2` the axiomatized operations of
`natMachineDeps` have compiled pre-definitions (their `_unsafe_rec` companions under
`structural := .unsafeRec`) whose constants are outside the closure, so `preAxB` is false there and
the conditions at `X := ∅` (the bundles' `hM`) are false (`not_mutEnvMR_ble`, `not_mutEnvMR_ops`, kernel
evaluation of `preConstsB`): `preConsts` and `preRead` should exempt the axiomatized declarations,
whose values and pre-definitions the traversal does not read.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M

/-- **No axiomatized declaration of the closure has a compiled pre-definition.** Counterpart:
none. -/
def preAxB (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Bool :=
  decls.all fun ci => !(axiomatized view cfg ci) || (preDef? view cfg ci).isNone

/-- **The mutual-environment conditions from the closure facts, `PreDefsOK`, the check `preAxB` and
the fragment parts.** Counterpart: none. -/
theorem mutEnvMR_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {X : Name → Prop}
    {Q : Lean.Expr → Prop} (hinj : KernameInj decls) (hpre : PreDefsOK E B view cfg P)
    (hcons : ∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      axiomatized view cfg ci = false → ConstsIn (SibIn decls) pre)
    (hchk : preAxB decls view cfg = true)
    (hpreRead : ∀ ci ∈ decls, ¬ X ci.name → ∀ p, preDef? view cfg ci = some p →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      ConstsIn (fun c => (findDecl decls c).isSome) p ∧ FVarsIn (fun _ => False) p ∧ Q p ∧
        FrameM.MachineFreeM cfg p)
    (hreadQ : ∀ ci ∈ decls, ¬ X ci.name → ∀ x, ReadExpr decls ci x → Q x) :
    MutEnvMR E B P decls view cfg X Q := by
  refine ⟨hinj, hpre, fun ci hci p hp hcs => ?_, hpreRead, hreadQ⟩
  have hax : axiomatized view cfg ci = false := by
    simp only [preAxB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at hchk
    rcases hchk ci hci with h | h
    · exact h
    · rw [hp] at h
      cases h
  exact NonRec.ConstsIn_mono (fun c h => h.1) (hcons ci hci p hp hcs hax)

/-- The check of the field `preConsts` of the mutual-environment conditions: the constants of every compiled pre-definition of the closure
(of a declaration that is no recognized `casesOn`) are in the closure. -/
def preConstsB (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Bool :=
  decls.all fun ci => match preDef? view cfg ci with
    | some p => !(EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone ||
        Iface7.constsInB (fun c => (findDecl decls c).isSome) p
    | none => true

/-- The field `preConsts` of the mutual-environment conditions gives its check. Counterpart: none. -/
theorem preConstsB_of {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (h : ∀ ci ∈ decls, ∀ p, preDef? view cfg ci = some p →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      ConstsIn (fun c => (findDecl decls c).isSome) p) :
    preConstsB decls view cfg = true := by
  simp only [preConstsB, List.all_eq_true]
  intro ci hci
  split
  · rename_i p hp
    cases hcs : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      exact Iface7.constsInB_of (h ci hci p hp hcs)
  · rfl

/-- The check at the closure of a front source: `preConstsB` is false there. -/
def frontPreConstsFalseB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => !preConstsB D s.view s.cfg
  | .error _ => false

set_option maxHeartbeats 0 in
/-- **`preConstsB` is false at the front source of `Nat.ble 1 2`** (kernel evaluation).
Counterpart: none. -/
theorem frontPreConstsFalse_ble : frontPreConstsFalseB bleS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **`preConstsB` is false at the front source of `k1ops 2`** (kernel evaluation). Counterpart:
none. -/
theorem frontPreConstsFalse_ops : frontPreConstsFalseB opsS = true := by decide +kernel

/-- **The mutual-environment conditions at `X := ∅` are false on the closure of `Nat.ble 1 2`**: the
axiomatized operations `Nat.add`, `Nat.sub`, `Nat.beq`, `Nat.shiftLeft`, `Nat.ble` of the closure
have compiled pre-definitions (`_unsafe_rec` companions, `structural := .unsafeRec`) whose
constants are outside the closure, and `preConsts` does not exempt axiomatized declarations
(kernel evaluation of `preConstsB`). Counterpart: none. -/
theorem not_mutEnvMR_ble {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {Q : Lean.Expr → Prop} (D : List ConstantInfo)
    (hD : collectDepsMachine bleS.view bleS.cfg bleS.e = .ok D) :
    ¬ MutEnvMR E B P D bleS.view bleS.cfg (fun _ => False) Q := by
  intro hM
  have h := frontPreConstsFalse_ble
  simp only [frontPreConstsFalseB, hD, preConstsB_of hM.preConsts] at h
  cases h

/-- **The mutual-environment conditions at `X := ∅` are false on the closure of `k1ops 2`** (as `not_mutEnvMR_ble`).
Counterpart: none. -/
theorem not_mutEnvMR_ops {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {Q : Lean.Expr → Prop} (D : List ConstantInfo)
    (hD : collectDepsMachine opsS.view opsS.cfg opsS.e = .ok D) :
    ¬ MutEnvMR E B P D opsS.view opsS.cfg (fun _ => False) Q := by
  intro hM
  have h := frontPreConstsFalse_ops
  simp only [frontPreConstsFalseB, hD, preConstsB_of hM.preConsts] at h
  cases h

end EraseProof.Machine.Iface8
