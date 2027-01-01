import EraseProof.Machine.Iface9.FragQ
import EraseProof.Machine.Iface8.DeclsCheck

/-!
# A Boolean test for axiomatized names

`axNameB decls c` tests whether the declaration of `c` in `decls` is axiomatized. `axNameB_false`:
the test is `false` when `c` is not in `AxNames`, the set of names that `MutEnvMRA`
(`Iface8/MutEnvA.lean`) exempts.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed

namespace EraseProof.Machine.Iface9

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M

/-- Whether the declaration of a name is axiomatized (`AxNames` as a test). -/
def axNameB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name) : Bool :=
  match findDecl decls c with
  | some ci => axiomatized view cfg ci
  | none => false

/-- The check of `MutEnvMRA.readQ` at `QF`. -/
def readQAB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => axNameB view cfg decls ci.name ||
    (fragQB decls ci.type && (Iface8.valuesReadB view cfg decls ci).all (fragQB decls))

/-- The check of `MutEnvMRA.preRead` at `QF`. -/
def preReadAB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => axNameB view cfg decls ci.name ||
    match preDef? view cfg ci with
    | some p => !(EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone ||
        (Iface7.constsInB (fun c => (findDecl decls c).isSome) p && Iface8.fvarFreeB p &&
          fragQB decls p && Iface8.mfB cfg p)
    | none => true

/-- The three checks of `MutEnvMRA` at `QF`. -/
def mutEnvAB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  Iface8.preConstsAB decls view cfg && preReadAB view cfg decls && readQAB view cfg decls

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

theorem axNameB_false {c : Name} (h : ¬ Iface8.AxNames view cfg decls c) :
    axNameB view cfg decls c = false := by
  unfold axNameB
  split
  · rename_i ci hci
    cases hax : axiomatized view cfg ci
    · rfl
    · exact absurd ⟨ci, hci, hax⟩ h
  · rfl

/-- **`MutEnvMRA` at the fragment from the closure facts and the checks.** Counterpart: none. -/
theorem mutEnvMRA_of_B (hinj : KernameInj decls) (hpre : PreDefsB E B view cfg P)
    (h : mutEnvAB view cfg decls = true) : Iface8.MutEnvMRA E B P decls view cfg (QF decls) := by
  simp only [mutEnvAB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨hinj, hpre, Iface8.preConstsA_of_B h1, fun ci hci hn p hp hcs => ?_,
    fun ci hci hn x hx hrd => ?_⟩
  · have h := List.all_eq_true.1 h2 ci hci
    simp only [axNameB_false hn, Bool.false_or, hp, hcs, Bool.not_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    exact ⟨Iface8.constsIn_of_B ha, Iface8.fvarsIn_of_B hb, hc, Iface8.mf_of_B hd⟩
  · have h := List.all_eq_true.1 h3 ci hci
    simp only [axNameB_false hn, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    rcases Iface8.readExpr_casesP hx hrd with rfl | hm
    · exact h.1
    · exact h.2 x hm

end

end EraseProof.Machine.Iface9
