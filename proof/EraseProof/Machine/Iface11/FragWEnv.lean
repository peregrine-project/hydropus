import EraseProof.Machine.Iface11.FragW
import EraseProof.Machine.NV.Progs

/-!
# `MutEnvMRA` at the fragment `QW` from checks

`MutEnvMRA` collects what the traversal needs of the declarations it reads: injective kernames, the
pre-definitions, and that types and values lie in the fragment. `mutEnvWB` is a Boolean check on a
closure of declarations, the conjunction of `Iface8.preConstsAB`, `preReadWB` and `readQWB`.
`mutEnvMRA_of_WB`: with injective kernames and `PreDefsOK`, the check implies `MutEnvMRA` at the
fragment `QW`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface11

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame
  EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Iface9
  EraseProof.Machine.Iface10

-- `RecFlag` has a default instance and the lemmas are for every instance.
set_option linter.concreteInstances false

section
variable [RecFlag] {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

/-! ## `MutEnvMRA` at `QW` from checks -/

/-- The check of `MutEnvMRA.readQ` at `QW`. -/
def readQWB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => axNameB view cfg decls ci.name ||
    (fragQWB view cfg decls ci.type && (Iface8.valuesReadB view cfg decls ci).all (fragQWB view cfg decls))

/-- The check of `MutEnvMRA.preRead` at `QW`. -/
def preReadWB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => axNameB view cfg decls ci.name ||
    match preDef? view cfg ci with
    | some p => !(EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone ||
        (Iface7.constsInB (fun c => (findDecl decls c).isSome) p && Iface8.fvarFreeB p &&
          fragQWB view cfg decls p && Iface8.mfB cfg p)
    | none => true

/-- The three checks of `MutEnvMRA` at `QW`. -/
def mutEnvWB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  Iface8.preConstsAB decls view cfg && preReadWB view cfg decls && readQWB view cfg decls

/-- **`MutEnvMRA` at `QW` from the closure facts and the checks**.
Counterpart: none. -/
theorem mutEnvMRA_of_WB {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} (hinj : KernameInj decls) (hpre : PreDefsB E B view cfg P)
    (h : mutEnvWB view cfg decls = true) :
    Iface8.MutEnvMRA E B P decls view cfg (QW view cfg decls) := by
  simp only [mutEnvWB, Bool.and_eq_true] at h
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

set_option maxHeartbeats 0 in
/-- **The checks of `MutEnvMRA` at `QW` hold on the closure of `k1nvCases 3`** (kernel
evaluation). Counterpart: none. -/
theorem frontCasesQW :
    (match collectDepsMachine NV.casesS.view NV.casesS.cfg NV.casesS.e with
      | .ok D => mutEnvWB NV.casesS.view NV.casesS.cfg D
      | .error _ => false) = true := by
  decide +kernel

/-- **`MutEnvMRA` at `QW` on the closure of `k1nvCases 3`**, from `frontCasesQW` and
`mutEnvMRA_of_WB`. Counterpart: none. -/
theorem mutEnvMRA_casesS {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P D : List ConstantInfo}
    (hD : collectDepsMachine NV.casesS.view NV.casesS.cfg NV.casesS.e = .ok D)
    (hinj : KernameInj D) (hpre : PreDefsB E B NV.casesS.view NV.casesS.cfg P) :
    Iface8.MutEnvMRA E B P D NV.casesS.view NV.casesS.cfg (QW NV.casesS.view NV.casesS.cfg D) := by
  have hk := frontCasesQW
  rw [hD] at hk
  exact mutEnvMRA_of_WB hinj hpre hk

end EraseProof.Machine.Iface11
