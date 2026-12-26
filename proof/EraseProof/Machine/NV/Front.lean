import EraseProof.Machine.NV.Progs
import EraseProof.Machine.FrontD

/-!
# The front end as a function of the view, the configuration and the main term

The front end `frontM p` maps a program `p` to a λ□ program. It reads only the view, the
configuration and the main term of `p`: `frontMDOf` is the same function of these three arguments,
and `frontM_eq` states the equality. So the kernel can evaluate the front end without the other
fields of `p`. `frontMOf` is the variant with the eraser `erasePure` in place of `erasePureD`.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv
open Pipeline Pipeline.Spec LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N AsmNat

namespace EraseProof.Machine.NV

/-- The front end with the eraser `erasePure`, as a function of the view, the configuration and the
main term. -/
def frontMOf (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except EraseError LProg :=
  match collectDepsMachine view cfg e with
  | .error err => .error err
  | .ok decls => match erasePure view cfg decls e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

theorem frontMP_eq (p : FrontProg) : frontMP p = frontMOf p.view p.cfg p.e := rfl

/-- The front end with the eraser `erasePureD`, as a function of the view, the configuration and the
main term. -/
def frontMDOf (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except EraseError LProg :=
  match collectDepsMachine view cfg e with
  | .error err => .error err
  | .ok decls => match erasePureD view cfg decls e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

theorem frontMD_eq (p : FrontProg) : frontMD p = frontMDOf p.view p.cfg p.e := rfl

/-- `frontM` is `frontMDOf` at the program's view,
configuration and main term. -/
theorem frontM_eq (p : FrontProg) : frontM p = frontMDOf p.view p.cfg p.e := rfl

/-- The run succeeds, and the checks of `WfLB` hold of its output. -/
def wfRunB (r : Except EraseError LProg) : Bool :=
  match r with
  | .ok q => Middle.LBoxNat.frontCheckS q && natChecks q.1 q.2
  | .error _ => false

theorem wfRun_of_B {r : Except EraseError LProg} (h : wfRunB r = true) :
    ∃ q, r = .ok q ∧ WfLB q := by
  unfold wfRunB at h
  split at h
  · rename_i q
    simp only [Bool.and_eq_true] at h
    exact ⟨q, rfl, wfLB_of_checks h.1 h.2⟩
  · cases h

/-- The run succeeds with a λ□ environment that declares the axiom `c` and no constructor `1`
(`true`) of `Bool`. -/
def axFailB (c : Name) (r : Except EraseError LProg) : Bool :=
  match r with
  | .ok q => (match lookupConst q.1 (toKername c) with
      | some ⟨none⟩ => true
      | _ => false) && (lookupCtor q.1 boolInd 1).isNone
  | .error _ => false

/-- **`AxResOK` fails** where the axiom `Nat.beq` or `Nat.ble` is declared without `Bool`: the
realizer's result `true` of `Nat.beq 0 0` (`Nat.ble 0 0`) asks for `Bool`'s constructor `1`. -/
theorem not_axResOK_of {L : GlobalDeclarations} {c : Name} (hc : c = ``Nat.beq ∨ c = ``Nat.ble)
    (hax : lookupConst L (toKername c) = some ⟨none⟩) (hb : lookupCtor L boolInd 1 = none) :
    ¬ G0.N.AxResOK L := by
  intro h
  rcases hc with rfl | rfl
  · obtain ⟨mib, oib, cb, hl, -⟩ := h _ opBeq hax rfl ([0, 0] : List Nat) rfl
    exact absurd (hb ▸ (hl : lookupCtor L boolInd 1 = _)) (by simp)
  · obtain ⟨mib, oib, cb, hl, -⟩ := h _ opBle hax rfl ([0, 0] : List Nat) rfl
    exact absurd (hb ▸ (hl : lookupCtor L boolInd 1 = _)) (by simp)

theorem axFail_of_B {c : Name} (hc : c = ``Nat.beq ∨ c = ``Nat.ble)
    {r : Except EraseError LProg} (h : axFailB c r = true) :
    ∃ q, r = .ok q ∧ ¬ WfLB q := by
  unfold axFailB at h
  split at h
  · rename_i q
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨q, rfl, fun hw => not_axResOK_of hc ?_ h2 hw.axRes⟩
    split at h1
    · rename_i hl; exact hl
    · cases h1
  · cases h

/-! ## `frontM` -/

/-- **`5`**: `frontM` succeeds and `WfLB` holds (kernel). -/
theorem fiveWfB : wfRunB (frontMOf allS.view cfgK eFive) = true := by decide +kernel

/-- **`2 ^ 62 + 1`**: `frontM` succeeds and `WfLB` holds (kernel). -/
theorem bigWfB : wfRunB (frontMOf allS.view cfgK eBig) = true := by decide +kernel

/-- **`k1nvCases 3`**: `frontM` succeeds and `WfLB` holds (kernel). -/
theorem casesWfB : wfRunB (frontMOf casesS.view cfgK eCases) = true := by decide +kernel

/-- **`k1nvRec 2`**: `frontM` succeeds and `WfLB` holds (kernel). -/
theorem recWfB : wfRunB (frontMOf recS.view cfgK eRec) = true := by decide +kernel

/-- **`Nat.ble 1 2`**: `frontM` succeeds, its λ□ environment declares `Nat.ble` and not `Bool`
(kernel). -/
theorem bleFailB : axFailB ``Nat.ble (frontMOf bleS'.view cfgK eBle) = true := by decide +kernel

/-- **`k1all 2`** (the program): `frontM` succeeds, its λ□ environment declares `Nat.beq`
and not `Bool` (kernel). -/
theorem allFailB : axFailB ``Nat.beq (frontMOf allS.view cfgK allS.e) = true := by decide +kernel

/-! ## `frontMD` -/

theorem fiveWfDB : wfRunB (frontMDOf allS.view cfgK eFive) = true := by decide +kernel

theorem bigWfDB : wfRunB (frontMDOf allS.view cfgK eBig) = true := by decide +kernel

theorem casesWfDB : wfRunB (frontMDOf casesS.view cfgK eCases) = true := by decide +kernel

theorem recWfDB : wfRunB (frontMDOf recS.view cfgK eRec) = true := by decide +kernel

theorem bleWfDB : wfRunB (frontMDOf bleS'.view cfgK eBle) = true := by decide +kernel

theorem allWfDB : wfRunB (frontMDOf allS.view cfgK allS.e) = true := by decide +kernel

end EraseProof.Machine.NV
