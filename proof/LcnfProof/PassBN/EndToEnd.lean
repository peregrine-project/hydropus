import LcnfProof.PassBN.GuardedD
import LcnfProof.PassBN.FuelS
import LcnfProof.PassBN.InstanceHub

/-!
# λ□ to λpure with `Nat` primitives

`lbox_to_pure_nat`: a closed λ□ program that evaluates under `LBEvalS RNatS defaultFlags` (hence
under `LBEvalD RNat`, `LBEvalS.toRNat`) and satisfies the syntactic conditions
(`satT`, `wfix`, closed bodies, `SatL`, `AxNoBody`, `AxResOK`; all decidable, `natChecks`) is
compiled by pass B under `inputCheck` to a λpure program that evaluates to a value related to a
λ□env representation of the λ□ result; on a number `enc x`, to `num x` (`lbox_to_pure_nat_num`).
The step λ□ → λ□env is `G0.N.lbox_env_correct_nat`; the step λ□env → λpure is
`PassB.N.passB_correct3`. The instances discharge every hypothesis by kernel runs.
-/

open Lean EraseProof LcnfProof.LBEnv LcnfProof.Impure LcnfProof.PassB AsmNat LcnfProof.Sim
open NaturalModel.LBEvalFuel (bodiesClosedB bodiesClosed_of_B)
open LcnfProof.LBEnv.G0.N (AxNoBody AxResOK simG lbox_env_correct_nat)

namespace LcnfProof.PassB.N

/-! ## Decidable side conditions -/

def satLB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => satT b
      | none => true
    | .inductiveDecl _ => true

theorem satL_of_B {lenv : GlobalDeclarations} (h : satLB lenv = true) : SatL lenv := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  split at hl
  · rename_i k cb' hf
    cases hl
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp h _ hm
    simpa [hb] using this
  · cases hl

def axNoBodyB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body with
      | some _ => (natOpOf e.1).isNone
      | none => true
    | .inductiveDecl _ => true

theorem axNoBody_of_B {lenv : GlobalDeclarations} (h : axNoBodyB lenv = true) : AxNoBody lenv := by
  intro c hn d hl
  unfold lookupConst at hl
  split at hl
  · rename_i k cb' hf
    cases hl
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [beq_iff_eq] at hk
    subst hk
    have := List.all_eq_true.mp h _ hm
    cases hb : d.cst_body with
    | none => rfl
    | some b =>
      simp only [hb] at this
      rw [Option.isNone_iff_eq_none] at this
      simp [this] at hn
  · cases hl

/-- The kind of result of an operation: `0` a number, `1` a `Bool`, `2` a `Decidable`. -/
def kindOf (op : NatOp) : Nat :=
  if op.name == ``Nat.beq || op.name == ``Nat.ble || op.name == ``Nat.blt then 1
  else if op.name == ``Nat.decEq || op.name == ``Nat.decLt || op.name == ``Nat.decLe ||
    uDecNames.contains op.name then 2
  else 0

theorem kind_uNat {n : Name} (hn : n ∈ uNatNames) :
    (n == ``Nat.beq || n == ``Nat.ble || n == ``Nat.blt) = false ∧
      (n == ``Nat.decEq || n == ``Nat.decLt || n == ``Nat.decLe || uDecNames.contains n) = false := by
  revert n hn; decide

theorem kind_uDec {n : Name} (hn : n ∈ uDecNames) :
    (n == ``Nat.beq || n == ``Nat.ble || n == ``Nat.blt) = false ∧
      (n == ``Nat.decEq || n == ``Nat.decLt || n == ``Nat.decLe || uDecNames.contains n) = true := by
  revert n hn; decide

theorem f_kind : ∀ op ∈ natOps, ∀ xs : List Nat, xs.length = op.ar →
    (kindOf op = 0 → ∃ n, op.f xs = .nat n) ∧ (kindOf op = 1 → ∃ b, op.f xs = .bool b) ∧
      (kindOf op = 2 → ∃ b, op.f xs = .dec b) := by
  intro op hop xs hl
  rcases natOps_mem hop with hop | hop
  swap
  · rcases uintOps_shape hop with ⟨n, g, rfl, hn⟩ | ⟨n, g, rfl, hn⟩ | ⟨n, g, rfl, hn⟩
    · have hk : kindOf (opU2 n g) = 0 := by
        simp only [kindOf, opU2_name, (kind_uNat hn).1, (kind_uNat hn).2]; rfl
      refine ⟨fun _ => opU2_f n g xs, fun h => ?_, fun h => ?_⟩ <;> rw [hk] at h <;> cases h
    · have hk : kindOf (opU1 n g) = 0 := by
        simp only [kindOf, opU1_name, (kind_uNat hn).1, (kind_uNat hn).2]; rfl
      refine ⟨fun _ => opU1_f n g xs, fun h => ?_, fun h => ?_⟩ <;> rw [hk] at h <;> cases h
    · have hk : kindOf (opUD n g) = 2 := by
        simp only [kindOf, opUD_name, (kind_uDec hn).1, (kind_uDec hn).2]; rfl
      refine ⟨fun h => ?_, fun h => ?_, fun _ => opUD_f n g hl⟩ <;> rw [hk] at h <;> cases h
  simp only [natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;>
    first
    | (exact absurd hk (by decide))
    | (rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;>
       simp_all [opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand, opLor, opXor,
        opShiftLeft, opShiftRight, opPred, opSucc, opLog2, opBeq, opBle, opBlt, opDecEq, opDecLt,
        opDecLe, op1, op2])

theorem kindOf_cases (op : NatOp) : kindOf op = 0 ∨ kindOf op = 1 ∨ kindOf op = 2 := by
  unfold kindOf
  split
  · simp
  · split <;> simp

/-- The constructors that the results of an operation need. -/
def opOK (lenv : GlobalDeclarations) (op : NatOp) : Bool :=
  if kindOf op = 1 then resOKB lenv (.bool true) && resOKB lenv (.bool false)
  else if kindOf op = 2 then resOKB lenv (.dec true) && resOKB lenv (.dec false)
  else true

def axResOKB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body, natOpOf e.1 with
      | none, some op => opOK lenv op
      | _, _ => true
    | .inductiveDecl _ => true

theorem axResOK_of_B {lenv : GlobalDeclarations} (h : axResOKB lenv = true) : AxResOK lenv := by
  intro c op hl hop xs hxs
  unfold lookupConst at hl
  split at hl
  · rename_i k cb' hf
    cases hl
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [beq_iff_eq] at hk
    subst hk
    have hok := List.all_eq_true.mp h _ hm
    simp only [hop] at hok
    have hmem := natOpOf_mem hop
    obtain ⟨k0, k1, k2⟩ := f_kind op hmem xs hxs
    unfold opOK at hok
    rcases kindOf_cases op with hkd | hkd | hkd
    · obtain ⟨n, hn⟩ := k0 hkd
      rw [hn]
      trivial
    · rw [if_pos hkd] at hok
      obtain ⟨b, hb⟩ := k1 hkd
      rw [hb]
      simp only [Bool.and_eq_true] at hok
      cases b
      · exact resOKB_sound hok.2
      · exact resOKB_sound hok.1
    · rw [if_neg (by omega), if_pos hkd] at hok
      obtain ⟨b, hb⟩ := k2 hkd
      rw [hb]
      simp only [Bool.and_eq_true] at hok
      cases b
      · exact resOKB_sound hok.2
      · exact resOKB_sound hok.1
  · cases hl

/-- The side conditions of `lbox_to_pure_nat` as one Boolean. -/
def natChecks (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  closedn 0 t && G0.wfix t && satT t && bodiesClosedB lenv && G0.lenvWfixB lenv && satLB lenv &&
    axNoBodyB lenv && axResOKB lenv && inputCheck lenv t

/-! ## The theorem -/

/-- `lbox_env_correct_nat` with `SatV` of the result. -/
theorem lbox_env_correct_natS {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv)
    (hwl : G0.LenvWfix lenv) (hsl : SatL lenv) (hax : AxNoBody lenv) (hres : AxResOK lenv)
    {t v : LBTerm} (h : LBEvalS RNatS defaultFlags lenv t v) (hc : closedn 0 t = true)
    (hw : G0.wfix t = true) (hs : satT t = true) :
    ∃ rv, EvalEnv lenv List.nil t rv ∧ G0.ReprG rv v ∧ SatV rv :=
  (simG hcl hwl hsl hax hres h).1 List.nil List.nil t .nil (by simp) hc hw hs (by simp [substl])

/-- **λ□ to λpure with `Nat` primitives.** -/
theorem lbox_to_pure_nat {lenv : GlobalDeclarations} {t v : LBTerm} {out : PassBOut}
    (h : LBEvalS RNatS defaultFlags lenv t v) (hk : natChecks lenv t = true)
    (hout : passBOut lenv t = .ok out) :
    LBEvalD RNat defaultFlags lenv t v ∧
    ∃ n w rv, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      G0.ReprG rv v ∧ W lenv (originOf out) rv w := by
  simp only [natChecks, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, hb⟩, hwl⟩, hsl⟩, hax⟩, hres⟩, hin⟩ := hk
  obtain ⟨rv, d, r⟩ := lbox_env_correct_nat (bodiesClosed_of_B hb) (G0.lenvWfix_of_B hwl)
    (satL_of_B hsl) (axNoBody_of_B hax) (axResOK_of_B hres) h hc hw hs
  exact ⟨h.toRNat, lbox_to_pure h.toRNat ⟨rv, d, r⟩ hout hin⟩

/-- On a number: the λpure program returns `num x` when the λ□ result is `enc x`. -/
theorem lbox_to_pure_nat_num {lenv : GlobalDeclarations} {t : LBTerm} {x : Nat} {out : PassBOut}
    (h : LBEvalS RNatS defaultFlags lenv t (enc x)) (hk : natChecks lenv t = true)
    (hout : passBOut lenv t = .ok out) :
    LBEvalD RNat defaultFlags lenv t (enc x) ∧
    ∃ n, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok (.num x) := by
  simp only [natChecks, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, hb⟩, hwl⟩, hsl⟩, hax⟩, hres⟩, hin⟩ := hk
  obtain ⟨rv, d, r, s⟩ := lbox_env_correct_natS (bodiesClosed_of_B hb) (G0.lenvWfix_of_B hwl)
    (satL_of_B hsl) (axNoBody_of_B hax) (axResOK_of_B hres) h hc hw hs
  have hd := LcnfProof.LBEnv.G0.N.decV_of_decS r s (decS_enc x)
  exact ⟨h.toRNat, lbox_to_pure_num h.toRNat ⟨rv, d, hd⟩ hout hin⟩

/-! ## Instances -/

namespace Instance

open AsmNat.NonVacuity

theorem evS1 : evalS RNatS 10 L1 T1 = some (enc v1) := by krfl
theorem evS2 : evalS RNatS 20 L2 T2 = some (enc v2) := by krfl
theorem evSC : evalS RNatS 20 LC TC = some (enc (2 ^ 100 + 2)) := by krfl
theorem evS3 : evalS RNatS 1000 LR3 TR3 = some (enc (2 ^ 70)) := by krfl

theorem chk1 : natChecks L1 T1 = true := by decide +kernel
theorem chk2 : natChecks L2 T2 = true := by decide +kernel
theorem chkC : natChecks LC TC = true := by decide +kernel
theorem chk3 : natChecks LR3 TR3 = true := by decide +kernel

/-- `2 ^ 100 + 1`, from λ□ to λpure with no open hypothesis. -/
theorem e2e1 : LBEvalD RNat defaultFlags L1 T1 (enc v1) ∧
    ∃ n, Impure.evalDecl (progOfDecls out1.decls) n mainName = .ok (.num v1) :=
  lbox_to_pure_nat_num (evalS_sound evS1) chk1 passBOut1

theorem e2e2 : LBEvalD RNat defaultFlags L2 T2 (enc v2) ∧
    ∃ n, Impure.evalDecl (progOfDecls out2.decls) n mainName = .ok (.num v2) :=
  lbox_to_pure_nat_num (evalS_sound evS2) chk2 passBOut2

theorem e2eC : LBEvalD RNat defaultFlags LC TC (enc (2 ^ 100 + 2)) ∧
    ∃ n, Impure.evalDecl (progOfDecls outC.decls) n mainName = .ok (.num (2 ^ 100 + 2)) :=
  lbox_to_pure_nat_num (evalS_sound evSC) chkC passBOutC

theorem e2e3 : LBEvalD RNat defaultFlags LR3 TR3 (enc (2 ^ 70)) ∧
    ∃ n, Impure.evalDecl (progOfDecls out3.decls) n mainName = .ok (.num (2 ^ 70)) :=
  lbox_to_pure_nat_num (evalS_sound evS3) chk3 passBOut3

end Instance

end LcnfProof.PassB.N
