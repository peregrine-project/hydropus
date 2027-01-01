import Middle.Feat.UInt.Lcnf

/-!
# The LCNF front for the primitives, of any arity

`primTbl`: the fixed-width operations (`uintOps`) and the linked kernels (`natOpsK`) as one table of
the LCNF front, read off the table of the kernel front, so both fronts use one table. An entry is a
name, an arity and a function on a list of first-order values. A saturated call of an entry is a call
of the primitive; an application to fewer arguments is a closure, as for every other function. Neither
the front nor the proofs here distinguish arities.

* `tableOk_primTbl`: `primTbl` satisfies `TableOk`;
* `checked_correct_prim`: **the LCNF front for programs with these primitives**, with the decidable
  hypotheses of `checkAllT primTbl`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF AsmNat LcnfProof.PassB.N
open LcnfProof (Val Prog builtinNames readback)
open LcnfProof.Sim LcnfProof.Sim.Adequacy LcnfProof.Checked
open Middle.MachineFrag Middle.Feat.Array Middle.Feat.UInt

namespace Middle.Feat.Prim

/-- The operations of `natOps` that are no `Nat` builtins: the fixed-width ones and the kernels. -/
def primOps : List NatOp := uintOps ++ natOpsK

theorem primOps_natOps {op : NatOp} (h : op ∈ primOps) : op ∈ natOps := by
  rw [natOps, List.append_assoc]
  exact List.mem_append_right _ h

/-- **The primitives as a table of the LCNF front**, by Lean name, arity and function. -/
def primTbl : OpTable := primOps.map fun op => (op.name, op.ar, opFV op)

theorem primTbl_kn_nodup : (primTbl.map fun e => toKername e.1).Nodup := by
  have h := natOps_kn_nodup
  rw [natOps, List.append_assoc, List.map_append] at h
  simpa [primTbl, primOps, List.map_map, Function.comp_def] using (List.nodup_append.mp h).2.1

/-- No primitive is a `Nat` builtin of the LCNF front, nor `Nat.succ`. -/
theorem primTbl_disjoint : (builtinNames.all fun c =>
    (primTbl.find? fun e => e.1 == c).isNone &&
      (primTbl.find? fun e => toKername e.1 == toKername c).isNone) = true := by
  decide

/-- **The table of the primitives satisfies `TableOk`.** -/
theorem tableOk_primTbl : TableOk primTbl where
  ar_pos := by
    intro e he
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp he
    exact natOps_ar_pos op (primOps_natOps hop)
  table := by
    intro e he
    simp only [tblOf]
    rw [find?_key_of_nodup (fun e => toKername e.1) primTbl_kn_nodup he]
    rfl
  nat := by
    intro c hc
    have h := List.all_eq_true.mp primTbl_disjoint c hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨h.1, by simp only [tblOf, h.2, Option.map_none]⟩
  succ := by decide

/-- The table finds a primitive by its kernel name. -/
theorem primTbl_of_mem {op : NatOp} (h : op ∈ primOps) :
    tblOf primTbl (toKername op.name) = some (op.ar, opFV op) :=
  tableOk_primTbl.table (op.name, op.ar, opFV op) (List.mem_map_of_mem h)

/-- **The LCNF front for programs with primitives of any arity, with decidable hypotheses.** If the
checks `checkAllT primTbl` pass, the run of the typed semantics of `progT … primTbl` at clock `fuel`
returns the first-order value `v`, and the translation succeeds, then the λ□ program evaluates to the
readback of `v` under the realizer `RT sig primTbl`. -/
theorem checked_correct_prim (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val) (ns : NSig) (sig : Sig)
    (hchk : checkAllT primTbl pc comps f ns = true)
    (hTyped : evalDeclT (findConst pc.decls) (progT ns sig primTbl (findConst pc.decls) comps) fuel f =
      .ok v)
    (hfo : firstOrderB v = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (RT sig primTbl (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) :=
  checked_correct_T pc comps f fuel v ns sig tableOk_primTbl hchk hTyped hfo hTrans

/-- The arity of the entry of `c` and its value on the numerals `ns`. -/
def primNat? (c : Name) (ns : List Nat) : Option (Nat × Option Nat) :=
  (tblOf primTbl (toKername c)).map fun e =>
    (e.1, match e.2 (ns.map .nat) with
      | some (.nat n) => some n
      | some .box | some (.ctor _ _ _) | none => none)

/-- The meaning of a kernel with three arguments and of one with five, on numerals. -/
example : primNat? ``_root_.Prim.subShift ([100, 4, 3]) = some (3, some 12) := by decide

example : primNat? ``_root_.Prim.subMulAddShift ([9, 2, 5, 1, 2]) = some (5, some 9) := by decide

/-- Fewer arguments than the arity have no value: the front builds a closure. -/
example : primNat? ``_root_.Prim.subShift ([100, 4]) = some (3, none) := by decide

end Middle.Feat.Prim
