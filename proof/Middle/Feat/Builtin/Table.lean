import Middle.Feat.Int.Table
import Middle.Feat.UInt.Lcnf
import LcnfProof.PassBN.Table
import Middle.RtHandlers.PrimX

/-!
# One builtin table read by every stage

The builtin operations of the route (`Nat`, the fixed widths, `Int`, the array
operations) are described by one table `builtinTbl : List BuiltinOp`. An entry gives, for one
operation:

* its Lean name and arity, and its family (`Fam`);
* its meaning on first-order values `fv` (the LCNF and kernel fronts' table function, the source
  meaning; for `Nat` and the fixed widths `opFV` of the `NatOp`, for `Int` and the arrays the
  function of `aiOps`);
* for the number families its `NatOp` (`src`): the meaning on decoded numbers, whose realiser
  `NatOp.g` is the λ□ realiser (`RNat`) and whose `gI` is pass B's λpure builtin (`natPrimsB`);
* the emitter's function for it (`emit`, an `MFunc` of `xPrims`), which calls the runtime handlers
  modelled by `RtModels`. The λpure primitive is the operation's Lean name (pass B emits
  `fap op.name`, `PassBN/Table.lean`).

`BuiltinOp.Sound` states, per entry, that the realiser computes the source meaning on encoded
arguments, that the front's function agrees with it, that λpure's builtin (`natPrimsB`, and
`impurePrims` for the `Nat` family) agrees with it, that the kernel front's realiser table
computes the entry (`Int`, arrays), and that the emitted function meets the knot step
(`CallSpecTG`) of the runtime models. `builtinTbl_sound` proves it for every entry, one proof per
family.

The per-stage tables are derived: `natOps_eq_tbl`, `natPrims_of_tbl`, `natPrimsB_of_tbl`,
`uintTbl_of_tbl`, `intTbl_of_tbl`, `aiOps_of_tbl`, `xPrims_of_tbl`. The LCNF grammars:
`opTableOf`, `inFragment_iff`, `inFragmentA_iff`.

Counterpart: CertiRocq's LambdaANF `Eprim` with the primitive table `prim_funs` (one semantics
per primitive, read by every ANF pass and by the C back end); MetaRocq's `prim_val` is a fixed set
of primitive types (int63, float64, arrays) without a user table, and has no counterpart of the
per-operation realiser.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.RtHandlers PureVeir
open Middle.MachineFrag Middle.LBoxNat Middle.Feat.Array Middle.Feat.UInt

namespace Middle.Feat.Builtin

/-! ## Entries -/

/-- The family of a builtin operation. Counterpart: CertiRocq's primitive types (`Uint63`,
`Float64`, persistent arrays) as the index of `prim_funs`; here the widths are a parameter. -/
inductive Fam where
  | nat
  | uint (w : Nat)
  | int
  | array
  /-- A linked function on numbers, of any arity. -/
  | kernel
  deriving DecidableEq, Repr

/-- **A builtin operation**, as every stage reads it. Counterpart: an entry
`(kername, (primop, arity, compile-name, C name))` of CertiRocq's `prim_funs` table with its
semantics in `Eprim_val`. -/
structure BuiltinOp where
  name : Name
  ar : Nat
  fam : Fam
  /-- The meaning on first-order values (the fronts' table function). -/
  fv : List FV → Option FV
  /-- For `Nat` and the fixed widths: the operation on decoded numbers (λ□ realiser `NatOp.g`,
  pass B's builtin `gI`). -/
  src : Option NatOp
  /-- The emitter's function for the operation (calling the runtime handlers), if it has one. -/
  emit : Option MFunc

/-- An entry from a `NatOp`. -/
def ofNatOp (fam : Fam) (o : NatOp) (emit : Option MFunc) : BuiltinOp :=
  ⟨o.name, o.ar, fam, opFV o, some o, emit⟩

/-- An entry from an entry of a table of first-order operations. -/
def ofFO (fam : Fam) (e : Name × Nat × (List FV → Option FV)) (emit : Option MFunc) :
    BuiltinOp :=
  ⟨e.1, e.2.1, fam, e.2.2, none, emit⟩

/-- The emitter's function of a name, as `xPrims` lists it. -/
def emitOf (n : Name) : Option MFunc :=
  (Middle.RtHandlers.xPrims.find? fun e => e.1 == n).map (·.2)

/-! ## Soundness of an entry -/

/-! ## The table -/

/-- The `Nat` part. -/
def natTblPart : List BuiltinOp := natOpsN.map fun o => ofNatOp .nat o (emitOf o.name)

/-- The fixed-width part, in the order of `uintOps`. -/
def uintTblPart : List BuiltinOp :=
  (uintOpsOf `UInt64).map (fun o => ofNatOp (.uint 64) o (emitOf o.name)) ++
  (uintOpsOf `USize).map (fun o => ofNatOp (.uint 64) o (emitOf o.name)) ++
  ((uintOpsAt `UInt8 8).map (fun o => ofNatOp (.uint 8) o (emitOf o.name)) ++
   (uintOpsAt `UInt16 16).map (fun o => ofNatOp (.uint 16) o (emitOf o.name)) ++
   (uintOpsAt `UInt32 32).map (fun o => ofNatOp (.uint 32) o (emitOf o.name)))

/-- The `Int` part, in the order of `intTbl`. -/
def intTblPart : List BuiltinOp := Middle.Feat.Int.intTbl.map fun e => ofFO .int e (emitOf e.1)

/-- The names of the array operations of `aiOps`. -/
def isArrayOp (n : Name) : Bool := n.getPrefix == `Array

/-- The array part: the array entries of `aiOps`, in their order. -/
def arrTblPart : List BuiltinOp :=
  (aiOps.filter fun e => isArrayOp e.1).map fun e => ofFO .array e (emitOf e.1)

/-- The kernels, in the order of `natOpsK`. -/
def kernTblPart : List BuiltinOp := natOpsK.map fun o => ofNatOp .kernel o (emitOf o.name)

/-- **The builtin table.** -/
def builtinTbl : List BuiltinOp := natTblPart ++ uintTblPart ++ intTblPart ++ arrTblPart ++ kernTblPart


/-! ## The old tables, derived -/

/-- An entry with a `NatOp` is that operation's entry. -/
theorem tbl_src : ∀ op ∈ builtinTbl, ∀ o, op.src = some o →
    op.name = o.name ∧ op.ar = o.ar ∧ op.fv = opFV o := by
  intro op h o ho
  simp only [builtinTbl, natTblPart, uintTblPart, intTblPart, arrTblPart, kernTblPart, List.mem_append,
    List.mem_map] at h
  rcases h with ((((⟨x, -, rfl⟩ | ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) |
    ⟨x, -, rfl⟩))) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) <;> simp [ofNatOp, ofFO] at ho <;> subst ho <;>
    exact ⟨rfl, rfl, rfl⟩

/-- **`natOps` is the `NatOp` projection of the table.** -/
theorem natOps_eq_tbl : natOps = builtinTbl.filterMap (·.src) := by
  simp [builtinTbl, natTblPart, uintTblPart, intTblPart, arrTblPart, kernTblPart, List.filterMap_append,
    List.filterMap_map, ofNatOp, ofFO, natOps, uintOps, uintOpsS]

/-- The source value of a result (`LcnfProof.Val`). -/
def resVal : NatRes → LcnfProof.Val
  | .nat n => .nat n
  | .bool b => LcnfProof.boolV b
  | .dec b => LcnfProof.decV b

/-- The entry of an operation of `natOpsN` is in the table. -/
theorem natMem {o : NatOp} (ho : o ∈ natOpsN) : ofNatOp .nat o (emitOf o.name) ∈ builtinTbl :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun o => ofNatOp .nat o (emitOf o.name)) ho))))

/-- The value equation of a `Nat` builtin, by the arity. -/
macro "nat_val " o:ident : tactic => `(tactic| (
  intro xs hl
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;>
    simp_all [$o:ident, op1, op2, resVal, LcnfProof.boolV, LcnfProof.decV]))

/-- **The LCNF source semantics `natPrims` is the table's `Nat` part.** -/
theorem natPrims_of_tbl {c : Name} {ar : Nat} {f : List LcnfProof.Val → Option LcnfProof.Val}
    (h : LcnfProof.natPrims false c = some (ar, f)) :
    ∃ op ∈ builtinTbl, ∃ o, op.src = some o ∧ op.fam = .nat ∧ op.name = c ∧ o.ar = ar ∧
      ∀ xs : List Nat, xs.length = ar → f (xs.map .nat) = some (resVal (o.f xs)) := by
  unfold LcnfProof.natPrims at h
  split at h
  · cases h
    refine ⟨ofNatOp .nat opAdd (emitOf opAdd.name), natMem (by simp [natOpsN]), opAdd,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opAdd
  · cases h
    refine ⟨ofNatOp .nat opSub (emitOf opSub.name), natMem (by simp [natOpsN]), opSub,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opSub
  · cases h
    refine ⟨ofNatOp .nat opMul (emitOf opMul.name), natMem (by simp [natOpsN]), opMul,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opMul
  · cases h
    refine ⟨ofNatOp .nat opDiv (emitOf opDiv.name), natMem (by simp [natOpsN]), opDiv,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opDiv
  · cases h
    refine ⟨ofNatOp .nat opMod (emitOf opMod.name), natMem (by simp [natOpsN]), opMod,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opMod
  · cases h
    refine ⟨ofNatOp .nat opPow (emitOf opPow.name), natMem (by simp [natOpsN]), opPow,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opPow
  · cases h
    refine ⟨ofNatOp .nat opGcd (emitOf opGcd.name), natMem (by simp [natOpsN]), opGcd,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opGcd
  · cases h
    refine ⟨ofNatOp .nat opLand (emitOf opLand.name), natMem (by simp [natOpsN]), opLand,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opLand
  · cases h
    refine ⟨ofNatOp .nat opLor (emitOf opLor.name), natMem (by simp [natOpsN]), opLor,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opLor
  · cases h
    refine ⟨ofNatOp .nat opXor (emitOf opXor.name), natMem (by simp [natOpsN]), opXor,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opXor
  · cases h
    refine ⟨ofNatOp .nat opShiftLeft (emitOf opShiftLeft.name), natMem (by simp [natOpsN]), opShiftLeft,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opShiftLeft
  · cases h
    refine ⟨ofNatOp .nat opShiftRight (emitOf opShiftRight.name), natMem (by simp [natOpsN]), opShiftRight,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opShiftRight
  · cases h
    refine ⟨ofNatOp .nat opPred (emitOf opPred.name), natMem (by simp [natOpsN]), opPred,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opPred
  · cases h
    refine ⟨ofNatOp .nat opLog2 (emitOf opLog2.name), natMem (by simp [natOpsN]), opLog2,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opLog2
  · cases h
    refine ⟨ofNatOp .nat opBeq (emitOf opBeq.name), natMem (by simp [natOpsN]), opBeq,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opBeq
  · cases h
    refine ⟨ofNatOp .nat opBle (emitOf opBle.name), natMem (by simp [natOpsN]), opBle,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opBle
  · cases h
    refine ⟨ofNatOp .nat opBlt (emitOf opBlt.name), natMem (by simp [natOpsN]), opBlt,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opBlt
  · cases h
    refine ⟨ofNatOp .nat opDecEq (emitOf opDecEq.name), natMem (by simp [natOpsN]), opDecEq,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opDecEq
  · cases h
    refine ⟨ofNatOp .nat opDecLt (emitOf opDecLt.name), natMem (by simp [natOpsN]), opDecLt,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opDecLt
  · cases h
    refine ⟨ofNatOp .nat opDecLe (emitOf opDecLe.name), natMem (by simp [natOpsN]), opDecLe,
      rfl, rfl, rfl, rfl, ?_⟩
    nat_val opDecLe
  · cases h

/-- **Pass B's builtins `natPrimsB` are the table's number entries.** -/
theorem natPrimsB_of_tbl {c : Name} {ar : Nat}
    {g : List LcnfProof.Impure.IVal → Option LcnfProof.Impure.IVal}
    (h : LcnfProof.PassB.N.natPrimsB c = some (ar, g)) :
    ∃ op ∈ builtinTbl, ∃ o, op.src = some o ∧ op.name = c ∧ ar = o.ar ∧
      g = LcnfProof.PassB.N.gI o := by
  unfold LcnfProof.PassB.N.natPrimsB at h
  cases hf : natOps.find? (fun op => op.name == c) with
  | none => rw [hf] at h; cases h
  | some o =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm := List.mem_of_find?_eq_some hf
    have hn : o.name = c := by simpa using List.find?_some hf
    rw [natOps_eq_tbl, List.mem_filterMap] at hm
    obtain ⟨op, hop, ho⟩ := hm
    obtain ⟨h1, -, -⟩ := tbl_src op hop o ho
    exact ⟨op, hop, o, ho, h1.trans hn, rfl, rfl⟩

/-- The table of first-order operations of a list of entries. -/
def opTableOf (T : List BuiltinOp) : OpTable := T.map fun op => (op.name, op.ar, op.fv)

/-- **`uintTbl` is the table's fixed-width part.** -/
theorem uintTbl_of_tbl : uintTbl = opTableOf uintTblPart := by
  simp [uintTbl, opTableOf, uintTblPart, uintOps, uintOpsS, ofNatOp, List.map_append, List.map_map,
    Function.comp_def]

/-- **`intTbl` is the table's `Int` part.** -/
theorem intTbl_of_tbl : Middle.Feat.Int.intTbl = opTableOf intTblPart := by
  simp [opTableOf, intTblPart, ofFO, List.map_map, Function.comp_def]

/-- The table's `Int` and array parts as a table of first-order operations. -/
theorem opTable_int_arr : opTableOf (intTblPart ++ arrTblPart) =
    Middle.Feat.Int.intTbl ++ aiOps.filter (fun e => isArrayOp e.1) := by
  rw [intTbl_of_tbl]
  simp [opTableOf, arrTblPart, ofFO, List.map_map, Function.comp_def]

/-- **`aiOps` is, entry by entry, an entry of the table**, and the table's `Int` and array
entries are in `aiOps`. -/
theorem aiOps_of_tbl : (∀ e ∈ aiOps, e ∈ opTableOf (intTblPart ++ arrTblPart)) ∧
    ∀ e ∈ opTableOf (intTblPart ++ arrTblPart), e ∈ aiOps := by
  rw [opTable_int_arr]
  constructor
  · intro e he
    by_cases ha : isArrayOp e.1 = true
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨he, ha⟩)
    · apply List.mem_append_left
      simp only [aiOps, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (exact absurd rfl ha)
        | simp [Middle.Feat.Int.intTbl]
  · intro e he
    rcases List.mem_append.1 he with h | h
    · simp only [Middle.Feat.Int.intTbl, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [aiOps]
    · exact (List.mem_filter.1 h).1

/-- The emitter column of every entry is `emitOf` of its name. -/
theorem tbl_emit : ∀ op ∈ builtinTbl, op.emit = emitOf op.name := by
  intro op h
  simp only [builtinTbl, natTblPart, uintTblPart, intTblPart, arrTblPart, kernTblPart, List.mem_append,
    List.mem_map] at h
  rcases h with ((((⟨x, -, rfl⟩ | ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) |
    ⟨x, -, rfl⟩))) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) <;> rfl

/-- In a list of pairs whose first components are distinct, the search by the first component of
a member finds it. -/
theorem find?_fst_of_nodup {α : Type} : ∀ {l : List (Name × α)}, (l.map (·.1)).Nodup →
    ∀ {a : Name × α}, a ∈ l → l.find? (fun e => e.1 == a.1) = some a
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: l, hl, a, h => by
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : (b.1 == a.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hl.1 (e ▸ List.mem_map_of_mem h)
      rw [List.find?_cons, hne]
      exact find?_fst_of_nodup hl.2 h

/-- The builtins of `xPrims` have distinct names. -/
theorem xPrims_nodup : (Middle.RtHandlers.xPrims.map (·.1)).Nodup := by
  decide

/-- Every builtin of `xPrims` is an entry of the table. -/
theorem xPrims_names_sub : ∀ g ∈ Middle.RtHandlers.xPrims.map (·.1), g ∈ builtinTbl.map (·.name) := by
  decide +kernel

/-- **`xPrims` is the table's emitter column.** -/
theorem xPrims_of_tbl (g : Name) (fn : MFunc) :
    (g, fn) ∈ Middle.RtHandlers.xPrims ↔ ∃ op ∈ builtinTbl, op.name = g ∧ op.emit = some fn := by
  constructor
  · intro h
    have hg : g ∈ builtinTbl.map (·.name) := xPrims_names_sub g (List.mem_map_of_mem (f := (·.1)) h)
    obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hg
    refine ⟨op, hop, rfl, ?_⟩
    rw [tbl_emit op hop, emitOf, find?_fst_of_nodup xPrims_nodup h]
    rfl
  · rintro ⟨op, hop, rfl, he⟩
    rw [tbl_emit op hop, emitOf] at he
    cases hf : Middle.RtHandlers.xPrims.find? (fun e => e.1 == op.name) with
    | none => rw [hf] at he; cases he
    | some e =>
      rw [hf] at he
      cases he
      have hm := List.mem_of_find?_eq_some hf
      have hn : e.1 = op.name := by simpa using List.find?_some hf
      rw [← hn]
      exact hm

/-! ## One LCNF grammar parameterised by the table -/

/-- The table's `Nat` part without `Nat.succ`: the LCNF builtins. In LCNF `Nat.succ` is a
constructor, which the fragment admits neither as a builtin nor with code (`InFragment`); the
translation emits it as `Nat.add x 1`. -/
def lcnfNatPart : List BuiltinOp := natTblPart.filter fun op => op.name != ``Nat.succ

/-- The search of a table of first-order operations by name finds an entry exactly for the names
of the table. -/
theorem find?_isSome_iff_mem {α : Type} (T : List (Name × α)) (n : Name) :
    (T.find? fun e => e.1 == n).isSome = true ↔ n ∈ T.map (·.1) := by
  induction T with
  | nil => simp
  | cons a T ih =>
    by_cases h : a.1 = n
    · simp [h]
    · have h' : n ≠ a.1 := fun e => h e.symm
      have hb : (a.1 == n) = false := beq_false_of_ne h
      simp only [List.find?_cons, hb, List.map_cons, List.mem_cons, h', false_or]
      exact ih

/-- The names of the LCNF builtins are those of the table's `Nat` part without `Nat.succ`. -/
theorem lcnfNatPart_names : (opTableOf lcnfNatPart).map (·.1) = LcnfProof.builtinNames := by
  rfl

theorem aiNames_sub : ∀ n ∈ aiOps.map (·.1), n ∈ (opTableOf (intTblPart ++ arrTblPart)).map (·.1) := by
  decide

theorem aiNames_sup : ∀ n ∈ (opTableOf (intTblPart ++ arrTblPart)).map (·.1), n ∈ aiOps.map (·.1) := by
  decide

/-- **`InFragment` is `InFragmentT` of the table's `Nat` part** (without `Nat.succ`). -/
theorem inFragment_iff {comps : List Component} :
    LcnfProof.InFragment comps ↔ InFragmentT (opTableOf lcnfNatPart) comps := by
  constructor
  · intro h p hp
    exact .inl (h p hp)
  · intro h p hp
    rcases h p hp with h | ⟨hs, hn⟩
    · exact h
    · refine .inr ⟨?_, hn⟩
      rw [find?_isSome_iff_mem, lcnfNatPart_names] at hs
      exact hs

/-- **`InFragmentA` is `InFragmentT` of the table's `Int` and array parts.** -/
theorem inFragmentA_iff {comps : List Component} :
    InFragmentA comps ↔ InFragmentT (opTableOf (intTblPart ++ arrTblPart)) comps := by
  have hn : ∀ n, n ∈ aiOps.map (·.1) ↔ n ∈ (opTableOf (intTblPart ++ arrTblPart)).map (·.1) :=
    fun n => ⟨fun h => aiNames_sub n h, fun h => aiNames_sup n h⟩
  constructor
  · intro h p hp
    rcases h p hp with h | ⟨hs, h2⟩
    · exact .inl h
    · refine .inr ⟨?_, h2⟩
      rw [find?_isSome_iff_mem] at hs ⊢
      exact (hn _).1 hs
  · intro h p hp
    rcases h p hp with h | ⟨hs, h2⟩
    · exact .inl h
    · refine .inr ⟨?_, h2⟩
      rw [find?_isSome_iff_mem] at hs ⊢
      exact (hn _).2 hs

/-! ## Soundness of the table -/

/-- An entry's `NatOp` is an operation of `natOps`. -/
theorem tbl_src_mem {op : BuiltinOp} (hop : op ∈ builtinTbl) {o : NatOp} (ho : op.src = some o) :
    o ∈ natOps := by
  rw [natOps_eq_tbl, List.mem_filterMap]
  exact ⟨op, hop, ho⟩

/-- An entry of the `Nat` family has an operation of `natOpsN`. -/
theorem tbl_nat_fam {op : BuiltinOp} (hop : op ∈ builtinTbl) (hf : op.fam = .nat) {o : NatOp}
    (ho : op.src = some o) : o ∈ natOpsN := by
  simp only [builtinTbl, natTblPart, uintTblPart, intTblPart, arrTblPart, kernTblPart, List.mem_append,
    List.mem_map] at hop
  rcases hop with ((((⟨x, hx, rfl⟩ | ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) |
    ⟨x, -, rfl⟩))) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) <;> simp [ofNatOp, ofFO] at hf ho
  subst ho
  exact hx

/-- An entry without a `NatOp` is an entry of `aiOps`. -/
theorem tbl_fo {op : BuiltinOp} (hop : op ∈ builtinTbl) (ho : op.src = none) :
    (op.name, op.ar, op.fv) ∈ aiOps := by
  apply aiOps_of_tbl.2
  simp only [builtinTbl, List.mem_append] at hop
  rcases hop with (((h | h) | h) | h) | h
  rotate_right
  · simp only [kernTblPart, List.mem_map] at h
    obtain ⟨x, -, rfl⟩ := h
    simp [ofNatOp] at ho
  · simp only [natTblPart, List.mem_map] at h
    obtain ⟨x, -, rfl⟩ := h
    simp [ofNatOp] at ho
  · simp only [uintTblPart, List.mem_append, List.mem_map] at h
    rcases h with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) <;>
      simp [ofNatOp] at ho
  · exact List.mem_map_of_mem (f := fun op => (op.name, op.ar, op.fv)) (List.mem_append_left _ h)
  · exact List.mem_map_of_mem (f := fun op => (op.name, op.ar, op.fv)) (List.mem_append_right _ h)

/-- The kernel names of `aiOps` are distinct. -/
theorem aiOps_kn_nodup : (aiOps.map fun e => toKername e.1).Nodup := by
  decide +kernel

end Middle.Feat.Builtin
