import Middle.ComposeK.PrimArity.Entry
import Middle.ComposeK.PrimP1.ShaChain
import Middle.ComposeK.Word.BitEnv

/-!
# One computed check of the operations on `Nat`, from a table

An operation that the compiler runs by itself needs one fact in the typed environment: on literals its Lean definition is the operation
(`OpEqAt`). `OpChk` is an operation with a **computed** check of this fact, the operations whose equations it uses, and the proof that the
check gives the equation. `opsTabB T ks` runs the table `T`: each operation that the program declares passes its own check at one of the
parameters `ks`. So a program may use any set of operations together, and a new operation is a new entry.

* `OpChk`, `OpChk.orElse`: two checks of one operation; `opsTabB`, `opEqAt_of_tab`: **the equations from the table**;
* `opTable`: an entry for each operation of the kernel table, the comparisons apart (`covers_opTable`), with the linked kernels of `natOpsK`;
* `opTable_of_B`: `kernelOpsB` implies `opsTabB opTable`, so no program is lost;
* `machineSrc_of_tab`: `MachineSrc` from the table.

How the equation of an entry is obtained:

| operations | method |
| --- | --- |
| `add`, `mul`, `sub`, `pow`, `shiftLeft`, `shiftRight`, `ble`, `beq` | recursion on an argument: one judgement for each constructor, then induction |
| `log2` | recursion on a fuel: the same for the function with the fuel as an argument |
| `div`, `mod`, `gcd`, `land`, `lor`, `xor` | recursion on a fuel with a proof, or `WellFounded.Nat.fix`: the same, with the proofs as variables |
| `subShift`, `subMulAddShift`, `sha256Absorb` | no recursion: the definition is a term over the operations above |

Counterpart: Metalean `Checker/Fast/Acceleration`, one `verify` for each operation.
-/

open Lean Erasure EraseProof EraseProof.MachineEnv AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Middle.FrontProg.Closed
open Middle.Prim Middle.Prim.Eq
open Metalean (EnvWF Env Sigs)

namespace Middle.Word

/-- An operation with a computed check of its equation. -/
structure OpChk where
  /-- the name, the arity and the meaning -/
  op : NatOp
  /-- the operations whose equations it uses -/
  deps : List NatOp
  /-- the check, at a parameter of the checker -/
  chk : Nat → ∀ {ζ : Sigs} (E : Env ζ), EnvWF E → Binds ζ → Bool
  /-- **the equation from the check** -/
  eqn : ∀ {k : Nat} {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}, chk k E hE B = true →
    (∀ d ∈ deps, OpEqAt E B d.name d) → OpEqAt E B op.name op

/-- Two checks of one operation: `b` runs where `a` fails. -/
def OpChk.orElse (a b : OpChk) (h : b.op = a.op) : OpChk where
  op := a.op
  deps := a.deps ++ b.deps
  chk k _ E hE B := a.chk k E hE B || b.chk k E hE B
  eqn hc hd := by
    rcases Bool.or_eq_true_iff.1 hc with hc | hc
    · exact a.eqn hc fun d h => hd d (List.mem_append_left _ h)
    · exact h ▸ b.eqn hc fun d h => hd d (List.mem_append_right _ h)

/-- The program does not declare the operation, or the check passes at one of the parameters. -/
def OpChk.run (e : OpChk) (ks : List Nat) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  (B e.op.name).isNone || ks.any fun k => e.chk k E hE B

/-- The entry of `OpTable.lean` for a computed check. -/
def OpChk.entry (ks : List Nat) (e : OpChk) : OpEntry where
  op := e.op
  deps := e.deps
  chk E hE B := e.run ks E hE B = true
  eqn h hd := by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact opEqAt_of_none h
    · obtain ⟨_, -, h⟩ := List.any_eq_true.1 h
      exact e.eqn h hd

/-- **The check of the operations by the table `T`** at the parameters `ks`, with the comparisons. -/
def opsTabB (T : List OpChk) (ks : List Nat) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  (T.all fun e => e.run ks E hE B) && ks.any fun k => decOpB k k E hE B

/-! ## The table -/

def bleC : OpChk := ⟨opBle, [], fun k _ E hE B => bleEqB k E hE B, fun h _ => opEqAt_ble_of_B h⟩
def addC : OpChk := ⟨opAdd, [], fun k _ E hE B => addEqB k E hE B, fun h _ => opEqAt_add_of_B h⟩
def beqC : OpChk := ⟨opBeq, [], fun k _ E hE B => beqEqB k E hE B, fun h _ => opEqAt_beq_of_B h⟩
def subC : OpChk := ⟨opSub, [], fun k _ E hE B => subEqB k E hE B, fun h _ => opEqAt_sub_of_B h⟩
def mulC : OpChk := ⟨opMul, [opAdd], fun k _ E hE B => mulEqB k E hE B, fun h hd => opEqAt_mul_of_B h (hd opAdd (by simp))⟩
def shlC : OpChk := ⟨opShiftLeft, [opMul], fun k _ E hE B => shlEqB k E hE B, fun h hd => opEqAt_shl_of_B h (hd opMul (by simp))⟩
def powC : OpChk := ⟨opPow, [opMul], fun k _ E hE B => powEqB k E hE B, fun h hd => opEqAt_pow_of_B h (hd opMul (by simp))⟩
def divC : OpChk := ⟨opDiv, [opSub, opBle], fun k _ E hE B => DivGo.divEqB k E hE B,
  fun h hd => DivGo.opEqAt_div_of_B h (hd opSub (by simp)) (hd opBle (by simp))⟩
def shrC : OpChk := ⟨opShiftRight, [opDiv], fun k _ E hE B => shrEqB k E hE B, fun h hd => opEqAt_shr_of_B h (hd opDiv (by simp))⟩
def modC : OpChk := ⟨opMod, [opSub, opBle], fun k _ E hE B => ModGo.modEqB k E hE B,
  fun h hd => ModGo.opEqAt_mod_of_B h (hd opSub (by simp)) (hd opBle (by simp))⟩
def gcdC : OpChk := ⟨opGcd, [opMod, opBeq], fun k _ E hE B => GcdFix.gcdEqB k E hE B,
  fun h hd => GcdFix.opEqAt_gcd_of_B h (hd opMod (by simp)) (hd opBeq (by simp))⟩

/-- The operations below those on bits (`PF.NatOps`). -/
def bitDeps : List NatOp := [opAdd, opBeq, opBle, opSub, opMul, opShiftLeft, opPow, opDiv, opShiftRight, opMod]

/-- An operation on bits by the judgements for a variable `f` (`BitEnv.lean`), which has some constants opaque. -/
def bitWC (op : NatOp) (f : Bool → Bool → Bool) (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpChk where
  op := op
  deps := bitDeps
  chk _ _ E _ B := (List.range PF.nLeaf).all (PF.leafB (PF.Tab.one E) B bitFuel) && bitOpB (PF.Tab.one E) B op.name f
  eqn {_ _ _ hE _} h hd := by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact opEqAt_of_bitOpB hE h1 h2 ⟨hd opAdd (by simp [bitDeps]), hd opBeq (by simp [bitDeps]), hd opBle (by simp [bitDeps]),
      hd opSub (by simp [bitDeps]), hd opMul (by simp [bitDeps]), hd opShiftLeft (by simp [bitDeps]), hd opPow (by simp [bitDeps]),
      hd opDiv (by simp [bitDeps]), hd opShiftRight (by simp [bitDeps]), hd opMod (by simp [bitDeps])⟩ har hop

/-- An operation on bits by the checker that unfolds every constant. -/
def bitBC (op : NatOp) (f : Bool → Bool → Bool) (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpChk where
  op := op
  deps := bitDeps
  chk k _ E hE B := BitFix.bitEqB k E hE B op.name f
  eqn h hd := BitFix.opEqAt_bit_of_B h har hop (hd opMod (by simp [bitDeps])) (hd opBeq (by simp [bitDeps]))
    (hd opDiv (by simp [bitDeps])) (hd opAdd (by simp [bitDeps]))

def bitC (op : NatOp) (f : Bool → Bool → Bool) (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpChk :=
  (bitWC op f har hop).orElse (bitBC op f har hop) rfl

/-- The depth of the checker with opaque constants (`recStop`), which has no budget. -/
def stopFuel : Nat := 300

/-- `Nat.log2`, a recursion on a fuel. -/
def log2C : OpChk := ⟨opLog2, [opDiv, opBle],
  fun _ _ E hE B => (List.range 7).all fun i => Log2.log2EqOn (Log2.log2J stopFuel hE B i) E B,
  fun h hd => Log2.opEqAt_log2_of_J (fun i hi => List.all_eq_true.1 h i (List.mem_range.2 hi)) (hd opDiv (by simp)) (hd opBle (by simp))⟩

open Comp in
/-- A kernel of any arity whose definition is the term `e`. -/
def compC (op : NatOp) (e : KExp) (hbin : ∀ o ∈ e.ops, Bin o) (hf : ∀ xs, xs.length = op.ar → op.f xs = .nat (e.eval xs)) : OpChk :=
  ⟨op, e.ops, fun _ _ E hE B => compEqB stopFuel E hE B op e, fun h hd => opEqAt_comp h hbin hf hd⟩

def subShiftC : OpChk := compC opSubShift Comp.eSubShift
  (fun o h => Comp.bin_ops o (by have := Comp.eSubShift_ops h; simp only [List.mem_cons] at this ⊢; tauto)) Comp.subShift_f

def subMulAddShiftC : OpChk := compC opSubMulAddShift Comp.eSubMulAddShift
  (fun o h => Comp.bin_ops o (Comp.eSubMulAddShift_ops h)) Comp.subMulAddShift_f

/-- The depth that a parameter of the checks stands for (`SlowC.recSelC`, `SlowW.recSel`): above `cOff`, and from `wOff` on, it is a depth with this offset.
The checker of the chain, `Middle.Prim.Eq.recStop`, has a depth only and builds each level, so `cOff` or `wOff` levels would end the process. -/
def chainDepth (k : Nat) : Nat :=
  if k < EraseProof.ProgModel.SlowW.wOff then k else if k < EraseProof.ProgModel.SlowC.cOff then k - EraseProof.ProgModel.SlowW.wOff
  else k - EraseProof.ProgModel.SlowC.cOff

/-- The block step of SHA-256: a chain of definitions without recursion. -/
def shaC : OpChk :=
  ⟨opSha256Absorb, Chain.Sha.baseOps, fun k _ E hE B => Chain.Sha.shaEqB (chainDepth k) E hE B, fun h hd => Chain.Sha.shaEq_of h hd⟩

/-- **The table**: every operation of the kernel table, the comparisons apart. -/
def opTable : List OpChk :=
  [subShiftC, subMulAddShiftC, shaC, log2C, bitC opXor bne rfl fun _ _ => rfl, bitC opLor or rfl fun _ _ => rfl,
    bitC opLand and rfl fun _ _ => rfl, gcdC, modC, shrC, divC, powC, shlC, mulC, subC, beqC, addC, bleC]

/-- Each entry uses only entries after it, by the names. -/
def namesOK : List (Name × List Name) → Bool
  | [] => true
  | e :: T => (e.2.all fun d => T.any fun e' => e'.1 == d) && namesOK T

/-- An operation of the kernel table, which its name determines. -/
def InK (op : NatOp) : Prop := kernelOp? op.name = some op

theorem tableOK_of_names (ks : List Nat) : ∀ {T : List OpChk}, (∀ e ∈ T, InK e.op ∧ ∀ d ∈ e.deps, InK d) →
    namesOK (T.map fun e => (e.op.name, e.deps.map (·.name))) = true → TableOK (T.map (·.entry ks))
  | [], _, _ => trivial
  | e :: T, h, hn => by
    simp only [List.map_cons, namesOK, Bool.and_eq_true] at hn
    refine ⟨(h e List.mem_cons_self).1, fun d hd => ?_, tableOK_of_names ks (fun e he => h e (List.mem_cons_of_mem _ he)) hn.2⟩
    obtain ⟨x, hx, hxd⟩ := List.any_eq_true.1 (List.all_eq_true.1 hn.1 d.name (List.mem_map_of_mem hd))
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
    refine ⟨e'.entry ks, List.mem_map_of_mem he', ?_⟩
    have h1 : kernelOp? e'.op.name = some e'.op := (h e' (List.mem_cons_of_mem _ he')).1
    have h2 : kernelOp? d.name = some d := (h e List.mem_cons_self).2 d hd
    have h3 : e'.op.name = d.name := beq_iff_eq.1 hxd
    rw [h3, h2] at h1
    exact (Option.some.inj h1).symm

theorem opTable_ok (ks : List Nat) : TableOK (opTable.map (·.entry ks)) := by
  refine tableOK_of_names ks ?_ (by decide)
  have hb : ∀ d ∈ bitDeps ++ bitDeps, InK d := by
    simp only [bitDeps, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  have hk : ∀ d ∈ [opShiftRight, opAdd, opMul, opSub], InK d := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hs : ∀ d ∈ Chain.Sha.baseOps, InK d := by
    simp only [Chain.Sha.baseOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [opTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨rfl, fun d h => hk d ?_⟩, ⟨rfl, fun d h => hk d (Comp.eSubMulAddShift_ops h)⟩, ⟨rfl, hs⟩, ⟨rfl, ?_⟩, ⟨rfl, hb⟩, ⟨rfl, hb⟩,
    ⟨rfl, hb⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · have := Comp.eSubShift_ops h
    simp only [List.mem_cons] at this ⊢
    tauto
  all_goals
    simp only [log2C, gcdC, modC, shrC, divC, powC, shlC, mulC, subC, beqC, addC, bleC, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
  all_goals first | exact ⟨rfl, rfl⟩ | rfl

theorem covers_opTable (ks : List Nat) {ζ : Sigs} {B : Binds ζ} : Covers B (opTable.map (·.entry ks)) := by
  have key : ∀ op ∈ kernelOps, (opTable.any fun e => e.op.name == op.name) = true ∨ (decOp? op.name).isSome = true := by decide
  intro op hm
  refine (key op hm).imp (fun h => ?_) .inl
  rw [List.any_map]
  exact h

variable {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}

/-- **The equations of all operations from the check of the table.** -/
theorem opEqAt_of_tab {ks : List Nat} (h : opsTabB opTable ks E hE B = true) :
    ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op := by
  refine opEqAt_of_table (opTable_ok ks) (covers_opTable ks) (hE := hE) fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 e he

theorem decOpB_of_tab {T : List OpChk} {ks : List Nat} (h : opsTabB T ks E hE B = true) : ∃ k, decOpB k k E hE B = true :=
  (List.any_eq_true.1 (Bool.and_eq_true_iff.1 h).2).imp fun _ h => h.2

theorem run_of_chk {e : OpChk} {ks : List Nat} {k : Nat} (hk : k ∈ ks) (h : e.chk k E hE B = true) : e.run ks E hE B = true :=
  Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨k, hk, h⟩))

theorem run_of_none {e : OpChk} {ks : List Nat} (h : (B e.op.name).isNone = true) : e.run ks E hE B = true :=
  Bool.or_eq_true_iff.2 (.inl h)

/-- **`kernelOpsB` implies the check of the table**: every environment that passes the older check passes this one. -/
theorem opTable_of_B {ks : List Nat} {k : Nat} (hk : k ∈ ks) (h : kernelOpsB k E hE B = true) : opsTabB opTable ks E hE B = true := by
  simp only [kernelOpsB, moreEqB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hall, h1⟩, h2⟩, h3⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩, m9⟩, m10⟩, m11⟩⟩, hd⟩ := h
  have hn : ∀ op ∈ kernelOps, (op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq || moreOps.contains op.name ||
      (decOp? op.name).isSome) = false → (B op.name).isNone = true := fun op hm h => by
    have := List.all_eq_true.1 hall op hm
    rwa [h, Bool.false_or] at this
  refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 ?_, List.any_eq_true.2 ⟨k, hk, hd⟩⟩
  have mK : ∀ op ∈ natOpsK, op ∈ kernelOps := fun op h => by simp only [kernelOps, List.mem_append]; exact .inr h
  simp only [opTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨run_of_none (hn opSubShift (mK _ (by simp [natOpsK])) (by decide)),
    run_of_none (hn opSubMulAddShift (mK _ (by simp [natOpsK])) (by decide)),
    run_of_none (hn opSha256Absorb (mK _ (by simp [natOpsK])) (by decide)), run_of_none (hn opLog2 (by simp [kernelOps]) (by decide)),
    run_of_chk hk (Bool.or_eq_true_iff.2 (.inr m11)), run_of_chk hk (Bool.or_eq_true_iff.2 (.inr m10)),
    run_of_chk hk (Bool.or_eq_true_iff.2 (.inr m9)), run_of_chk hk m8, run_of_chk hk m7, run_of_chk hk m6, run_of_chk hk m5,
    run_of_chk hk m4, run_of_chk hk m3, run_of_chk hk m2, run_of_chk hk m1, run_of_chk hk h3, run_of_chk hk h2, run_of_chk hk h1⟩

/-- **`kernelOpsL` implies the check of the table**, if `L` has no other name than that of the block step of SHA-256, whose entry is then a premise. -/
theorem opTable_of_L {L : List Name} {ks : List Nat} {k : Nat} (hk : k ∈ ks) (h : kernelOpsL L k E hE B = true)
    (hL : ∀ n ∈ L, n = opSha256Absorb.name) (hs : opSha256Absorb.name ∈ L → shaC.run ks E hE B = true) :
    opsTabB opTable ks E hE B = true := by
  simp only [kernelOpsL, moreEqW, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hall, h1⟩, h2⟩, h3⟩, ⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩, hbits⟩⟩, hd⟩ := h
  have hn : ∀ op ∈ kernelOps, (op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq || moreOps.contains op.name ||
      (decOp? op.name).isSome) = false → (B op.name).isNone = true ∨ op.name ∈ L := fun op hm h => by
    have := List.all_eq_true.1 hall op hm
    rwa [h, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at this
  have mK : ∀ op ∈ natOpsK, op ∈ kernelOps := fun op h => by simp only [kernelOps, List.mem_append]; exact .inr h
  have hbit : ∀ (n : Name) (f : Bool → Bool → Bool), (B n).isNone = true ∨ ((List.range PF.nLeaf).all (PF.leafB (PF.Tab.one E) B bitFuel) = true ∧
      bitOpB (PF.Tab.one E) B n f = true) → ∀ e : OpChk, e.op.name = n →
      e.chk k E hE B = (((List.range PF.nLeaf).all (PF.leafB (PF.Tab.one E) B bitFuel) && bitOpB (PF.Tab.one E) B n f) ||
        BitFix.bitEqB k E hE B n f) → e.run ks E hE B = true := by
    intro n f h e hen he
    rcases h with h | ⟨h, h'⟩
    · exact run_of_none (hen ▸ h)
    · exact run_of_chk hk (by rw [he, h, h']; rfl)
  have hb : ((B ``Nat.land).isNone = true ∨ (List.range PF.nLeaf).all (PF.leafB (PF.Tab.one E) B bitFuel) = true ∧
        bitOpB (PF.Tab.one E) B ``Nat.land and = true) ∧
      ((B ``Nat.lor).isNone = true ∨ (List.range PF.nLeaf).all (PF.leafB (PF.Tab.one E) B bitFuel) = true ∧
        bitOpB (PF.Tab.one E) B ``Nat.lor or = true) ∧
      ((B ``Nat.xor).isNone = true ∨ (List.range PF.nLeaf).all (PF.leafB (PF.Tab.one E) B bitFuel) = true ∧
        bitOpB (PF.Tab.one E) B ``Nat.xor bne = true) := by
    rcases Bool.or_eq_true_iff.1 hbits with h | h <;> simp only [Bool.and_eq_true] at h
    · exact ⟨.inl h.1.1, .inl h.1.2, .inl h.2⟩
    · exact ⟨.inr ⟨h.1.1.1, h.1.1.2⟩, .inr ⟨h.1.1.1, h.1.2⟩, .inr ⟨h.1.1.1, h.2⟩⟩
  refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 ?_, List.any_eq_true.2 ⟨k, hk, hd⟩⟩
  simp only [opTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨run_of_none ((hn opSubShift (mK _ (by simp [natOpsK])) (by decide)).resolve_right fun h => absurd (hL _ h) (by decide)),
    run_of_none ((hn opSubMulAddShift (mK _ (by simp [natOpsK])) (by decide)).resolve_right fun h => absurd (hL _ h) (by decide)),
    (hn opSha256Absorb (mK _ (by simp [natOpsK])) (by decide)).elim (run_of_none (e := shaC)) hs,
    run_of_none ((hn opLog2 (by simp [kernelOps]) (by decide)).resolve_right fun h => absurd (hL _ h) (by decide)),
    hbit _ _ hb.2.2 _ rfl rfl, hbit _ _ hb.2.1 _ rfl rfl, hbit _ _ hb.1 _ rfl rfl, run_of_chk hk m8, run_of_chk hk m7, run_of_chk hk m6,
    run_of_chk hk m5, run_of_chk hk m4, run_of_chk hk m3, run_of_chk hk m2, run_of_chk hk m1, run_of_chk hk h3, run_of_chk hk h2, run_of_chk hk h1⟩

/-- `kernelOpsW` implies the check of the table. -/
theorem opTable_of_W {ks : List Nat} {k : Nat} (hk : k ∈ ks) (h : kernelOpsW k E hE B = true) : opsTabB opTable ks E hE B = true :=
  opTable_of_L hk h (fun _ h => nomatch h) fun h => nomatch h

/-- The two equations of `Nat.add` on variables, which the class uses, are a part of the check. -/
theorem addEqB_of_tab {ks : List Nat} (h : opsTabB opTable ks E hE B = true) (hb : B ``Nat.add ≠ none) : ∃ k, addEqB k E hE B = true := by
  have h1 : addC.run ks E hE B = true := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 addC (by simp [opTable])
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  · exact absurd (Option.isNone_iff_eq_none.1 h1) hb
  · exact (List.any_eq_true.1 h1).imp fun _ h => h.2

/-! ## The environment -/

/-- **The checks of `MachineSrc`** on a generated front program, with the operations by the table. -/
def k1EnvT (ks : List Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  machineSigmaB r.1.view r.1.cfg r.1.P && natBindsB r.1.B && boolBindsB r.1.B && boolNPB r.1.E r.1.B &&
    opsTabB opTable ks r.1.E r.2.2.2.2.2.2.hwf r.1.B && ks.any fun k => foChecksB k r.1.E r.2.2.2.2.2.2.hwf r.1.B

/-- **`MachineSrc` from the table.** The proof is that of `machineSrc_of_checks`, with the equations by `opEqAt_of_tab`. -/
theorem machineSrc_of_tab {ks : List Nat} {s : FrontSrc} (r : FrontOK s) (h : k1EnvT ks r = true) :
    MachineSrc r.1.E r.1.B r.1.lps r.1.σ := by
  simp only [k1EnvT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hσ, hN⟩, hBo⟩, hNP⟩, hops⟩, hfo⟩ := h
  obtain ⟨_, -, hfo⟩ := List.any_eq_true.1 hfo
  have hE := r.2.2.2.2.2.2.hwf
  obtain ⟨htab, hnd, hbd, hkn, hlvl, hrec, hcases⟩ := machineSigma_of_B hσ
  obtain ⟨ηN, hT, hNB, hlN⟩ := foChecks_of_B hfo
  have hdefeq : ∀ {lps : List Name}, KernelOpsDefeq r.1.E r.1.B lps := fun {_} =>
    kernelOpsDefeq_of_natOpEq hE (natBinds_of_B hN) (boolBinds_of_B hBo) (opEqAt_of_tab hops)
  obtain ⟨k, hd⟩ := decOpB_of_tab hops
  have hdec : DecOpsOK r.1.E r.1.B r.1.lps r.1.σ := by
    have hl : r.1.lps = List.nil := r.2.2.2.2.1
    rw [hl]
    refine decOpsOK_of_B r.2.2.2.2.2.2.henv rfl hd (natBinds_of_B hN) hdefeq ?_
    rintro c o ho ⟨c', us', bb, h1, h2, h3⟩
    cases h1
    obtain ⟨op, hk⟩ : ∃ op, kernelOp? c = some op := by
      rcases (decName_cases ho).2 with rfl | rfl | rfl
      · exact ⟨opDecEq, rfl⟩
      · exact ⟨opDecLt, rfl⟩
      · exact ⟨opDecLe, rfl⟩
    obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk h2
    cases h3
  exact {
    dec := hdec
    table := htab
    natNE := natNE_of hE hT hNB hlN
    spineNE := spineNE_of hE hT hNB hlN
    tableNS := fun c op bb hk hb => by
      obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk hb
      rfl
    natDecl := hnd
    tableKn := hkn
    tableLvl := hlvl
    natRecKn := hrec
    natCases := hcases
    boolNP := boolNP_of_B hNP
    defeq := hdefeq
    boolDecl := hbd
    natBinds := natBinds_of_B hN }

end Middle.Word
