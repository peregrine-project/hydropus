import Hydropus.Print.RenameMem
import Middle.Inline.Checks.UsedProp

/-!
# A module with other symbols has the same runs

The second part: from one operation to the runs of two modules. `S` is a list of pairs of symbols, one to one (`SOk`).

* `OpRen`: two operations are the same but for the symbols that they name, which are pairs of `S`.
* `op_ren`, `chain_ren`, `block_ren`, `cfg_ren`, `func_ren`: what follows for an operation, the rest of a block, a block, a function.
* `ModRen S M M'`: functions with paired symbols are the same but for paired symbols. `run_ren`: then the runs are the same but for the symbols of the memory.

`P` is a property of the symbols of the second memory (`MRelP`). No step of a run changes the symbols, so each memory of the run has it. With `P` true everywhere this is `MRel`; with
`P G := G = G'` the second run has the table `G'` all the time (`RenameBack.lean`).

The outcomes are compared with pure-veir's `OLe`: a run that returns has the same results in the other module, and with `f = true` a run that fails, or has undefined behaviour
at an operation, does so there too. A run without an end (`.ub none`) says nothing, so the full comparison needs the two directions.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used Lean.Order

namespace Hydropus.Rename

variable {P : Std.HashMap ByteArray Nat → Prop} {S : List (ByteArray × ByteArray)} {ctx ctx' : WfIRContext OpCode}

/-- The results are the same, and the memories but for the symbols. -/
def RRel (S : List (ByteArray × ByteArray)) (r r' : MemoryState × Array RuntimeValue) : Prop := MRel S r.1 r'.1 ∧ r'.2 = r.2

/-- `RRel`, where the symbols of the second memory have the property `P`. -/
def RRelP (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (r r' : MemoryState × Array RuntimeValue) : Prop := MRelP P S r.1 r'.1 ∧ r'.2 = r.2

/-- Calls of functions with paired symbols. -/
def OrRen (f : Bool) (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (g g' : CallOracle) : Prop :=
  ∀ s s', (s, s') ∈ S → ∀ a m m', MRelP P S m m' → OLe f (RRelP P S) (g s a m) (g' s' a m')

structure StRen (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (L : List (ValuePtr × ValuePtr)) (s : InterpreterState ctx) (s' : InterpreterState ctx') : Prop where
  vars : VRel L s.variables s'.variables
  mem : MRelP P S s.memory s'.memory

def OutRen (P : Std.HashMap ByteArray Nat → Prop) {γ : Type} (A : γ → γ → Prop) (S : List (ByteArray × ByteArray)) (L : List (ValuePtr × ValuePtr)) (r : InterpreterState ctx × γ) (r' : InterpreterState ctx' × γ) : Prop :=
  StRen P S L r.1 r'.1 ∧ A r.2 r'.2

/-- The properties of an operation that the builder makes: the same, but for paired symbols. -/
def PropRen (S : List (ByteArray × ByteArray)) : (o : OpCode) → propertiesOf o → propertiesOf o → Prop
  | .llvm .mlir__addressof, p, p' => ∃ s s', (s, s') ∈ S ∧ p.global_name.getName? = some s ∧ p'.global_name.getName? = some s'
  | .llvm .call, p, p' => p' = p ∧ p.callee = none ∨ ∃ r r' s s', (s, s') ∈ S ∧ p.callee = some r ∧ r.getName? = some s ∧ r'.getName? = some s' ∧ p' = { p with callee := some r' }
  | .llvm c, p, p' => plainCode c = true ∧ p' = p
  | _, _, _ => False

/-- Two operations that are the same but for paired symbols, values and blocks. -/
structure OpRen (ctx ctx' : WfIRContext OpCode) (S : List (ByteArray × ByteArray)) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) (o o' : OperationPtr) : Prop where
  i : o.InBounds ctx.raw
  i' : o'.InBounds ctx'.raw
  ty : o'.getOpType! ctx'.raw = o.getOpType! ctx.raw
  props : PropRen S (o.getOpType! ctx.raw) (o.getProperties! ctx.raw (o.getOpType! ctx.raw)) (o'.getProperties! ctx'.raw (o.getOpType! ctx.raw))
  res : o'.getResultTypes! ctx'.raw = o.getResultTypes! ctx.raw
  num : o'.getNumResults! ctx'.raw = o.getNumResults! ctx.raw
  ress : ∀ i < o.getNumResults! ctx.raw, (ValuePtr.opResult (o.getResult i), ValuePtr.opResult (o'.getResult i)) ∈ L
  ops : allPairs (fun v v' => decide ((v, v') ∈ L)) (o.getOperands! ctx.raw).toList (o'.getOperands! ctx'.raw).toList = true
  succ : SuccRel (fun b b' => (b, b') ∈ B) (o.getSuccessors! ctx.raw) (o'.getSuccessors! ctx'.raw)

/-! ## One operation -/

theorem operands_ren {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)} {o o' : OperationPtr} (h : OpRen ctx ctx' S L B o o')
    {v : VariableState ctx} {v' : VariableState ctx'} (hv : VRel L v v') : v'.getOperandValues o' = v.getOperandValues o := by
  unfold VariableState.getOperandValues
  rw [← Array.toArray_toList (xs := o'.getOperands! ctx'.raw), ← Array.toArray_toList (xs := o.getOperands! ctx.raw)]
  rw [List.mapM_toArray, List.mapM_toArray, mapM_rel hv _ _ h.ops]

theorem results_ren {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)} {o o' : OperationPtr} (hL : Vals ctx ctx' L) (h : OpRen ctx ctx' S L B o o')
    {v : VariableState ctx} {v' : VariableState ctx'} (hv : VRel L v v') (rs : Array RuntimeValue) :
    Same (fun a b => VRel L a b) (liftM (v.setResultValues? o rs h.i) : Interp _) (liftM (v'.setResultValues? o' rs h.i') : Interp _) := by
  have := setResults_rel hL h.i h.i' h.num h.ress rs hv
  cases e : v.setResultValues? o rs h.i <;> cases e' : v'.setResultValues? o' rs h.i' <;> rw [e, e'] at this
  · exact rfl
  · exact this.elim
  · exact this.elim
  · exact this

theorem resolve_ren (hS : SOk S) {p p' : propertiesOf (OpCode.llvm .call)} (hp : PropRen S (.llvm .call) p p') (ops : Array RuntimeValue) {m m' : MemoryState} (hm : MRelP P S m m') :
    Same (fun r r' => (r.1, r'.1) ∈ S ∧ r'.2 = r.2) (resolveCallee Llvm.callInterface p ops m) (resolveCallee Llvm.callInterface p' ops m') := by
  rcases hp with ⟨rfl, hn⟩ | ⟨r, r', s, s', hs, h1, h2, h3, rfl⟩
  · simp only [resolveCallee, Llvm.callInterface, hn]
    cases ops[0]? with
    | none => exact rfl
    | some v =>
      dsimp only [Option.map]
      split
      · rename_i e; cases e
      · rename_i ptr e
        rcases hm.globalAt hS ptr with ⟨e1, e2⟩ | ⟨s, s', hs, e1, e2⟩
        · rw [e1, e2]; exact rfl
        · rw [e1, e2]; exact ⟨hs, rfl⟩
      · exact rfl
      · exact rfl
  · simp only [resolveCallee, Llvm.callInterface, h1, h2, h3]
    exact ⟨hs, rfl⟩

/-- The outcomes of two operations. -/
def ResRen (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (B : BlockPtr → BlockPtr → Prop) (r r' : Array RuntimeValue × MemoryState × Option ControlFlowAction) : Prop :=
  r'.1 = r.1 ∧ MRelP P S r.2.1 r'.2.1 ∧ ActRel B r.2.2 r'.2.2

theorem plain_keepOp {c : Llvm} (h : plainCode c = true) : keepOp (.llvm c) = true := by
  cases c <;> first | rfl | (exact absurd h (by decide))

theorem plain_ren {c : Llvm} (hc : plainCode c = true) {B : BlockPtr → BlockPtr → Prop} {bs bs' : Array BlockPtr} (hb : SuccRel B bs bs') (p : propertiesOf (OpCode.llvm c))
    (rt : Array TypeAttr) (ops : Array RuntimeValue) {m m' : MemoryState} (hm : MRelP P S m m') (lay : DataLayout) :
    Same (ResRen P S B) (interpretOp' (.llvm c) p rt ops bs m lay) (interpretOp' (.llvm c) p rt ops bs' m' lay) := by
  have h := interp_same hb (.llvm c) (plain_keepOp hc) p rt ops m lay
  have hk := fun r => plain_keep c hc p rt ops bs m lay (r := r)
  rw [hm.eq, plain_setG _ c hc]
  cases e : interpretOp' (.llvm c) p rt ops bs m lay <;> cases e' : interpretOp' (.llvm c) p rt ops bs' m lay <;> rw [e, e'] at h
  all_goals first | (exact h.elim) | (exact h) | skip
  rename_i r r'
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨h1.symm, ?_, h4⟩
  have := hm.keep (hk _ e)
  rw [h2] at this
  rw [h2]
  exact this

theorem addressof_ren (hS : SOk S) {B : BlockPtr → BlockPtr → Prop} {bs bs' : Array BlockPtr} {p p' : propertiesOf (OpCode.llvm .mlir__addressof)}
    (hp : PropRen S (.llvm .mlir__addressof) p p') (rt : Array TypeAttr) (ops : Array RuntimeValue) {m m' : MemoryState} (hm : MRelP P S m m') (lay : DataLayout) :
    Same (ResRen P S B) (interpretOp' (.llvm .mlir__addressof) p rt ops bs m lay) (interpretOp' (.llvm .mlir__addressof) p' rt ops bs' m' lay) := by
  obtain ⟨s, s', hs, h1, h2⟩ := hp
  have e : m'.pointerToGlobalRef p'.global_name = m.pointerToGlobalRef p.global_name := by
    simp only [MemoryState.pointerToGlobalRef, h1, h2]
    exact hm.pointer hS hs
  dsimp only [interpretOp', Llvm.interpretOp']
  rw [e]
  cases m.pointerToGlobalRef p.global_name with
  | none => exact rfl
  | some q => exact ⟨rfl, hm, trivial⟩

theorem noCall {c : Llvm} (h : c ≠ .call) : HasOpInfo.callOpInterface? (OpCode.llvm c) = none := by
  cases c <;> first | rfl | (exact absurd rfl h)
theorem prop_plain {c : Llvm} (h1 : c ≠ .call) (h2 : c ≠ .mlir__addressof) {p p' : propertiesOf (OpCode.llvm c)} (h : PropRen S (.llvm c) p p') :
    plainCode c = true ∧ p' = p := by
  cases c <;> first | exact h | (exact absurd rfl h1) | (exact absurd rfl h2)

theorem op_ren {f : Bool} {g g' : CallOracle} (hS : SOk S) (hg : OrRen f P S g g') {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)} (hL : Vals ctx ctx' L)
    {o o' : OperationPtr} (h : OpRen ctx ctx' S L B o o') {s : InterpreterState ctx} {s' : InterpreterState ctx'} (hs : StRen P S L s s') :
    OLe f (OutRen P (ActRel fun b b' => (b, b') ∈ B) S L) (interpretOpWith (some g) o s h.i) (interpretOpWith (some g') o' s' h.i') := by
  have hp := h.props
  obtain ⟨t, ht⟩ : ∃ t, o.getOpType! ctx.raw = t := ⟨_, rfl⟩
  have ht' : o'.getOpType! ctx'.raw = t := h.ty.trans ht
  rw [ht] at hp
  rw [interpretOpWith_eq g ht, interpretOpWith_eq g' ht']
  have ho := operands_ren h hs.vars
  have key : HasOpInfo.callOpInterface? t = none →
      (∀ ops, Same (ResRen P S fun b b' => (b, b') ∈ B) (interpretOp' t (o.getProperties! ctx.raw t) (o.getResultTypes! ctx.raw) ops (o.getSuccessors! ctx.raw) s.memory)
        (interpretOp' t (o'.getProperties! ctx'.raw t) (o.getResultTypes! ctx.raw) ops (o'.getSuccessors! ctx'.raw) s'.memory)) →
      OLe f (OutRen P (ActRel fun b b' => (b, b') ∈ B) S L)
        (match HasOpInfo.callOpInterface? t with
        | some I => interpretCallWith g I (o.getProperties! ctx.raw t) o s h.i
        | none => interpretOp o s h.i)
        (match HasOpInfo.callOpInterface? t with
        | some I => interpretCallWith g' I (o'.getProperties! ctx'.raw t) o' s' h.i'
        | none => interpretOp o' s' h.i') := by
    intro hn hk
    rw [hn]
    dsimp only
    rw [interpretOp_eq ht, interpretOp_eq ht']
    refine Same.ole ?_ f o o'
    rw [ho, h.res]
    cases s.variables.getOperandValues o with
    | none => exact rfl
    | some ops =>
      refine Same.bind (R := fun a b => a = ops ∧ b = ops) ⟨rfl, rfl⟩ ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine Same.bind (hk _) fun r r' hr => ?_
      obtain ⟨h1, h2, h3⟩ := hr
      rw [h1]
      refine Same.bind (results_ren hL h hs.vars r.1) fun v v' hv => ?_
      exact ⟨⟨hv, h2⟩, h3⟩
  cases t with
  | llvm c =>
    by_cases h1 : c = .call
    · subst h1
      show OLe f _ (interpretCallWith g Llvm.callInterface _ o s h.i) (interpretCallWith g' Llvm.callInterface _ o' s' h.i')
      unfold interpretCallWith
      rw [ho]
      cases s.variables.getOperandValues o with
      | none => exact fun _ => ⟨_, rfl⟩
      | some ops =>
        dsimp only
        refine OLe.bind (Same.ole (resolve_ren hS hp ops hs.mem) f o o') ?_
        rintro ⟨c, as⟩ ⟨c', as'⟩ ⟨hc, rfl⟩
        refine OLe.bind (hg _ _ hc _ _ _ hs.mem) ?_
        rintro ⟨m1, rs⟩ ⟨m1', rs'⟩ ⟨hm, rfl⟩
        refine OLe.bind (Same.ole (results_ren hL h hs.vars _) f o o') fun v v' hv => ?_
        exact OLe.ok ⟨⟨hv, hm⟩, trivial⟩
    · refine key (noCall h1) fun ops => ?_
      by_cases h2 : c = .mlir__addressof
      · subst h2
        exact addressof_ren hS hp _ ops hs.mem _
      · obtain ⟨h3, h4⟩ := prop_plain h1 h2 hp
        rw [h4]
        exact plain_ren h3 h.succ _ _ ops hs.mem _
  | _ => exact hp.elim

/-! ## Blocks -/

/-- The operations from `o` and from `o'` on. -/
inductive ChainRen (ctx ctx' : WfIRContext OpCode) (S : List (ByteArray × ByteArray)) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) : OperationPtr → OperationPtr → Prop
  | last {o o'} : OpRen ctx ctx' S L B o o' → o.getNextOp! ctx.raw = none → o'.getNextOp! ctx'.raw = none → ChainRen ctx ctx' S L B o o'
  | cons {o o' q q'} : OpRen ctx ctx' S L B o o' → o.getNextOp! ctx.raw = some q → o'.getNextOp! ctx'.raw = some q' → ChainRen ctx ctx' S L B q q' → ChainRen ctx ctx' S L B o o'

theorem chain_ren {f : Bool} {g g' : CallOracle} (hS : SOk S) (hg : OrRen f P S g g') {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)} (hL : Vals ctx ctx' L)
    {o o' : OperationPtr} (h : ChainRen ctx ctx' S L B o o') : ∀ (hi : o.InBounds ctx.raw) (hi' : o'.InBounds ctx'.raw) {s : InterpreterState ctx} {s' : InterpreterState ctx'},
      StRen P S L s s' → OLe f (OutRen P (EndRel B) S L) (interpretOpChain o s hi (some g)) (interpretOpChain o' s' hi' (some g')) := by
  induction h with
  | last ho hn hn' =>
    intro hi hi' s s' hs
    rw [interpretOpChain.eq_1, interpretOpChain.eq_1]
    refine OLe.bind (op_ren hS hg hL ho hs) ?_
    rintro ⟨s1, a⟩ ⟨s1', a'⟩ ⟨h1, h2⟩
    cases a with
    | none =>
      cases a' with
      | some _ => exact h2.elim
      | none =>
        dsimp only
        split
        · split
          · exact fun _ => ⟨_, rfl⟩
          · rename_i e
            rw [← OperationPtr.getNextOp!_eq_getNextOp, hn'] at e; cases e
        · rename_i e
          rw [← OperationPtr.getNextOp!_eq_getNextOp, hn] at e; cases e
    | some a =>
      cases a' with
      | none => cases a <;> exact h2.elim
      | some a' => exact OLe.ok ⟨h1, h2⟩
  | cons ho hn hn' _ ih =>
    intro hi hi' s s' hs
    rw [interpretOpChain.eq_1, interpretOpChain.eq_1]
    refine OLe.bind (op_ren hS hg hL ho hs) ?_
    rintro ⟨s1, a⟩ ⟨s1', a'⟩ ⟨h1, h2⟩
    cases a with
    | none =>
      cases a' with
      | some _ => exact h2.elim
      | none =>
        dsimp only
        split
        · rename_i e
          rw [← OperationPtr.getNextOp!_eq_getNextOp, hn] at e; cases e
        · rename_i e
          split
          · rename_i e'
            rw [← OperationPtr.getNextOp!_eq_getNextOp, hn'] at e'; cases e'
          · rename_i e'
            rw [← OperationPtr.getNextOp!_eq_getNextOp, hn] at e; cases e
            rw [← OperationPtr.getNextOp!_eq_getNextOp, hn'] at e'; cases e'
            exact ih _ _ h1
    | some a =>
      cases a' with
      | none => cases a <;> exact h2.elim
      | some a' => exact OLe.ok ⟨h1, h2⟩

/-- Two blocks that are the same but for paired symbols, values and blocks. -/
structure BlockRen (ctx ctx' : WfIRContext OpCode) (S : List (ByteArray × ByteArray)) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) (b b' : BlockPtr) : Prop where
  i : b.InBounds ctx.raw
  i' : b'.InBounds ctx'.raw
  num : b'.getNumArguments! ctx'.raw = b.getNumArguments! ctx.raw
  args : ∀ i < b.getNumArguments! ctx.raw, (ValuePtr.blockArgument (b.getArgument i), ValuePtr.blockArgument (b'.getArgument i)) ∈ L
  ops : ∃ o o', b.getFirstOp! ctx.raw = some o ∧ b'.getFirstOp! ctx'.raw = some o' ∧ ChainRen ctx ctx' S L B o o'

theorem block_ren {f : Bool} {g g' : CallOracle} (hS : SOk S) (hg : OrRen f P S g g') {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)} (hL : Vals ctx ctx' L)
    {b b' : BlockPtr} (h : BlockRen ctx ctx' S L B b b') (hi : b.InBounds ctx.raw) (hi' : b'.InBounds ctx'.raw) (vs : Array RuntimeValue) {s : InterpreterState ctx}
    {s' : InterpreterState ctx'} (hs : StRen P S L s s') :
    OLe f (OutRen P (EndRel B) S L) (interpretBlock b vs s hi (some g)) (interpretBlock b' vs s' hi' (some g')) := by
  unfold interpretBlock
  have ha := setArgs_rel hL hi hi' h.num h.args vs hs.vars
  obtain ⟨o, o', h1, h2, h3⟩ := h.ops
  refine OLe.bind (R := fun a b => VRel L a b) ?_ fun v v' hv => ?_
  · cases e : s.variables.setArgumentValues? b vs hi <;> cases e' : s'.variables.setArgumentValues? b' vs hi' <;> rw [e, e'] at ha
    · exact fun _ => ⟨_, rfl⟩
    · exact ha.elim
    · exact ha.elim
    · exact OLe.ok ha
  · dsimp only
    split
    · rename_i e
      rw [← BlockPtr.getFirstOp!_eq_getFirstOp, h1] at e; cases e
    · rename_i e
      split
      · rename_i e'
        rw [← BlockPtr.getFirstOp!_eq_getFirstOp, h2] at e'; cases e'
      · rename_i e'
        rw [← BlockPtr.getFirstOp!_eq_getFirstOp, h1] at e; cases e
        rw [← BlockPtr.getFirstOp!_eq_getFirstOp, h2] at e'; cases e'
        exact chain_ren hS hg hL h3 _ _ ⟨hv, hs.mem⟩

theorem cfg_ren {f : Bool} {g g' : CallOracle} (hS : SOk S) (hg : OrRen f P S g g') {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)} (hL : Vals ctx ctx' L)
    (hB : ∀ p ∈ B, BlockRen ctx ctx' S L B p.1 p.2) : ∀ (b : BlockPtr) (vs : Array RuntimeValue) (s : InterpreterState ctx) (h : b.InBounds ctx.raw) (b' : BlockPtr)
      (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B → StRen P S L s s' →
        OLe f (OutRen P Eq S L) (interpretBlockCFG b vs s h (some g)) (interpretBlockCFG b' vs s' h' (some g')) := by
  refine interpretBlockCFG.fixpoint_induct (some g) (fun F => ∀ (b : BlockPtr) (vs : Array RuntimeValue) (s : InterpreterState ctx) (h : b.InBounds ctx.raw) (b' : BlockPtr)
      (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B → StRen P S L s s' →
        OLe f (OutRen P Eq S L) (F b vs s h) (interpretBlockCFG b' vs s' h' (some g'))) ?_ ?_
  · refine admissible_pi_apply (β := fun b => Array RuntimeValue → InterpreterState ctx → b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
      (fun b fb => ∀ (vs : Array RuntimeValue) (s : InterpreterState ctx) (h : b.InBounds ctx.raw) (b' : BlockPtr) (s' : InterpreterState ctx')
      (h' : b'.InBounds ctx'.raw), (b, b') ∈ B → StRen P S L s s' → OLe f (OutRen P Eq S L) (fb vs s h) (interpretBlockCFG b' vs s' h' (some g'))) fun b => ?_
    refine admissible_pi_apply (β := fun _ => InterpreterState ctx → b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue)) (fun vs fv => ∀ (s : InterpreterState ctx) (h : b.InBounds ctx.raw) (b' : BlockPtr) (s' : InterpreterState ctx')
      (h' : b'.InBounds ctx'.raw), (b, b') ∈ B → StRen P S L s s' → OLe f (OutRen P Eq S L) (fv s h) (interpretBlockCFG b' vs s' h' (some g'))) fun vs => ?_
    refine admissible_pi_apply (β := fun _ => b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue)) (fun s fs => ∀ (h : b.InBounds ctx.raw) (b' : BlockPtr) (s' : InterpreterState ctx')
      (h' : b'.InBounds ctx'.raw), (b, b') ∈ B → StRen P S L s s' → OLe f (OutRen P Eq S L) (fs h) (interpretBlockCFG b' vs s' h' (some g'))) fun s => ?_
    refine admissible_pi_apply (β := fun _ => Interp (InterpreterState ctx × Array RuntimeValue)) (fun h fh => ∀ (b' : BlockPtr) (s' : InterpreterState ctx')
      (h' : b'.InBounds ctx'.raw), (b, b') ∈ B → StRen P S L s s' → OLe f (OutRen P Eq S L) fh (interpretBlockCFG b' vs s' h' (some g'))) fun h => ?_
    exact Interp.admissible_of_ub _ fun _ _ _ _ _ => trivial
  · intro F ih b vs s h b' s' h' hb hs
    rw [interpretBlockCFG.eq_1 b']
    have hbl := block_ren hS hg hL (hB _ hb) h h' vs hs
    dsimp only at hbl ⊢
    rcases e : interpretBlock b vs s h (some g) with x | (_ | x) | ⟨s1, a⟩ <;> rw [e] at hbl
    · intro hf
      obtain ⟨y, e'⟩ := hbl hf
      rw [e']; exact ⟨_, rfl⟩
    · trivial
    · intro hf
      obtain ⟨y, e'⟩ := hbl hf
      rw [e']; exact ⟨_, rfl⟩
    · obtain ⟨⟨s1', a'⟩, e', h1, h2⟩ := hbl
      rw [e']
      cases a with
      | «return» r =>
        cases a' with
        | «return» r' => exact OLe.ok ⟨h1, h2⟩
        | branch _ _ => exact h2.elim
      | branch r q =>
        cases a' with
        | «return» r' => exact h2.elim
        | branch r' q' =>
          obtain ⟨rfl, h3⟩ := h2
          have h4 := hB _ h3
          dsimp only
          rw [dite_eq_left h4.i, dite_eq_left h4.i']
          exact ih _ _ _ _ _ _ _ h3 h1

/-! ## Functions and modules -/

/-- Two functions that are the same but for paired symbols. -/
def FnRen (S : List (ByteArray × ByteArray)) (q : Fn ctx) (q' : Fn ctx') : Prop :=
  ∃ L B, Vals ctx ctx' L ∧ (∀ p ∈ B, BlockRen ctx ctx' S L B p.1 p.2) ∧ q.1.getNumRegions! ctx.raw = 1 ∧ q'.1.getNumRegions! ctx'.raw = 1 ∧
    ∃ b b', (ModuleEnv.funcOp q).getFunctionBody!.getFirstBlock! ctx.raw = some b ∧ (ModuleEnv.funcOp q').getFunctionBody!.getFirstBlock! ctx'.raw = some b' ∧ (b, b') ∈ B

theorem popFrame_keep (m : MemoryState) (d : Nat) : Keep m (m.popFrame d) := by
  refine ⟨rfl, fun i o h => ?_⟩
  unfold MemoryState.popFrame
  dsimp only
  rw [Array.getElem?_map, h]
  refine ⟨_, rfl, ?_, ?_⟩ <;> dsimp only <;> split <;> rfl

theorem func_ren {f : Bool} {g g' : CallOracle} (hS : SOk S) (hg : OrRen f P S g g') {q : Fn ctx} {q' : Fn ctx'} (h : FnRen S q q') (a : Array RuntimeValue) {m m' : MemoryState}
    (hm : MRelP P S m m') : OLe f (RRelP P S) (interpretFunction (ModuleEnv.funcOp q) a m q.2.1 (some g)) (interpretFunction (ModuleEnv.funcOp q') a m' q'.2.1 (some g')) := by
  obtain ⟨L, B, hL, hB, h1, h2, b, b', h3, h4, hb⟩ := h
  unfold interpretFunction
  have n1 : ¬ q.1.getNumRegions ctx.raw q.2.1 ≠ 1 := by rw [← OperationPtr.getNumRegions!_eq_getNumRegions q.2.1]; exact not_not.2 h1
  have n2 : ¬ q'.1.getNumRegions ctx'.raw q'.2.1 ≠ 1 := by rw [← OperationPtr.getNumRegions!_eq_getNumRegions q'.2.1]; exact not_not.2 h2
  rw [dite_eq_right n1, dite_eq_right n2]
  obtain ⟨G, rfl⟩ : ∃ G, m' = setG G m := ⟨_, hm.eq⟩
  have hs : StRen (ctx := ctx) (ctx' := ctx') P S L { «variables» := .empty ctx, memory := { m with depth := m.depth + 1 } }
      { «variables» := .empty ctx', memory := { setG G m with depth := (setG G m).depth + 1 } } :=
    ⟨fun _ _ _ => by simp [VariableState.empty, VariableState.getVar?], hm.keep (r := { m with depth := m.depth + 1 }) (.of_objects rfl rfl)⟩
  refine OLe.bind (R := OutRen P Eq S L) ?_ ?_
  · unfold interpretRegion
    split
    · rename_i e
      rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, h3] at e; cases e
    · rename_i e
      split
      · rename_i e'
        rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, h4] at e'; cases e'
      · rename_i e'
        rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, h3] at e; cases e
        rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, h4] at e'; cases e'
        exact cfg_ren hS hg hL hB _ _ _ _ _ _ _ hb hs
  · rintro ⟨⟨v, m1⟩, r⟩ ⟨⟨v', m1'⟩, r'⟩ ⟨⟨-, h5⟩, h6⟩
    have h5 : MRelP P S m1 m1' := h5
    cases (show r = r' from h6)
    obtain ⟨G', rfl⟩ : ∃ G', m1' = setG G' m1 := ⟨_, h5.eq⟩
    exact OLe.ok ⟨h5.keep (popFrame_keep m1 m.depth), rfl⟩

/-- **Functions with paired symbols are the same but for paired symbols**, and the other symbols of the pairs have no function. -/
def ModRen (S : List (ByteArray × ByteArray)) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Prop :=
  ∀ s s', (s, s') ∈ S → match M.functions[s]?, M'.functions[s']? with
    | some q, some q' => FnRen S q q'
    | none, none => True
    | _, _ => False

/-- **The linked functions are renamed alike**: on memories that are the same but for the symbols, the outcomes are. -/
def ExtRen (f : Bool) (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Prop :=
  ∀ s s', (s, s') ∈ S → M.functions[s]? = none → ∀ a m m', MRelP P S m m' → OLe f (RRelP P S) (extO M s a m) (extO M' s' a m')

/-- **A module with other symbols has the same runs.** -/
theorem run_ren {f : Bool} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} (hS : SOk S) (h : ModRen S M M') (hE : ExtRen f P S M M') : OrRen f P S (interpretSym M) (interpretSym M') := by
  refine interpretSym.fixpoint_induct M (fun F => OrRen f P S F (interpretSym M')) ?_ ?_
  · refine admissible_pi_apply (β := fun _ => Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
      (fun s fs => ∀ s', (s, s') ∈ S → ∀ a m m', MRelP P S m m' → OLe f (RRelP P S) (fs a m) (interpretSym M' s' a m')) fun s => ?_
    refine admissible_pi _ fun s' => ?_
    refine admissible_pi _ fun _ => ?_
    refine admissible_pi_apply (β := fun _ => MemoryState → Interp (MemoryState × Array RuntimeValue))
      (fun a fa => ∀ m m', MRelP P S m m' → OLe f (RRelP P S) (fa m) (interpretSym M' s' a m')) fun a => ?_
    refine admissible_pi_apply (β := fun _ => Interp (MemoryState × Array RuntimeValue))
      (fun m fm => ∀ m', MRelP P S m m' → OLe f (RRelP P S) fm (interpretSym M' s' a m')) fun m => ?_
    exact Interp.admissible_of_ub _ fun _ _ => trivial
  · intro F ih s s' hs a m m' hm
    have hk := h s s' hs
    rw [interpretSym.eq_1 M']
    dsimp only
    cases e : M.functions[s]? with
    | some q =>
      cases e' : M'.functions[s']? with
      | some q' => rw [e, e'] at hk; exact func_ren hS ih hk a hm
      | none => rw [e, e'] at hk; cases hk
    | none =>
      cases e' : M'.functions[s']? with
      | some q' => rw [e, e'] at hk; cases hk
      | none =>
        have := hE s s' hs e a m m' hm
        unfold extO at this
        cases h1 : M.externals s <;> cases h2 : M'.externals s' <;> rw [h1, h2] at this <;> exact this

end Hydropus.Rename
