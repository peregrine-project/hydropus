import Middle.Inline.Accept.Layout
import Middle.Inline.Accept.Refs
import Middle.RouteRR.RcM.Module
import PureVeir.Proof.ShapesA

/-!
# The check of the shapes accepts every built function

`funcShapedA`, `funcShapedB` (PureVeir) compare a function of the text with the function of VeIR's module. `RcM.build_shaped` gives the shapes that they check, as a
proposition; the emitter computes the checks. **Here: they are true of every function that the builder made** (`FnAre.shapedA`, `funcShaped_plain`), if the calls have the
result types `ty`. `ModShapes.lean` has the statement for a module.

* `opD_shapedA`, `termD_shapedB`: the converse of the soundness of the checks for one operation.
* `FnAre.vm`, `FnAre.ptr`: the lists `vmList`, `ptrList` that the checks read from the module are those of the builder.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Accept

variable {c c' c'' : WfIRContext OpCode} {L L' : Names} {P P' : Labels}

/-! ## One operation -/

theorem tm_int_B (w : Nat) : isIntTyB (Tm (.i w)) w = true := by
  obtain ⟨sg, h⟩ := isInt w
  unfold isIntTyB
  rw [h]
  exact decide_eq_true rfl
theorem tm_any_B (w : Nat) : intTyAnyB (Tm (.i w)) = true := by
  obtain ⟨sg, h⟩ := isInt w
  unfold intTyAnyB
  rw [h]
theorem tm_ptr_B : isPtrTyB (Tm .ptr) = true := by
  obtain ⟨pa, h⟩ := isPtr
  unfold isPtrTyB
  rw [h]

theorem operandsB_of {o : OperationPtr} {vm : VMap} {as : List String} (h : OperandsAre (vctx := c) vm o as) : operandsB (vctx := c) vm o as = true := by
  obtain ⟨ps, h1, h2⟩ := h
  simp [operandsB, h1, h2]

theorem resultIsB_of {o : OperationPtr} {vm : VMap} {r : String} (h : ResultIs (vctx := c) vm o r) : resultIsB (vctx := c) vm o r = true := by
  simp only [resultIsB, Bool.and_eq_true, decide_eq_true_eq]
  exact h

/-- What the checks ask of a call. -/
def CallTyA (ty : ByteArray → Option MTy) : MOp → Prop
  | .call _ rty f _ => ty (sym f) = some rty
  | .callInd _ rty _ _ => rty = .ptr
  | _ => True

/-- **An operation that `opD` describes passes the check.** -/
theorem opD_shapedA {ty : ByteArray → Option MTy} {o : OperationPtr} (hle : L.Le L') {mop : MOp} {d : OpD} (hd : opD L mop = some d) (h : IsOp c o d [])
    (hr : ResBound L' o d) (hcall : CallTyA ty mop) : opShapedA (vctx := c) Tm ty L'.vm o mop = true := by
  cases mop with
  | const r t v =>
    cases t with
    | ptr => cases hd
    | i w =>
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre rfl)⟩, h2⟩, tm_int_B w⟩, ?_⟩
      rw [h.props]
      simp [ofInt_signedOf w v]
  | binop r op t a b =>
    cases t with
    | ptr => cases hd
    | i w =>
      simp only [opD] at hd
      split at hd
      · rename_i k hk
        split at hd
        · rename_i pr p q hpr hp hq
          cases hd
          obtain ⟨h1, h2⟩ := h.resultIs hr rfl
          simp only [opShapedA, opShapedB, hk, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre ?_)⟩, h2⟩, tm_int_B w⟩, ?_⟩
          · simp [valOf_vm hle hp, valOf_vm hle hq]
          · have hpp := h.props
            cases k <;> cases hpr <;> simp only [noFlagsB] <;> simp [hpp]
        · cases hd
      · cases hd
  | icmp r pred t a b =>
    cases t with
    | ptr => cases hd
    | i w =>
      simp only [opD] at hd
      split at hd
      · rename_i pr p q hpr hp hq
        cases hd
        obtain ⟨h1, h2⟩ := h.resultIs hr rfl
        simp only [opShapedA, opShapedB, hpr, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre (by simp [valOf_vm hle hp, valOf_vm hle hq]))⟩, tm_int_B 1⟩, h2⟩, by rw [h.props]⟩
      · cases hd
  | cast r op src dst a =>
    simp only [opD] at hd
    split at hd
    · rename_i p hp
      have ha : [a].mapM L'.vm = some [p] := by simp [valOf_vm hle hp]
      cases src with
      | i wa =>
        cases dst with
        | i wb =>
          simp only at hd
          split at hd
          · rename_i hop
            cases hd
            obtain ⟨h1, h2⟩ := h.resultIs hr rfl
            have hty := h.type
            have hpp := h.props
            simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨resultIsB_of h1, operandsB_of (h.operandsAre ha)⟩, h2⟩, ?_⟩
            simp only at hty hpp
            simp [castCaseB, hop, tm_int_B, hty, hpp]
          · split at hd
            · rename_i hop
              cases hd
              obtain ⟨h1, h2⟩ := h.resultIs hr rfl
              have hty := h.type
              have hpp := h.props
              simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨resultIsB_of h1, operandsB_of (h.operandsAre ha)⟩, h2⟩, ?_⟩
              simp only at hty hpp
              simp [castCaseB, hop, tm_int_B, hty, hpp]
            · cases hd
        | ptr =>
          simp only at hd
          split at hd
          · rename_i hop
            obtain ⟨hop, rfl⟩ := hop
            cases hd
            obtain ⟨h1, h2⟩ := h.resultIs hr rfl
            have hty := h.type
            simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨resultIsB_of h1, operandsB_of (h.operandsAre ha)⟩, h2⟩, ?_⟩
            simp only at hty
            simp [castCaseB, hop, tm_ptr_B, hty]
          · cases hd
      | ptr =>
        cases dst with
        | i wb =>
          simp only at hd
          split at hd
          · rename_i hop
            obtain ⟨hop, rfl⟩ := hop
            cases hd
            obtain ⟨h1, h2⟩ := h.resultIs hr rfl
            have hty := h.type
            simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨resultIsB_of h1, operandsB_of (h.operandsAre ha)⟩, h2⟩, ?_⟩
            simp only at hty
            simp [castCaseB, hop, tm_int_B, hty]
          · cases hd
        | ptr => cases hd
    · cases hd
  | gep r b off =>
    simp only [opD] at hd
    split at hd
    · rename_i p hp
      split at hd
      · rename_i hoff
        cases hd
        obtain ⟨h1, h2⟩ := h.resultIs hr rfl
        simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre (by simp [valOf_vm hle hp]))⟩, h2⟩, tm_ptr_B⟩, by rw [h.props]; rfl⟩,
          by rw [h.props]; rfl⟩, by omega⟩
      · cases hd
    · cases hd
  | gepDyn r b i =>
    simp only [opD] at hd
    split at hd
    · rename_i p q hp hq
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre (by simp [valOf_vm hle hp, valOf_vm hle hq]))⟩, h2⟩, tm_ptr_B⟩,
        by rw [h.props]; rfl⟩, by rw [h.props]; rfl⟩
    · cases hd
  | load r t p =>
    simp only [opD] at hd
    split at hd
    · rename_i q hp
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre (by simp [valOf_vm hle hp]))⟩, h2⟩, ?_⟩, ?_⟩
      · rw [h.props]; simp [Llvm.accessAlignment, loadProps]
      · cases t with
        | i w => simp [tm_any_B]
        | ptr => simp [tm_ptr_B]
    · cases hd
  | store v t p =>
    simp only [opD] at hd
    split at hd
    · rename_i q1 q2 hv hp
      cases hd
      simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨h.type, by simp [h.numRes]⟩, operandsB_of (h.operandsAre (by simp [valOf_vm hle hv, valOf_vm hle hp]))⟩, by rw [h.props]; show (1 : Int) ≠ 0; decide⟩,
        by rw [h.props]; show (1 : Int).toNat = 1; decide⟩
    · cases hd
  | call r rty f args =>
    simp only [opD] at hd
    split at hd
    · rename_i ps ref hps href
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨resultIsB_of h1, operandsB_of (h.operandsAre (mapM_valOf_vm hle hps))⟩, ?_⟩, h2⟩, hcall⟩
      rw [callee_of_call h.type h.props]
      simp [refOf_getName href]
    · cases hd
  | callInd r rty fp args =>
    simp only [opD] at hd
    split at hd
    · rename_i p ps hp hps
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨resultIsB_of h1, operandsB_of (h.operandsAre ?_)⟩, ?_⟩, h2⟩, hcall⟩
      · simp [List.mapM_cons, valOf_vm hle hp, mapM_valOf_vm hle hps]
      · rw [callee_of_call h.type h.props]; rfl
    · cases hd
  | addressof r s =>
    simp only [opD] at hd
    split at hd
    · rename_i ref href
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      simp only [opShapedA, opShapedB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre rfl)⟩, h2⟩, tm_ptr_B⟩, by rw [h.props]; exact refOf_getName href⟩
    · cases hd
  | alloca r n =>
    simp only [opD] at hd
    split at hd
    · rename_i p hp
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨h.type, resultIsB_of h1⟩, operandsB_of (h.operandsAre (by simp [valOf_vm hle hp]))⟩, h2⟩, tm_ptr_B⟩, by rw [h.props]; rfl⟩
    · cases hd
  | memcpy d s n =>
    simp only [opD] at hd
    split at hd
    · rename_i p q r h1 h2 h3
      cases hd
      simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h.type, by simp [h.numRes]⟩, operandsB_of (h.operandsAre (by simp [valOf_vm hle h1, valOf_vm hle h2, valOf_vm hle h3]))⟩
    · cases hd

/-- **A terminator that `termD` describes passes the check.** -/
theorem termD_shapedB (hle : L.Le L') (hL : NOk c L') (hP : POk c P) {o : OperationPtr} {t : MTerm} {d : OpD} (hd : termD L P t = some d) (h : IsOp c o d []) :
    termShapedB (vctx := c) L'.vm P.ptr o t = true := by
  have hs := termD_shaped hle hL hP hd h
  match t, hd, hs with
  | .ret v, _, hs =>
    obtain ⟨h1, h2, h3⟩ := hs
    simp only [termShapedB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, operandsB_of h3⟩
  | .br l args, _, hs =>
    obtain ⟨h1, h2, h3, β, h4, h5, h6⟩ := hs
    simp only [termShapedB, h5, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨h1, h2⟩, operandsB_of h3⟩, h4, fun j hj => ?_⟩
    obtain ⟨p, h7, h8⟩ := h6 j hj
    simp [brArgB, h7, h8]
  | .condBr b t [] f [], _, hs =>
    obtain ⟨h1, h2, h3, βt, βf, h4, h5, h6, h7⟩ := hs
    simp only [termShapedB, h4, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h1, h2⟩, operandsB_of h3⟩, ⟨h5, h6⟩, h7⟩
  | .condBr _ _ (_ :: _) _ _, hd, _ => cases hd
  | .condBr _ _ [] _ (_ :: _), hd, _ => cases hd
  | .switch v (.i w) dl cs, _, hs =>
    obtain ⟨h1, h2, h3, βd, βs, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
    simp only [termShapedB, h4, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨h1, h2⟩, operandsB_of h3⟩, ⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩, ?_⟩, h11⟩
    rw [h10]
    simp
  | .switch _ .ptr _ _, hd, _ => cases hd
  | .unreachable, hd, _ =>
    cases hd
    simp only [termShapedB, decide_eq_true_eq]
    exact h.type

/-! ## The operations of a block -/

/-- **The operations of a block pass the check.** -/
theorem OpsAre.shapedA {ty : ByteArray → Option MTy} (hL : NOk c L) (hP : POk c P) : ∀ {ops : List MOp} {o l : OperationPtr} {t : MTerm}, OpsAre c L P o ops t l →
    (∀ op ∈ ops, CallTyA ty op) → opsShapedA (vctx := c) Tm ty L.vm P.ptr o ops t = true
  | [], o, _, t, ⟨_, ⟨L₀, d, h1, h2, h3⟩⟩, _ => by
    simp only [opsShapedA, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h3.inb, termD_shapedB h1 hL hP h2 h3⟩
  | op :: ops, o, _, t, ⟨⟨L₀, d, h1, h2, h3, h4⟩, o', h5, h6⟩, hc => by
    simp only [opsShapedA]
    rw [dite_eq_left h3.inb, Bool.and_eq_true]
    refine ⟨opD_shapedA h1 h2 h3 h4 (hc op (List.mem_cons_self ..)), ?_⟩
    rw [← OperationPtr.getNextOp!_eq_getNextOp h3.inb, h5]
    exact h6.shapedA hL hP fun x hx => hc x (List.mem_cons_of_mem _ hx)

/-- The results of the operations, as `vmList` lists them. -/
def resL (ops : List MOp) (os : List OperationPtr) : List (String × ValuePtr) :=
  (ops.zip os).filterMap fun (mop, o) => (mopRes? mop).map fun r => (r, ValuePtr.opResult (o.getResult 0))

theorem mopRes_def (op : MOp) : mopRes? op = (opDef op).map (·.1) := by cases op <;> rfl

/-- What `vmList` lists for the operations of a block. -/
theorem OpsAre.res : ∀ {ops : List MOp} {o l : OperationPtr} {t : MTerm}, OpsAre c L P o ops t l →
    (resL ops (opsFrom c.raw ops.length (some o))).map (·.1) = opsK ops ∧
      ∀ s p, (s, p) ∈ resL ops (opsFrom c.raw ops.length (some o)) → L.vm s = some p
  | [], _, _, _, _ => ⟨rfl, by simp [resL]⟩
  | op :: ops, o, _, _, ⟨⟨L₀, d, h1, h2, h3, h4⟩, o', h5, h6⟩ => by
    obtain ⟨g1, g2⟩ := h6.res
    have hd := opD_res h2
    have e : opsFrom c.raw (op :: ops).length (some o) = o :: opsFrom c.raw ops.length (some o') := by
      rw [List.length_cons, opsFrom, h5]
    rw [e, opsK_cons]
    have e2 : resL (op :: ops) (o :: opsFrom c.raw ops.length (some o')) =
        ((opDef op).map fun q => (q.1, ValuePtr.opResult (o.getResult 0))).toList ++ resL ops (opsFrom c.raw ops.length (some o')) := by
      cases op <;> rfl
    rw [e2]
    refine ⟨?_, fun s p hm => ?_⟩
    · rw [List.map_append, g1]
      cases opDef op <;> rfl
    · rcases List.mem_append.1 hm with hm | hm
      · cases hq : opDef op with
        | none => rw [hq] at hm; simp at hm
        | some q =>
          rw [hq] at hm
          simp only [Option.map_some, Option.toList, List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          simp [Names.vm, h4 q.1 q.2 (by rw [hd, hq])]
      · exact g2 s p hm

/-! ## The lists of the check -/

theorem BlksAre.from : ∀ {βs : List BlockPtr} {β l : BlockPtr}, BlksAre c β βs l → blocksFrom c.raw (βs.length + 1) (some β) = β :: βs
  | [], β, _, _ => by simp [blocksFrom]
  | β' :: βs, β, _, ⟨h1, h2⟩ => by
    rw [List.length_cons, blocksFrom, h1, h2.from]

/-- Two lists with the same names and values give the same map. -/
theorem lookup_ext {α : Type} {L1 : List (String × α)} {f : String → Option α} (h : ∀ s p, (s, p) ∈ L1 → f s = some p)
    (hk : ∀ s p, f s = some p → s ∈ L1.map (·.1)) (s : String) : L1.lookup s = f s := by
  cases h1 : L1.lookup s with
  | some p => exact (h s p (lookup_mem h1)).symm
  | none =>
    cases h2 : f s with
    | none => rfl
    | some p =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hk s p h2)
      rw [List.lookup_eq_none_iff] at h1
      simpa using h1 q hq

/-- The values of a list whose names differ are different if the map is injective. -/
theorem nodup_values {L1 : List (String × ValuePtr)} {f : VMap} (hf : f.Inj) (h : ∀ s p, (s, p) ∈ L1 → f s = some p) (hn : (L1.map (·.1)).Nodup) :
    (L1.map (·.2)).Nodup := by
  induction L1 with
  | nil => simp
  | cons q L1 ih =>
    rw [List.map_cons, List.nodup_cons] at hn ⊢
    refine ⟨fun hm => hn.1 ?_, ih (fun s p hp => h s p (List.mem_cons_of_mem _ hp)) hn.2⟩
    obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
    have h1 := h x.1 x.2 (List.mem_cons_of_mem _ hx)
    have h2 := h q.1 q.2 (List.mem_cons_self ..)
    rw [he] at h1
    have := hf _ _ _ h1 h2
    exact List.mem_map.2 ⟨x, hx, this⟩

/-- What `vmList` lists for one block. -/
def blkL (c : WfIRContext OpCode) (x : MBlock × BlockPtr) : List (String × ValuePtr) :=
  (x.1.args.zipIdx.map fun (a, i) => (a.1, ValuePtr.blockArgument (x.2.getArgument i))) ++
    ((x.1.ops.toList.zip (opsFrom c.raw x.1.ops.size (x.2.getFirstOp! c.raw))).filterMap
      fun (mop, o) => (mopRes? mop).map fun r => (r, ValuePtr.opResult (o.getResult 0)))

variable {fn : MFunc} {o : OperationPtr} {β0 : BlockPtr} {βs : List BlockPtr}

theorem blkL_ok {b : MBlock} {β : BlockPtr} (h1 : HasBlock L P b β) (h2 : OpsIn c L P b β) :
    (blkL c (b, β)).map (·.1) = b.args.map (·.1) ++ opsK b.ops.toList ∧ ∀ s p, (s, p) ∈ blkL c (b, β) → L.vm s = some p := by
  obtain ⟨o0, l, h3, h4, -⟩ := h2
  obtain ⟨g1, g2⟩ := h4.res
  have e : blkL c (b, β) = (b.args.zipIdx.map fun (a, i) => (a.1, ValuePtr.blockArgument (β.getArgument i))) ++
      resL b.ops.toList (opsFrom c.raw b.ops.toList.length (some o0)) := by
    unfold blkL resL
    rw [h3, Array.length_toList]
  rw [e]
  refine ⟨?_, fun s p hm => ?_⟩
  · rw [List.map_append, g1]
    congr 1
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi hi' => by simp
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨⟨a, i⟩, ha, he⟩ := List.mem_map.1 hm
      cases he
      obtain ⟨hi, rfl⟩ : ∃ h : i < b.args.length, b.args[i] = a := by
        have := List.mem_zipIdx' ha
        exact ⟨this.1, this.2.symm⟩
      simp [Names.vm, h1.2 i hi]
    · exact g2 s p hm

/-- The blocks of the check are those of the builder. -/
theorem FnAre.parsed {M : ModuleEnv c} (h : FnAre c fn o L P β0 βs) {f : _} (hf : M.functions[sym fn.name]? = some f) (ho : f.1 = o) :
    parsedBlocks M fn = fn.blocks.zip (β0 :: βs) := by
  obtain ⟨l, hc, -⟩ := h.chain
  have hlen : fn.blocks.length = βs.length + 1 := by simpa using List.Forall₂.length_eq h.args
  unfold parsedBlocks
  rw [hf]
  dsimp only
  rw [ho, h.first, hlen, hc.from]

theorem BlkArgs.zip : ∀ {bs : List MBlock} {βs : List BlockPtr}, BlkArgs L P bs βs → ∀ x ∈ bs.zip βs, x.1 ∈ bs ∧ x.2 ∈ βs ∧ HasBlock L P x.1 x.2
  | [], _, _, x, hx => by simp at hx
  | _ :: _, _ :: _, .cons h hF, x, hx => by
    rw [List.zip_cons_cons] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨List.mem_cons_self .., List.mem_cons_self .., h⟩
    · obtain ⟨h1, h2, h3⟩ := BlkArgs.zip hF x hx
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

theorem zip_fst {α β : Type} : ∀ {l : List α} {l' : List β}, l.length = l'.length → (l.zip l').map (·.1) = l
  | [], [], _ => rfl
  | a :: l, b :: l', h => by simp [zip_fst (l := l) (l' := l') (by simpa using h)]

/-- The names of `vmList`. -/
theorem names_blkL {xs : List (MBlock × BlockPtr)} (h : ∀ x ∈ xs, (blkL c x).map (·.1) = x.1.args.map (·.1) ++ opsK x.1.ops.toList) :
    ((xs.flatMap (blkL c)).map (·.1)).Perm (argsK (xs.map (·.1)) ++ defsK (xs.map (·.1))) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, h x (List.mem_cons_self ..)]
    refine ((ih fun y hy => h y (List.mem_cons_of_mem _ hy)).append_left _).trans ?_
    simp only [argsK, defsK, List.map_cons, List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- The names of the arguments and of the results differ. -/
theorem FnAre.names_nodup (h : FnAre c fn o L P β0 βs) : (argsK fn.blocks ++ defsK fn.blocks).Nodup := (h.keys.nodup_iff).1 h.keysN

/-- **The list of the values that the check reads is that of the builder.** -/
theorem FnAre.vm {M : ModuleEnv c} (h : FnAre c fn o L P β0 βs) {f : _} (hf : M.functions[sym fn.name]? = some f) (ho : f.1 = o) :
    vmL (vmList M fn) = L.vm ∧ ((vmList M fn).map (·.2)).Nodup := by
  have hk := h.keys.symm
  have hz := h.args.zip
  have hlen : fn.blocks.length = (β0 :: βs).length := List.Forall₂.length_eq h.args
  have e : vmList M fn = (fn.blocks.zip (β0 :: βs)).flatMap (blkL c) := by
    unfold vmList
    rw [h.parsed hf ho]
    rfl
  have hx : ∀ x ∈ fn.blocks.zip (β0 :: βs), (blkL c x).map (·.1) = x.1.args.map (·.1) ++ opsK x.1.ops.toList ∧ ∀ s p, (s, p) ∈ blkL c x → L.vm s = some p :=
    fun x hx => blkL_ok (hz x hx).2.2 (h.ops _ (hz x hx).1 _ _ (hz x hx).2.2.1)
  have hv : ∀ s p, (s, p) ∈ vmList M fn → L.vm s = some p := by
    intro s p hm
    rw [e] at hm
    obtain ⟨x, h1, h2⟩ := List.mem_flatMap.1 hm
    exact (hx x h1).2 s p h2
  have hp : ((vmList M fn).map (·.1)).Perm (argsK fn.blocks ++ defsK fn.blocks) := by
    have := names_blkL (c := c) fun x hx' => (hx x hx').1
    rw [zip_fst hlen] at this
    rw [e]; exact this
  refine ⟨funext fun s => lookup_ext hv (fun s p hs => ?_) s, nodup_values h.names.vm_inj hv ((hp.nodup_iff).2 h.names_nodup)⟩
  rw [hp.mem_iff, hk.mem_iff]
  simp only [Names.vm, Option.map_eq_some_iff] at hs
  obtain ⟨q, hq, -⟩ := hs
  exact List.mem_map.2 ⟨_, lookup_mem hq, rfl⟩

/-- **The list of the blocks that the check reads is that of the builder.** -/
theorem FnAre.ptr {M : ModuleEnv c} (h : FnAre c fn o L P β0 βs) {f : _} (hf : M.functions[sym fn.name]? = some f) (ho : f.1 = o) :
    ptrL (ptrList M fn) = P.ptr := by
  have hz := h.args.zip
  have hlen : fn.blocks.length = (β0 :: βs).length := List.Forall₂.length_eq h.args
  have e : ptrList M fn = (fn.blocks.zip (β0 :: βs)).map fun x => (x.1.label, x.2) := by
    unfold ptrList
    rw [h.parsed hf ho]
  refine funext fun s => lookup_ext (fun s p hm => ?_) (fun s p hs => ?_) s
  · rw [e] at hm
    obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
    cases he
    simp [Labels.ptr, (hz x hx).2.2.1]
  · simp only [Labels.ptr, Option.map_eq_some_iff] at hs
    obtain ⟨q, hq, -⟩ := hs
    have := (h.keysP s).1 (List.mem_map.2 ⟨_, lookup_mem hq, rfl⟩)
    rw [e, List.map_map]
    rw [← zip_fst hlen, List.map_map] at this
    exact this

/-! ## The function -/

/-- **A built function passes the check with the operations of `pg_apply_1`.** -/
theorem FnAre.shapedA {M : ModuleEnv c} {ty : ByteArray → Option MTy} (h : FnAre c fn o L P β0 βs) {f : _} (hf : M.functions[sym fn.name]? = some f) (ho : f.1 = o)
    (hc : ∀ b ∈ fn.blocks, ∀ op ∈ b.ops.toList, CallTyA ty op) :
    funcShapedA M Tm ty fn (vmList M fn) (ptrList M fn) = true := by
  obtain ⟨h1, h2⟩ := h.vm hf ho
  have h3 := h.ptr hf ho
  unfold funcShapedA
  rw [h1, h3, hf]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨h2, List.all_eq_true.2 fun b hb => ?_⟩, ?_, ?_⟩
  · obtain ⟨β, -, hβ⟩ := h.args.mem hb
    obtain ⟨o0, l, g1, g2, -⟩ := h.ops b hb β _ hβ.1
    have hin := h.labels.inb hβ.1
    have hp : P.ptr b.label = some β := by simp [Labels.ptr, hβ.1]
    unfold blockShapedA
    rw [hp]
    dsimp only
    rw [dite_eq_left hin, ← BlockPtr.getFirstOp!_eq_getFirstOp hin, g1]
    simp only [argsAreB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by simpa using h.labels.nargs hβ.1, fun j hj => by simp [Names.vm, hβ.2 j hj]⟩, hβ.nodup⟩, g2.shapedA h.names h.labels (hc b hb)⟩
  · rw [← OperationPtr.getNumRegions!_eq_getNumRegions f.2.1, ho, h.isOp.numRegs]; rfl
  · have ha := h.args
    have hen := h.entry
    cases hbs : fn.blocks with
    | nil => rw [hbs] at ha; cases ha
    | cons b0 more =>
      rw [hbs] at ha
      obtain ⟨hb0, -⟩ : HasBlock L P b0 β0 ∧ BlkArgs L P more βs := by cases ha with | cons a b => exact ⟨a, b⟩
      have hp : P.ptr b0.label = some β0 := by simp [Labels.ptr, hb0.1]
      simp only [entryOK, hbs, decide_eq_true_eq] at hen
      dsimp only
      rw [hp]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨h.labels.inb hb0.1, ?_⟩, fun j hj => h.labels.argTy hb0.1 j _ (by rw [hen]; simp [hj])⟩
      have := h.first
      rw [← ho] at this
      exact this

/-! ## Functions without the operations of `pg_apply_1` -/

theorem opShaped_plain {ty : ByteArray → Option MTy} {vm : VMap} {o : OperationPtr} {op : MOp} (h : plainOp op = true) :
    opShapedA (vctx := c) Tm ty vm o op = opShapedB (vctx := c) Tm ty vm o op := by
  cases op <;> first | rfl | cases h

theorem opsShaped_plain {ty : ByteArray → Option MTy} {vm : VMap} {ptr : String → Option BlockPtr} : ∀ {ops : List MOp} {o : OperationPtr} {t : MTerm},
    ops.all plainOp = true → opsShapedA (vctx := c) Tm ty vm ptr o ops t = opsShapedB (vctx := c) Tm ty vm ptr o ops t
  | [], _, _, _ => rfl
  | op :: ops, o, t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [opsShapedA, opsShapedB, opShaped_plain h.1, opsShaped_plain h.2]
    rfl

/-- For such functions the two checks are the same. -/
theorem funcShaped_plain {M : ModuleEnv c} {ty : ByteArray → Option MTy} {L1 : List (String × ValuePtr)} {P1 : List (String × BlockPtr)} (h : plainFn fn = true) :
    funcShapedB M Tm ty fn L1 P1 = funcShapedA M Tm ty fn L1 P1 := by
  have e : fn.blocks.all (blockShapedA (vctx := c) Tm ty (vmL L1) (ptrL P1)) = fn.blocks.all (blockShapedB (vctx := c) Tm ty (vmL L1) (ptrL P1)) := by
    have : ∀ b ∈ fn.blocks, blockShapedA (vctx := c) Tm ty (vmL L1) (ptrL P1) b = blockShapedB (vctx := c) Tm ty (vmL L1) (ptrL P1) b := by
      intro b hb
      have hb' := List.all_eq_true.1 h b hb
      unfold blockShapedA blockShapedB
      simp only [opsShaped_plain hb']
      rfl
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h b hb => by rw [← this b hb]; exact h b hb, fun h b hb => by rw [this b hb]; exact h b hb⟩
  unfold funcShapedA funcShapedB
  rw [e]
  rfl

end Middle.Inline.Accept
