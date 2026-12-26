import Middle.RouteRR.RcM.ExtBlock

/-!
# The operations that the builder makes have the shapes of the emitted ones

* `Names.vm`, `Labels.ptr`: the maps of `FuncShapedC`, read from the lists of the builder.
* `opD_shaped`, `termD_shaped`: an operation that `opD` (`termD`) describes is `OpShaped` (`TermShaped`). The name
  list may have grown since.
* `CallTy ty`: what an operation must satisfy for `ty`, the types of the functions: the result type of a direct call is
  the one of the function called; that of an indirect call is the one of all functions.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)

namespace Middle.RouteRR.RcM

variable {c c' : WfIRContext OpCode}

def Names.vm (L : Names) : VMap := fun s => (L.lookup s).map (·.1)
def Labels.ptr (P : Labels) : String → Option BlockPtr := fun l => (P.lookup l).map (·.1)

/-- `L'` has the names of `L` with the same values and types. -/
def Names.Le (L L' : Names) : Prop := ∀ s q, L.lookup s = some q → L'.lookup s = some q

theorem Names.Le.refl (L : Names) : L.Le L := fun _ _ h => h
theorem Names.Le.trans {L L' L'' : Names} (h : L.Le L') (h' : L'.Le L'') : L.Le L'' := fun s q hq => h' s q (h s q hq)

theorem valOf_lookup {L : Names} {a : MArg} {p : ValuePtr} (h : valOf L a = some p) :
    L.lookup a.1 = some (p, a.2) := by
  unfold valOf at h
  split at h
  · rename_i q t hl
    split at h
    · rename_i ht; cases h; rw [hl, ht]
    · cases h
  · cases h

theorem valOf_vm {L L' : Names} (hle : L.Le L') {a : MArg} {p : ValuePtr} (h : valOf L a = some p) :
    L'.vm a.1 = some p := by
  simp [Names.vm, hle _ _ (valOf_lookup h)]

theorem mapM_valOf_vm {L L' : Names} (hle : L.Le L') : ∀ {as : List MArg} {ps : List ValuePtr},
    as.mapM (valOf L) = some ps → (as.map (·.1)).mapM L'.vm = some ps
  | [], ps, h => by simpa using h
  | a :: as, ps, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, qs, hq, rfl⟩ := h
    simp [List.mapM_cons, valOf_vm hle hp, mapM_valOf_vm hle hq]

theorem blkOf_lookup {P : Labels} {l : String} {ts : List MTy} {β : BlockPtr} (h : blkOf P l ts = some β) :
    P.lookup l = some (β, ts) := by
  unfold blkOf at h
  split at h
  · rename_i q t hl
    split at h
    · rename_i ht; cases h; rw [hl, ht]
    · cases h
  · cases h

theorem blkOf_ptr {P : Labels} {l : String} {ts : List MTy} {β : BlockPtr} (h : blkOf P l ts = some β) :
    P.ptr l = some β := by
  simp [Labels.ptr, blkOf_lookup h]

/-- The constant that the emitter prints has the bits of the constant of the model. -/
theorem ofInt_signedOf (w : Nat) (v : Int) : BitVec.ofInt w (signedOf w v) = BitVec.ofInt w v := by
  apply BitVec.eq_of_toNat_eq
  have h : signedOf w v % (2 : Int) ^ w = v % (2 : Int) ^ w := by
    unfold signedOf
    simp only
    split
    · rw [Int.sub_emod_right, Int.emod_emod]
    · rw [Int.emod_emod]
  simp only [BitVec.toNat_ofInt]
  push_cast
  rw [h]

/-- The result of a call has the type that `ty` gives. -/
def CallTy (ty : ByteArray → Option MTy) : MOp → Prop
  | .call _ rty f _ => ty (sym f) = some rty
  | .callInd _ rty _ _ => ∀ s, ty s = some rty
  | _ => True

/-- The result of `o`, if `d` has one, is bound to its name. -/
def ResBound (L : Names) (o : OperationPtr) (d : OpD) : Prop :=
  ∀ r t, d.res = some (r, t) → L.lookup r = some (.opResult (o.getResult 0), t)

theorem isInt (w : Nat) : IsIntTy (Tm (.i w)) w := E2E.tm_int w
theorem isPtr : IsPtrTy (Tm .ptr) := E2E.tm_ptr

section
variable {L L' : Names} {o : OperationPtr}

theorem IsOp.resultIs {d : OpD} (h : IsOp c o d []) (hr : ResBound L' o d) {r : String} {t : MTy}
    (hd : d.res = some (r, t)) : ResultIs (vctx := c) L'.vm o r ∧ o.getResultTypes! c.raw = #[Tm t] := by
  refine ⟨⟨by simp [h.numRes, hd], by simp [Names.vm, hr r t hd]⟩, by simp [h.resTypes, hd]⟩

theorem IsOp.operandsAre {d : OpD} (h : IsOp c o d []) {as : List String} (ha : as.mapM L'.vm = some d.args) :
    OperandsAre (vctx := c) L'.vm o as := ⟨_, ha, h.operands⟩

/-- The callee of an `llvm.call` without further attributes. -/
theorem callee_of_call {r : Option FlatSymbolRefAttr} (ht : o.getOpType! c.raw = OpCode.llvm Llvm.call)
    (hp : o.getProperties! c.raw (OpCode.llvm Llvm.call) = (⟨r, .empty⟩ : LLVMCallProperties)) :
    o.callee? c.raw = some (r.elim .indirect fun ref => (ref.getName?.map .direct).getD .other) := by
  unfold OperationPtr.callee?
  have hI : ∀ t : OpCode, t = OpCode.llvm Llvm.call → HasOpInfo.callOpInterface? t ≠ none := by
    rintro _ rfl h; cases h
  split
  · rename_i h; exact absurd h (hI _ ht)
  · simp only [hp]; cases r <;> rfl
  · rename_i h; exact absurd ht (by simpa using h)

/-- **An operation that `opD` describes has the shape of the emitted operation.** -/
theorem opD_shaped {ty : ByteArray → Option MTy} {call : CallOracle} (hc : OracleConforms Tm ty call)
    (hle : L.Le L') {mop : MOp} {d : OpD} (hd : opD L mop = some d) (h : IsOp c o d []) (hr : ResBound L' o d)
    (hcall : CallTy ty mop) : OpShaped (vctx := c) Tm call L'.vm o mop := by
  cases mop with
  | const r t v =>
    cases t with
    | ptr => cases hd
    | i w =>
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      exact .const ⟨h.type, h1, h.operandsAre rfl, h2, isInt w, _, by rw [h.props], ofInt_signedOf w v⟩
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
          refine .binop ⟨k, hk, h.type, h1, h.operandsAre ?_, h2, isInt w, ?_⟩
          · simp [valOf_vm hle hp, valOf_vm hle hq]
          · have hpp := h.props
            cases k <;> cases hpr <;> simp only [NoFlags] <;> simp [hpp]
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
        exact .icmp ⟨h.type, h1, h.operandsAre (by simp [valOf_vm hle hp, valOf_vm hle hq]), isInt 1, h2, pr, hpr,
          by rw [h.props]⟩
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
            exact .cast h1 (h.operandsAre ha) h2 (.inl ⟨hop, wa, wb, rfl, rfl, isInt wb, h.type, by rw [h.props]⟩)
          · split at hd
            · rename_i hop
              cases hd
              obtain ⟨h1, h2⟩ := h.resultIs hr rfl
              exact .cast h1 (h.operandsAre ha) h2
                (.inr (.inl ⟨hop, wa, wb, rfl, rfl, isInt wb, h.type, by rw [h.props], by rw [h.props]⟩))
            · cases hd
        | ptr =>
          simp only at hd
          split at hd
          · rename_i hop
            obtain ⟨hop, rfl⟩ := hop
            cases hd
            obtain ⟨h1, h2⟩ := h.resultIs hr rfl
            exact .cast h1 (h.operandsAre ha) h2 (.inr (.inr (.inl ⟨hop, rfl, rfl, isPtr, h.type⟩)))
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
            exact .cast h1 (h.operandsAre ha) h2 (.inr (.inr (.inr ⟨hop, rfl, rfl, isInt 64, h.type⟩)))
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
        exact .gep h.type h1 (h.operandsAre (by simp [valOf_vm hle hp])) h2 isPtr (by rw [h.props]; rfl)
          (by rw [h.props]; rfl) (by omega)
      · cases hd
    · cases hd
  | gepDyn r b i =>
    simp only [opD] at hd
    split at hd
    · rename_i p q hp hq
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      exact .gepDyn h.type h1 (h.operandsAre (by simp [valOf_vm hle hp, valOf_vm hle hq])) h2 isPtr
        (by rw [h.props]; rfl) (by rw [h.props]; rfl)
    · cases hd
  | load r t p =>
    simp only [opD] at hd
    split at hd
    · rename_i q hp
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      have hal : ∀ τ : Attribute, Llvm.accessAlignment .riscv64
          (o.getProperties! c.raw (OpCode.llvm Llvm.load)).alignment τ = 1 := by
        intro τ; rw [h.props]; simp [Llvm.accessAlignment, loadProps]
      cases t with
      | i w => exact .load (w := w) h.type h1 (h.operandsAre (by simp [valOf_vm hle hp])) h2 (hal _) (.inl (isInt w))
      | ptr => exact .load (w := 0) h.type h1 (h.operandsAre (by simp [valOf_vm hle hp])) h2 (hal _) (.inr isPtr)
    · cases hd
  | store v t p =>
    simp only [opD] at hd
    split at hd
    · rename_i q1 q2 hv hp
      cases hd
      refine .store h.type (by simp [h.numRes]) (h.operandsAre (by simp [valOf_vm hle hv, valOf_vm hle hp])) ?_
      intro τ; rw [h.props]; simp [Llvm.accessAlignment, storeProps]
    · cases hd
  | call r rty f args =>
    simp only [opD] at hd
    split at hd
    · rename_i ps ref hps href
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      refine .call h1 (h.operandsAre (mapM_valOf_vm hle hps)) ?_ h2
        fun vs m m' rv hcl => hc _ _ _ _ _ _ hcall hcl rv (by simp)
      rw [callee_of_call h.type h.props]
      simp [refOf_getName href]
    · cases hd
  | callInd r rty fp args =>
    simp only [opD] at hd
    split at hd
    · rename_i p ps hp hps
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      refine .callInd h1 (h.operandsAre ?_) ?_ h2
        fun s vs m m' rv hcl => hc _ _ _ _ _ _ (hcall s) hcl rv (by simp)
      · simp [List.mapM_cons, valOf_vm hle hp, mapM_valOf_vm hle hps]
      · rw [callee_of_call h.type h.props]; rfl
    · cases hd
  | addressof r s =>
    simp only [opD] at hd
    split at hd
    · rename_i ref href
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      exact .addressof h.type h1 (h.operandsAre rfl) h2 isPtr (by rw [h.props]; exact refOf_getName href)
    · cases hd
  | alloca r n =>
    simp only [opD] at hd
    split at hd
    · rename_i p hp
      cases hd
      obtain ⟨h1, h2⟩ := h.resultIs hr rfl
      exact .alloca h.type h1 (h.operandsAre (by simp [valOf_vm hle hp])) h2 isPtr (by rw [h.props]; rfl)
    · cases hd
  | memcpy d s n =>
    simp only [opD] at hd
    split at hd
    · rename_i p q r h1 h2 h3
      cases hd
      exact .memcpy h.type (by simp [h.numRes])
        (h.operandsAre (by simp [valOf_vm hle h1, valOf_vm hle h2, valOf_vm hle h3]))
    · cases hd

end

end Middle.RouteRR.RcM
