import E2E.FrontNat
import E2E.NatWrapSim
import E2E.Emitter
import PureVeir.Proof.KnotRt
import PureVeirTest.BigNatNonVacuity

/-!
# The emitter with `Nat` builtins and Lean's runtime as a refinement pass

* `LeanRt`: a runtime for the emitted module: the external functions `ext` of the module
  (`pg_alloc` among them), a representation `N` of runtime number objects, and `spec`:
  the specification `RuntimeSpec N (interpretSym M) ps` for every parsed module `M` whose externals
  are `ext` and in which the runtime entry points are not functions, and every list `ps` of builtins
  of `goodW`. This is the only hypothesis on the runtime.
* `VeirNL rt l`: VeIR programs with the runtime `rt` and heap limit `l`: the functions of
  PureVeir's model of the module, the companions, the builtins, and the module VeIR's parser
  returns. `Eval` is VeIR's interpretation `interpretSym` of the module with externals `rt.ext` at the
  entry, from VeIR's start memory; `Fails`: PureVeir's model with the runtime (`knotCall2SE`) fails
  at every fuel.
* `emitNR rt l : PassR PureNL (VeirNL rt l)`: the wrapper translation `wrapDs`, PureVeir's
  emitter `compileProg` and VeIR's parser; check: `wcheck`, PureVeir's program-side checks and
  the module-side checks; relation: `Rv` at the result representation, for the representation
  `rt.N`. Correct by `evalDecl_wrap` and `pure_veir_correct2SR`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW

namespace E2E.NatE2E

/-! ## The runtime -/

/-- The parsed module with the externals `ext` (pure-veir's `modRt`). -/
abbrev modRtN (ctx : WfIRContext OpCode) (mop : OperationPtr)
    (ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))) :
    ModuleEnv ctx :=
  { PureVeirTest.VeirCheck.moduleEnv ctx mop with externals := ext }

/-- **Lean's runtime, as the emitted module sees it.** `spec` is pure-veir's `RuntimeSpec` (the
platform condition and the models `RtModels` of the 20 runtime entry points, for the
representation `N` of runtime numbers) of the module's interpretation, for every parsed module
with externals `ext` in which the runtime entry points are not functions. -/
structure LeanRt where
  ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
  alloc : ext (sym "pg_alloc") = some pgAlloc
  N : NatRep
  spec : ∀ (ctx : WfIRContext OpCode) (mop : OperationPtr) (ps : List Name),
    (∀ g ∈ ps, g ∈ goodW) →
    (∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none) →
    RuntimeSpec N (interpretSym (modRtN ctx mop ext)) ps

/-! ## The VeIR side -/

/-- A VeIR program: the translated declarations, the functions of pure-veir's model, the
companions, the emitted builtins, and the parsed module. -/
structure VProgN where
  /-- The translated declarations (`wrapDs`). -/
  dsW : List (Decl .impure)
  /-- The widths of scalar fields chosen by the emitter. -/
  widths : List ((Name × Nat) × Nat)
  /-- The functions of the model: the emitted declarations, their companions, the builtins. -/
  fns : List MFunc
  /-- The declarations with a companion. -/
  cs : List Name
  /-- The emitted builtins. -/
  ps : List Name
  ctx : WfIRContext OpCode
  mop : OperationPtr

/-- The module with the runtime's externals. -/
abbrev VProgN.M (q : VProgN) (rt : LeanRt) : ModuleEnv q.ctx := modRtN q.ctx q.mop rt.ext

/-- VeIR's start memory with heap limit `l`. -/
abbrev VProgN.m₀ (q : VProgN) (rt : LeanRt) (l : Nat) : MemoryState := MemoryState.ofModule (q.M rt) l

/-- Pure-veir's model with closures, builtins and the runtime, at fuel `k`, at the entry. -/
noncomputable def VProgN.model (q : VProgN) (rt : LeanRt) (l k : Nat) :
    Interp (MemoryState × Array RuntimeValue) :=
  knotCall2SE Tm (interpretSym (q.M rt)) q.fns k rootSym #[] (q.m₀ rt l)

/-- VeIR programs with the runtime `rt` and heap limit `l`. -/
def VeirNL (rt : LeanRt) (l : Nat) : Lang where
  Prog := VProgN
  Val := MemoryState × Array RuntimeValue
  Eval q r := interpretSym (q.M rt) rootSym #[] (q.m₀ rt l) = .ok r
  Fails q := ∀ k, ∃ op, q.model rt l k = .fail op

/-! ## The emitter -/

/-- PureVeir's emitter on the translated declarations, from `mainName`. The code counts no
    reference, so a realised update increments its array first (`realInc := true`): the runtime then copies an array that the program may still use. -/
def emitCN (ds : Array (Decl .impure)) : Except CompileError Compiled :=
  compileProg (IProg.ofDeclsP (wrapDs ds)) (List.cons LcnfProof.PassB.mainName List.nil) false true

/-- The emitted declarations of a compiled module. -/
def emittedN (dsW : List (Decl .impure)) (C : Compiled) : List Name :=
  (dsW.filter fun d => (C.module.funcs.map (·.name)).contains (mangle (nameStr d.name))).map (·.name)

/-- The emitted builtins of `specPrims`. -/
def primsN (C : Compiled) : List Name :=
  specPrims.filter fun g => (C.module.funcs.map (·.name)).contains (mangle (nameStr g))

/-- The translation, the emitter and VeIR's parser. -/
def emitCompileN (ds : Array (Decl .impure)) : Except EmitErr VProgN :=
  match emitCN ds with
  | .error e => .error (.emit e)
  | .ok C =>
    match PureVeirTest.VeirCheck.parseModule C.module.print with
    | .error e => .error (.parse e)
    | .ok (ctx, mop) =>
      let dsW := wrapDs ds
      let cs := C.clos.map (·.2)
      let ps := primsN C
      .ok { dsW, widths := C.widths, fns := fns2P (IProg.ofDeclsP dsW) dsW (emittedN dsW C) cs ps,
            cs, ps, ctx, mop }

/-- The signature check of the entry. -/
def sigBP (ds : List (Decl .impure)) : Bool :=
  match (IProg.ofDeclsP ds).decl? LcnfProof.PassB.mainName with
  | some d =>
    (match d.value with | .code _ => true | .extern _ => false) && d.params.isEmpty &&
      (match rtyOf d.type with | .ok _ => true | .error _ => false)
  | none => false

theorem sigBP_sound {ds : List (Decl .impure)} (h : sigBP ds = true) :
    ∃ d rt, SigT (IProg.ofDeclsP ds) LcnfProof.PassB.mainName d List.nil rt := by
  unfold sigBP at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hv, hp⟩, hr⟩ := h
    split at hr
    · rename_i rt hrt
      refine ⟨d, rt, hd, ?_, ?_, hrt⟩
      · split at hv
        · rename_i b hb; exact ⟨b, hb⟩
        · cases hv
      · have : d.params = #[] := by simpa using hp
        simp [this]; rfl
    · cases hr
  · cases h

/-- The program-side checks (pure-veir's, kernel-reducible) on the translated declarations, with
`wcheck` on pass B's. -/
def progBN (ds : Array (Decl .impure)) (widths : List ((Name × Nat) × Nat)) : Bool :=
  wcheck ds && InFragment (rtOfP (wrapDs ds) widths) (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) &&
    srcProgB (wrapDs ds) && namesP2 (wrapDs ds) && arB (wrapDs ds) && sigBP (wrapDs ds)

/-- The module-side checks: companions, the shapes of the emitted functions and of
the function that applies a closure to one argument (`applyFnLit`), `pg_alloc` external, the runtime entry points not functions of the module, the
builtins among `goodW`, VeIR's start memory below `2^64`. -/
def moduleBN (l : Nat) (q : VProgN) : Bool :=
  let M := PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop
  closB q.dsW q.cs && shapesB M Tm (tyOf2P q.fns) q.fns &&
    funcShapedA M Tm tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) &&
    (M.functions[sym "pg_alloc"]?).isNone &&
    (rtNames.all fun s => (M.functions[sym s]?).isNone) &&
    q.ps.all (fun g => goodW.contains g) &&
    decide ((MemoryState.ofModule M l).nextBase < 2 ^ 64)

/-- The check of the emitter pass. -/
def emitCheckN (l : Nat) (ds : Array (Decl .impure)) : Bool :=
  match emitCompileN ds with
  | .ok q => progBN ds q.widths && moduleBN l q
  | .error _ => false

/-- The relation: the result word realises the translated λpure value at the result
representation of `mainName`, with the runtime's representation of numbers. -/
def EmitRelN (rt : LeanRt) (ds : Array (Decl .impure)) (v : LcnfProof.Impure.IVal)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ d rty, SigT (IProg.ofDeclsP (wrapDs ds)) LcnfProof.PassB.mainName d List.nil rty ∧
    ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP (wrapDs ds) (widthsN ds) rt.N) r.1 rty (tv v) rv
where
  /-- The widths the emitter chose. -/
  widthsN (ds : Array (Decl .impure)) : List ((Name × Nat) × Nat) :=
    match emitCN ds with
    | .ok C => C.widths
    | .error _ => List.nil

theorem emitCompileN_ok {ds : Array (Decl .impure)} {q : VProgN} (h : emitCompileN ds = .ok q) :
    ∃ C, emitCN ds = .ok C ∧ q.dsW = wrapDs ds ∧ q.widths = C.widths ∧ q.ps = primsN C ∧
      q.fns = fns2P (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) (emittedN (wrapDs ds) C) q.cs q.ps := by
  unfold emitCompileN at h
  split at h
  · cases h
  · rename_i C hC
    split at h
    · cases h
    · cases h
      exact ⟨C, hC, rfl, rfl, rfl, rfl⟩

theorem alloc_modRtN (rt : LeanRt) (q : VProgN)
    (h : ((PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop).functions[sym "pg_alloc"]?).isNone = true) :
    ∀ a m, interpretSym (q.M rt) (sym "pg_alloc") a m = pgAlloc a m :=
  fun a m => interpretSym_eq_external (q.M rt) (Option.isNone_iff_eq_none.mp h) rt.alloc a m

/-- **The emitter's theorem with the runtime on pass B's program**: pure-veir's
`pure_veir_correct2SR` on the translated declarations, with `evalDecl_wrap` for the λpure run and
`rt.spec` for `RuntimeSpec`. -/
theorem emitN_correct (rt : LeanRt) {l : Nat} {ds : Array (Decl .impure)} {q : VProgN} {n : Nat}
    {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    ∃ d rty, SigT (IProg.ofDeclsP (wrapDs ds)) LcnfProof.PassB.mainName d List.nil rty ∧
    (∀ k, OkOrFail (q.model rt l k)
      fun r => Extends (q.m₀ rt l) r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) rt.N) r.1 rty (tv w) rv) ∧
    (∀ k r, q.model rt l k = .ok r →
      interpretSym (q.M rt) rootSym #[] (q.m₀ rt l) = .ok r ∧
      Extends (q.m₀ rt l) r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) rt.N) r.1 rty (tv w) rv) := by
  unfold emitCheckN at hk
  rw [hq] at hk
  simp only [Bool.and_eq_true, progBN, moduleBN] at hk
  obtain ⟨⟨⟨⟨⟨⟨hwc, hfrag⟩, hsrc⟩, hnames⟩, har⟩, hsig⟩,
    ⟨⟨⟨⟨⟨⟨hcs, hsh⟩, hshA⟩, hpa⟩, hrtn⟩, hps⟩, hb⟩⟩ := hk
  obtain ⟨C, hC, hdsW, hwd, hpsq, hfns⟩ := emitCompileN_ok hq
  have hwidths : EmitRelN.widthsN ds = q.widths := by
    simp [EmitRelN.widthsN, hC, hwd]
  rw [hwidths]
  obtain ⟨d, rty, hsigT⟩ := sigBP_sound hsig
  obtain ⟨k0, hw'⟩ := evalDecl_wrap hwc hw
  have hb' : (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop) l).nextBase < 2 ^ 64 :=
    of_decide_eq_true hb
  have hheap := (ofModule_ok _ l hb').1
  have hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop).functions[sym s]? = none := by
    intro s hs
    have := List.all_eq_true.mp hrtn s hs
    exact Option.isNone_iff_eq_none.mp this
  have hps' : ∀ g ∈ q.ps, g ∈ goodW := by
    intro g hg
    have := List.all_eq_true.mp hps g hg
    simpa using this
  have hrt := rt.spec q.ctx q.mop q.ps hps' hfn
  rw [hdsW] at hcs
  rw [hfns] at hsh
  have H := pure_veir_correct2SR (M := q.M rt) (widths := q.widths) (m₀ := q.m₀ rt l)
    (ns := emittedN (wrapDs ds) C) (cs := q.cs) (ps := q.ps)
    rt.N hrt hfrag hsrc hnames hcs har tm_ptr tm_int hsh hshA (alloc_modRtN rt q hpa) hheap hsigT hw'
  refine ⟨d, rty, hsigT, ?_, ?_⟩
  · intro k
    have := H.1 k
    rw [← hfns] at this
    exact this
  · intro k r h
    have := H.2 k r
    rw [← hfns] at this
    exact this h

/-- **The emitter with the runtime as a refinement pass.** -/
def emitNR (rt : LeanRt) (l : Nat) : PassR PureNL (VeirNL rt l) where
  Err := EmitErr
  compile := emitCompileN
  check := emitCheckN l
  Rel := EmitRelN rt
  correct := by
    intro ds q w hk hq ⟨n, hw⟩
    obtain ⟨d, rty, hsig, h1, h2⟩ := emitN_correct rt hk hq hw
    by_cases hex : ∃ k r, q.model rt l k = .ok r
    · obtain ⟨k, r, hr⟩ := hex
      obtain ⟨hi, -, -, hR⟩ := h2 k r hr
      exact .inl ⟨r, hi, d, rty, hsig, hR⟩
    · refine .inr fun k => ?_
      rcases h1 k with hf | ⟨r, hr, -⟩
      · exact hf
      · exact absurd ⟨k, r, hr⟩ hex

/-- λpure has no allowed failure, so the emitter preserves allowed failures. -/
theorem emitNR_failPres (rt : LeanRt) (l : Nat) : (emitNR rt l).FailPres :=
  fun _ _ hf => hf.elim

end E2E.NatE2E
