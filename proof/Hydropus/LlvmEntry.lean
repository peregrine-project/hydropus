import Hydropus.IO.RunLlvm
import Hydropus.Print.FrameBack

/-!
# The run of the entry of the LLVM IR's module

The conclusions of the routes (`Route.CorrectBig`, `Route.CorrectPart`, `Route.Correct`, `Route.CorrectSmall`) speak of the module `q` of the theorems. Here are the same conclusions for the
module `llvmModule own q.C.module` that the command prints, built as `b'`, **from every start memory of it** (`StartOK`) **and for every linked side of it**:

* `Route.BigLlvm`, `Route.PartLlvm`: the module has its own number functions, whole or the part that a run can reach. `Route.BigArrLlvm`, `Route.PartArrLlvm`: with the contract of each
  primitive on arrays of words.
* `Route.SmallLlvm`, `Route.SmallPartLlvm`: the module calls Lean's number functions.

In the second case of each the model fails. It has the names of the theorems, so it runs over `L.back` from `unMem r μ`: the same linked functions and the same memory under these names
(`Print/RenameBack.lean`). A linked function that keeps the symbols and the addresses of the objects fails there exactly where it fails in the run of the LLVM IR's module (`backH_fail`).
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink
open PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.Used (wholeP)
open Middle.Inline.Hyd Middle.Inline.Big Middle.Inline.Tag
open Middle.RouteRR.RcM (VBuilt Built buildModule)
open Middle.RouteRR.Rc0 (RcRt)
open Hydropus.Rename

namespace Hydropus

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-! ## One call -/

/-- The linked functions of a module. -/
abbrev Ext := ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))

/-- **The entry of the built module `b` returns with `Q`**, with the linked functions `ext` and from the memory `μ`. -/
def EntryReturns (b : Built) (ext : Ext) (μ : MemoryState) (Q : MemoryState → MemoryState × Array RuntimeValue → Prop) : Prop :=
  ∃ res, interpretSym ({ functions := b.functions, externals := ext } : ModuleEnv b.ctx) E2E.rootSym #[] μ = .ok res ∧ Q μ res

/-- **If the entry returns in the module of the theorems, it returns in the LLVM IR's module**, with the same result. -/
theorem entry_back {own : Bool} {m : MModule} {b b' : Built} (h : buildModule m = some b) (h' : buildModule (llvmModule own m) = some b') {ext : Ext} {μ : MemoryState}
    (hs : StartOK (llvmModule own m) b' μ) {Q : MemoryState → MemoryState × Array RuntimeValue → Prop} (hQ : IO.SymFree Q)
    (H : EntryReturns b (backExt (llvmSym own m) μ.globals ext) (unMem (llvmSym own m) μ) Q) : EntryReturns b' ext μ Q := by
  obtain ⟨r, e, hr⟩ := H
  have hS : SOk (symPairs (llvmSym own m) (rootName :: allSyms m)) := symPairs_ok (fun _ _ => addTag_inj) _
  have hm : MRelP (· = μ.globals) (symPairs (llvmSym own m) (rootName :: allSyms m)) (unMem (llvmSym own m) μ) μ := ⟨unMem_rel (fun _ _ => addTag_inj) hs.globals fun s i e => by
    obtain ⟨t, ht, e1⟩ := hs.only s i e
    obtain ⟨n, hn, e2⟩ := allSyms_llvm ht
    exact ⟨n, List.mem_cons_of_mem _ hn, (congrArg sym e2).trans e1⟩, rfl⟩
  have key := back_calls (G := μ.globals) h h' (N := rootName :: allSyms m) (fun n hn => List.mem_cons_of_mem _ hn) ext E2E.rootSym E2E.rootSym
    (List.mem_map.2 ⟨rootName, List.mem_cons_self, by rw [rootName_kept]; rfl⟩) #[] _ _ hm
  rw [e] at key
  obtain ⟨r', e', h3, h4⟩ := key
  refine ⟨r', e', ?_⟩
  have := hQ _ _ _ r'.1.globals (h3.eq ▸ h3.toMRel.ok' hS) hr
  rw [← h3.eq, ← h4] at this
  exact this

/-! ## The results -/

/-- **The number `n`, of any size, and no other object of the program is live**: the result of a module with its own number functions. -/
def BigResult (n : Nat) (μ : MemoryState) (res : MemoryState × Array RuntimeValue) : Prop :=
  PureVeir.Proof.RcMain.Free.RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth

theorem bigResult_symFree (n : Nat) : IO.SymFree (BigResult n) := fun _ _ _ _ hg h => ⟨IO.runFreed_setG hg h.1, h.2⟩

theorem cany_setG {G : Std.HashMap ByteArray Nat} {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : CAny (setG G m) e n :=
  h.imp (fun h => { h with }) fun h => { h with }

theorem cheap_setG {G : Std.HashMap ByteArray Nat} {U : List CEnt} {m : MemoryState} {E : List CEnt} {T : List Nat} (h : CHeap U m E T) : CHeap U (setG G m) E T :=
  { h with obj := fun e he => cany_setG (h.obj e he) }

/-- The result of a module without them is the box of a number below `2^63`, and no object of the program is live. -/
theorem smallResult_symFree (n : Nat) : IO.SymFree (RunFreed n) := fun _ _ _ _ _ h => by
  obtain ⟨⟨h1, h2, U, G, h3, h4⟩, h5⟩ := h
  exact ⟨⟨h1, h2, U, G, cheap_setG h3, h4⟩, h5⟩

/-! ## A module with its own number functions -/

section big
variable (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q q' : VBuilt) (b' : Built) (n : Nat)

/-- The entry of a model fails at every bound. -/
def Fails (M : Nat → Nat → Nat → Nat → CallOracle) (μ : MemoryState) : Prop := ∀ F fi fuel lv, ∃ op, M F fi fuel lv E2E.rootSym #[] μ = .fail op

/-- The model of the whole module `q` over the linked functions of its part `q'`. A primitive on arrays runs as its stub. -/
noncomputable def partModel (L : PartLink (partNames q.C)) (F fi fuel lv : Nat) : CallOracle :=
  RcNumR.knotP (numRtA (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv

/-- `partModel`, where a primitive on arrays is the linked kernel. -/
noncomputable def partModelK (L : PartLink (partNames q.C)) (F fi fuel lv : Nat) : CallOracle :=
  RcNumR.knotP (numRtK (wholeP (partNames q.C) (bare q) (L.M q')) E2E.Tm F) E2E.Tm fi (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv

/-- **The conclusion for the LLVM IR of the whole module `q`** (`Route.CorrectBig`): for every linked side `L` and every start memory `μ` of the LLVM IR's module the run returns `n`, or the
model fails at every bound. -/
def _root_.Middle.Inline.Hyd.Route.BigLlvm : Prop :=
  ∃ hk : ∀ n ∈ linkNames, llvmSym true q.C.module n = n, ∀ (L : NumLink) (μ : MemoryState), StartOK (llvmModule true q.C.module) b' μ →
    EntryReturns b' L.ext μ (BigResult n) ∨ Fails (IO.model r ds C q (L.back _ μ.globals hk)) (unMem (llvmSym true q.C.module) μ)

/-- `Route.BigLlvm` with the contract of each primitive on arrays of words. -/
def _root_.Middle.Inline.Hyd.Route.BigArrLlvm : Prop :=
  ∃ hk : ∀ n ∈ linkNames, llvmSym true q.C.module n = n, ∀ L : NumLink, ArrExt L.ext (PureVeir.Proof.Mpn.Cnt.arrKernels.map sym) →
    ∀ μ : MemoryState, StartOK (llvmModule true q.C.module) b' μ →
      EntryReturns b' L.ext μ (BigResult n) ∨ Fails (IO.modelK r ds C q (L.back _ μ.globals hk)) (unMem (llvmSym true q.C.module) μ)

/-- **The conclusion for the LLVM IR of the part `q'` of `q`** (`Route.CorrectPart`). `L` has only the functions that the part names. -/
def _root_.Middle.Inline.Hyd.Route.PartLlvm : Prop :=
  ∃ hk : ∀ n ∈ linkNames, sym n ∈ partNames q.C → llvmSym true q'.C.module n = n, ∀ (L : PartLink (partNames q.C)) (μ : MemoryState),
    StartOK (llvmModule true q'.C.module) b' μ →
      EntryReturns b' L.ext μ (BigResult n) ∨ Fails (partModel r ds C q q' (L.back _ μ.globals hk)) (unMem (llvmSym true q'.C.module) μ)

/-- `Route.PartLlvm` with the contract of each primitive on arrays of words that the part names. -/
def _root_.Middle.Inline.Hyd.Route.PartArrLlvm : Prop :=
  ∃ hk : ∀ n ∈ linkNames, sym n ∈ partNames q.C → llvmSym true q'.C.module n = n, ∀ L : PartLink (partNames q.C), ArrExt L.ext (partNames q.C) →
    ∀ μ : MemoryState, StartOK (llvmModule true q'.C.module) b' μ →
      EntryReturns b' L.ext μ (BigResult n) ∨ Fails (partModelK r ds C q q' (L.back _ μ.globals hk)) (unMem (llvmSym true q'.C.module) μ)

end big

section big
variable {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q q' : VBuilt} {b' : Built} {n : Nat}

theorem StartOK.from {own : Bool} {m : MModule} {μ : MemoryState} (h : StartOK (llvmModule own m) b' μ) {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) :
    Middle.Inline.FromStart M (unMem (llvmSym own m) μ) := .inr ⟨h.unMem.1, h.unMem.2.1, h.unMem.2.2.1⟩

/-- The start memory of a part has only symbols of the part. -/
theorem StartOK.fromPart {own : Bool} {μ : MemoryState} {C' : PureVeir.Compiler.Compiled} (e : C' = partC C) (h : StartOK (llvmModule own C'.module) b' μ)
    {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) : Middle.Inline.FromStartIn (partNames C) M (unMem (llvmSym own C'.module) μ) :=
  .inr ⟨h.unMem.1, h.unMem.2.1, h.unMem.2.2.1, fun s hs => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (h.unMem.2.2.2 s hs)
    rw [e] at hn
    exact allSyms_part hn⟩

theorem bigLlvm (H : r.CorrectBig ds C q n) (hg : linkedB q = true) (h : buildModule q.C.module = some q.b) (h' : buildModule (llvmModule true q.C.module) = some b') :
    r.BigLlvm ds C q b' n :=
  ⟨linkNames_whole h hg, fun L _ hs => (H (L.back _ _ (linkNames_whole h hg)) _ (StartOK.from hs _)).imp_left (entry_back h h' hs (bigResult_symFree n))⟩

theorem bigArrLlvm (H : r.CorrectBig ds C q n) (hg : linkedB q = true) (h : buildModule q.C.module = some q.b) (h' : buildModule (llvmModule true q.C.module) = some b') :
    r.BigArrLlvm ds C q b' n :=
  ⟨linkNames_whole h hg, fun L hA _ hs => (H.contract hg (L.back _ _ (linkNames_whole h hg)) (arrExt_linked (fun n hn _ => linkNames_whole h hg n hn) hA)
    (StartOK.from hs _)).imp_left (entry_back h h' hs (bigResult_symFree n))⟩

theorem partLlvm (H : r.CorrectPart ds C q q' n) (hg : linkedB q = true) (h : buildModule q.C.module = some q.b) (hp : Middle.RouteRR.RcM.buildC (partC q.C) = some q')
    (h' : buildModule (llvmModule true q'.C.module) = some b') : r.PartLlvm ds C q q' b' n := by
  obtain ⟨e, hb'⟩ := Middle.RouteRR.RcM.buildC_ok hp
  have hk := linkNames_part (own := true) h hb' e hg
  exact ⟨hk, fun L μ hs => (H (L.back _ μ.globals hk) _ (StartOK.fromPart e hs _)).imp_left (entry_back hb' h' hs (bigResult_symFree n))⟩

theorem partArrLlvm (H : r.CorrectPart ds C q q' n) (hq : r.emitBig ds = some (C, q)) (hg : linkedB q = true) (hp : Middle.RouteRR.RcM.buildC (partC q.C) = some q')
    (h' : buildModule (llvmModule true q'.C.module) = some b') : r.PartArrLlvm ds C q q' b' n := by
  obtain ⟨e, hb'⟩ := Middle.RouteRR.RcM.buildC_ok hp
  have hk := linkNames_part (own := true) (Middle.Inline.Checks.emitBig_built hq).2 hb' e hg
  exact ⟨hk, fun L hA μ hs => (contract_part H hq hg hp (L.back _ μ.globals hk) (arrExt_linked hk hA) (StartOK.fromPart e hs _)).imp_left
    (entry_back hb' h' hs (bigResult_symFree n))⟩

end big

/-! ## A module that calls Lean's number functions -/

/-- The names of the two allocators and of Lean's multiplication stay in every module. -/
theorem smallNames_kept (own : Bool) (m : MModule) : ∀ n ∈ ["pg_alloc", "pg_free", mulName], llvmSym own m n = n := fun n hn => by
  have h : ∀ n ∈ ["pg_alloc", "pg_free", mulName], keptSym false n = true ∧ hasTag n = false := by decide
  refine llvmSym_kept ?_ (h n hn).2
  have := (h n hn).1
  cases own
  · exact this
  · unfold keptSym at this ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_and, Bool.false_eq_true, or_false] at this ⊢
    exact .inl this

/-- **The linked side `rt` of the LLVM IR's module, as one of the module of the theorems.** -/
noncomputable def _root_.Middle.RouteRR.Rc0.RcRt.back (rt : RcRt) (own : Bool) (m : MModule) (G : Std.HashMap ByteArray Nat) : RcRt where
  ext := backExt (llvmSym own m) G rt.ext
  alloc := (backExt_kept (smallNames_kept own m _ (by simp)) rt.alloc).trans (congrArg some backH_alloc)
  free := (backExt_kept (smallNames_kept own m _ (by simp)) rt.free).trans (congrArg some backH_free)

/-- If the linked multiplication does not depend on the frame numbers, it does not under the old names. -/
theorem mulFree_back {rt : RcRt} (h : MulFree rt) (own : Bool) (m : MModule) (G : Std.HashMap ByteArray Nat) : MulFree (rt.back own m G) := by
  intro f hf
  change backExt (llvmSym own m) G rt.ext (sym mulName) = some f at hf
  unfold backExt at hf
  rw [newSym_sym, smallNames_kept own m mulName (by simp)] at hf
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact frameFree_back (h g hg)

/-- A module that does not define the multiplication has the linked one. -/
theorem frameFree_linked {ctx : WfIRContext OpCode} {M : ModuleEnv ctx} (h0 : M.functions[sym mulName]? = none) (h : ∀ f, M.externals (sym mulName) = some f → FrameFree f) :
    FrameFree (interpretSym M (sym mulName)) := by
  cases hx : M.externals (sym mulName) with
  | some f =>
    have e : interpretSym M (sym mulName) = f := funext fun a => funext fun m => interpretSym_eq_external M h0 hx a m
    rw [e]; exact h f hx
  | none =>
    refine frameFree_pure fun a m r h => ?_
    rw [interpretSym.eq_1] at h
    simp only [h0, hx] at h
    cases h

/-- The mixed module of a part has the linked multiplication of the part, or one that always fails. -/
theorem wholeS_mul {q q' : VBuilt} {rt : RcRt} (hm : MulFree rt) {f : MemFn} (h : (wholeS q q' rt).externals (sym mulName) = some f) : FrameFree f := by
  have h' : (if sym mulName ∈ partNames q.C then (rt.ext (sym mulName)).map Used.keepG else Used.modelExt pgAlloc pgFreeModel (sym mulName)) = some f := h
  split at h'
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h'
    exact frameFree_keepG (hm g hg)
  · have e : Used.modelExt pgAlloc pgFreeModel (sym mulName) = some (Used.keepG (Mpn.kernelOracle (sym mulName))) := by
      unfold Used.modelExt
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [e] at h'
    cases h'
    refine frameFree_keepG (frameFree_pure fun a m r h => ?_)
    have e : Mpn.kernelOracle (sym mulName) a m = .fail none := by
      unfold Mpn.kernelOracle
      simp (decide := true) only [ite_false]
    rw [e] at h; cases h

section small
variable (r : Route) (ds : Array (Decl .impure)) (q q' : VBuilt) (b' : Built) (n : Nat)

/-- The entry of the model with the multiplication `R` fails at every bound. -/
def SmallFails (R : OvfRt) (μ : MemoryState) : Prop := ∀ fi fuel lv, ∃ op, @knotRCN R E2E.Tm fi (fueled (fuel + 4) (r.table ds)) lv E2E.rootSym #[] μ = .fail op

/-- **The conclusion for the LLVM IR of the whole module `q` of `Route.emit`** (`Route.Correct`, with its two forms of the model). -/
def _root_.Middle.Inline.Hyd.Route.SmallLlvm : Prop :=
  ∀ (rt : RcRt) (μ : MemoryState), StartOK (llvmModule false q.C.module) b' μ →
    let M := q.M (rt.back false q.C.module μ.globals)
    let μ₀ := unMem (llvmSym false q.C.module) μ
    (EntryReturns b' rt.ext μ (RunFreed n) ∨ SmallFails r ds (mulOf M) μ₀) ∧
      (r.Linked rt → EntryReturns b' rt.ext μ (RunFreed n) ∨ SmallFails r ds (ovfOf M) μ₀)

/-- **The conclusion for the LLVM IR of the part `q'` of `q`** (`Route.CorrectSmall`). -/
def _root_.Middle.Inline.Hyd.Route.SmallPartLlvm : Prop :=
  ∀ (rt : RcRt) (μ : MemoryState), StartOK (llvmModule false q'.C.module) b' μ →
    let M := wholeS q q' (rt.back false q'.C.module μ.globals)
    let μ₀ := unMem (llvmSym false q'.C.module) μ
    (EntryReturns b' rt.ext μ (RunFreed n) ∨ SmallFails r ds (mulOf M) μ₀) ∧
      (r.Linked rt → EntryReturns b' rt.ext μ (RunFreed n) ∨ SmallFails r ds (ovfOf M) μ₀)

end small

section small
variable {r : Route} {ds : Array (Decl .impure)} {q q' : VBuilt} {b' : Built} {n : Nat}

theorem smallLlvm (H : r.Correct ds q n) (h : buildModule q.C.module = some q.b) (h' : buildModule (llvmModule false q.C.module) = some b') : r.SmallLlvm ds q b' n := by
  intro rt μ hs
  obtain ⟨h1, h2⟩ := H (rt.back false q.C.module μ.globals) _ (StartOK.from hs _)
  exact ⟨h1.imp_left (entry_back h h' hs (smallResult_symFree n)), fun hl => (h2 fun e => mulFree_back (hl e) _ _ _).imp_left (entry_back h h' hs (smallResult_symFree n))⟩

theorem smallPartLlvm (H : r.CorrectSmall ds q q' n) (hmul : q.b.functions[sym mulName]? = none) (hp : partOf q = some q') (h' : buildModule (llvmModule false q'.C.module) = some b') :
    r.SmallPartLlvm ds q q' b' n := by
  obtain ⟨e, h, -⟩ := partOf_ok hp
  intro rt μ hs
  obtain ⟨h1, h2⟩ := H (rt.back false q'.C.module μ.globals) _ (StartOK.fromPart e hs _)
  exact ⟨h1.imp_left (entry_back h h' hs (smallResult_symFree n)), fun hl =>
    (h2 fun e => frameFree_linked hmul fun f hf => wholeS_mul (mulFree_back (hl e) _ _ _) hf).imp_left (entry_back h h' hs (smallResult_symFree n))⟩

end small

end Hydropus
