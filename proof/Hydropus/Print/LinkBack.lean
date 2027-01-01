import Hydropus.Print.RenameBack
import Middle.Inline.Checks.Part

/-!
# The linked side and the start memory of the LLVM IR's module

`RenameBack.lean` compares one call in the module `m` of the theorems and in the module `llvmModule own m` that the command prints. Here are the two sides of an end theorem.

* `llvmSym_kept`, `llvmSym_linked`: the names that stay: those of `keptSym`, and each name without a body in the module. So the contracts of a linked side are about the same names in both.
* `NumLink.back`, `PartLink.back`: **a linked side of the LLVM IR's module is one of the module of the theorems**, for every choice of its functions: no premise besides its contracts.
* `StartOK w b μ`: **the memories from which a run of the module `w` may start**. VeIR's own start is one (`StartOK.own`).
* `StartOK.unMem`: the memory with the old names is a start for the theorems (`FromStart`, `FromStartIn`).
* `backH_fail`, `backH_ok`: a linked function that keeps the symbols and the addresses of the objects fails (returns) under the old names exactly where it does under the new ones.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used Middle.RouteRR.RcM
open Middle.Inline Middle.Inline.Big

namespace Hydropus.Rename

/-! ## The names that stay -/

theorem addTag_kept {p : String → Bool} {n : String} (h : p n = false) (ht : hasTag n = false) : addTag p n = n := by
  simp [addTag, h, ht]

/-- A symbol of `progSyms` is the name of a function with a body that is not of `keptSym`. -/
theorem progSyms_spec {own : Bool} {m : MModule} {n : String} (h : (progSyms own (ownLabels own addDot m)).contains n = true) :
    keptSym own n = false ∧ ∃ f ∈ m.funcs, f.name = n ∧ f.blocks ≠ .nil := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 h)
  obtain ⟨hg, hb⟩ := List.mem_filter.1 hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
  have hn : (if own && ownName f.name then funcLabels addDot f else f).name = f.name := by split <;> rfl
  have hl : f.blocks = .nil → (if own && ownName f.name then funcLabels addDot f else f).blocks = .nil := fun e => by
    split
    · simp [funcLabels, e]
    · exact e
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hb
  exact ⟨by simpa using h2, f, hf, hn.symm, fun e => by rw [hl e] at h1; cases h1⟩

/-- **The entry, the functions that the C files call, and the module's own number functions keep their names.** -/
theorem llvmSym_kept {own : Bool} {m : MModule} {n : String} (h : keptSym own n = true) (ht : hasTag n = false) : llvmSym own m n = n := by
  refine addTag_kept ?_ ht
  by_contra hc
  rw [(progSyms_spec (by simpa using hc)).1] at h
  cases h

/-- **A name without a body in the module stays**, if it does not begin with the prefix. -/
theorem llvmSym_linked {own : Bool} {m : MModule} {b : Built} (hb : buildModule m = some b) {n : String} (h : b.functions[sym n]? = none) (ht : hasTag n = false) :
    llvmSym own m n = n := by
  refine addTag_kept ?_ ht
  by_contra hc
  obtain ⟨-, f, hf, hn, hne⟩ := progSyms_spec (by simpa using hc)
  exact hne ((Middle.Inline.Checks.built_none_iff hb n).1 h f hf hn)

/-- The names of the contracts of a linked side. -/
def linkNames : List String :=
  "pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: (Mpn.kernelNames ++ Mpn.Cnt.arrKernels)

theorem linkNames_tag : ∀ n ∈ linkNames, hasTag n = false := by decide

/-- The names that a driver in C calls, besides the entry. -/
def driverNames : List String := ["pg_apply_1", "pg_inc", "pg_dec"]

theorem driverNames_kept : ∀ n ∈ driverNames, keptSym true n = true ∧ hasTag n = false := by decide

/-- The name of the entry. -/
abbrev rootName : String := mangle (nameStr LcnfProof.PassB.mainName)

theorem rootName_eq : rootName = "passB.main" := by decide +kernel

theorem rootName_kept (own : Bool) (m : MModule) : llvmSym own m rootName = rootName := by
  rw [rootName_eq]
  exact llvmSym_kept (by cases own <;> decide) (by decide)

/-! ## The linked side -/

/-- **The linked side `L` of the LLVM IR's module, as one of the module of the theorems**, for a run with the symbols `G`. `hk`: the names of its contracts stay. -/
noncomputable def _root_.Middle.Inline.Big.NumLink.back (L : NumLink) (r : String → String) (G : Std.HashMap ByteArray Nat) (hk : ∀ n ∈ linkNames, r n = n) : NumLink where
  ext := backExt r G L.ext
  alloc := (backExt_kept (hk _ (by decide)) L.alloc).trans (congrArg some backH_alloc)
  free := (backExt_kept (hk _ (by decide)) L.free).trans (congrArg some backH_free)
  numAlloc := (backExt_kept (hk _ (by decide)) L.numAlloc).trans (congrArg some backH_alloc)
  numFree := (backExt_kept (hk _ (by decide)) L.numFree).trans (congrArg some backH_free)
  kernels := fun s => backH G (L.kernels s)
  runs := kernelRuns_back L.runs
  linked := fun n hn => backExt_kept (hk n (by simp [linkNames, hn])) (L.linked n hn)

/-- `NumLink.back` for the linked side of a part with the names `K`: only the names of contracts that the part has must stay. -/
noncomputable def _root_.Middle.Inline.Big.PartLink.back {K : List ByteArray} (L : PartLink K) (r : String → String) (G : Std.HashMap ByteArray Nat)
    (hk : ∀ n ∈ linkNames, sym n ∈ K → r n = n) : PartLink K where
  ext := backExt r G L.ext
  alloc h := (backExt_kept (hk _ (by decide) h) (L.alloc h)).trans (congrArg some backH_alloc)
  free h := (backExt_kept (hk _ (by decide) h) (L.free h)).trans (congrArg some backH_free)
  numAlloc h := (backExt_kept (hk _ (by decide) h) (L.numAlloc h)).trans (congrArg some backH_alloc)
  numFree h := (backExt_kept (hk _ (by decide) h) (L.numFree h)).trans (congrArg some backH_free)
  kernels := fun s => backH G (L.kernels s)
  runs := kernelRuns_back L.runs
  linked := fun n hn h => backExt_kept (hk n (by simp [linkNames, hn]) h) (L.linked n hn h)

/-- The contracts of the kernels on arrays, for the linked side under the old names. -/
theorem arrExt_linked {r : String → String} {G : Std.HashMap ByteArray Nat} {ext : ByteArray → Option Hdl} {K : List ByteArray} (hk : ∀ n ∈ linkNames, sym n ∈ K → r n = n)
    (h : ArrExt ext K) : ArrExt (backExt r G ext) K :=
  arrExt_back (fun A hA hK => hk A.kernel (by simp only [linkNames, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr (.inr (List.mem_map_of_mem hA)))))) hK) h

/-- The names of the contracts stay in the whole module of the theorems. -/
theorem linkNames_whole {own : Bool} {q : VBuilt} (hb : buildModule q.C.module = some q.b) (hg : linkedB q = true) :
    ∀ n ∈ linkNames, llvmSym own q.C.module n = n := fun n hn =>
  llvmSym_linked hb (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n hn)) (linkNames_tag n hn)

/-- The names of the contracts that the part has stay in the part. -/
theorem linkNames_part {own : Bool} {q q' : VBuilt} (hb : buildModule q.C.module = some q.b) (hb' : buildModule q'.C.module = some q'.b) (he : q'.C = partC q.C)
    (hg : linkedB q = true) : ∀ n ∈ linkNames, sym n ∈ partNames q.C → llvmSym own q'.C.module n = n := fun n hn hK => by
  refine llvmSym_linked hb' ?_ (linkNames_tag n hn)
  refine (Middle.Inline.Checks.fun_iffP (M := bare q) (M' := bare q') ?_ hK).1 (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n hn))
  refine Middle.Inline.Checks.part_same hb ?_
  rw [he] at hb'
  exact hb'

/-! ## What a linked function does under the old names -/

section
variable {G : Std.HashMap ByteArray Nat} {g : Hdl} {a : Array RuntimeValue} {m : MemoryState}

/-- **`backH` fails only where the linked function fails**, if the function keeps the symbols and the addresses of the objects there. A kernel does so where its contract applies. -/
theorem backH_fail (hm : FitsG m.globals m) (hf : FitsG G m) (hk : ∀ r, g a (setG G m) = .ok r → Keep (setG G m) r.1) (o : Option OperationPtr) :
    backH G g a m = .fail o ↔ g a (setG G m) = .fail o := by
  classical
  unfold backH
  rw [ite_eq_left ⟨hm, hf⟩]
  cases e : g a (setG G m) with
  | «ok» r =>
    dsimp only
    rw [ite_eq_left (hk r e)]
    simp
  | fail _ => simp
  | ub _ => simp

/-- **`backH` returns exactly where the linked function returns**, with the same words and the same memory but for the symbols. -/
theorem backH_ok (hm : FitsG m.globals m) (hf : FitsG G m) (hk : ∀ r, g a (setG G m) = .ok r → Keep (setG G m) r.1) {r : MemoryState × Array RuntimeValue} (h : g a (setG G m) = .ok r) :
    backH G g a m = .ok (setG m.globals r.1, r.2) := by
  classical
  unfold backH
  rw [ite_eq_left ⟨hm, hf⟩, h]
  dsimp only
  rw [ite_eq_left (hk r h)]

end

/-! ## The memories from which a run may start -/

/-- **A memory from which a run of the module `w` may start**; `b` is the module that VeIR builds for `w`. The addresses of the functions are free: those of a linker are allowed. -/
structure StartOK (w : MModule) (b : Built) (μ : MemoryState) : Prop where
  /-- The objects lie below `2^64`, none with a positive size at address 0, and each symbol has an object. -/
  heap : HeapInv μ
  /-- The object of a symbol is no stack object, and no two symbols have one address. -/
  globals : GlobalsOK μ
  /-- No stack object of a frame that has ended is alive. -/
  frames : NLA μ
  /-- The symbols are those of the module. -/
  only : ∀ s i, μ.globals[s]? = some i → ∃ n ∈ allSyms w, sym n = s
  /-- Each function of the module has a symbol. -/
  all : ∀ s, s ∈ b.functions → s ∈ μ.globals

/-- **VeIR's own start memory is one**, for every linked side and every heap limit `l`. -/
theorem StartOK.own {w : MModule} {b : Built} (h : buildModule w = some b) (hl : w.funcs.length < 2 ^ 59) (ext : ByteArray → Option Hdl) (l : Nat) :
    StartOK w b (MemoryState.ofModule ({ functions := b.functions, externals := ext } : ModuleEnv b.ctx) l) := by
  have hb : (MemoryState.ofModule ({ functions := b.functions, externals := ext } : ModuleEnv b.ctx) l).nextBase < 2 ^ 64 := by
    have := build_nextBase h (M := ({ functions := b.functions, externals := ext } : ModuleEnv b.ctx)) rfl rfl l
    omega
  exact ⟨(ofModule_ok _ l hb).1, (ofModule_ok _ l hb).2, nla_ofModule _ l, fun s i e => ofModule_syms h e, fun s hs => MemoryState.contains_ofModule _ l hs⟩

theorem llvmModule_length (own : Bool) (m : MModule) : (llvmModule own m).funcs.length = m.funcs.length := by
  rw [llvmModule_eq]
  simp [renMod]

theorem opSyms_refs (r : String → String) (o : MOp) : (opSyms r o).refs = o.refs.map r := by
  cases o <;> rfl

/-- The symbols of the LLVM IR's module are the new names of those of the module of the theorems. -/
theorem allSyms_llvm {own : Bool} {m : MModule} {s : String} (h : s ∈ allSyms (llvmModule own m)) : ∃ n ∈ allSyms m, llvmSym own m n = s := by
  have hr : ∀ (rl : String → String) (f : MFunc), (renFn (llvmSym own m) rl f).refs = f.refs.map (llvmSym own m) := fun rl f => by
    simp only [MFunc.refs, renFn_blocks, renBlk, List.flatMap_map, List.map_flatMap, Array.toList_map, opSyms_refs]
  rw [llvmModule_eq] at h
  rcases List.mem_append.1 (List.mem_dedup.1 h) with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    exact ⟨f.name, List.mem_dedup.2 (List.mem_append_left _ (List.mem_map_of_mem hf)), rfl⟩
  · obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    rw [hr] at h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    exact ⟨n, List.mem_dedup.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hn⟩)), rfl⟩

/-- **The start memory with the old names** has the invariants of a start for the theorems, and its symbols are those of the module. -/
theorem StartOK.unMem {own : Bool} {m : MModule} {b' : Built} {μ : MemoryState} (h : StartOK (llvmModule own m) b' μ) :
    HeapInv (unMem (llvmSym own m) μ) ∧ GlobalsOK (unMem (llvmSym own m) μ) ∧ NLA (unMem (llvmSym own m) μ) ∧ GIn ((allSyms m).map sym) (unMem (llvmSym own m) μ) := by
  have hrel : MRel (symPairs (llvmSym own m) (allSyms m)) (Rename.unMem (llvmSym own m) μ) μ := unMem_rel (fun _ _ => addTag_inj) h.globals fun s i e => by
    obtain ⟨t, ht, e1⟩ := h.only s i e
    obtain ⟨n, hn, e2⟩ := allSyms_llvm ht
    exact ⟨n, hn, (congrArg sym e2).trans e1⟩
  refine ⟨⟨fun s i e => ?_, h.heap.2⟩, hrel.gok, h.frames, fun s hs => ?_⟩
  · obtain ⟨o, h1, -⟩ := hrel.gok.1 s i e
    exact (Array.getElem?_eq_some_iff.1 h1).1
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (Std.HashMap.mem_iff_isSome_getElem?.1 hs)
    obtain ⟨s', hs', -⟩ := hrel.fwd s i hi
    obtain ⟨n, hn, e⟩ := List.mem_map.1 hs'
    cases e
    exact List.mem_map.2 ⟨n, hn, rfl⟩

/-- The symbols of a pruned module are names that a run from its roots can reach. -/
theorem allSyms_prune {roots : List String} {m : MModule} {n : String} (h : n ∈ allSyms (pruneMod roots m)) : n ∈ usedNames roots m := by
  have hk : ∀ f ∈ (pruneMod roots m).funcs, f ∈ m.funcs ∧ f.name ∈ usedNames roots m := fun f hf => by
    rw [pruneMod_funcs, List.mem_filter] at hf
    exact ⟨hf.1, by simpa using hf.2⟩
  rcases List.mem_append.1 (List.mem_dedup.1 h) with h | h
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
    exact (hk f hf).2
  · obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 h
    exact Middle.Inline.Checks.usedNames_closed roots m _ (hk f hf).2 n (List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨(hk f hf).1, by simp⟩, h⟩)

/-- The symbols of the part are names of the part. -/
theorem allSyms_part {C : Compiled} {n : String} (h : n ∈ allSyms (partC C).module) : sym n ∈ partNames C := List.mem_map.2 ⟨n, allSyms_prune h, rfl⟩

end Hydropus.Rename
