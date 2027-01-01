import Hydropus.Print.RenameBuild
import Hydropus.Print.LlvmFindings

/-!
# Linked functions that do not look at symbols

`llvmModule_alike` has a premise about the linked functions: they are renamed alike (`ExtAlike`). It holds for functions that do the same in a memory with other names of the symbols
(`Blind`), if each keeps its place under the new name (`extAlike_of_blind`). The models of the allocator are of this kind (`blind_pgAlloc`, `blind_pgFree`), so the premise is not empty.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used Middle.RouteRR.RcM

namespace Hydropus.Rename

variable {S : List (ByteArray × ByteArray)} {ctx ctx' : WfIRContext OpCode}

/-- The function does the same in a memory with other names of the symbols, and keeps the symbols and the addresses of the objects. -/
structure Blind (g : Hdl) : Prop where
  same : ∀ G a m, g a (setG G m) = Interp.map (fun r => (setG G r.1, r.2)) (g a m)
  keep : ∀ a m r, g a m = .ok r → Keep m r.1

/-- **Blind functions under the new names are renamed alike.** -/
theorem extAlike_of_blind {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} (hb : ∀ s g, M.externals s = some g → Blind g)
    (he : ∀ s s', (s, s') ∈ S → M.functions[s]? = none → M'.externals s' = M.externals s) : ExtAlike S M M' := by
  intro s s' hs hn a m m' hm
  unfold extO
  rw [he s s' hs hn]
  cases e : M.externals s with
  | none => trivial
  | some g =>
    have hg := hb s g e
    obtain ⟨G, rfl⟩ : ∃ G, m' = setG G m := ⟨_, hm.eq⟩
    dsimp only
    rw [hg.same]
    rcases h : g a m with _ | (_ | _) | r
    · trivial
    · trivial
    · trivial
    · exact ⟨hm.keep (hg.keep _ _ _ h), rfl⟩

theorem blind_pgAlloc : Blind pgAlloc := by
  constructor
  · intro G a m
    unfold pgAlloc
    split
    · exact bind_rel (fun r => (setG G r.1, r.2)) _ (alloc_setG G m _ _) fun _ => rfl
    · rfl
    · rfl
  · intro a m r h
    unfold pgAlloc at h
    split at h
    · obtain ⟨_, e, h⟩ := ok_bind h
      cases h
      exact alloc_keep e
    · cases h
    · cases h

theorem blind_pgFree : Blind pgFreeModel := by
  constructor
  · intro G a m
    unfold pgFreeModel
    split
    · rw [show (setG G m).objects = m.objects from rfl]
      split <;> rfl
    · rfl
  · intro a m r h
    unfold pgFreeModel at h
    split at h
    · split at h
      · rename_i i _
        cases h
        refine ⟨rfl, fun j o e => ?_⟩
        dsimp only
        rw [Array.getElem?_modify, e]
        by_cases hj : i = j
        · rw [ite_eq_left hj]; exact ⟨_, rfl, rfl, rfl⟩
        · rw [ite_eq_right hj]; exact ⟨_, rfl, rfl, rfl⟩
      · cases h
    · cases h

/-- **The run of the entry of the LLVM IR's module**, with linked functions that do not look at symbols and keep their names but for the prefix. It starts from the memory `μ` of the module with the new names. A
run of the module of the theorems that returns `r` gives a run that returns the same results. -/
theorem llvmModule_returns {own : Bool} {m : MModule} {b b' : Built} (h : buildModule m = some b) (h' : buildModule (llvmModule own m) = some b') {ex ex' : ByteArray → Option Hdl}
    (hb : ∀ s g, ex s = some g → Blind g) (he : ∀ n ∈ allSyms m, b.functions[sym n]? = none → ex' (sym (llvmSym own m n)) = ex (sym n)) {n : String} (hn : n ∈ allSyms m)
    (a : Array RuntimeValue) {μ : MemoryState} (hg : GlobalsOK μ) (hμ : ∀ s i, μ.globals[s]? = some i → ∃ n ∈ allSyms m, sym n = s) {r : MemoryState × Array RuntimeValue}
    (hr : interpretSym ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) (sym n) a μ = .ok r) :
    ∃ r', interpretSym ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx) (sym (llvmSym own m n)) a (startMem (llvmSym own m) (allSyms m) μ) = .ok r' ∧
      r'.2 = r.2 ∧ MRel (symPairs (llvmSym own m) (allSyms m)) r.1 r'.1 := by
  have hE : ExtAlike (symPairs (llvmSym own m) (allSyms m)) ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx)
      ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx) := extAlike_of_blind hb fun s s' hs hn => by
    obtain ⟨n, hm, e⟩ := List.mem_map.1 hs
    cases e
    exact he n hm hn
  have hs : MRel (symPairs (llvmSym own m) (allSyms m)) μ (startMem (llvmSym own m) (allSyms m) μ) := startMem_rel (fun _ _ => addTag_inj) (List.nodup_dedup _) hg hμ
  have key := llvmModule_alike h h' hE hn a hs
  rw [hr] at key
  rcases e : interpretSym ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx) (sym (llvmSym own m n)) a (startMem (llvmSym own m) (allSyms m) μ) with _ | (_ | _) | r' <;>
    rw [e] at key
  · exact key.elim
  · exact key.elim
  · exact key.elim
  · exact ⟨r', rfl, key.2, key.1⟩

/-- The symbols of the memory in which a run of the built module starts are those of the module, so `llvmModule_returns` covers it. -/
theorem ofModule_syms {m : MModule} {b : Built} (h : buildModule m = some b) {ex : ByteArray → Option Hdl} {l : Nat} {s : ByteArray} {i : Nat}
    (hs : (MemoryState.ofModule ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) l).globals[s]? = some i) : ∃ n ∈ allSyms m, sym n = s := by
  have hO : onlyB ((allSyms m).map sym) ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) = true := by
    simp only [onlyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun s hs => ?_, fun g hg => by cases hg⟩
    have h1 : b.functions[s]? ≠ none := by simpa using Std.HashMap.mem_keys.1 hs
    obtain ⟨fn, hfn, rfl⟩ := Middle.Inline.Checks.built_key h h1
    exact List.mem_map.2 ⟨fn.name, List.mem_dedup.2 (List.mem_append_left _ (List.mem_map.2 ⟨fn, hfn, rfl⟩)), rfl⟩
  have := gin_ofModule hO l s (Std.HashMap.mem_iff_isSome_getElem?.2 (by rw [hs]; rfl))
  obtain ⟨n, hn, e⟩ := List.mem_map.1 this
  exact ⟨n, hn, e⟩

/-! ## The constants

The printed text has each constant in the signed range of its type, so the readers give `signedConsts m` back. VeIR builds the same module for both: not only the runs are the same. -/

open Hydropus.Print

theorem opD_signed (L : Names) (o : MOp) : opD L (signedConst o) = opD L o := by
  cases o with
  | const r t v =>
    cases t with
    | ptr => rfl
    | i w => simp only [signedConst, opD, widthOf, (signedConst_bits w v).2]
  | _ => rfl

theorem buildOps_signed (β : BlockPtr) (P : Labels) (t : MTerm) : ∀ (ops : List MOp) (c : WfIRContext OpCode) (L : Names),
    buildOps β P t (ops.map signedConst) c L = buildOps β P t ops c L
  | [], _, _ => rfl
  | o :: ops, c, L => by
    simp only [List.map_cons, buildOps, opD_signed, buildOps_signed β P t ops]

theorem fillBlocks_signed (P : Labels) : ∀ (bs : List MBlock) (c : WfIRContext OpCode) (L : Names), fillBlocks P (bs.map signedBlock) c L = fillBlocks P bs c L
  | [], _, _ => rfl
  | b :: bs, c, L => by
    simp only [List.map_cons, fillBlocks, signedBlock, Array.toList_map, buildOps_signed, fillBlocks_signed P bs]

theorem buildBlocks_signed (rg : RegionPtr) : ∀ (bs : List MBlock) (c : WfIRContext OpCode) (L : Names) (P : Labels),
    buildBlocks rg (bs.map signedBlock) c L P = buildBlocks rg bs c L P
  | [], _, _, _ => rfl
  | b :: bs, c, L, P => by
    simp only [List.map_cons, buildBlocks, signedBlock, buildBlocks_signed rg bs]

theorem buildFunc_signed (mb : BlockPtr) (fn : MFunc) (c : WfIRContext OpCode) :
    buildFunc mb { fn with blocks := fn.blocks.map signedBlock } c = buildFunc mb fn c := by
  have h : entryOK { fn with blocks := fn.blocks.map signedBlock } = entryOK fn := by
    unfold entryOK
    cases fn.blocks <;> rfl
  simp only [buildFunc, h, buildBlocks_signed, fillBlocks_signed]
  rfl

theorem buildFuncs_signed (mb : BlockPtr) : ∀ (fns : List MFunc) (c : WfIRContext OpCode),
    buildFuncs mb (fns.map fun f => { f with blocks := f.blocks.map signedBlock }) c = buildFuncs mb fns c
  | [], _ => rfl
  | fn :: fns, c => by
    simp only [List.map_cons, buildFuncs, buildFunc_signed, buildFuncs_signed mb fns, List.isEmpty_map]

/-- **VeIR builds the same module with each constant as the signed number of the same bits.** So `readLlvm_llvmText` and `readMlir_print` lose nothing. -/
theorem buildModule_signed (m : MModule) : buildModule (signedConsts m) = buildModule m := by
  have h : ((m.funcs.map fun f => { f with blocks := f.blocks.map signedBlock }).map (·.name)) = m.funcs.map (·.name) := by simp [Function.comp_def]
  simp only [buildModule, signedConsts, h, buildFuncs_signed]

/-- **The module that the verified reader finds in the LLVM IR** is built as `llvmModule own m`, which runs as `m` (`llvmModule_alike`). -/
theorem llvmText_builds {own : Bool} {m : MModule} (h : printableB (llvmModule own m) = true) :
    ∃ m', readLlvm (llvmText (llvmModule own m)) = some m' ∧ buildModule m' = buildModule (llvmModule own m) :=
  ⟨_, readLlvm_llvmText _ h, buildModule_signed _⟩

end Hydropus.Rename
