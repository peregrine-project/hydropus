import Middle.RouteRR.RcM.Func
import Middle.RouteRR.RcM.Env
import PureVeir.Proof.StartMem
import PureVeir.Proof.RcBlink.FrontB

/-!
# The built module

* `build_shaped`: every function of the emitted module that has a body has its shapes (`FuncShapedC`) in the built
  module, for every table of result types that its calls respect.
* `build_noBody`: a symbol of which the emitted module has no body is not a function of the built module.
* `build_nextBase`: the start memory of the built module ends at most 16 bytes for each function after the arena.
* `callTy_of_typed`: the typing check of the emitted function (`fnTyB`) gives the condition on its calls.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcLink
open E2E (Tm)

namespace Middle.RouteRR.RcM

variable {c c' : WfIRContext OpCode}

/-! ## All functions -/

theorem buildFuncs_spec {mb : BlockPtr} : ∀ {fns : List MFunc} {c : WfIRContext OpCode}
    {fs : List (String × OperationPtr)}, buildFuncs mb fns c = some (c', fs) →
      Ext c c' ∧ fs.map (·.1) = (fns.filter fun fn => !fn.blocks.isEmpty).map (·.name) ∧
        ∀ fn ∈ fns, fn.blocks ≠ [] → ∃ o, (fn.name, o) ∈ fs ∧ ∀ ty, FnCallTy ty fn → FnShape ty c' fn o
  | [], c, fs, h => by
    cases h
    exact ⟨.refl _, rfl, by simp⟩
  | fn :: fns, c, fs, h => by
    simp only [buildFuncs] at h
    split at h
    · rename_i c1 o hf
      split at h
      · rename_i c2 fs2 hr
        cases h
        obtain ⟨e1, _, h1⟩ := buildFunc_spec hf
        obtain ⟨e2, h2, h3⟩ := buildFuncs_spec hr
        refine ⟨e1.trans e2, ?_, fun fn' hm hne => ?_⟩
        · by_cases hb : fn.blocks.isEmpty <;> simp [hb, h2]
        · rcases List.mem_cons.1 hm with rfl | hm
          · refine ⟨o, ?_, h1 hne _ e2⟩
            have : fn'.blocks.isEmpty = false := by simpa using hne
            simp [this]
          · obtain ⟨o', ho', hs⟩ := h3 fn' hm hne
            refine ⟨o', ?_, hs⟩
            split
            · exact ho'
            · exact List.mem_cons_of_mem _ ho'
      · cases h
    · cases h

theorem mapM_asFn {c : WfIRContext OpCode} : ∀ {fs : List (String × OperationPtr)} {fs' : List (String × FnOp c)},
    fs.mapM (asFn c) = some fs' → fs'.map (fun q => (q.1, q.2.1)) = fs
  | [], fs', h => by
    obtain rfl : fs' = [] := by simpa using h.symm
    rfl
  | q :: fs, fs', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, ps, hps, rfl⟩ := h
    unfold asFn at hp
    split at hp
    · cases hp
      simp [mapM_asFn hps]
    · cases hp

/-- What a successful `buildModule` gives. -/
theorem buildModule_spec {m : MModule} {b : Built} (h : buildModule m = some b) :
    (m.funcs.map (·.name)).Nodup ∧
      b.fs.map (·.1) = (m.funcs.filter fun fn => !fn.blocks.isEmpty).map (·.name) ∧
      ∀ fn ∈ m.funcs, fn.blocks ≠ [] → ∃ f : FnOp b.ctx, (fn.name, f) ∈ b.fs ∧
        ∀ ty, FnCallTy ty fn → FnShape ty b.ctx fn f.1 := by
  unfold buildModule at h
  split at h
  · rename_i hnd
    split at h
    · split at h
      · split at h
        · rename_i c' fs hfs
          split at h
          · rename_i fs' hfs'
            cases h
            obtain ⟨_, h2, h3⟩ := buildFuncs_spec hfs
            have hm := mapM_asFn hfs'
            refine ⟨hnd, ?_, fun fn hf hne => ?_⟩
            · rw [← h2, ← hm]; simp
            · obtain ⟨o, ho, hs⟩ := h3 fn hf hne
              rw [← hm] at ho
              obtain ⟨⟨s, f⟩, hq, he⟩ := List.mem_map.1 ho
              cases he
              exact ⟨f, hq, hs⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## The functions by symbol -/

theorem Built.names_nodup {m : MModule} {b : Built} (h : buildModule m = some b) : (b.fs.map (·.1)).Nodup := by
  obtain ⟨h1, h2, _⟩ := buildModule_spec h
  rw [h2]
  exact h1.sublist (List.Sublist.map _ List.filter_sublist)

theorem Built.lookup_mem {m : MModule} {b : Built} (h : buildModule m = some b) {s : String} {f : FnOp b.ctx}
    (hf : (s, f) ∈ b.fs) : b.functions[sym s]? = some f := by
  unfold Built.functions
  refine Std.HashMap.getElem?_ofList_of_mem (k := sym s) (k' := sym s) (by simp) ?_
    (List.mem_map.2 ⟨(s, f), hf, rfl⟩)
  rw [List.pairwise_map]
  have hnd := Built.names_nodup h
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
  exact hnd.imp fun hne => by simpa using fun he => hne (sym_inj he)

/-- **A symbol without a body in the emitted module is not a function of the built one.** -/
theorem build_noBody {m : MModule} {b : Built} (h : buildModule m = some b) {s : String}
    (hs : ∀ fn ∈ m.funcs, fn.name = s → fn.blocks = []) : b.functions[sym s]? = none := by
  unfold Built.functions
  refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
  rw [← Bool.not_eq_true, List.contains_iff_mem]
  intro hm
  simp only [List.map_map, List.mem_map] at hm
  obtain ⟨q, hq, he⟩ := hm
  have h1 : q.1 ∈ b.fs.map (·.1) := List.mem_map.2 ⟨q, hq, rfl⟩
  rw [(buildModule_spec h).2.1] at h1
  obtain ⟨fn, hfn, hn⟩ := List.mem_map.1 h1
  have h2 := List.mem_filter.1 hfn
  have h3 := hs fn h2.1 (hn.trans (sym_inj he))
  simp [h3] at h2

/-- **A declaration without a body keeps its symbol out of the functions**: the names of the module differ. -/
theorem build_noBody_of_decl {m : MModule} {b : Built} (h : buildModule m = some b) {fn : MFunc}
    (hm : fn ∈ m.funcs) (hb : fn.blocks = []) : b.functions[sym fn.name]? = none := by
  refine build_noBody h fun fn' hm' hn => ?_
  rw [List.inj_on_of_nodup_map (buildModule_spec h).1 hm' hm hn, hb]

/-! ## The shapes -/

/-- **Every function with a body has the shapes of the emitted one**, in the built module with any externals. -/
theorem build_shaped {m : MModule} {b : Built} (h : buildModule m = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) {ty : ByteArray → Option MTy} {fn : MFunc} (hf : fn ∈ m.funcs)
    (hne : fn.blocks ≠ []) (hty : FnCallTy ty fn) : FuncShapedC M Tm ty fn := by
  obtain ⟨_, _, h3⟩ := buildModule_spec h
  obtain ⟨f, hfm, hs⟩ := h3 fn hf hne
  obtain ⟨vm, ptr, b0, more, β0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hs ty hty
  refine ⟨vm, ptr, f, b0, more, β0, s1, s2, ?_, ?_, s4, s5, s6, s7, fun m s v hv => ?_, s8⟩
  · rw [hM]; exact Built.lookup_mem h hfm
  · rw [← OperationPtr.getNumRegions!_eq_getNumRegions f.2.1]; exact s3
  · cases hv

/-- The typing check of a function gives the condition on its calls. -/
theorem callTy_of_typed {sg : Sigs} {fn : MFunc} {ty : ByteArray → Option MTy} (h : fnTyB sg fn = true)
    (h1 : ∀ s ps rt, sg.ty s = some (ps, rt) → ty s = some rt) (h2 : sg.ci = true → ∀ s, ty s = some .ptr) :
    FnCallTy ty fn := by
  intro b hb op hop
  simp only [fnTyB, Bool.and_eq_true] at h
  have h3 := List.all_eq_true.1 h.1 b hb
  simp only [blockTyB, Bool.and_eq_true] at h3
  have h4 := List.all_eq_true.1 h3.1.2 op hop
  simp only [opTyB, Bool.and_eq_true] at h4
  have h5 := h4.2
  cases op with
  | call r t f args =>
    simp only [opCallB] at h5
    split at h5
    · rename_i ps rt hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      rw [← h5.1]
      exact h1 _ _ _ hs
    · cases h5
  | callInd r t fp args =>
    simp only [opCallB, Bool.and_eq_true, decide_eq_true_eq] at h5
    obtain ⟨⟨hc, rfl⟩, _⟩ := h5
    exact h2 hc
  | _ => trivial

/-! ## The start memory -/

theorem nextBase_addSymbol_le (m : MemoryState) (s : ByteArray) : (m.addSymbol s 0).nextBase ≤ m.nextBase + 16 := by
  have h1 := nextBase_eq m
  have h2 : (m.addSymbol s 0).nextBase =
      (max (m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
        MemoryState.arenaSize.toNat) (m.nextBase.toUInt64.toNat + 0 + 1) + 16 - 1) / 16 * 16 := by
    rw [nextBase_eq]; simp [MemoryState.addSymbol]
  have h3 : m.nextBase.toUInt64.toNat ≤ m.nextBase := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  rw [h2]
  omega

theorem foldl_nextBase_le : ∀ (ks : List ByteArray) (m : MemoryState),
    (ks.foldl (fun m s => m.addSymbol s 0) m).nextBase ≤ m.nextBase + 16 * ks.length
  | [], m => by simp
  | k :: ks, m => by
    have h1 := foldl_nextBase_le ks (m.addSymbol k 0)
    have h2 := nextBase_addSymbol_le m k
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **The start memory of the built module**: 16 bytes for each function after the arena. -/
theorem build_nextBase {m : MModule} {b : Built} (h : buildModule m = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (hg : M.globals = []) (l : Nat) :
    (MemoryState.ofModule M l).nextBase ≤ 2 ^ 16 + 16 * m.funcs.length := by
  have h0 : ({ MemoryState.empty with heapLimit := l } : MemoryState).nextBase = 2 ^ 16 := by
    rw [nextBase_eq]
    simp [MemoryState.empty, MemoryState.arenaSize]
  have h1 := foldl_nextBase_le M.functions.keys { MemoryState.empty with heapLimit := l }
  have h2 : M.functions.keys.length ≤ m.funcs.length := by
    rw [Std.HashMap.length_keys, hM]
    refine Nat.le_trans Std.HashMap.size_ofList_le ?_
    have h3 := congrArg List.length (buildModule_spec h).2.1
    simp only [List.length_map] at h3 ⊢
    rw [h3]
    exact List.length_filter_le _ _
  have h4 : MemoryState.ofModule M l =
      M.functions.keys.foldl (fun m s => m.addSymbol s 0) { MemoryState.empty with heapLimit := l } := by
    unfold MemoryState.ofModule
    rw [hg]
    rfl
  rw [h4]
  omega

end Middle.RouteRR.RcM
