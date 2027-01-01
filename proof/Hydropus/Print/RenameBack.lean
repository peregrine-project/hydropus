import Hydropus.Print.RenameLink
import Middle.Inline.Big.Used

/-!
# The linked functions of the LLVM IR's module, seen from the module of the theorems

The theorems speak of the module `m` and its linked functions; the command prints `llvmModule own m`, where the functions of the program have other symbols. `llvmModule_returns` compares
the two if the linked functions do not look at symbols (`Blind`), and a contract of a kernel does not say that. Here there is no such premise. Given are the linked functions `ext'` and the
start memory `μ'` **of the LLVM IR's module**. From them the other side is defined:

* `unMem r μ'`: the memory `μ'` with the old names of its symbols.
* `backH G g`: the function `g` on a memory with the old names. `g` runs on the memory with the symbols `G` of the LLVM IR's run, and the result has the old symbols again. If `g` moves an
  object or changes the symbols, `backH G g` fails (`Keep`); a function that meets a contract of a kernel does neither. Where the memory has a symbol without an object, or `G` has one, it is `g`: no run gets there.
* `backExt r G ext'`: each linked function so, under its old name.

Theorems:

* `backH_blind`: `backH G g = g` if `g` does not look at symbols, so the two models of the allocator stay (`backH_alloc`, `backH_free`).
* `kernelRuns_back`, `arrExt_back`: the contracts of the kernels hold for the functions `backH G g` if they hold for `g`.
* `back_calls`: every call that returns in the module `m` with `backExt` returns in the LLVM IR's module with `ext'`, with the same results and the same memory but for the symbols.
* `back_returns`: this for one call from `unMem r μ'` and `μ'`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used Middle.RouteRR.RcM

namespace Hydropus.Rename

/-- Each symbol of `G` has an object of the memory. -/
def FitsG (G : Std.HashMap ByteArray Nat) (m : MemoryState) : Prop := ∀ (s : ByteArray) (i : Nat), G[s]? = some i → i < m.objects.size

open Classical in
/-- **The linked function `g` of a run with the symbols `G`, on a memory with other names of the symbols.** -/
noncomputable def backH (G : Std.HashMap ByteArray Nat) (g : Hdl) : Hdl := fun a m =>
  if FitsG m.globals m ∧ FitsG G m then
    match g a (setG G m) with
    | .ok r => if Keep (setG G m) r.1 then .ok (setG m.globals r.1, r.2) else .fail none
    | .fail o => .fail o
    | .ub o => .ub o
  else g a m

variable {G : Std.HashMap ByteArray Nat} {g : Hdl} {a : Array RuntimeValue} {m : MemoryState}

theorem backH_blind (h : Blind g) : backH G g = g := by
  classical
  funext a m
  unfold backH
  split
  · rw [h.same]
    cases e : g a m with
    | «ok» r =>
      have k := h.keep _ _ _ e
      have k' : Keep (setG G m) (setG G r.1) := ⟨rfl, k.objects⟩
      show (if Keep (setG G m) (setG G r.1) then Interp.ok (setG m.globals (setG G r.1), r.2) else Interp.fail none) = Interp.ok r
      rw [ite_eq_left k', ← k.globals]
      rfl
    | fail _ => rfl
    | ub _ => rfl
  · rfl

theorem backH_alloc : backH G pgAlloc = pgAlloc := backH_blind blind_pgAlloc
theorem backH_free : backH G pgFreeModel = pgFreeModel := backH_blind blind_pgFree

/-! ## The contracts -/

/-- A statement on the result of `g`, for a result that keeps the objects and the symbols. -/
theorem backH_run {Q Q' : MemoryState × Array RuntimeValue → Prop} (hG : FitsG G m → OkOrFail (g a (setG G m)) Q') (hm : OkOrFail (g a m) Q)
    (hk : ∀ r, Q' r → Keep (setG G m) r.1) (hq : ∀ r, Q' r → Q (setG m.globals r.1, r.2)) : OkOrFail (backH G g a m) Q := by
  unfold backH
  split
  · rename_i hf
    rcases hG hf.2 with ⟨o, e⟩ | ⟨r, e, h⟩
    · rw [e]; exact .inl ⟨o, rfl⟩
    · rw [e]
      dsimp only
      rw [ite_eq_left (hk r h)]
      exact .inr ⟨_, rfl, hq r h⟩
  · exact hm

theorem heapInv_setG (h : HeapInv m) (hf : FitsG G m) : HeapInv (setG G m) := ⟨hf, h.2⟩

/-- A kernel writes in a range and changes nothing else. -/
theorem writes_keep {m r : MemoryState} {p n : Nat} (h : Mpn.Writes m r p n) : Keep m r := .of_objects h.globals h.objects

theorem writes_back {r : MemoryState} {p n : Nat} (h : Mpn.Writes (setG G m) r p n) : Mpn.Writes m (setG m.globals r) p n :=
  ⟨h.objects, rfl, h.heapLimit, h.depth, h.bytes⟩

theorem linRun_back {K : List Nat → List Nat → List Nat × Nat} (h : Mpn.LinRun K g) : Mpn.LinRun K (backH G g) := by
  intro m rp ap bp as bs n p
  exact backH_run (fun hf => h (setG G m) rp ap bp as bs n ⟨heapInv_setG p.inv hf, p.la, p.lb, p.a, p.b, p.r, p.oa, p.ob⟩) (h m rp ap bp as bs n p)
    (fun _ hr => writes_keep hr.2.1) fun _ hr => ⟨hr.1, writes_back hr.2.1, hr.2.2⟩

theorem mulRun_back (h : Mpn.MulRun g) : Mpn.MulRun (backH G g) := by
  intro m rp up vp us vs p
  refine backH_run (fun hf => h (setG G m) rp up vp us vs ⟨heapInv_setG p.inv hf, p.u, p.v, p.r, p.ou, p.ov⟩) (h m rp up vp us vs p) ?_ ?_
  · rintro _ ⟨_, _, hw, _⟩
    exact writes_keep hw
  · rintro _ ⟨rv, h1, h2, h3⟩
    exact ⟨rv, h1, writes_back h2, h3⟩

theorem bitRun_back {op : Nat → Nat → Nat} (h : Mpn.BitRun op g) : Mpn.BitRun op (backH G g) := by
  intro m rp ap bp as bs n p
  refine backH_run (fun hf => h (setG G m) rp ap bp as bs n ⟨heapInv_setG p.inv hf, p.la, p.lb, p.a, p.b, p.r, p.oa, p.ob⟩) (h m rp ap bp as bs n p) ?_ ?_
  · rintro _ ⟨_, _, hw, _⟩
    exact writes_keep hw
  · rintro _ ⟨rv, h1, h2, h3⟩
    exact ⟨rv, h1, writes_back h2, h3⟩

theorem shiftRun_back (h : Mpn.ShiftRun g) : Mpn.ShiftRun (backH G g) := by
  intro m rp up us sh lo p
  refine backH_run (fun hf => h (setG G m) rp up us sh lo ⟨heapInv_setG p.inv hf, p.u, p.r, p.r0, p.sh0, p.sh64, p.lo_lt, p.ou⟩) (h m rp up us sh lo p) ?_ ?_
  · rintro _ ⟨_, _, hw, _⟩
    exact writes_keep hw
  · rintro _ ⟨rv, h1, h2, h3⟩
    exact ⟨rv, h1, writes_back h2, h3⟩

/-- **The contracts of the seven kernels.** -/
theorem kernelRuns_back {E : CallOracle} (h : Mpn.KernelRuns E) : Mpn.KernelRuns fun s => backH G (E s) :=
  ⟨linRun_back h.add, linRun_back h.sub, mulRun_back h.mul, bitRun_back h.and, bitRun_back h.ior, bitRun_back h.xor, shiftRun_back h.shift⟩

theorem kInsAt_setG {dst len : Nat} : ∀ {ks : List Prim.KIn} {vs : List RuntimeValue}, Prim.KInsAt (setG G m) dst len ks vs ↔ Prim.KInsAt m dst len ks vs
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | .word _ :: ks, _ :: vs => and_congr Iff.rfl (kInsAt_setG (ks := ks) (vs := vs))
  | .buf _ :: ks, _ :: vs => and_congr Iff.rfl (kInsAt_setG (ks := ks) (vs := vs))

theorem out_back {t : Prim.WTy} {r : MemoryState} {dst : Nat} {y : t.repr.α} {u : RuntimeValue} (h : t.Out r dst y u) : t.Out (setG m.globals r) dst y u := by
  cases t <;> exact h

/-- **The contract of a kernel on arrays.** -/
theorem kernelSpec_back {X : Prim.StubSig} {k : String} {dom : Prim.StubArgs X.args → Prop} {f : Prim.StubArgs X.args → X.res.repr.α}
    (h : X.KernelSpec k dom f (Mpn.guardOracle fun _ => g)) : X.KernelSpec k dom f (Mpn.guardOracle fun _ => backH G g) := by
  rw [Prim.StubSig.kernelSpec_guard] at h ⊢
  intro m hi hn dst x vs hd p
  refine backH_run (fun hf => h (setG G m) (heapInv_setG hi hf) hn dst x vs hd ⟨p.1, kInsAt_setG.2 p.2.1, p.2.2⟩) (h m hi hn dst x vs hd p) ?_ ?_
  · rintro _ ⟨hw, _⟩
    exact writes_keep hw
  · rintro _ ⟨hw, u, h1, h2⟩
    exact ⟨writes_back hw, u, h1, out_back h2⟩

/-! ## The old names -/

open Classical in
/-- The new symbol of an old one. -/
noncomputable def newSym (r : String → String) (s : ByteArray) : ByteArray := if h : ∃ n, sym n = s then sym (r h.choose) else s

theorem newSym_sym (r : String → String) (n : String) : newSym r (sym n) = sym (r n) := by
  have h : ∃ n', sym n' = sym n := ⟨n, rfl⟩
  unfold newSym
  rw [dite_eq_left h, sym_inj h.choose_spec]

open Classical in
/-- The old symbol of a new one. -/
noncomputable def oldSym (r : String → String) (s : ByteArray) : ByteArray := if h : ∃ n, sym (r n) = s then sym h.choose else s

theorem oldSym_sym {r : String → String} (hr : ∀ a b, r a = r b → a = b) (n : String) : oldSym r (sym (r n)) = sym n := by
  have h : ∃ n', sym (r n') = sym (r n) := ⟨n, rfl⟩
  unfold oldSym
  rw [dite_eq_left h, hr _ _ (sym_inj h.choose_spec)]

/-- **The linked functions under the old names**, for a run with the symbols `G`. -/
noncomputable def backExt (r : String → String) (G : Std.HashMap ByteArray Nat) (ext' : ByteArray → Option Hdl) : ByteArray → Option Hdl :=
  fun s => (ext' (newSym r s)).map (backH G)

/-- A name that stays has the function of the same name. -/
theorem backExt_kept {r : String → String} {ext' : ByteArray → Option Hdl} {n : String} (hn : r n = n) {g : Hdl} (h : ext' (sym n) = some g) :
    backExt r G ext' (sym n) = some (backH G g) := by
  unfold backExt
  rw [newSym_sym, hn, h]
  rfl

/-- **The contracts of the kernels on arrays that are linked.** -/
theorem arrExt_back {r : String → String} {ext' : ByteArray → Option Hdl} {K : List ByteArray} (hr : ∀ A ∈ PureVeir.arrCalls, sym A.kernel ∈ K → r A.kernel = A.kernel)
    (h : Middle.Inline.Big.ArrExt ext' K) : Middle.Inline.Big.ArrExt (backExt r G ext') K := by
  intro A hA hK
  obtain ⟨g, h1, h2⟩ := h A hA hK
  exact ⟨backH G g, backExt_kept (hr A hA hK) h1, kernelSpec_back h2⟩

/-- **The memory with the old names of its symbols.** Objects, bytes, heap limit and depth are the same. -/
noncomputable def unMem (r : String → String) (μ : MemoryState) : MemoryState :=
  setG (Std.HashMap.ofList (μ.globals.toList.map fun p => (oldSym r p.1, p.2))) μ

/-- The names `N` contain the old name of each symbol of the memory. -/
theorem unMem_rel {r : String → String} (hr : ∀ a b, r a = r b → a = b) {N : List String} {μ : MemoryState} (hg : GlobalsOK μ)
    (hN : ∀ s i, μ.globals[s]? = some i → ∃ n ∈ N, sym (r n) = s) : MRel (symPairs r N) (unMem r μ) μ := by
  have hmem : ∀ {s i}, (s, i) ∈ μ.globals.toList ↔ μ.globals[s]? = some i := fun {s i} => Std.HashMap.mem_toList_iff_getElem?_eq_some
  have hd : (μ.globals.toList.map fun p => (oldSym r p.1, p.2)).Pairwise fun a b => (a.1 == b.1) = false := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ μ.globals.distinct_keys_toList)
    intro p q hp hq hne
    obtain ⟨n, -, e⟩ := hN p.1 p.2 (hmem.1 hp)
    obtain ⟨n', -, e'⟩ := hN q.1 q.2 (hmem.1 hq)
    dsimp only
    rw [← e, ← e', oldSym_sym hr, oldSym_sym hr]
    refine beq_eq_false_iff_ne.2 fun h => beq_eq_false_iff_ne.1 hne ?_
    rw [← e, ← e', sym_inj h]
  refine MRel.unswap (symPairs_ok hr N) ⟨rfl, fun s i e => ?_, fun s i e => ?_, hg⟩
  · obtain ⟨n, hn, rfl⟩ := hN s i e
    refine ⟨sym n, mem_swapP.2 (List.mem_map.2 ⟨n, hn, rfl⟩), ?_⟩
    exact Std.HashMap.getElem?_ofList_of_mem (k := sym n) (k' := sym n) (by simp) hd (List.mem_map.2 ⟨_, hmem.2 e, by rw [oldSym_sym hr]⟩)
  · by_cases hc : s ∈ (μ.globals.toList.map fun p => (oldSym r p.1, p.2)).map Prod.fst
    · obtain ⟨⟨k, j⟩, hq, rfl⟩ := List.mem_map.1 hc
      have e' : (unMem r μ).globals[k]? = some j := Std.HashMap.getElem?_ofList_of_mem (k := k) (k' := k) (by simp) hd hq
      have : j = i := Option.some.inj (e'.symm.trans e)
      subst this
      obtain ⟨⟨t, j'⟩, hp, h1⟩ := List.mem_map.1 hq
      cases h1
      obtain ⟨n, hn, rfl⟩ := hN t _ (hmem.1 hp)
      refine ⟨sym (r n), mem_swapP.2 (List.mem_map.2 ⟨n, hn, ?_⟩), hmem.1 hp⟩
      rw [oldSym_sym hr]
    · have : (unMem r μ).globals[s]? = none := Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using hc)
      rw [this] at e; cases e

/-! ## The runs -/

variable {S : List (ByteArray × ByteArray)} {ctx ctx' : WfIRContext OpCode}

theorem MRel.fits (hS : SOk S) {m m' : MemoryState} (h : MRel S m m') : FitsG m'.globals m := by
  intro s i e
  obtain ⟨o, h1, -⟩ := (h.ok' hS).1 s i e
  rw [h.objects] at h1
  exact (Array.getElem?_eq_some_iff.1 h1).1

/-- What `backH` returns, `g` returns in the run with the symbols `G`. -/
theorem backH_ren (hS : SOk S) {m m' : MemoryState} (h : MRelP (· = G) S m m') : OLe false (RRelP (· = G) S) (backH G g a m) (g a m') := by
  have hf : FitsG G m := by have := MRel.fits hS h.toMRel; rwa [h.glob] at this
  obtain rfl : m' = setG G m := by have := h.eq; rwa [h.glob] at this
  have hf' : FitsG m.globals m := fun s i e => by
    obtain ⟨o, h1, -⟩ := h.gok.1 s i e
    exact (Array.getElem?_eq_some_iff.1 h1).1
  unfold backH
  rw [ite_eq_left ⟨hf', hf⟩]
  cases e : g a (setG G m) with
  | «ok» r =>
    dsimp only
    split
    · rename_i k
      have k' : Keep m (setG m.globals r.1) := ⟨rfl, k.objects⟩
      refine ⟨r, rfl, ?_, rfl⟩
      have := h.keep k'
      have e2 : setG (setG G m).globals (setG m.globals r.1) = r.1 := by
        have := k.globals
        change _ = G at this
        show setG G (setG m.globals r.1) = r.1
        rw [← this]; rfl
      rwa [e2] at this
    · intro hh; cases hh
  | fail _ => intro hh; cases hh
  | ub o => cases o with
    | none => trivial
    | some _ => intro hh; cases hh

/-- **Every call.** `N`: names that contain all of the module. A call that returns in the module of the theorems, with the linked functions `backExt`, returns in the LLVM IR's module with the
linked functions `ext'`, from memories that are the same but for the symbols, and the second has the symbols `G`. -/
theorem back_calls {own : Bool} {m : MModule} {b b' : Built} (h : buildModule m = some b) (h' : buildModule (llvmModule own m) = some b') {N : List String}
    (hN : ∀ n ∈ allSyms m, n ∈ N) (ext' : ByteArray → Option Hdl) :
    OrRen false (· = G) (symPairs (llvmSym own m) N) (interpretSym ({ functions := b.functions, externals := backExt (llvmSym own m) G ext' } : ModuleEnv b.ctx))
      (interpretSym ({ functions := b'.functions, externals := ext' } : ModuleEnv b'.ctx)) := by
  have hS : SOk (symPairs (llvmSym own m) N) := symPairs_ok (fun _ _ => addTag_inj) N
  rw [llvmModule_eq] at h'
  refine run_ren hS (mod_ren (fun _ _ => addTag_inj) h h' fun fn hfn n hn => hN n (List.mem_dedup.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨fn, hfn, hn⟩)))) ?_
  intro s s' hs _ a x x' hx
  obtain ⟨n, -, e⟩ := List.mem_map.1 hs
  cases e
  unfold extO backExt
  dsimp only
  rw [newSym_sym]
  cases ext' (sym (llvmSym own m n)) with
  | none => trivial
  | some g => exact backH_ren hS hx

/-- **The run of the LLVM IR's module.** `ext'` and `μ'` are its linked functions and its start memory. If the module of the theorems returns `res` with `backExt` from `unMem`, then the
LLVM IR's module returns the same results, and the same memory but for the symbols, which are those of `μ'`. -/
theorem back_returns {own : Bool} {m : MModule} {b b' : Built} (h : buildModule m = some b) (h' : buildModule (llvmModule own m) = some b') {ext' : ByteArray → Option Hdl}
    {μ' : MemoryState} (hg : GlobalsOK μ') (hμ : ∀ s i, μ'.globals[s]? = some i → ∃ n, sym (llvmSym own m n) = s) {n : String} {a : Array RuntimeValue}
    {res : MemoryState × Array RuntimeValue}
    (hr : interpretSym ({ functions := b.functions, externals := backExt (llvmSym own m) μ'.globals ext' } : ModuleEnv b.ctx) (sym n) a (unMem (llvmSym own m) μ') = .ok res) :
    interpretSym ({ functions := b'.functions, externals := ext' } : ModuleEnv b'.ctx) (sym (llvmSym own m n)) a μ' = .ok (setG μ'.globals res.1, res.2) ∧ GlobalsOK res.1 := by
  classical
  let N := n :: (allSyms m ++ μ'.globals.toList.map fun p => if h : ∃ n, sym (llvmSym own m n) = p.1 then h.choose else n)
  have hrel : MRel (symPairs (llvmSym own m) N) (unMem (llvmSym own m) μ') μ' := unMem_rel (fun _ _ => addTag_inj) hg fun s i e => by
    have hh := hμ s i e
    refine ⟨hh.choose, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨(s, i), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 e, ?_⟩)), hh.choose_spec⟩
    exact dite_eq_left hh
  have key := back_calls (G := μ'.globals) h h' (N := N) (fun n hn => List.mem_cons_of_mem _ (List.mem_append_left _ hn)) ext' (sym n) (sym (llvmSym own m n))
    (List.mem_map.2 ⟨n, List.mem_cons_self, rfl⟩) a _ _ ⟨hrel, rfl⟩
  rw [hr] at key
  obtain ⟨⟨r1, r2⟩, h1, h2, h3⟩ := key
  refine ⟨h1.trans ?_, h2.gok⟩
  have h4 := h2.eq
  rw [h2.glob] at h4
  dsimp only at h3 h4
  rw [h3, h4]

end Hydropus.Rename
