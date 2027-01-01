import Hydropus.IO.Rename
import Hydropus.IO.ArrContract

/-!
# The runs of the LLVM IR's module, for a module with its own number functions

`Runs` (and `RunsArr`, with the contracts of the primitives on arrays) says what a driver gives on the module `q` of the theorems. The command prints the LLVM IR of `llvmModule true q.C.module`,
where the functions of the program have other symbols. Here are the same statements for that module:

* `RunsLlvm`, `RunsArrLlvm`: for every linked side `L` of the LLVM IR's module and every start memory (`StartOK`) the driver gives a result with `Q`, or it fails on the model. **There is no premise
  on `L` but its contracts.** The model has the names of the theorems, so it runs over `L.back`, the same linked functions under these names, from `unMem r μ`, the same memory under these names.
* `Runs.llvm`, `RunsArr.llvm`: they follow from `Runs` and `RunsArr`, for each driver that reads no symbol (`Even`: `runObs_even`, `drive_even`) and each `Q` that does not speak about symbols
  (`SymFree`).
* `RunsLlvm.right`, `RunsArrLlvm.right`: where the model returns at one choice of the bounds, there is no second case.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.Used
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt Built buildModule)
open Middle.Inline.Big (NumLink ArrExt)
open Hydropus.Rename

namespace Hydropus.IO

/-- The built module `b` with the linked side `L`. -/
abbrev _root_.Middle.Inline.Big.NumLink.on (L : NumLink) (b : Built) : ModuleEnv b.ctx := { functions := b.functions, externals := L.ext }

/-- The driver reads no symbol: on related calls it has related runs. -/
def Even {β : Type} (d : CallOracle → MemoryState → Interp (MemoryState × β)) : Prop :=
  ∀ (f : Bool) (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (E E' : CallOracle), DrvRen f P S E E' →
    ∀ m m', MRelP P S m m' → OLe f (DRel P S) (d E m) (d E' m')

theorem runObs_even (a : Obs) : Even fun call => runObs call a := fun _ _ _ _ _ h _ _ hm => runObs_ren h a hm
theorem drive_even (rs : List Nat) : Even fun call => drive call rs := fun _ _ _ _ _ h _ _ hm => drive_ren h rs hm

/-- The statement `Q` on the result does not speak about the symbols: it stays under other symbols `G'` of the result, if each of these has an object of its own (`GlobalsOK`). -/
def SymFree {β : Type} (Q : MemoryState → MemoryState × β → Prop) : Prop :=
  ∀ μ G (r : MemoryState × β) G', GlobalsOK (setG G' r.1) → Q (setG G μ) r → Q μ (setG G' r.1, r.2)

/-- The invariant of the objects under other symbols. -/
theorem heapInv_setG {G : Std.HashMap ByteArray Nat} {m : MemoryState} (hg : GlobalsOK (setG G m)) (h : HeapInv m) : HeapInv (setG G m) :=
  ⟨fun s i e => by
    obtain ⟨o, h1, -⟩ := hg.1 s i e
    exact (Array.getElem?_eq_some_iff.1 h1).1, h.2⟩

theorem cntObj_setG {G : Std.HashMap ByteArray Nat} {m : MemoryState} {a d : Nat} {ls : List Nat} (h : Free.CntObj m a d ls) : Free.CntObj (setG G m) a d ls := { h with }

theorem natObj_setG {G : Std.HashMap ByteArray Nat} {m : MemoryState} {p k : Nat} (h : NatObj Free.cntRep m p k) : NatObj Free.cntRep (setG G m) p k := by
  rcases h with h | ⟨h, h', d, ls, ho, hn⟩
  · exact .inl h
  · exact .inr ⟨h, h', d, ls, cntObj_setG ho, hn⟩

theorem cnum_setG {_ : Free.NumM} {G : Std.HashMap ByteArray Nat} {m : MemoryState} {e : CEnt} {n : Nat} (h : Free.CNum m e n) : Free.CNum (setG G m) e n := { h with }

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

theorem runFreed_setG {G : Std.HashMap ByteArray Nat} {b k : Nat} {r : MemoryState × Array RuntimeValue} (hg : GlobalsOK (setG G r.1)) (h : Free.RunFreed b k r) :
    Free.RunFreed b k (setG G r.1, r.2) := by
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := h
  refine ⟨p, hp, h1, heapInv_setG hg h2, natObj_setG h3, h4.imp id ?_⟩
  rintro ⟨h5, e, h6, h7, h8⟩
  exact ⟨h5, e, h6, cnum_setG h7, h8⟩

theorem numFreed_symFree (n : Nat) : SymFree (NumFreed n) := fun _ _ r _ hg h => ⟨runFreed_setG (r := (r.1, #[r.2])) hg h.1, h.2⟩
theorem kitFreed_symFree (ops : List (Nat × Nat)) (res : Option Nat) : SymFree (KitFreed ops res) := fun _ _ _ _ _ h => h

/-! ## The calls of a driver in the two modules -/

/-- **The calls of a driver in the module of the theorems and in the LLVM IR's module**, from the start memory `μ` of the second. -/
theorem drv_back {m : MModule} {b b' : Built} (h : buildModule m = some b) (h' : buildModule (llvmModule true m) = some b') (ext : ByteArray → Option Hdl) {μ : MemoryState}
    (hs : StartOK (llvmModule true m) b' μ) : ∃ S, SOk S ∧ DrvRen false (· = μ.globals) S
      (interpretSym ({ functions := b.functions, externals := backExt (llvmSym true m) μ.globals ext } : ModuleEnv b.ctx))
      (interpretSym ({ functions := b'.functions, externals := ext } : ModuleEnv b'.ctx)) ∧ MRelP (· = μ.globals) S (unMem (llvmSym true m) μ) μ := by
  have key := back_calls (G := μ.globals) h h' (N := rootName :: (driverNames ++ allSyms m)) (fun n hn => by simp [hn]) ext
  have hc : ∀ n ∈ rootName :: driverNames, CallRen false (· = μ.globals) (symPairs (llvmSym true m) (rootName :: (driverNames ++ allSyms m)))
      (interpretSym ({ functions := b.functions, externals := backExt (llvmSym true m) μ.globals ext } : ModuleEnv b.ctx) (sym n))
      (interpretSym ({ functions := b'.functions, externals := ext } : ModuleEnv b'.ctx) (sym n)) := fun n hn => by
    have hk : llvmSym true m n = n := by
      rcases List.mem_cons.1 hn with rfl | hn
      · exact rootName_kept true m
      · exact llvmSym_kept (driverNames_kept n hn).1 (driverNames_kept n hn).2
    refine key (sym n) (sym n) (List.mem_map.2 ⟨n, ?_, by rw [hk]⟩)
    rcases List.mem_cons.1 hn with rfl | hn
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hn)
  refine ⟨_, symPairs_ok (fun _ _ => addTag_inj) _, ⟨hc rootName (by simp), hc _ (List.mem_cons_of_mem _ (by decide)), hc _ (List.mem_cons_of_mem _ (by decide)), hc _ (List.mem_cons_of_mem _ (by decide))⟩, unMem_rel (fun _ _ => addTag_inj) hs.globals fun s i e => ?_, rfl⟩
  obtain ⟨t, ht, e1⟩ := hs.only s i e
  obtain ⟨n, hn, e2⟩ := allSyms_llvm ht
  exact ⟨n, by simp [hn], (congrArg sym e2).trans e1⟩

/-- **A driver that returns on the module of the theorems returns on the LLVM IR's module.** -/
theorem even_back {β : Type} {d : CallOracle → MemoryState → Interp (MemoryState × β)} (hd : Even d) {Q : MemoryState → MemoryState × β → Prop} (hQ : SymFree Q) {m : MModule} {b b' : Built}
    (h : buildModule m = some b) (h' : buildModule (llvmModule true m) = some b') {ext : ByteArray → Option Hdl} {μ : MemoryState} (hs : StartOK (llvmModule true m) b' μ)
    (H : ∃ res, d (interpretSym ({ functions := b.functions, externals := backExt (llvmSym true m) μ.globals ext } : ModuleEnv b.ctx)) (unMem (llvmSym true m) μ) = .ok res ∧
      Q (unMem (llvmSym true m) μ) res) :
    ∃ res, d (interpretSym ({ functions := b'.functions, externals := ext } : ModuleEnv b'.ctx)) μ = .ok res ∧ Q μ res := by
  obtain ⟨S, hS, h1, h2⟩ := drv_back h h' ext hs
  obtain ⟨r, e, hr⟩ := H
  have := hd _ _ _ _ _ h1 _ _ h2
  rw [e] at this
  obtain ⟨r', e', h3, h4⟩ := this
  refine ⟨r', e', ?_⟩
  have := hQ _ _ _ r'.1.globals (h3.eq ▸ h3.toMRel.ok' hS) hr
  rw [← h3.eq, ← h4] at this
  exact this

/-! ## The conclusions -/

variable {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {b' : Built} {β : Type} {d : CallOracle → MemoryState → Interp (MemoryState × β)}
  {Q : MemoryState → MemoryState × β → Prop}

/-- **The driver `d` gives a result with `Q` on the LLVM IR's module `b'`**, for every linked side `L` of it and every memory from which a run may start; or the driver fails at every bound on the
model of the module `q` of the theorems, over the same linked functions and from the same memory, both under the old names of the symbols (`L.back`, `unMem`). -/
def RunsLlvm (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q : VBuilt) (b' : Built) (d : CallOracle → MemoryState → Interp (MemoryState × β))
    (Q : MemoryState → MemoryState × β → Prop) : Prop :=
  ∃ hk : ∀ n ∈ linkNames, llvmSym true q.C.module n = n, ∀ (L : NumLink) (μ : MemoryState), StartOK (llvmModule true q.C.module) b' μ →
    (∃ res, d (interpretSym (L.on b')) μ = .ok res ∧ Q μ res) ∨
    ∀ F fi fuel lv, ∃ op, d (model r ds C q (L.back _ μ.globals hk) F fi fuel lv) (unMem (llvmSym true q.C.module) μ) = .fail op

/-- `RunsLlvm` with the contract of each primitive on arrays of words: the model runs over the linked kernels as they are. -/
def RunsArrLlvm (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q : VBuilt) (b' : Built) (d : CallOracle → MemoryState → Interp (MemoryState × β))
    (Q : MemoryState → MemoryState × β → Prop) : Prop :=
  ∃ hk : ∀ n ∈ linkNames, llvmSym true q.C.module n = n, ∀ L : NumLink, ArrExt L.ext (Mpn.Cnt.arrKernels.map sym) →
    ∀ μ : MemoryState, StartOK (llvmModule true q.C.module) b' μ →
      (∃ res, d (interpretSym (L.on b')) μ = .ok res ∧ Q μ res) ∨
      ∀ F fi fuel lv, ∃ op, d (modelK r ds C q (L.back _ μ.globals hk) F fi fuel lv) (unMem (llvmSym true q.C.module) μ) = .fail op

/-- **From the module of the theorems to the LLVM IR's module.** -/
theorem Runs.llvm (H : Runs r ds C q d Q) (hd : Even d) (hQ : SymFree Q) (hg : Middle.Inline.Big.linkedB q = true) (h : buildModule q.C.module = some q.b)
    (h' : buildModule (llvmModule true q.C.module) = some b') : RunsLlvm r ds C q b' d Q := by
  refine ⟨linkNames_whole h hg, fun L μ hs => ?_⟩
  have hu := hs.unMem
  exact (H (L.back _ μ.globals (linkNames_whole h hg)) _ (.inr ⟨hu.1, hu.2.1, hu.2.2.1⟩)).imp_left (even_back hd hQ h h' hs)

theorem RunsArr.llvm (H : RunsArr r ds C q d Q) (hd : Even d) (hQ : SymFree Q) (hg : Middle.Inline.Big.linkedB q = true) (h : buildModule q.C.module = some q.b)
    (h' : buildModule (llvmModule true q.C.module) = some b') : RunsArrLlvm r ds C q b' d Q := by
  refine ⟨linkNames_whole h hg, fun L hA μ hs => ?_⟩
  have hu := hs.unMem
  exact (H (L.back _ μ.globals (linkNames_whole h hg)) (arrExt_linked (fun n hn _ => linkNames_whole h hg n hn) hA) _ (.inr ⟨hu.1, hu.2.1, hu.2.2.1⟩)).imp_left
    (even_back hd hQ h h' hs)

/-- **A run of the model that returns, at any bounds, excludes the second case**: the driver returns on the LLVM IR's module, with `Q`. -/
theorem RunsLlvm.right (H : RunsLlvm r ds C q b' d Q) {L : NumLink} {μ : MemoryState} (hs : StartOK (llvmModule true q.C.module) b' μ) {F fi fuel lv : Nat} {x : MemoryState × β}
    (hx : ∀ hk : ∀ n ∈ linkNames, llvmSym true q.C.module n = n, d (model r ds C q (L.back _ μ.globals hk) F fi fuel lv) (unMem (llvmSym true q.C.module) μ) = .ok x) : ∃ res, d (interpretSym (L.on b')) μ = .ok res ∧ Q μ res := by
  obtain ⟨hk, H⟩ := H
  refine (H L μ hs).resolve_right fun h => ?_
  obtain ⟨op, e⟩ := h F fi fuel lv
  rw [hx hk] at e
  cases e

theorem RunsArrLlvm.right (H : RunsArrLlvm r ds C q b' d Q) {L : NumLink} (hA : ArrExt L.ext (Mpn.Cnt.arrKernels.map sym)) {μ : MemoryState}
    (hs : StartOK (llvmModule true q.C.module) b' μ) {F fi fuel lv : Nat} {x : MemoryState × β}
    (hx : ∀ hk : ∀ n ∈ linkNames, llvmSym true q.C.module n = n, d (modelK r ds C q (L.back _ μ.globals hk) F fi fuel lv) (unMem (llvmSym true q.C.module) μ) = .ok x) : ∃ res, d (interpretSym (L.on b')) μ = .ok res ∧ Q μ res := by
  obtain ⟨hk, H⟩ := H
  refine (H L hA μ hs).resolve_right fun h => ?_
  obtain ⟨op, e⟩ := h F fi fuel lv
  rw [hx hk] at e
  cases e

end Hydropus.IO
