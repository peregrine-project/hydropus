import Hydropus.LlvmCorrect

/-!
# The run of the LLVM IR returns, or it has a named cause

In `Output.CorrectLlvm` the second case is a failure of the model, over the linked functions under the names of the theorems (`NumLink.back`). Where the kernels return on all numbers whose words lie
below an address `B` (`KernelsRet`), there is a statement without the model, in which every word is about the LLVM IR's module:

* `Output.ReturnsLlvm`: the run returns the number, or one of the causes of `Route.ReturnsBig` holds (`CauseOf`): the memory is too small, a number or a count is out of bounds, or the run makes or
  applies a closure. Of the start memory a cause reads only the first free address and the heap limit, which do not depend on the names.
* **`accepted_returns`**: it holds for the LLVM IR of an accepted code with its own number functions.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used (KernelsRet keptO kernelsRet_congr)
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.RouteRR.RcM (VBuilt Built buildModule FewFuncs)

/-! ## Kernels that return, under the old names -/

namespace Hydropus.Rename

variable {G : Std.HashMap ByteArray Nat} {g : Used.Hdl} {a : Array RuntimeValue} {m : MemoryState} {B : Nat}

/-- A function that returns, and keeps the symbols and the addresses there, returns under the old names. -/
theorem backH_returns {P : Array RuntimeValue → Prop} {Q : MemoryState × Array RuntimeValue → Prop} (hG : FitsG G m → OkOrFail (g a (setG G m)) Q)
    (hk : ∀ r, Q r → Keep (setG G m) r.1) (h1 : FitsG G m → ∃ r, g a (setG G m) = .ok r ∧ P r.2) (h2 : ∃ r, g a m = .ok r ∧ P r.2) :
    ∃ r, backH G g a m = .ok r ∧ P r.2 := by
  classical
  by_cases hf : FitsG m.globals m ∧ FitsG G m
  · obtain ⟨r, e, hp⟩ := h1 hf.2
    have k : Keep (setG G m) r.1 := by
      rcases hG hf.2 with ⟨o, e'⟩ | ⟨r', e', hq⟩
      · rw [e] at e'; cases e'
      · rw [e] at e'; cases e'; exact hk _ hq
    refine ⟨(setG m.globals r.1, r.2), ?_, hp⟩
    unfold backH
    rw [ite_eq_left hf, e]
    dsimp only
    rw [ite_eq_left k]
  · unfold backH
    rw [ite_eq_right hf]
    exact h2

/-- The result is one word. -/
def OneWord (v : Array RuntimeValue) : Prop := ∃ x, v = #[RuntimeValue.int 64 x]

theorem oneWord_iff {x : Interp (MemoryState × Array RuntimeValue)} : (∃ r, x = .ok r ∧ OneWord r.2) ↔ ∃ m' w, x = .ok (m', #[RuntimeValue.int 64 w]) :=
  ⟨fun ⟨⟨m', _⟩, e, w, h⟩ => by cases h; exact ⟨m', w, e⟩, fun ⟨m', w, e⟩ => ⟨_, e, w, rfl⟩⟩

theorem linearPre_setG {rp ap bp n : Nat} {as bs : List Nat} (p : Mpn.LinearPre m rp ap bp as bs n) (hf : FitsG G m) : Mpn.LinearPre (setG G m) rp ap bp as bs n :=
  ⟨heapInv_setG p.inv hf, p.la, p.lb, p.a, p.b, p.r, p.oa, p.ob⟩

theorem linReturns_back {K : List Nat → List Nat → List Nat × Nat} (h : Mpn.LinRun K g) (hr : RcEval.LinReturns B g) : RcEval.LinReturns B (backH G g) := by
  intro m rp ap bp as bs n hb p
  obtain ⟨r, e, -⟩ := backH_returns (P := fun _ => True) (fun hf => h (setG G m) rp ap bp as bs n (linearPre_setG p hf)) (fun _ hq => writes_keep hq.2.1)
    (fun hf => (hr (setG G m) rp ap bp as bs n hb (linearPre_setG p hf)).imp fun _ e => ⟨e, trivial⟩) ((hr m rp ap bp as bs n hb p).imp fun _ e => ⟨e, trivial⟩)
  exact ⟨r, e⟩

theorem bitReturns_back {op : Nat → Nat → Nat} (h : Mpn.BitRun op g) (hr : RcEval.BitReturns B g) : RcEval.BitReturns B (backH G g) := by
  intro m rp ap bp as bs n hb p
  refine oneWord_iff.1 (backH_returns (fun hf => h (setG G m) rp ap bp as bs n (linearPre_setG p hf)) ?_ (fun hf =>
    oneWord_iff.2 (hr (setG G m) rp ap bp as bs n hb (linearPre_setG p hf))) (oneWord_iff.2 (hr m rp ap bp as bs n hb p)))
  rintro _ ⟨_, _, hw, _⟩
  exact writes_keep hw

theorem mulReturns_back (h : Mpn.MulRun g) (hr : RcEval.MulReturns B g) : RcEval.MulReturns B (backH G g) := by
  intro m rp up vp us vs hb p
  have p' : FitsG G m → Mpn.MulPre (setG G m) rp up vp us vs := fun hf => ⟨heapInv_setG p.inv hf, p.u, p.v, p.r, p.ou, p.ov⟩
  refine oneWord_iff.1 (backH_returns (fun hf => h (setG G m) rp up vp us vs (p' hf)) ?_ (fun hf => oneWord_iff.2 (hr (setG G m) rp up vp us vs hb (p' hf)))
    (oneWord_iff.2 (hr m rp up vp us vs hb p)))
  rintro _ ⟨_, _, hw, _⟩
  exact writes_keep hw

theorem shiftReturns_back (h : Mpn.ShiftRun g) (hr : RcEval.ShiftReturns B g) : RcEval.ShiftReturns B (backH G g) := by
  intro m rp up us sh lo hb p
  have p' : FitsG G m → Mpn.ShiftPre (setG G m) rp up us sh lo := fun hf => ⟨heapInv_setG p.inv hf, p.u, p.r, p.r0, p.sh0, p.sh64, p.lo_lt, p.ou⟩
  refine oneWord_iff.1 (backH_returns (fun hf => h (setG G m) rp up us sh lo (p' hf)) ?_ (fun hf => oneWord_iff.2 (hr (setG G m) rp up us sh lo hb (p' hf)))
    (oneWord_iff.2 (hr m rp up us sh lo hb p)))
  rintro _ ⟨_, _, hw, _⟩
  exact writes_keep hw

/-- **Kernels that return below `B` do so under the old names.** -/
theorem kernelsRet_back {E : CallOracle} (h : KernelsRet E B) : KernelsRet (fun s => backH G (E s)) B where
  runs := kernelRuns_back h.runs
  add := linReturns_back h.runs.add h.add
  sub := linReturns_back h.runs.sub h.sub
  mul := mulReturns_back h.runs.mul h.mul
  shift := shiftReturns_back h.runs.shift h.shift
  bit
    | .land => bitReturns_back h.runs.and (h.bit .land)
    | .lor => bitReturns_back h.runs.ior (h.bit .lor)
    | .xor => bitReturns_back h.runs.xor (h.bit .xor)

/-- The kernels of two lists together, each from one of them. -/
theorem kernelsRet_mix {E E' : CallOracle} {K : List ByteArray} (h : KernelsRet E B) (h' : KernelsRet E' B) : KernelsRet (fun s => if s ∈ K then E s else E' s) B where
  runs := by
    constructor <;> split
    exacts [h.runs.add, h'.runs.add, h.runs.sub, h'.runs.sub, h.runs.mul, h'.runs.mul, h.runs.and, h'.runs.and, h.runs.ior, h'.runs.ior, h.runs.xor, h'.runs.xor, h.runs.shift,
      h'.runs.shift]
  add := by split; exacts [h.add, h'.add]
  sub := by split; exacts [h.sub, h'.sub]
  mul := by split; exacts [h.mul, h'.mul]
  shift := by split; exacts [h.shift, h'.shift]
  bit o := by split; exacts [h.bit o, h'.bit o]

end Hydropus.Rename

namespace Hydropus
open Hydropus.Rename Hydropus.Print

/-! ## The conclusions -/

/-- **The LLVM IR of the whole module `q`**: for every linked side whose kernels return below `B`, and every start memory `μ`, the run returns `n`, or it has a named cause. -/
def _root_.Middle.Inline.Hyd.Route.BigReturnsLlvm (r : Route) (ds : Array (Decl .impure)) (q : VBuilt) (b' : Built) (n : Nat) : Prop :=
  ∀ (L : NumLink) (μ : MemoryState), StartOK (llvmModule true q.C.module) b' μ → ∀ B : Nat, KernelsRet L.kernels B →
    EntryReturns b' L.ext μ (BigResult n) ∨ CauseOf r ds B μ

/-- **The LLVM IR of the part `q'` of `q`**: the same. `keptO`: only the kernels that the part names are asked for. -/
def _root_.Middle.Inline.Hyd.Route.PartReturnsLlvm (r : Route) (ds : Array (Decl .impure)) (q q' : VBuilt) (b' : Built) (n : Nat) : Prop :=
  ∀ (L : PartLink (partNames q.C)) (μ : MemoryState), StartOK (llvmModule true q'.C.module) b' μ → ∀ B : Nat, KernelsRet (keptO (partNames q.C) L.kernels) B →
    EntryReturns b' L.ext μ (BigResult n) ∨ CauseOf r ds B μ

section
variable {r : Route} {ds : Array (Decl .impure)} {q q' : VBuilt} {b' : Built} {n : Nat}

theorem bigReturnsLlvm (H : r.ReturnsBig ds q n) (hg : linkedB q = true) (h : buildModule q.C.module = some q.b) (h' : buildModule (llvmModule true q.C.module) = some b') :
    r.BigReturnsLlvm ds q b' n := by
  intro L μ hs B hK
  have hk := linkNames_whole (own := true) h hg
  let L' := L.back _ μ.globals hk
  have e : ∀ n ∈ Mpn.kernelNames, interpretSym (q.M L'.rt) (sym n) = backH μ.globals (L.kernels (sym n)) := fun n hn => funext fun a => funext fun m =>
    interpretSym_eq_external _ (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n (by simp [hn]))) (L'.linked n hn) a m
  have K := kernelsRet_congr e (kernelsRet_back (G := μ.globals) hK)
  rcases H L' _ (StartOK.from hs _) B ⟨K.runs, K.add, K.sub, K.mul, K.shift, K.bit⟩ with H | H
  · exact .inl (entry_back h h' hs (bigResult_symFree n) H)
  · exact .inr (cause_same (μ := unMem (llvmSym true q.C.module) μ) (μ' := μ) rfl rfl H)

theorem partReturnsLlvm (H : r.ReturnsPart ds q q' n) (hg : linkedB q = true) (h : buildModule q.C.module = some q.b) (hp : Middle.RouteRR.RcM.buildC (partC q.C) = some q')
    (h' : buildModule (llvmModule true q'.C.module) = some b') : r.PartReturnsLlvm ds q q' b' n := by
  obtain ⟨e, hb'⟩ := Middle.RouteRR.RcM.buildC_ok hp
  intro L μ hs B hK
  have hk := linkNames_part (own := true) h hb' e hg
  let L' := L.back _ μ.globals hk
  have hb'' := hb'
  rw [e] at hb''
  have hu : Middle.Inline.Checks.UsedP (partNames q.C) (bare q) (bare q') := Middle.Inline.Checks.part_same h hb''
  have e1 : ∀ n ∈ Mpn.kernelNames, keptO (partNames q.C) (interpretSym (L'.M q')) (sym n) =
      (fun s => if s ∈ partNames q.C then backH μ.globals (keptO (partNames q.C) L.kernels s) else Mpn.kernelOracle s) (sym n) := fun n hn => by
    unfold keptO
    dsimp only
    split
    · rename_i hK
      refine funext fun a => funext fun m => interpretSym_eq_external _ ?_ (L'.linked n hn hK) a m
      exact (Middle.Inline.Checks.fun_iffP hu hK).1 (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n (by simp [hn])))
    · rfl
  have K := kernelsRet_congr e1 (kernelsRet_mix (kernelsRet_back (G := μ.globals) hK) (Used.kernelOracle_ret B))
  rcases H L' _ (StartOK.fromPart e hs _) B K with H | H
  · exact .inl (entry_back hb' h' hs (bigResult_symFree n) H)
  · exact .inr (cause_same (μ := unMem (llvmSym true q'.C.module) μ) (μ' := μ) rfl rfl H)

end

/-- **The conclusion with named causes for the LLVM IR**, for the whole module (`o.whole`) or the part that a run can reach. -/
def Output.ReturnsLlvm (c : Config) (o : Output) (n : Nat) (m : MModule) (b' : Built) : Prop :=
  if o.whole then ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ m = q.C.module ∧ c.route.BigReturnsLlvm o.pure q b' n
  else ∃ C q q', c.route.emitBig o.pure = some (C, q) ∧ Middle.RouteRR.RcM.buildC (partC q.C) = some q' ∧ m = q'.C.module ∧ c.route.PartReturnsLlvm o.pure q q' b' n

/-- **From the module of the theorem to the LLVM IR.** -/
theorem Output.Returns.llvm {c : Config} {ds : Array (Decl .impure)} {o : Output} {n : Nat} {txt : String} {m : MModule} {b' : Built} (H : o.Returns c n)
    (h : emit c ds = .ok o) (hb : o.big = true) (hm : LlvmOf c o txt m b') : o.ReturnsLlvm c n m b' := by
  have h0 := hm.module
  have h' := hm.builds
  rw [hb] at h'
  obtain ⟨rfl, ⟨-, hu, -, ht⟩ | ⟨-, hu, -, ht⟩ | ⟨-, hb', -⟩⟩ := emit_ok h
  · rw [Output.Returns, ite_eq_right (by simp [hu])] at H
    rw [Output.ReturnsLlvm, ite_eq_right (by simp [hu])]
    obtain ⟨C, q, q', hq, hp, e, H⟩ := H
    obtain ⟨-, C₁, q₁, hq₁, -, hg, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    cases hq.symm.trans hq₁
    rw [moduleOf, ite_eq_right (by simp [hu]), ite_eq_left hb, hq] at h0
    obtain rfl : q'.C.module = m := by
      rw [(Middle.RouteRR.RcM.buildC_ok hp).1]
      exact Option.some.inj h0
    exact ⟨C, q, q', hq, hp, rfl, partReturnsLlvm H (Middle.Inline.Checks.gateT_linked hq hg) (Middle.Inline.Checks.emitBig_built hq).2 hp h'⟩
  · rw [Output.Returns, ite_eq_left hu] at H
    rw [Output.ReturnsLlvm, ite_eq_left hu]
    obtain ⟨C, q, hq, e, H⟩ := H
    obtain ⟨e, hg, h1, h2⟩ := hm.whole h hu hq
    exact ⟨C, q, hq, e, bigReturnsLlvm H hg h1 h2⟩
  · rw [hb'] at hb; cases hb

/-- **The theorem with named causes about the LLVM IR of an accepted code** with its own number functions (`o.big`). `H` is what `emit_returns` gives. -/
theorem accepted_returns {c : Config} {t : Target} {ds : Array (Decl .impure)} {o : Output} {n : Nat} (a : Accepted c t) (ht : t ≠ .mlir) {kind : Unit → Kind} {layout : Layout}
    (ha : a.code = { o.code c kind with layout }) (h : emit c ds = .ok o) (hb : o.big = true) (H : o.Returns c n) :
    ∃ m b', LlvmOf c o (a.text.llvm ht) m b' ∧ o.ReturnsLlvm c n m b' := by
  obtain ⟨m, b', hm⟩ := a.llvmOf ht ha
  exact ⟨m, b', hm, H.llvm h hb hm⟩

end Hydropus
