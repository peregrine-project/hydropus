import Hydropus.Array
import Hydropus.LlvmCorrect

/-!
# The LLVM IR of a program with arrays, byte arrays or strings

`LlvmCorrect.lean` for the route of `Hydropus/Array.lean`. Its module is the part `a.part ds` of the module of pure-veir's emitter for arrays, and its conclusion is `CorrectArr`.

* `CorrectArrLlvm`: this conclusion for the module `b'` of the LLVM IR, for every linked side of it (`ArrLink`) and every start memory of it (`StartOK`).
* **`accepted_arrays`**: for a code that `acceptCode` accepted, the verified reader gives a module from the LLVM IR, and its run returns the number or the model fails.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF PureVeir.Proof.RcNumR PureVeir.Proof.RcLink PureVeir.Proof.ArrFront
open Middle.Inline.Arr
open Middle.RouteRR.RcM (Built buildModule)
open Hydropus.Rename Hydropus.Print

namespace Hydropus

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-- The names of the contracts of `ArrLink`. -/
def arrLinkNames : List String := "pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: PureVeir.Proof.Mpn.kernelNames

theorem arrLinkNames_sub : ∀ n ∈ arrLinkNames, n ∈ linkNames := by decide

/-- **The linked side `L` of the LLVM IR's module, as one of the module of the theorem**, for a run with the symbols `G`. -/
noncomputable def _root_.Middle.Inline.Arr.ArrLink.back {K : List ByteArray} (L : ArrLink K) (r : String → String) (G : Std.HashMap ByteArray Nat)
    (hk : ∀ n ∈ arrLinkNames, sym n ∈ K → r n = n) : ArrLink K where
  ext := backExt r G L.ext
  alloc h := (backExt_kept (hk _ (by decide) h) (L.alloc h)).trans (congrArg some backH_alloc)
  free h := (backExt_kept (hk _ (by decide) h) (L.free h)).trans (congrArg some backH_free)
  numAlloc h := (backExt_kept (hk _ (by decide) h) (L.numAlloc h)).trans (congrArg some backH_alloc)
  numFree h := (backExt_kept (hk _ (by decide) h) (L.numFree h)).trans (congrArg some backH_free)
  kernels := fun s => backH G (L.kernels s)
  runs := kernelRuns_back L.runs
  linked := fun n hn h => backExt_kept (hk n (by simp [arrLinkNames, hn]) h) (L.linked n hn h)

/-- The model of `CorrectArr`, for the built whole module `b` over the linked functions of the built part `b₀`. -/
noncomputable def arrModel (a : ArrI) (ds : Array (Decl .impure)) (b b₀ : Built) (L : ArrLink (a.names ds)) (F fi fuel lv : Nat) : CallOracle :=
  @knotP decCArr (numRt (wholeP (a.names ds) (bareA b) (L.M b₀)) E2E.Tm F) E2E.Tm fi (fueled (fuel + 4) (a.fns ds)) lv

/-- **The conclusion for the LLVM IR of the part `a.part ds`**, built as `b'`; `b` and `b₀` are the whole module and the part of the theorem. For every linked side and every start memory of the
LLVM IR's module the run returns `n` and leaves only its objects, or the model fails at every bound. -/
def CorrectArrLlvm (a : ArrI) (ds : Array (Decl .impure)) (b b₀ b' : Built) (n : Nat) : Prop :=
  ∃ hk : ∀ n ∈ arrLinkNames, sym n ∈ a.names ds → llvmSym true (a.part ds) n = n, ∀ (L : ArrLink (a.names ds)) (μ : MemoryState),
    StartOK (llvmModule true (a.part ds)) b' μ →
      EntryReturns b' L.ext μ (BigResult n) ∨ Fails (arrModel a ds b b₀ (L.back _ μ.globals hk)) (unMem (llvmSym true (a.part ds)) μ)

/-- The comparison of the whole module and the part, which a written text has passed. -/
theorem textArr_part {a : ArrI} {ds : Array (Decl .impure)} {txt : String} (h : textArr a ds = .ok txt) {b b₀ : Built} (hb : buildModule (a.mod ds) = some b)
    (hb₀ : buildModule (a.part ds) = some b₀) : partB (a.names ds) a.fuel (bareA b) (bareA b₀) E2E.rootSym = true := by
  unfold textArr at h
  split at h
  · split at h
    · rw [hb, hb₀] at h
      dsimp only at h
      split at h
      · split at h
        · rename_i h2
          have h3 := (Bool.and_eq_true_iff.1 h2).2
          simp only [ArrI.modOK, Bool.and_eq_true] at h3
          exact h3.2
        · cases h
      · cases h
    · cases h
  · cases h

/-- **From the module of the theorem to the LLVM IR.** -/
theorem correctArrLlvm {a : ArrI} {ds : Array (Decl .impure)} {txt : String} (h : textArr a ds = .ok txt) {b b₀ b' : Built} {n : Nat} (H : CorrectArr a ds b b₀ n)
    (hb : buildModule (a.mod ds) = some b) (hb₀ : buildModule (a.part ds) = some b₀) (h' : buildModule (llvmModule true (a.part ds)) = some b') :
    CorrectArrLlvm a ds b b₀ b' n := by
  have hp := partB_sound (textArr_part h hb hb₀)
  have hk : ∀ n ∈ arrLinkNames, sym n ∈ a.names ds → llvmSym true (a.part ds) n = n := fun n hn hK =>
    llvmSym_linked hb₀ ((fun_iff hp.1 hK).1 (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hp.2.1 n hn))) (linkNames_tag n (arrLinkNames_sub n hn))
  refine ⟨hk, fun L μ hs => ?_⟩
  refine (H (L.back _ μ.globals hk) (unMem (llvmSym true (a.part ds)) μ) (.inr ⟨hs.unMem.1, hs.unMem.2.1, hs.unMem.2.2.1, fun s h => ?_⟩)).imp_left
    (entry_back hb₀ h' hs (bigResult_symFree n))
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (hs.unMem.2.2.2 s h)
  exact List.mem_map.2 ⟨n, allSyms_prune hn, rfl⟩

/-- **The theorem about the LLVM IR of an accepted program with arrays**, for the code that the command makes (`answerPrims`): its text is `txt` and its module `a.part ds`. The LLVM IR that
the printer of Hydropus writes reads back, and the module `b'` that VeIR builds from it is correct for the number `n`. `H` is the conclusion of `compile_correct_arrays` and of
`compile_correct_arrays_kernel`. -/
theorem accepted_arrays {c : Config} {t : Target} (acc : Accepted c t) (ht : t ≠ .mlir) {a : ArrI} {ds : Array (Decl .impure)} {txt : String} (h : textArr a ds = .ok txt)
    (hm : acc.code.module?.get = some (a.part ds)) (hg : acc.code.big = true) {n : Nat}
    (H : ∃ b b₀, buildModule (a.mod ds) = some b ∧ buildModule (a.part ds) = some b₀ ∧ txt = (a.part ds).print ∧ CorrectArr a ds b b₀ n) :
    ∃ b b₀ b', acc.code.text = (a.part ds).print ∧ acc.text.llvm ht = llvmText (llvmModule true (a.part ds)) ∧
      (readLlvm (acc.text.llvm ht)).bind buildModule = some b' ∧ buildModule (a.mod ds) = some b ∧ buildModule (a.part ds) = some b₀ ∧ CorrectArrLlvm a ds b b₀ b' n := by
  obtain ⟨m, b', h1, h2, h3, h4⟩ := checkPrintable_llvm ht acc.text.ok
  cases h1.symm.trans hm
  rw [show acc.text.code.big = true from hg] at h3 h4
  have e : acc.text.llvm ht = llvmText (llvmModule true (a.part ds)) := by
    unfold Printed.llvm
    rw [h1, show acc.text.code.big = true from hg]
  obtain ⟨b, b₀, hb, hb₀, -, H⟩ := H
  refine ⟨b, b₀, b', h2.symm, e, ?_, hb, hb₀, correctArrLlvm h H hb hb₀ h4⟩
  obtain ⟨m', h5, h6⟩ := llvmText_builds h3
  rw [e, h5]
  exact h6.trans h4

end Hydropus
