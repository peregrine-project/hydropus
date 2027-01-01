import Hydropus.Entry.ShaCommand
import Hydropus.LlvmCorrect

/-!
# The SHA-256 command: the LLVM IR

`sha256_command_digest` is about the module `q` whose print `hydropus mlir` writes. Here are the same two statements for the LLVM IR that is compiled, as instances of `LlvmCorrect.lean`:

* `sha256_command_llvm`: the driver gets the words of the digest from the module of the LLVM IR, from every start memory of it and for every linked side of it that meets the contracts, or the model
  fails.
* `sha256_command_llvm_returns`: if the model returns at some bounds, there is no second case.
-/

open Hydropus.IO hiding askTrace
open PureVeir.Compiler PureVeir.Proof
open Veir (interpretSym MemoryState)
open Middle.Inline.Big (NumLink ArrExt)
open Hydropus.Rename

namespace Hydropus.Entry.Sha

universe u

/-- **The SHA-256 command, for the LLVM IR of its accepted code.** The premises are those of `sha256_command_digest`, and `a`, `ha`: `acceptCode` accepted the code of the output `p.o`.
`LlvmOf`: the LLVM IR is that of the module `w`, whose print is the text of the theorem, and VeIR builds `b'` from what the verified reader makes of it. For every message `m` the driver, run on `b'`, asks for the
reads and writes `operations m`, which are the words of the digest (`writes_operations`), and returns the length, and no object of the program is live (`KitFreed`); or the model fails at every bound. -/
theorem sha256_command_llvm {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term) {t : Target}
    (a : Accepted { io := .program } t) (ht : t ≠ .mlir) {kind : Unit → Kind} {layout : Layout} (ha : a.code = { p.o.code { io := .program } kind with layout }) :
    ∃ w b' C q, LlvmOf { io := .program } p.o (a.text.llvm ht) w b' ∧ ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ w = q.C.module ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m →
        RunsArrLlvm ({ io := .program } : Config).route p.o.pure C q b' (fun call => drive call (inputs m)) (KitFreed (operations m) (some m.length)) := by
  obtain ⟨w, b', hw⟩ := a.llvmOf ht ha
  obtain ⟨C, q, hq, -, R⟩ := sha256_command_runs hm hi p he
  obtain ⟨e, hg, h1, h2⟩ := hw.whole p.emits p.whole hq
  exact ⟨w, b', C, q, hw, hq, e, fun m hl hp => (R m hl hp).llvm (drive_even _) (kitFreed_symFree _ _) hg h1 h2⟩

/-- **The SHA-256 command, for the LLVM IR, where the model returns at some bounds** (`hr`): the driver gets the digest from the module of the LLVM IR. The model runs over the same linked
functions and from the same memory under the names of the theorems (`NumLink.back`, `unMem`). -/
theorem sha256_command_llvm_returns {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term) {t : Target}
    (a : Accepted { io := .program } t) (ht : t ≠ .mlir) {kind : Unit → Kind} {layout : Layout} (ha : a.code = { p.o.code { io := .program } kind with layout }) :
    ∃ w b' C q, LlvmOf { io := .program } p.o (a.text.llvm ht) w b' ∧ ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ w = q.C.module ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m → ∃ hk : ∀ n ∈ linkNames, llvmSym true w n = n,
        ∀ L : NumLink, ArrExt L.ext (Mpn.Cnt.arrKernels.map sym) → ∀ μ : MemoryState, StartOK (llvmModule true w) b' μ →
          (∃ F fi fuel lv r, drive (modelK ({ io := .program } : Config).route p.o.pure C q (L.back _ μ.globals hk) F fi fuel lv) (inputs m) (unMem (llvmSym true w) μ) = .ok r) →
          ∃ mem, drive (interpretSym (L.on b')) (inputs m) μ = .ok (mem, operations m, some m.length) ∧ AllFreed μ mem ∧ Kept μ mem := by
  obtain ⟨w, b', C, q, hw, hq, rfl, H⟩ := sha256_command_llvm hm hi p he a ht ha
  refine ⟨_, b', C, q, hw, hq, rfl, fun m hl hp => ?_⟩
  obtain ⟨hk, H⟩ := H m hl hp
  refine ⟨hk, fun L hA μ hs ⟨F, fi, fuel, lv, r, hr⟩ => ?_⟩
  obtain ⟨⟨mem, out⟩, h1, h2, h3, h4⟩ := (H L hA μ hs).resolve_right fun h => by
    obtain ⟨op, e⟩ := h F fi fuel lv
    cases hr.symm.trans e
  cases h2
  exact ⟨mem, h1, h3, h4⟩

end Hydropus.Entry.Sha
