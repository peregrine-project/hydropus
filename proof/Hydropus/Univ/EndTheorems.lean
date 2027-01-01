import Hydropus.CorrectTotalNum
import Hydropus.IO.CodeWord
import MetaleanExt.StructSemantics.SetUniverse

/-!
# The theorems of the compiler with a chain of universes of sets as the premise

The theorems of `Hydropus/CorrectTotal.lean`, `CorrectTotalNum.lean` and `IO/CodeWord.lean` have the premise that there is a strictly increasing
sequence of inaccessible cardinals. Here the premise is `SetUniverses.InfiniteChain`: a sequence of universes of sets, each an element of the
next. The two are equivalent (`infiniteChain_iff`), so nothing is weaker or stronger. The other premises and the conclusions are unchanged.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof Erasure
open Pipeline Pipeline.Spec
open EraseProof.Machine.NV Middle.FrontProg.Closed Middle.FrontProg.Inst
open NaturalModel.E4.Gen.Mach
open SetUniverses (InfiniteChain)

namespace Hydropus.Univ

universe u

/-- `Hydropus.compile_correct_total` with a chain of universes of sets. -/
theorem compile_correct_total (hU : InfiniteChain.{u}) {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource}
    {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView}
    (hcl : inClass k ns v u.src = true) (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNat (classP v ns) u.src.e n :=
  hU.elim fun _ hm hi => Hydropus.compile_correct_total hm hi hcfg h hcl hp ho

/-- `Hydropus.compile_correct_num` with a chain of universes of sets. -/
theorem compile_correct_num (hU : InfiniteChain.{u}) {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {k d : Nat}
    {ns : List Name} {v : EnvView} (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hnum : numB k d ns v s = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNum.{u} (classP v ns) s.e n :=
  hU.elim fun _ hm hi => Hydropus.compile_correct_num hm hi hbox hcl hnum hp ho

section word
open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open EraseProof.Machine EraseProof.MachineEnv
open Middle.FrontProg.Inst Hydropus.IO

/-- `Hydropus.IO.code_of_runs_word` with a chain of universes of sets. -/
theorem code_of_runs_word (hU : InfiniteChain.{u}) {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource}
    {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView}
    (hcl : inClassFun k ns v u.src = true) (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    {g : ℕ → ℕ} (hr : RunsAt (classP v ns) u.src.e g) :
    ∀ x < 2 ^ 63, o.Runs c (fun call => runObs call (.app .main (.num x)))
      fun m₀ res => NumFreed (g x) m₀ res ∧ (g x < 2 ^ 63 → res.2 = box (g x)) :=
  hU.elim fun _ hm hi => Hydropus.IO.code_of_runs_word hm hi hcfg h hcl hp ho hb hr

end word

end Hydropus.Univ
