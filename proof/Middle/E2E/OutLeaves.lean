import Middle.E2E.FoldRan
import Hydropus.IO.CodeRight

/-!
# The premise on compiled code, from its parts

`outFoldB s` says that the compiler gives a module for the source `s`. `out_of_leaves`: it follows from two parts.

* `pureB s`: the front gives a λpure program. The kernel evaluates it (`pure_of_B`).
* `OutLeaves r ds`: this program passes six checks of the back end: the gate on the program, that the model answers each call (`unansweredOn`), the limit on the number
  of functions, the gate on the emitted functions, that the text can be read again, and that VeIR's own parser reads the module from it. All are necessary (`leaves_of_out`).

## Why the kernel does not evaluate the six checks

Not even for the program that returns 3, and without the optional passes: it stops at `mixHash`, which has no definition in Lean's logic, so no look-up in a hash table
with names as keys computes. `compiled_decide` refuses the statement, which is not about numbers and lists of the user. What is in the way:

* The two gates: the variables of the emitter are in a hash table. Four functions of pure-veir use it (`genCode`, `genLet`, `compileDecl`, `Env.var`, 204 lines).
* `buildModule`: VeIR's modules are hash tables. This needs a theorem that the builder succeeds, not a computation.
* `veirReads`: also VeIR's lexer, parser and printer, which are `partial` (516 lines). The theorem on the text without this parser is `textWholeT_correct`.
* The optional passes: `partial` functions of 720 lines, of which 53 are those of the pass on tail calls (`Hyd/CutSel.lean`). Without these passes none of them runs.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Middle.FrontProg.Closed Middle.Inline.Hyd Middle.Inline.Checks Middle.Inline.Big
open Middle.RouteRR.RcM Middle.Inline.Hyd.Fast

namespace Hydropus.IO.Fold

/-- What `outFoldB` needs of the λpure program `ds` that the front gives. -/
structure OutLeaves (r : Route) (ds : Array (Decl .impure)) : Prop where
  gate : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true
  build : ∃ C q, r.emitBig ds = some (C, q) ∧ unansweredOn r (r.dsBig ds) C = List.nil ∧ FewFuncs q ∧ gateT r ds C = true ∧
    Hydropus.Print.printableB q.C.module = true ∧ veirReads q.C = true

theorem out_of_leaves {s : FrontSrc} {ds : Array (Decl .impure)} (hp : kernelPure foldCfg.route.box s = .ok ds) (h : OutLeaves foldCfg.route ds) :
    outFoldB s = true := by
  obtain ⟨h1, C, q, h2, h0, h3, h4, h5, h6⟩ := h
  have hw : textWholeTC foldCfg.route (coresOf foldCfg.route ds) = .ok (q.C.module.print, true) :=
    bigOutC_ok.2 ⟨h1, C, q, h2, h0, h3, h4, (printTC_ok (emitBig_built h2).2).2 ⟨by unfold printT; rw [ite_eq_left h5], h6.symm⟩⟩
  have he : emit foldCfg ds = .ok { pure := ds, text := q.C.module.print, big := true, whole := true } := by
    unfold emit emitWith
    simp only [hw]
    rfl
  unfold outFoldB
  rw [show kernelPure ({} : Config).route.box s = .ok ds from hp]
  dsimp only
  rw [he]

/-- Each of the checks is necessary: without one of them the compiler gives no such module. -/
theorem leaves_of_out {s : FrontSrc} {ds : Array (Decl .impure)} (hp : kernelPure foldCfg.route.box s = .ok ds) (h : outFoldB s = true) :
    OutLeaves foldCfg.route ds := by
  unfold outFoldB at h
  rw [show kernelPure ({} : Config).route.box s = .ok ds from hp] at h
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i o ho
  obtain ⟨-, ⟨-, hu, -⟩ | ⟨-, -, hb, ht⟩ | ⟨hu, -⟩⟩ := emit_ok ho
  · rw [hu] at h; cases h
  · obtain ⟨C, q, hq, hr⟩ := emit_reads ho hb
    rw [ite_eq_left h] at hr
    have ha := bigTextT_answered ht hq
    obtain ⟨hk, C', q', hq', hl, hg, hT⟩ := bigTextT_ok ht
    cases hq.symm.trans hq'
    refine ⟨hk, C, q, hq, ha, hl, hg, ?_, hr⟩
    unfold printT at hT
    split at hT
    · assumption
    · cases hT
  · rw [hu] at h; cases h

/-- The premise from the front, which the kernel evaluates, and the six checks. -/
theorem out_of_pure {s : FrontSrc} (hp : pureB s = true) (h : ∀ ds, kernelPure foldCfg.route.box s = .ok ds → OutLeaves foldCfg.route ds) :
    outFoldB s = true :=
  have ⟨ds, e⟩ := pure_of_B hp foldCfg.route.box
  out_of_leaves e (h ds e)

end Hydropus.IO.Fold
