import Front.Lcnf.CheckFront

/-!
# The LCNF front on every value of the kernel semantics

`LeanLcnf` and `LeanLcnfC` evaluate a program to the kernel values that are first-order
(`FirstOrderValue`). The proof of `lcnfFront` does not use that premise: the simulation relates
every kernel value to a run-time value (`VRel`), whose values are first order on the LCNF side
(`VRel.firstOrder`), and `srcErase` reads every expression as a first-order λ□ term
(`srcErase_foTerm`). `LeanLcnfN` drops the premise, so the front applies to kernel values that
contain `Nat` literals (`Nat.succ (Nat.succ 1)`, the value of `add 2 1`; `FirstOrderValue` has no
case for a literal), the values of programs that compute numbers with literals.
`lcnfFrontN`/`lcnfFrontCN`/`lcnfPureCN` are `lcnfFront`/`lcnfFrontC`/`lcnfPureC` on `LeanLcnfN`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf

/-- Lean declarations with their LCNF code under `LcnfHyp`, evaluated by `SrcEval` (every value). -/
def LeanLcnfN : Lang where
  Prog := { p : LcnfProg // LcnfHyp p }
  Val := Expr
  Eval p v := SrcEval p.1.σ p.1.C (.const p.1.f []) v

/-- **The LCNF front on every kernel value**: the proof of `lcnfFront`, whose first-order premise
it does not use. -/
def lcnfFrontN : Pass LeanLcnfN LBoxPT where
  Err := EraseError
  compile p := lcnfCompile p.1
  check p := lcnfCheck p.1
  Rel p v w := w = srcErase p.1.σ v []
  correct := by
    rintro ⟨p, H⟩ ⟨F, lenv, main⟩ v hk hq hev
    obtain ⟨rfl, ws, hr⟩ := lcnfCompile_ok hq
    simp only [lcnfCheck, lcnfCheckD, Bool.and_eq_true] at hk
    obtain ⟨hchk, hT⟩ := hk
    obtain ⟨vT, hTyped⟩ := typedRunOkD_spec hT
    obtain ⟨d, body, ci, e, hd, hp, hb, hu, hc, hfresh⟩ := H.hcode
    obtain ⟨lenv', main', ws', hr', hlb⟩ := keq_lambdabox_vdataT (C := p.C) p.pc p.comps p.f
      p.fuel H.hdecls H.hwf H.hN hd hp hb hu hc hfresh hchk hTyped ⟨lenv, main, ws, hr⟩ hev
    rw [hr] at hr'
    cases hr'
    exact ⟨_, ⟨hlb, srcErase_foTerm _ _ _ (by simp)⟩, rfl⟩

/-- `lcnfFront` is `lcnfFrontN` restricted to first-order values. -/
theorem lcnfFront_of_N {p : LeanLcnf.Prog} {q : LBoxPT.Prog} {v : Expr}
    (hc : lcnfFront.check p = true) (hq : lcnfFront.compile p = .ok q) (hv : LeanLcnf.Eval p v) :
    ∃ w, LBoxPT.Eval q w ∧ lcnfFront.Rel p v w :=
  lcnfFrontN.correct (p := p) hc hq hv.1

/-- Lean to λpure through `lcnfFrontN`. -/
def lcnfPureN : Pass LeanLcnfN PureL :=
  lcnfFrontN.comp (noAxBridge.comp passBPass)

end Front.Lcnf

namespace Front.Lcnf.Check

/-- Source programs of `lcnfFrontC`, evaluated by `SrcEval` (every value). -/
def LeanLcnfCN : Lang where
  Prog := LcnfSrc
  Val := Expr
  Eval p v := SrcEval p.toProg.σ p.C (.const p.f []) v

/-- **The checked LCNF front on every kernel value.** -/
noncomputable def lcnfFrontCN : Pipeline.Pass LeanLcnfCN LBoxPT where
  Err := EraseError
  compile p := lcnfCompile p.toProg
  check p := lcnfCheck p.toProg && hypB p
  Rel p v w := w = srcErase p.toProg.σ v []
  correct := by
    intro p q v hk hq hv
    simp only [Bool.and_eq_true] at hk
    exact lcnfFrontN.correct (p := ⟨p.toProg, hyp_of_hypB hk.2⟩) hk.1 hq hv

/-- **Lean to λpure** through `lcnfFrontCN`, the bridge to λ□env and pass B. -/
noncomputable def lcnfPureCN : Pipeline.Pass LeanLcnfCN PureL :=
  lcnfFrontCN.comp (noAxBridge.comp passBPass)

end Front.Lcnf.Check
