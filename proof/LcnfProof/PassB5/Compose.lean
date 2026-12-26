import LcnfProof.PassB5.Input
import LcnfProof.PassB5.Bridge
import LcnfProof.PassB4.FirstOrder
import LcnfProof.PassB5.EraseState

/-!
# The Lean front composed with pass B

`lean_pure_correct_fo`: under the hypotheses of `erase_correct_firstorder` and the success of
`passB` on the eraser's output `(lenv, tb)`, the λpure program evaluates, with enough fuel, to the
λpure representation of the structural erasure `foErase (evalEnvOf view cfg P) v []` of the Lean
value `v`. There is no other hypothesis on `lenv` or `tb`.

The λpure representation of a first-order λ□ term `t` (`FOPure lenv t w`): `w` is related by `W`
(at some origins) to the first-order λ□env value whose read-back is `t`. It is unique
(`FOPure.unique`): the λ□env value is determined by its read-back (`FOVal.rbE_inj`) and the λpure
value by the λ□env value (`W_fo_det`).

The chain: `erase_correct_firstorder` (λ□, `LBEval defaultFlags`); closedness of the
eraser's output and `inputCheck`; `eraseEntry_wfixOut` (the condition `WfixOut` of the guarded
simulation, from the erasure relation and the traversal's final state, `PassB5/EraseState.lean`);
`lbeval_to_evalEnv` (λ□env); `passB_correct3` (λpure).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open Metalean (Defeq)

namespace LcnfProof.PassB5

open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure

/-- `w` is the λpure representation of the first-order λ□ term `t`. -/
def FOPure (lenv : GlobalDeclarations) (t : LBTerm) (w : IVal) : Prop :=
  ∃ v O, FOVal v ∧ rbE v = t ∧ W lenv O v w

/-- The λpure representation is unique. -/
theorem FOPure.unique {lenv : GlobalDeclarations} {t : LBTerm} {w w' : IVal}
    (h : FOPure lenv t w) (h' : FOPure lenv t w') : w = w' := by
  obtain ⟨v, O, hv, hr, hw⟩ := h
  obtain ⟨v', O', hv', hr', hw'⟩ := h'
  have : v = v' := hv.rbE_inj hv' (hr.trans hr'.symm)
  subst this
  exact W_fo_det v hv hw hw'

/-- The output of the eraser satisfies the condition of the guarded simulation. -/
theorem eraseEntry_wfixOut {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {lps : List Name}
    {e : Expr} {t : Metalean.Expr ζ lps.length 0} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧ WfixOut lenv tb := by
  obtain ⟨st, tb, hp, her, hok⟩ :=
    EraseProof.LB5.erasePure_stateOK henv hwf hview hpre he hty hfrag (eraseEntry_pure hfrag hrun)
  exact ⟨st.gdecls, tb, hp, ⟨G0.Erases.wfix0 her, EraseProof.LB5.lenvWfix0_of_stateOK hok⟩⟩

/-- **The Lean front composed with pass B, first-order values.** Under the hypotheses of
`erase_correct_firstorder` and the success of `passB` on the emitted program `(lenv, tb)`, the λpure program evaluates, with enough fuel `n`, to the λpure
representation `w` of the structural erasure of the Lean value `v`. -/
theorem lean_pure_correct_fo {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {lps : List Name}
    {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {p : Program} {inl : List Kername}
    {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hp : p = .untyped lenv (some tb)) (hout : passBOut lenv tb = .ok out) :
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      FOPure lenv (foErase (evalEnvOf view cfg P) v []) w := by
  obtain ⟨lenv1, tb1, hp1, hlb⟩ :=
    erase_correct_firstorder henv hwf hview hpre he hty hfrag hrun hev hfo
  obtain ⟨lenv2, tb2, hp2, hc, hcl, hin⟩ :=
    eraseEntry_inputCheck henv hwf hview hpre he hty hfrag hrun
  obtain ⟨lenv3, tb3, hp3, hwo⟩ := eraseEntry_wfixOut henv hwf hview hpre he hty hfrag hrun
  rw [hp] at hp1 hp2 hp3
  cases hp1
  cases hp2
  cases hp3
  obtain ⟨vb, hd, hfv, hrb⟩ := lbeval_to_evalEnv_foErase hlb hc hcl hwo
  obtain ⟨n, w, hrunB, hW⟩ := passB_correct3 hd hout hin
  exact ⟨n, w, hrunB, vb, originOf out, hfv, hrb, hW⟩

end LcnfProof.PassB5
