import EraseProof.Machine.SimKernelOpApp
import EraseProof.Machine.CasesNat
import EraseProof.Machine.Cases
import EraseProof.Machine.SimMACases
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp

/-!
# First cases of the simulation over `SrcEvalMA`

`SubjRedMA` is subject reduction for `SrcEvalMA` (it holds by `subjRedMA_of`). By it an erasable
term evaluates to an erasable value (`ErasableS.evalMA`), so an erasure to `□` is simulated by `□`
(`simM_boxA`). The other theorems are the cases of the rules `kernelConst`, `natZero`, `natSucc` and
`mdata` (`simM_kernelConstA`, `simM_natZeroA`, `simM_natSuccA`, `simM_mdataA`). The cases `lit`,
`atom` and `constAtom` (`simM_lit`, `simM_atom`, `simM_constAtom`) need no evaluation premise.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)
open EraseProof.SrcDefeq

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- An erasable term that evaluates to `v` is simulated by `□`, which is an erasure of `v`. -/
theorem simM_boxA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) (hb : ErasableS E B lps .nil List.nil e) :
    ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv .box vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x := by
  have hv := ErasableS.evalMA sr hev hb
  refine ⟨.box, .box hv, .atom rfl, ?_⟩
  intro x hx
  subst hx
  exact absurd hv (H.natNE _ (.lit x))

/-- **A constant of the kernel table** (`SrcEvalMA.kernelConst`): it erases to `□` or to the λ□
constant (`ErasesMR.plain_inv`), an axiom of `lenv` that the realizer implements with a positive
arity, a value (`LBEvalS.axConst`). -/
theorem simM_kernelConstA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {c : Name}
    {us : List Level} {op : NatOp} (hk : kernelOp? c = some op) :
    SimM E B lps σ lenv (.const c us) (.const c us) := by
  intro t tb _ _ her hdeps
  rcases ErasesMR.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hb⟩ | ⟨f, a, f', a', he', -⟩ | ⟨us', -, rfl⟩
  · exact simM_boxA H sr (.kernelConst hk) hb
  · cases he'
  · refine ⟨_, her, ?_, fun x hx => by cases hx⟩
    have hax := deps_table_ax H hk hdeps
    obtain ⟨hm, hn⟩ := kernelOp?_spec hk
    have hR := rNatS_kernelOp op hm
    rw [hn] at hR
    refine .axConst hax hR ?_
    rcases kernelOps_ar op hm with h | h <;> omega

/-- **`Nat.zero`** (`SrcEvalMA.natZero`): it erases to `0` (`ErasesMR.natZero`) or to `□`; as a
constructor of `Nat` (`NatDecl`) it has no other rule. -/
theorem simM_natZeroA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {us : List Level} :
    SimM E B lps σ lenv (.const ``Nat.zero us) (.lit (.natVal 0)) := by
  intro t tb _ _ her _
  obtain ⟨⟨cv, hcv, -, hind, hp, hf⟩, -⟩ := H.natDecl
  have hsp : specialArity σ ``Nat.zero = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hcv]
  have hfn : (Lean.Expr.const ``Nat.zero us).getAppFn = .const ``Nat.zero us := rfl
  generalize hx : Lean.Expr.const ``Nat.zero us = x at her
  cases her with
  | box hb => subst hx; exact simM_boxA H sr .natZero hb
  | natZero => exact ⟨enc 0, .litVal, evalS_lit_small (by decide), fun _ h => by cases h; rfl⟩
  | const _ har => cases hx; rw [hsp] at har; cases har
  | fixVar _ _ hF => rw [findFix_nil] at hF; cases hF
  | constFix hci hdef => cases hx; rw [hcv] at hci; cases hci; cases hdef
  | ctor hc hne =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hc; cases hc; exact absurd hind hne
  | eta heta =>
    obtain rfl := mkAppN_head hx.symm hfn
    have has := mkAppN_args hx.symm
    simp only [spineArgs] at has
    subst has
    unfold EvalEnv.etaSpine? at heta
    rw [hcv, hsp] at heta
    simp at heta
    exact absurd heta.1 (by omega)
  | cases hco | casesReduced hco | casesNat hco =>
    obtain rfl := mkAppN_head hx.symm hfn
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hcv] at hd; cases hd
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hq; cases hq
  | bvar | fvar | lam | letE | app | proj | mdata | litSmall | litBig | litVal | natSucc => cases hx

/-- **`Nat.succ` on a literal** (`SrcEvalMA.natSucc`): it erases to `Nat.add a 1`
(`ErasesMR.natSucc`) or to `□`; the argument's translation is typed (from the typing of the
constructor spine), the induction hypothesis gives `enc k`, and the realised `Nat.add` gives
`enc (k + 1)`. -/
theorem simM_natSuccA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {us : List Level} {a : Lean.Expr} {k : Nat}
    (hev : SrcEvalMA σ (SrcConv E B lps) a (.lit (.natVal k)))
    (iha : SimM E B lps σ lenv a (.lit (.natVal k))) :
    SimM E B lps σ lenv (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1))) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  obtain ⟨-, ⟨cv, hcv, -, hind, hp, hf⟩⟩ := H.natDecl
  have hsp : specialArity σ ``Nat.succ = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hcv]
  have hfn : (Lean.Expr.app (.const ``Nat.succ us) a).getAppFn = .const ``Nat.succ us := rfl
  generalize hx : Lean.Expr.app (.const ``Nat.succ us) a = x at her
  cases her with
  | box hb => subst hx; exact simM_boxA H sr (.natSucc hev) hb
  | natSucc ha' =>
    cases hx
    obtain ⟨ι, η, s, k', o, hB, -, -, -, hmo, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hcv)
    have he' : TrM E B lps .nil List.nil (mkAppN (.const ``Nat.succ us) ([a] : List Lean.Expr).toArray) t :=
      he
    obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl he'
    have htyped := SrcDefeq.satTr_ctor_typed hmo hsat ht
    obtain ⟨a₀, hbs⟩ : ∃ a₀, bs' = [a₀] := by
      match bs', hlb with
      | [a₀], _ => exact ⟨a₀, rfl⟩
    subst hbs
    obtain ⟨A, hA⟩ := htyped a₀ (List.mem_singleton_self _)
    cases hdeps with
    | app hd1 _ =>
    cases hd1 with
    | app _ hda =>
    obtain ⟨va, -, heva, hnuma⟩ := iha (hargs 0 a a₀ rfl rfl) ⟨A, hA⟩ ha' hda
    rw [hnuma k rfl] at heva
    have h2 := evalS_kernelOp2 kernelOp_add rfl H.add heva
      (evalS_lit_small (k := 1) (by decide))
    rw [natOp_add_toLB] at h2
    exact ⟨enc (k + 1), .litVal, h2, fun _ h => by cases h; rfl⟩
  | app hns =>
    cases hx
    exact absurd ⟨``Nat.succ, us, rfl, .inl ⟨cv, hcv⟩⟩ hns
  | ctor hc hne =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hc; cases hc; exact absurd hind hne
  | eta heta =>
    obtain rfl := mkAppN_head hx.symm hfn
    have has := mkAppN_args hx.symm
    simp only [spineArgs] at has
    subst has
    unfold EvalEnv.etaSpine? at heta
    rw [hcv, hsp] at heta
    simp at heta
    exact absurd heta.1 (by omega)
  | cases hco | casesReduced hco | casesNat hco =>
    obtain rfl := mkAppN_head hx.symm hfn
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hcv] at hd; cases hd
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hq; cases hq
  | bvar | fvar | lam | letE | const | fixVar | constFix | proj | mdata | litSmall | litBig | litVal
    | natZero => cases hx

/-- **Metadata** (`SrcEvalMA.mdata`): transparent in the translation, the relation and the
semantics. -/
theorem simM_mdataA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {d : MData}
    {e v : Lean.Expr} (hev : SrcEvalMA σ (SrcConv E B lps) e v) (ih : SimM E B lps σ lenv e v) :
    SimM E B lps σ lenv (.mdata d e) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have he' : TrM E B lps .nil List.nil e t := by
    generalize hx : Lean.Expr.mdata d e = x at he
    cases he with
    | mdata h => cases hx; exact h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  generalize hx : Lean.Expr.mdata d e = x at her
  cases her with
  | mdata h => cases hx; exact ih he' ⟨T, ht⟩ h hdeps
  | box hb => subst hx; exact simM_boxA H sr (.mdata hev) hb
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc => cases hx

end EraseProof.MachineMR
