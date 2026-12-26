import EraseProof.Machine.CasesQuot
import EraseProof.Machine.CasesProj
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

/-!
# Inversion of the erasure of a projection

`ErasesMR.proj_inv`: an erasure of a projection is `□` or the λ□ projection of an erasure of the
projected term. `enc_of_value`: an erasure of a literal `x` that is a λ□ value is its encoding
`enc x`.

Counterpart: used as in the `eval_proj` case of MetaRocq's `erases_correct`
(`erasure/theories/ErasureCorrectness.v:489`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- An erasure of a projection is `□` or the λ□ projection of an erasure of the major
(`proj_inv`). -/
theorem _root_.EraseProof.Machine.ErasesMR.proj_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name} {i : Nat} {e : Lean.Expr} {tb : LBTerm}
    (h : ErasesMR E B lps σ Γ Δ (.proj S i e) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (.proj S i e)) ∨
    ∃ iid iv e', Subsingleton E B S ∧ IndIdOf σ S = some iid ∧
      findDecl σ.decls S = some (.inductInfo iv) ∧
      (PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true) ∧
      ErasesMR E B lps σ Γ Δ e e' ∧ tb = .proj ⟨iid, iv.numParams, i⟩ e' := by
  generalize hx : Lean.Expr.proj S i e = x at h
  cases h with
  | proj hss hid hfd hdisj he' => cases hx; exact .inr ⟨_, _, _, hss, hid, hfd, hdisj, he', rfl⟩
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hx


/-- An erasure of a literal that is a λ□ value is its encoding (`isNum_erasesM'`; `□` is
excluded since literals are not erasable). -/
theorem enc_of_value (H : MachineEnv E B lps σ lenv) {x : Nat} {vb : LBTerm}
    (h : ErasesMR E B lps σ .nil List.nil (.lit (.natVal x)) vb)
    (hv : LBEvalS RNatS defaultFlags lenv vb vb) : vb = enc x := by
  refine isNum_erasesM' H.table H.natNE H.add H.shl rfl h.toM hv ?_
  rintro rfl
  rcases ErasesMR.lit_inv h with ⟨-, hb⟩ | ⟨-, h1⟩ | ⟨-, h2⟩ | h3
  · exact H.natNE _ (.lit x) hb
  · cases h1
  · exact H.natNE _ (.lit x) (by
      rcases ErasesMR.plain_inv (H.table _ _ kernelOp_add) rfl (findFix_nil (ζ := ζ) (lps := lps)) h2
        with ⟨-, hb⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, -, h⟩
      · exact absurd hb (H.natNE _ (.app (.app (.const List.nil kernelOp_add)
          (.app (.app (.const List.nil kernelOp_shiftLeft) (.lit _)) (.lit _))) (.lit _)))
      · cases h
      · cases h)
  · unfold enc at h3; split at h3 <;> simp [primN, limbVal] at h3


end EraseProof.MachineMR
