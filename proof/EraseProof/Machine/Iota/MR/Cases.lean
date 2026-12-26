import EraseProof.Machine.IsNum
import EraseProof.Machine.Cases
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp

/-!
# The simulation at literals and atoms

The motive `SimM E B lps σ lenv e v` says that every erasure of `e` evaluates in λ□ to an erasure
of the source value `v` (`Hyp.lean`). Two cases need no evaluation premise:

* `simM_lit`: a literal, under `MachineEnv` (`erasesM_case_lit`);
* `simM_atom`: a λ, a sort or a Π, which are their own values.

`deps_table_ax`: a constant of the kernel table on which an erased term depends is an axiom of the
λ□ environment.

Counterpart: cases of MetaRocq's `erases_correct` (`erasure/theories/ErasureCorrectness.v:51`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {lenv : GlobalDeclarations}



/-- **The literal case** (`SrcEvalM.lit`): the value's erasure is the encoding (`litVal`), which
every erasure of the literal evaluates to (`erasesM_case_lit`). -/
theorem simM_lit (H : MachineEnv E B lps σ lenv) (k : Nat) :
    SimM E B lps σ lenv (.lit (.natVal k)) (.lit (.natVal k)) := by
  intro t tb _ _ her _
  refine ⟨enc k, .litVal, erasesM_case_lit H.table H.natNE H.add H.shl k tb her, ?_⟩
  intro x hx
  cases hx
  rfl

/-- The λ□ environment holds the erasure of a table constant that the erased term mentions as an
axiom: the source constant is axiomatized (`TablePlain`), so `ErasesDepsMR.const` gives an empty body;
`ErasesDepsMR.natRec` does not apply (`Nat.rec` is no table constant, and `toKername` agrees on
the two only if the λ□ declaration is the axiom). -/
theorem deps_table_ax (H : MachineEnv E B lps σ lenv) {c : Name} {op : NatOp}
    (hk : kernelOp? c = some op) (hd : ErasesDepsMR E B σ lenv (.const (toKername c))) :
    lookupConst lenv (toKername c) = some ⟨none⟩ := by
  generalize hx : LBTerm.const (toKername c) = x at hd
  cases hd with
  | @const c' ci cb hci hlk hdecl _ =>
    have hc' : c' = c := H.tableKn c op c' hk (LBTerm.const.inj hx).symm
    subst hc'
    rw [hlk]
    have hax := (H.table _ _ hk).ax ci hci
    unfold ErasesDeclMR at hdecl
    cases cb with
    | mk b =>
      split at hdecl
      · simp_all
      · rcases hdecl with ⟨-, hb⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
        · simp_all
        · rw [hax] at hf; cases hf
        · rw [hax] at hf; cases hf
  | natRec =>
    have hc' := H.tableKn c op _ hk (LBTerm.const.inj hx).symm
    subst hc'
    cases hk
  | _ => cases hx

/-- **λ, sort, Π** (`SrcEvalM.atom`): they erase to a λ□ λ or to `□`, both values. -/
theorem simM_atom {e : Lean.Expr} (ha : SrcAtom e) : SimM E B lps σ lenv e e := by
  intro t tb _ _ her _
  have hnl : ∀ x, e ≠ .lit (.natVal x) := by
    intro x h; subst h; simp [SrcAtom] at ha
  refine ⟨tb, her, .atom ?_, fun x hx => absurd hx (hnl x)⟩
  have hns : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
      e ≠ mkAppN (.const c us) as.toArray := by
    intro c us as h
    have := congrArg Lean.Expr.getAppFn h
    rw [SrcDefeq.getAppFn_mkAppN_const] at this
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha this
  generalize hx : e = x at her
  cases her with
  | lam | box => rfl
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx hns
  | natSucc => subst hx; simp [SrcAtom] at ha
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | mdata | natZero => subst hx; simp [SrcAtom] at ha

end EraseProof.MachineMR
