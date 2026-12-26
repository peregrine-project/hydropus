import Middle.SatLBInst.EtaSim
import Middle.Feat.Builtin.Table
import Middle.Feat.Clo.Pap

/-!
# η-expansion of the realised axioms before pass B: definitions

Pass B's condition `satT` rejects a realised axiom (an axiom of the environment with
`natOpOf c ≠ none`) that is not applied to its full arity. `etaAx lenv t` replaces every such
occurrence of `c` in `t` by `λ x₁ … x_ar. c x₁ … x_ar`, and `etaAxEnv lenv` does the same in
every stored body. `etaOK lenv t` is the decidable condition under which the result is accepted:
`limbsOK` at every λ of `t`, and every realised constant of `t` is an axiom of `lenv`. The
proposition `satLB_etaAxEnv_Stmt` says this for environments; it is proved in `EtaAx.lean`.

Counterpart: MetaRocq's η-expansion pass (MetaRocq's `EEtaExpanded.v`, MetaRocq's `eta_expand`),
with MetaRocq's `isEtaExp` as the syntactic invariant that the later passes assume.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace Middle.Feat.Clo

/-! ## η-expansion of the realised axioms -/

section Eta

open LcnfProof.PassB LcnfProof.PassB.N LcnfProof.Impure Middle.SatLBInst
open LcnfProof.LBEnv.G0 (ReprG)

/-- **The η-expansion of the realised axioms** (MetaRocq's `eta_expand`). -/
def etaAx (lenv : GlobalDeclarations) (t : LBTerm) : LBTerm := etaA lenv 0 t

/-- Every stored body of `lenv` η-expanded. -/
def etaAxEnv (lenv : GlobalDeclarations) : GlobalDeclarations := mapBodiesE (etaAx lenv) lenv

/-- The arity of a realised axiom from the builtin table (`0` for a constant without entry). -/
def tblAr (c : Kername) : Nat :=
  ((Middle.Feat.Builtin.builtinTbl.find? fun op => op.src.any fun o => toKername o.name == c).map
    (·.ar)).getD 0

mutual
/-- `limbsOK` at every λ, and every realised constant an axiom of `lenv`. -/
def etaOK (lenv : GlobalDeclarations) : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => true
  | .const c => (natOpOf c).isNone || (lookupConst lenv c).any (·.cst_body.isNone)
  | .lambda na b => limbsOK na b && etaOK lenv b
  | .letIn _ b b' => etaOK lenv b && etaOK lenv b'
  | .app f a => etaOK lenv f && etaOK lenv a
  | .construct _ _ args => etaOKL lenv args
  | .case _ d brs => etaOK lenv d && etaOKB lenv brs
  | .proj _ d => etaOK lenv d
  | .fix defs _ => etaOKD lenv defs
/-- `etaOK` on argument lists. -/
def etaOKL (lenv : GlobalDeclarations) : List LBTerm → Bool
  | [] => true
  | t :: ts => etaOK lenv t && etaOKL lenv ts
/-- `etaOK` on case branches. -/
def etaOKB (lenv : GlobalDeclarations) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => etaOK lenv b && etaOKB lenv bs
/-- `etaOK` on fixpoint bodies. -/
def etaOKD (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → Bool
  | [] => true
  | d :: ds => etaOK lenv d.body && etaOKD lenv ds
end

/-- `etaOK` of every stored body. -/
def etaOKEnv (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => etaOK lenv b
      | none => true
    | .inductiveDecl _ => true

/-- **The value relation of the route with `etaAx`**: pass B's `ReprG` up to η of realised
axioms. -/
def ReprEta (lenv lenv' : GlobalDeclarations) (rv : LcnfProof.LBEnv.EVal) (v : LBTerm) : Prop :=
  ∃ v', ReprG rv v' ∧ ER lenv lenv' v v'

/-- The arity of η-expansion is the table's. -/
def etaAr_tbl_Stmt : Prop :=
  ∀ (lenv : GlobalDeclarations) (c : Kername), etaAr lenv c ≠ 0 → etaAr lenv c = tblAr c

/-- **`satT_etaAx`**: pass B's saturation check holds after η-expansion (`MetaRocq:
isEtaExp (eta_expand t)`). -/
def satT_etaAx_Stmt : Prop :=
  ∀ (lenv : GlobalDeclarations) (t : LBTerm), etaOK lenv t = true → satT (etaAx lenv t) = true

/-- `satLB` of the η-expanded environment. -/
def satLB_etaAxEnv_Stmt : Prop :=
  ∀ lenv : GlobalDeclarations, etaOKEnv lenv = true → satLB (etaAxEnv lenv) = true

/-- **`etaAx_correct`**: the η-expanded program evaluates to a value related to the source value
by `ER` (`MetaRocq: eta_expand` preserves evaluation, `EEtaExpandedFix.v`). -/
def etaAx_correct_Stmt : Prop :=
  ∀ (lenv : GlobalDeclarations) (t v : LBTerm), Middle.BodiesClosed lenv →
    Middle.LBoxNat.RGoodS lenv → Middle.LBoxNat.RGoodS (etaAxEnv lenv) → closedn 0 t = true →
    LBEvalS RNatS defaultFlags lenv t v →
    ∃ v', LBEvalS RNatS defaultFlags (etaAxEnv lenv) (etaAx lenv t) v' ∧
      ER lenv (etaAxEnv lenv) v v'

/-- **`passB_value_eta`**: pass B's value relation accepts η-expanded realised axioms: a λ□env
value related by `ReprG` to the target value is related by `ReprEta` to the source value, and at
a number `ReprEta` is `ReprG`. -/
def passB_value_eta_Stmt : Prop :=
  (∀ (lenv lenv' : GlobalDeclarations) (rv : LcnfProof.LBEnv.EVal) (v v' : LBTerm),
    ER lenv lenv' v v' → ReprG rv v' → ReprEta lenv lenv' rv v) ∧
  (∀ (lenv lenv' : GlobalDeclarations) (rv : LcnfProof.LBEnv.EVal) (n : Nat),
    ReprEta lenv lenv' rv (AsmNat.enc n) ↔ ReprG rv (AsmNat.enc n))

/-- **The route λ□ → λpure with `etaAx` before pass B**: `lbox_to_pure_nat` on the η-expanded
program, with the source value related by `ReprEta`. -/
def lbox_to_pure_nat_eta_Stmt : Prop :=
  ∀ (lenv : GlobalDeclarations) (t v : LBTerm) (out : PassBOut),
    LBEvalS RNatS defaultFlags lenv t v → natChecks (etaAxEnv lenv) (etaAx lenv t) = true →
    N.passBOut (etaAxEnv lenv) (etaAx lenv t) = .ok out →
    ∃ v', AsmNat.LBEvalD AsmNat.RNat defaultFlags (etaAxEnv lenv) (etaAx lenv t) v' ∧
      ER lenv (etaAxEnv lenv) v v' ∧
      ∃ n w rv, LcnfProof.Impure.evalDecl (N.progOfDecls out.decls) n mainName = .ok w ∧
        ReprEta lenv (etaAxEnv lenv) rv v ∧ N.W (etaAxEnv lenv) (N.originOf out) rv w

end Eta

/-! ## A4: the arity of a function-typed variable's kernel λ -/

section Arity

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunAppN LcnfProof.Init.CloData

-- The number of leading arrows of a run-time type: `LcnfProof.Init.CloRel.arrArity`.
export LcnfProof.Init.CloRel (arrArity)

/-- **`KVal` with arity**: the kernel term of a function-typed variable has at least as many
leading λs as its run-time type has arrows. `KVal` itself records the arity, so
`KValA` is `KVal` (`kValA_iff`). -/
abbrev KValA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (t : FTy) (e : Lean.Expr) : Prop :=
  KVal σ C t e

/-- `FRel` with `KValA`: `FRel`. -/
abbrev FRelA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (P : Prog)
    (Φ : List (FVarId × FTy × Lean.Expr)) (ρ : Env) : Prop :=
  FRel σ C P Φ ρ

/-- `FSem` with `FRelA`: `FSem`. -/
abbrev FSemA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Lean.Expr)) (N : List FVarId) (R : RCtx) (e : Lean.Expr)
    (c : Code .pure) : Prop :=
  FSem σ C P H Φ N R e c

/-- `VSemF` with `FRelA` and `KValA`: `VSemF`. -/
abbrev VSemFA (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Lean.Expr)) (N : List FVarId) (R : RCtx) (t : FTy)
    (val : LetValue .pure) (a : Lean.Expr) : Prop :=
  VSemF σ C P H Φ N R t val a

/-- `FSem` gives `FSemA` (`FRelA` is the stronger premise); at the root (`Φ = []`) they agree. -/
def fsemA_iff_Stmt : Prop :=
  ∀ (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (P : Prog) (H : Nat → Prop)
    (N : List FVarId) (R : RCtx) (e : Lean.Expr) (c : Code .pure),
    FSemA σ C P H List.nil N R e c ↔ FSem σ C P H List.nil N R e c

/-- **`hk_of_arity`**: the premise `hk` of `vsemF_pap`, by β on a λ of sufficient arity: the
partial application of a variable of `Φ` at `arrs (data…) (arrs rest data)` with `rest ≠ []`
evaluates to a λ with at least `rest.length` leading binders. -/
def hk_of_arity_Stmt : Prop :=
  ∀ (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (lam : Lean.Expr) (xs : List Lean.Expr)
    (rest : List FTy) (va : Lean.Expr), rest ≠ [] →
    xs.length + rest.length ≤ lamArity lam → IsLam lam →
    SrcEval σ C (mkAppN lam xs.toArray) va →
    KValA σ C (FTy.arrs rest (.data none)) va

end Arity

end Middle.Feat.Clo
