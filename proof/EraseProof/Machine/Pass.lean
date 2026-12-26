import EraseProof.Machine.Main

/-!
# The environment hypotheses, split into a source part and a λ□ part

* `MachineSrc`: the part of `MachineEnv` that concerns the source program (the table plain and
  axiomatized, not erasable, translated to Metalean constants, kernames injective; `Nat`, `Bool`
  and `Nat.casesOn` as in Lean; the per-operation lemma).
* `MachineLenv`: the part that concerns the λ□ environment.
* `MachineEnv.of`: the two parts together give `MachineEnv`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- **The source part of the environment hypotheses of K1** (`MachineEnv` without the fields on
the λ□ environment), with `Bool` declared as in Lean. -/
structure MachineSrc {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : Prop where
  table : TablePlain σ
  natNE : NatNotErasable E B lps
  spineNE : ∀ (c : Name) (us : List Level) (as : List Lean.Expr) (op : NatOp),
    kernelOp? c = some op → as.length < op.ar →
    ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray)
  tableNS : ∀ c op (bb : MBinding ζ), kernelOp? c = some op → B c = some bb → bb.isSpecial = false
  natDecl : NatDecl σ
  tableKn : ∀ c op c', kernelOp? c = some op → toKername c' = toKername c → c' = c
  tableLvl : ∀ c op ci, kernelOp? c = some op → findDecl σ.decls c = some ci → ci.levelParams = []
  natRecKn : ∀ c ci, findDecl σ.decls c = some ci → toKername c = toKername ``Nat.rec →
    ∃ rv, ci = .recInfo rv
  natCases : ∀ c iv, σ.casesOn? c = some iv → iv.name = ``Nat → NatCasesIV iv
  boolNP : ¬ PropInductive E B ``Bool
  defeq : KernelOpsDefeq E B lps
  dec : DecOpsOK E B lps σ
  boolDecl : BoolDecl σ
  natBinds : NatBinds B

/-- **The λ□ part of the environment hypotheses of K1**: the axioms of the limb split and of the
`Nat.casesOn` erasure, the dependencies of the realizer's results and of `Nat.rec`, the
realizer's results values (`RGoodS`). -/
structure MachineLenv {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) : Prop where
  add : lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩
  shl : lookupConst lenv (toKername ``Nat.shiftLeft) = some ⟨none⟩
  cases : CasesEnvS defaultFlags lenv
  resDeps : ResDeps E B σ lenv
  rgood : Middle.LBoxNat.RGoodS lenv

/-- The two parts give `MachineEnv`. -/
theorem MachineEnv.of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} {lenv : GlobalDeclarations} (S : MachineSrc E B lps σ)
    (L : MachineLenv E B σ lenv) : MachineEnv E B lps σ lenv :=
  ⟨S.table, S.natNE, S.spineNE, S.tableNS, S.natDecl, S.tableKn, S.tableLvl, S.natRecKn, L.add, L.shl, L.cases,
    S.natCases, S.boolNP, S.defeq, S.dec, L.resDeps, L.rgood, S.natBinds⟩

/-- **K1, the erasure, corrected**: the pinned `erasePure_erasesM_statement` with the λ□
part of the environment hypotheses (`MachineLenv`) added to the conclusion. Reference:
`erase_correct`, its erasure part (`MR E/ErasureFunctionProperties.v:172`). -/
def erasePure_erasesM_statement' : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOK E B view cfg P →
    cfg.nat = .machine →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls → erasePure view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧ WfLB (lenv, tb) ∧
        MachineLenv E B (evalEnvOf view cfg decls) lenv

/-- **K1, the front form, corrected**: the last conjunct of the pinned `K1_statement` with
`MachineSrc` added to the precondition, over the compiler `frontMP` (`erasePure`, the pinned
`frontM` before the first form). It is false at `Nat.ble 1 2`, where `frontMP`'s output
declares the axiom `Nat.ble` without `Bool` (`NV.k1nv_ble_cex`). -/
def K1_front_statement' : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    MachineSrc p.E p.B p.lps p.σ → frontMP p = .ok q →
      WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-- **K1, corrected**: the corrected forms of the four conjuncts of `K1_statement`. -/
def K1_statement' : Prop :=
  erases_correct_M_statement' ∧ erasePure_erasesM_statement' ∧ isNum_erasesM_statement' ∧
    K1_front_statement'

/-- **K1 as a pass** with `pre := FrontHyp ∧ nat = .machine ∧ MachineSrc`, `post := WfLB`, no
Boolean check, the value relation the identity on numbers. -/
def k1PassM (H : K1_front_statement') : PassI LeanMNP LBoxN where
  Err := EraseError
  compile := frontMP
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => (H _ _ hp.1 hp.2.1 hp.2.2 hq).1
  correct := fun {p q n} hp hq hv => ⟨n, (H p q hp.1 hp.2.1 hp.2.2 hq).2 n hv, rfl⟩

/-- The pass of the corrected `K1_statement'`. -/
def k1PassM' (H : K1_statement') : PassI LeanMNP LBoxN := k1PassM H.2.2.2

end EraseProof.Machine
