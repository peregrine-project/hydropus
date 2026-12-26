import EraseProof.Machine.K1NoLimbs

/-!
# The erasure pass over the eraser with the `.machine` declarations

Under `nat := .machine` the eraser declares the axioms of `natMachineDeps` and the inductive `Bool`
whatever the term. `Erasure.erasePureD` (`LeanToLambdaBox/Erasure/Pure.lean`) is `erasePure` through
`Erasure.visitTop`, which runs `Erasure.declareNatMachineDeps` (`LeanToLambdaBox/Erasure.lean`)
before the traversal; it also registers `Decidable` when the declarations have it.

* `frontMD`: the front of the compiler with `erasePureD`; it equals `Pipeline.Spec.frontM`
  (`frontM_eq_frontMD`).
* `erasePureD_erasesM_statement'`: the erasure statement for `erasePureD`.
* `K1_front_ofD`, `k1PassMD`: the correctness of `frontMD`, also as a `PassI`, from the simulation
  statement and the erasure statement.
* `erasePureD_eq_of_not_machine`: outside `nat := .machine`, `erasePureD` is `erasePure`.

Counterpart: CertiRocq `correct_rel` (`LambdaANF/toplevel_theorems.v:884`) for the pass;
MetaRocq `erase_global_deps` (`MR E/ErasureFunction.v:1602`) declares what the term reaches only.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)
open Pipeline

namespace EraseProof.Machine

/-- **K1 over the eraser with the `.machine` declarations**: `frontM` with `erasePureD`. -/
def frontMD (p : FrontProg) : Except EraseError LProg :=
  match collectDepsMachine p.view p.cfg p.e with
  | .error err => .error err
  | .ok decls => match erasePureD p.view p.cfg decls p.e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- **The erasure statement for `erasePureD`** (the erasure statement of `erasePure`, with
`erasePureD` in its place). Reference: `erase_correct`, its erasure part (`MR E/ErasureFunctionProperties.v:172`). -/
def erasePureD_erasesM_statement' : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOK E B view cfg P →
    cfg.nat = .machine →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls → erasePureD view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧ WfLB (lenv, tb) ∧
        MachineLenv E B (evalEnvOf view cfg decls) lenv

/-- **K1, the front form, over `frontMD`**: under `FrontHyp`, `nat = .machine`, `MachineSrc` and
`CollectMHyp`, a successful `frontMD` gives a `WfLB` program that computes the numbers of the
source. -/
def K1_front_statementD : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    MachineSrc p.E p.B p.lps p.σ → CollectMHyp p.P p.view p.cfg → frontMD p = .ok q →
      WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-- **K1, the front form over `frontMD`, from the simulation and the erasure statements.** -/
theorem K1_front_ofD (h1 : erases_correct_M_statement') (h2 : erasePureD_erasesM_statement') :
    K1_front_statementD := by
  intro p q hp hnat hS hH hq
  unfold frontMD at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ :=
      h2 hp.henv hp.hwf hp.hview hp.hpre hnat hp.he hp.hty hcd hep
    cases hpq
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hS'⟩ :=
      collectMSpec'_of hp.henv hp.hview hp.hpre hp.he hH hS hcd
    refine ⟨hwf, fun n ⟨v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalM.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hp.henv h) (res_in hsub
        (collectDepsMachine_spec hp.henv hp.hview hp.hpre hp.he hH hS hcd).2.2.2.2.2.2.2.2
        hS.boolDecl) hc hev
    have H := MachineEnv.of hS' hL
    obtain ⟨vb, hvb, hevb⟩ :=
      h1 hp.henv hp.hwf hsub hinj hbinj harity hlc hS'.boolDecl H hp.he hp.hty her hdeps hev'
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    have hvv := Middle.LBoxNat.evalS_idem H.rgood hevb
    have henc := erasesM_case_lit H.table H.natNE H.add H.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

/-- **`frontM` is `frontMD`**, by definition. -/
theorem frontM_eq_frontMD (p : FrontProg) : frontM p = frontMD p := rfl

/-- **The front statement over `frontM` is `K1_front_statementD`.** -/
theorem K1_front_statement''_iff : K1_front_statement'' ↔ K1_front_statementD := Iff.rfl

/-- **The correctness of `frontM`, from the simulation and the erasure statement for
`erasePureD`** (`K1_front_ofD`). -/
theorem K1_front_of''D (h1 : erases_correct_M_statement') (h2 : erasePureD_erasesM_statement') :
    K1_front_statement'' :=
  K1_front_statement''_iff.mpr (K1_front_ofD h1 h2)

/-- **K1 as a pass over the eraser with the `.machine` declarations** (`compile := frontMD`,
precondition `FrontHyp ∧ nat = .machine ∧ MachineSrc ∧ CollectMHyp`, postcondition `WfLB`). -/
def k1PassMD (H : K1_front_statementD) : PassI LeanMNP LBoxN where
  Err := EraseError
  compile := frontMD
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
    CollectMHyp p.P p.view p.cfg
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => (H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq).1
  correct := fun {p q n} hp hq hv => ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq).2 n hv, rfl⟩

/-- **K1 over `frontMD` from the open cases of the simulation** and the erasure statement
for `erasePureD`. -/
def k1PassMD_open
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM2 E B lps σ lenv)
    (h2 : erasePureD_erasesM_statement') : PassI LeanMNP LBoxN :=
  k1PassMD (K1_front_ofD (erases_correct_M_of_M2 hO) h2)

/-! ## Outside `.machine` the two erasers agree -/

/-- Outside `nat := .machine`, `visitTop` runs as `visitExpr` (`declareNatMachineDeps` does
nothing). -/
theorem visitTop_runPure_of_not_machine {fuel : Nat} {e : Lean.Expr} {st : ErasureState}
    {tc : TravCtx} {pc : PureCtx} {ps : PureState} (h : tc.config.nat.isMachine = false) :
    (visitTop (m := PureM) fuel e).runPure st tc pc ps =
      (visitExpr (m := PureM) fuel e).runPure st tc pc ps := by
  unfold visitTop declareNatMachineDeps
  rw [TravFrame.runPure_bind, TravFrame.runPure_read_bind]
  simp only [h]
  rfl

/-- **Outside `nat := .machine`, `erasePureD` is `erasePure`**, so the theorems about
`erasePure` at `.peano` and `.peanoLit` hold for `erasePureD`. -/
theorem erasePureD_eq_of_not_machine {view : EnvView} {cfg : ErasureConfig}
    {decls : List ConstantInfo} {e : Lean.Expr} (h : cfg.nat.isMachine = false) :
    erasePureD view cfg decls e = erasePure view cfg decls e := by
  unfold erasePureD erasePure
  rw [visitTop_runPure_of_not_machine (tc := { «config» := cfg }) h]

end EraseProof.Machine
