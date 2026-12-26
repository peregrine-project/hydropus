import EraseProof.Machine.Pass
import EraseProof.Machine.DepClosedA

/-!
# The correctness of the front of the compiler for machine naturals, from the statements

`K1_front_of`: the statement for the front from the simulation statement for `ErasesM`, the
erasure statement for `erasePure` at `.machine`, and `CollectMSpec`, the facts about the closure that the `.machine` fragment test computes
(`collectDepsMachine`), together with the environment hypotheses `MachineSrc` at the closure. The
closure is dependency-closed up to the values of axiomatized definitions (`DepClosedA`; an
`@[extern]` operation is a leaf of `closureM`). The steps are those of `erase_correct_of_pure`
(`EraseProof/Final.lean`): the source run restricts to the closure (`SrcEvalM.restrictA`),
the simulation runs there, and the λ□ value of a literal is its encoding (`erasesM_case_lit` and the determinism of `LBEvalS`). No move back to the program
(`ErasesM.extend`) is needed: the observation is a number.

Counterpart: `erase_correct` (`MR E/ErasureFunctionProperties.v:657`), which composes the
erasure's correctness with `erases_correct` (`MR E/ErasureCorrectness.v:51`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline Pipeline.Spec
open EraseProof.Restrict EraseProof.Extend
open Metalean (Defeq EnvWF)

namespace EraseProof.Machine

/-- **The closure of the `.machine` fragment test** (`collectDepsMachine`): it is a sub-environment
of the program, dependency-closed up to the values of axiomatized definitions (`DepClosedA`), with
injective kernames and block names and arities as inductive types; it contains the results of the
kernel table (literals and `Bool` constructors), and `MachineSrc` holds at its evaluation
environment. -/
def CollectMSpec : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig}
    {t : Metalean.Expr ζ lps.length 0},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOK E B view cfg P →
    TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) → cfg.nat = .machine →
    MachineSrc E B lps (evalEnvOf view cfg P) → collectDepsMachine view cfg e = .ok decls →
    SubEnv decls P ∧ DepClosedA decls (axiomatized view cfg) ∧
    (∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      axiomatized view cfg ci = false → ConstsIn (SibIn decls) pre) ∧
    (∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → (axiomatized view cfg ci = false ∨ x = ci.type) →
      ConstsIn (SibIn decls) x) ∧
    ConstsIn (SibIn decls) e ∧ KernameInj decls ∧ BlockNamesInj decls ∧ ArityTypes decls ∧
    (∀ (r : AsmNat.NatRes) (w : Lean.Expr), resExpr r = some w → ConstsIn (SibIn decls) w) ∧
    MachineSrc E B lps (evalEnvOf view cfg decls)

/-- **K1, the front form, from the corrected statements** and the closure facts `CollectMSpec`. -/
theorem K1_front_of (h1 : erases_correct_M_statement') (h2 : erasePure_erasesM_statement')
    (hC : CollectMSpec) : K1_front_statement' := by
  intro p q hp hnat hS hq
  unfold frontMP at hq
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
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hres, hS'⟩ :=
      hC hp.henv hp.hwf hp.hview hp.hpre hp.he hp.hty hnat hS hcd
    refine ⟨hwf, fun n ⟨v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalM.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hp.henv h) hres hc hev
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

/-- **The front statement from the open cases**: `K1_front_of` with the simulation from the open
cases of the induction (`erases_correct_M_of`). -/
theorem K1_front_of_open
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM E B lps σ lenv)
    (h2 : erasePure_erasesM_statement') (hC : CollectMSpec) : K1_front_statement' :=
  K1_front_of (erases_correct_M_of hO) h2 hC

/-- **K1 as a pass**, from the open cases, the erasure statement and the closure facts. -/
def k1PassM_of
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM E B lps σ lenv)
    (h2 : erasePure_erasesM_statement') (hC : CollectMSpec) : PassI LeanMNP LBoxN :=
  k1PassM (K1_front_of_open hO h2 hC)

end EraseProof.Machine
