import EraseProof.Machine.Iota.EtaNatRec

/-!
# K1's simulation without `etaNatRec`

`erases_correct_MA_statementN`: the statement `erases_correct_MA_statementE` with the premises
`NoSNREnv σ` and `NoSNR σ e` (no short spine of the recursor of `Nat` in an evaluated position of
the program or of a body the evaluation unfolds). It follows from the open cases `OpenCasesMA7`
(`recIota`, `recIotaMut`; `erases_correct_MA_of_M7`). Both premises are
decided per program (`noSNRB`, `noSNREnvB`, with the soundness lemmas `noSNR_of_B`,
`noSNREnv_of_B`).

Counterpart: MetaRocq `erases_correct` (`ErasureCorrectness.v`); the premise plays the role of
MetaRocq's η-expansion invariant on fixpoints and constructors (`EEtaExpanded.v`, `isEtaExp`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-! ## The check -/

/-- The check of `ShortNRk`. -/
def shortNRkB (σ : EvalEnv) (k : Nat) (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => match findDecl σ.decls c with
    | some (.recInfo rv) => rv.all == [``Nat] &&
        decide (e.getAppNumArgs + k < rv.numParams + rv.numMotives + rv.numMinors +
          rv.numIndices + 1)
    | _ => false
  | _ => false

theorem not_shortNRk_of_B {k : Nat} {e : Lean.Expr} (h : shortNRkB σ k e = false) :
    ¬ ShortNRk σ k e := by
  rintro ⟨c, us, rv, h1, h2, h3, h4⟩
  unfold shortNRkB at h
  rw [h1] at h
  simp only [h2, h3] at h
  simp [h4] at h

/-- The check of `NoSNRH`. -/
def noSNRHB (σ : EvalEnv) : Lean.Expr → Bool
  | .app f a => noSNRHB σ f && noSNRHB σ a && !shortNRkB σ 0 a
  | .lam _ _ b _ => noSNRHB σ b && !shortNRkB σ 0 b
  | .letE _ _ v b _ => noSNRHB σ v && !shortNRkB σ 0 v && noSNRHB σ b && !shortNRkB σ 0 b
  | .proj _ _ e => noSNRHB σ e && !shortNRkB σ 0 e
  | .mdata _ e => noSNRHB σ e && !shortNRkB σ 0 e
  | _ => true

theorem noSNRH_of_B : ∀ (e : Lean.Expr), noSNRHB σ e = true → NoSNRH σ e
  | .app f a, h => by
    simp only [noSNRHB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨noSNRH_of_B f h.1.1, noSNRH_of_B a h.1.2, not_shortNRk_of_B h.2⟩
  | .lam _ _ b _, h => by
    simp only [noSNRHB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨noSNRH_of_B b h.1, not_shortNRk_of_B h.2⟩
  | .letE _ _ v b _, h => by
    simp only [noSNRHB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨⟨noSNRH_of_B v h.1.1.1, not_shortNRk_of_B h.1.1.2⟩,
      ⟨noSNRH_of_B b h.1.2, not_shortNRk_of_B h.2⟩⟩
  | .proj _ _ e, h => by
    simp only [noSNRHB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨noSNRH_of_B e h.1, not_shortNRk_of_B h.2⟩
  | .mdata _ e, h => by
    simp only [noSNRHB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨noSNRH_of_B e h.1, not_shortNRk_of_B h.2⟩
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const .., _ => trivial
  | .forallE .., _ => trivial
  | .lit _, _ => trivial

/-- **The check of `NoSNR`.** -/
def noSNRB (σ : EvalEnv) (e : Lean.Expr) : Bool := noSNRHB σ e && !shortNRkB σ 0 e

theorem noSNR_of_B {e : Lean.Expr} (h : noSNRB σ e = true) : NoSNR σ e := by
  simp only [noSNRB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨noSNRH_of_B e h.1, not_shortNRk_of_B h.2⟩

/-- **The check of `NoSNREnv`**: every definition's body and every compiled pre-definition. -/
def noSNREnvB (σ : EvalEnv) : Bool :=
  σ.decls.all fun ci =>
    (match ci with
      | .defnInfo v => noSNRB σ v.value
      | _ => true) &&
    (match σ.recPre? ci with
      | some pre => noSNRB σ pre
      | none => true)

theorem noSNREnv_of_B (h : noSNREnvB σ = true) : NoSNREnv σ := by
  unfold noSNREnvB at h
  rw [List.all_eq_true] at h
  refine ⟨fun {v} hv => ?_, fun {ci pre} hci hpre => ?_⟩
  · have := h _ hv
    simp only [Bool.and_eq_true] at this
    exact noSNR_of_B this.1
  · have := h _ hci
    simp only [Bool.and_eq_true, hpre] at this
    exact noSNR_of_B this.2

/-! ## The simulation and the statement -/

/-- **The simulation over `SrcEvalMA` without `etaNatRec`**, at a term with `NoSNR`. -/
theorem simMA_ofE7 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (hEnv : NoSNREnv σ)
    (O : OpenCasesMA7 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr} (hn : NoSNR σ e)
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simM_of_simMH (simMH_nsr_gen H hT hEnv O henv hE hsub hB hinj hbinj harity hev hn).2

/-- `erases_correct_MA_statementE` at programs and environments without short recursor spines of
`Nat` (`NoSNR`, `NoSNREnv`). -/
def erases_correct_MA_statementN : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm}
    {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    MachineEnv E B lps σ lenv → EtaTotal σ → NoSNREnv σ → NoSNR σ e →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesM E B lps σ .nil List.nil e tb → ErasesDepsM E B σ lenv tb →
      SrcEvalMA σ (SrcConv E B lps) e v →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb

/-- **K1's simulation over the corrected rules without `etaNatRec`, from `OpenCasesMA7`.** -/
theorem erases_correct_MA_of_M7
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA7 E B lps σ lenv) :
    erases_correct_MA_statementN := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H hT hEnv hn t he ht her
    hdeps hev
  obtain ⟨vb, hvb, hevb, -⟩ :=
    simMA_ofE7 H hT hEnv (hO henv hE hsub hinj hbinj har hcl hB H) henv hE hsub hB hinj hbinj
      har hn hev he ht her hdeps
  exact ⟨vb, hvb, hevb⟩

/-- The statement without `etaNatRec` follows from the hypothesis of `erases_correct_MA_of_M6`
(`OpenCasesMA6` implies `OpenCasesMA7`). -/
theorem erases_correct_MA_N_of_M6
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA6 E B lps σ lenv) :
    erases_correct_MA_statementN :=
  erases_correct_MA_of_M7 fun henv hE hsub hinj hbinj har hcl hB H =>
    (hO henv hE hsub hinj hbinj har hcl hB H).to7

end EraseProof.Machine
