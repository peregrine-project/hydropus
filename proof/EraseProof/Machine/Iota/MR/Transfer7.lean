import EraseProof.Machine.Iota.MR.Statement7

/-!
# `ErasesM` and `ErasesMR` agree without a recursor of `Nat`

In an environment that declares no recursor of the block `[Nat]` (`NoNatRec`), the rule
`ErasesM.natRec` never applies, so `ErasesM` and `ErasesMR` coincide (`ErasesM.toMR_nr`), and so
do `ErasesDeclM`/`ErasesDeclMR` and `ErasesDepsM`/`ErasesDepsMR`. Then the motive `SimM` over the
pinned relations and the motive `MachineMR.SimM` over the corrected ones are equivalent
(`simM_toMR`, `simM_ofMR`), and `OpenCasesMA7` implies `OpenCasesMR7` (`OpenCasesMA7.toMR7`).
Without `NoNatRec` no such implication holds: the fields' hypotheses are motives (contravariant),
and a hypothesis over `ErasesMR` gives none over `ErasesM`.

`openCasesMR7_of_noRec`: in an environment without recursors the fields of `OpenCasesMR7` are
vacuous (the satisfiability witness; `openCasesMR7_nil`).

Counterpart: none (MetaRocq has one erasure relation).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- No recursor of the block `[Nat]` is declared (decidable for a concrete closure). -/
def NoNatRec (σ : EvalEnv) : Prop :=
  ∀ c rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat]

/-- No declaration at the kername of `Nat.rec` (decidable for a concrete closure). Since the
decision 6 the rule `ErasesDepsMR.const` excludes that kername, which an `ErasesDepsM` derivation
does not give. -/
def NoNatRecKn (σ : EvalEnv) : Prop :=
  ∀ c ci, findDecl σ.decls c = some ci → toKername c ≠ toKername ``Nat.rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

theorem ErasesM.toMR_nr_and (hN : NoNatRec σ) :
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
      {t : LBTerm}, ErasesM E B lps σ Γ Δ e t → ErasesMR E B lps σ Γ Δ e t) ∧
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {k : Nat}
      {e : Lean.Expr} {r : List BinderName × LBTerm},
      ErasesAltM E B lps σ Γ Δ k e r → ErasesAltMR E B lps σ Γ Δ k e r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ErasesM.rec (motive_1 := fun Γ Δ e t _ => ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · apply ErasesMR.bvar
    · apply ErasesMR.fvar
    · apply ErasesMR.lam <;> assumption
    · apply ErasesMR.letE <;> assumption
    · apply ErasesMR.app <;> assumption
    · apply ErasesMR.const <;> assumption
    · apply ErasesMR.fixVar <;> assumption
    · apply ErasesMR.constFix <;> assumption
    · apply ErasesMR.ctor <;> assumption
    · apply ErasesMR.cases <;> assumption
    · apply ErasesMR.casesReduced <;> assumption
    · apply ErasesMR.eta <;> assumption
    · apply ErasesMR.proj <;> assumption
    · apply ErasesMR.litSmall; assumption
    · apply ErasesMR.litBig <;> assumption
    · apply ErasesMR.litVal
    · apply ErasesMR.natZero
    · apply ErasesMR.natSucc; assumption
    · apply ErasesMR.casesNat <;> assumption
    · exact absurd ‹_ = [``Nat]› (hN _ _ ‹findDecl σ.decls _ = some (.recInfo _)›)
    · apply ErasesMR.quotMk <;> assumption
    · apply ErasesMR.quotLift <;> assumption
    · apply ErasesMR.recLet <;> assumption
    · apply ErasesMR.recFix <;> assumption
    · apply ErasesMR.mdata; assumption
    · apply ErasesMR.box; assumption
    · apply ErasesAltMR.done; assumption
    · apply ErasesAltMR.lam <;> assumption
    · apply ErasesAltMR.intro <;> assumption
  · refine ErasesAltM.rec (motive_1 := fun Γ Δ e t _ => ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · apply ErasesMR.bvar
    · apply ErasesMR.fvar
    · apply ErasesMR.lam <;> assumption
    · apply ErasesMR.letE <;> assumption
    · apply ErasesMR.app <;> assumption
    · apply ErasesMR.const <;> assumption
    · apply ErasesMR.fixVar <;> assumption
    · apply ErasesMR.constFix <;> assumption
    · apply ErasesMR.ctor <;> assumption
    · apply ErasesMR.cases <;> assumption
    · apply ErasesMR.casesReduced <;> assumption
    · apply ErasesMR.eta <;> assumption
    · apply ErasesMR.proj <;> assumption
    · apply ErasesMR.litSmall; assumption
    · apply ErasesMR.litBig <;> assumption
    · apply ErasesMR.litVal
    · apply ErasesMR.natZero
    · apply ErasesMR.natSucc; assumption
    · apply ErasesMR.casesNat <;> assumption
    · exact absurd ‹_ = [``Nat]› (hN _ _ ‹findDecl σ.decls _ = some (.recInfo _)›)
    · apply ErasesMR.quotMk <;> assumption
    · apply ErasesMR.quotLift <;> assumption
    · apply ErasesMR.recLet <;> assumption
    · apply ErasesMR.recFix <;> assumption
    · apply ErasesMR.mdata; assumption
    · apply ErasesMR.box; assumption
    · apply ErasesAltMR.done; assumption
    · apply ErasesAltMR.lam <;> assumption
    · apply ErasesAltMR.intro <;> assumption

/-- **Without a recursor of `Nat`, `ErasesM` is `ErasesMR`.** -/
theorem ErasesM.toMR_nr (hN : NoNatRec σ) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm} (h : ErasesM E B lps σ Γ Δ e t) :
    ErasesMR E B lps σ Γ Δ e t :=
  (ErasesM.toMR_nr_and hN).1 h

theorem ErasesDeclM.toMR_nr (hN : NoNatRec σ) {ci : ConstantInfo} {cb : ConstantBody}
    (h : ErasesDeclM E B σ ci cb) : ErasesDeclMR E B σ ci cb := by
  unfold ErasesDeclM at h
  unfold ErasesDeclMR
  split at h <;> rename_i heq <;> simp only [heq]
  · exact h
  · exact h.imp id (Or.imp (fun ⟨h1, h2, b', h3, h4⟩ => ⟨h1, h2, b', h3, ErasesM.toMR_nr hN h4⟩)
      (fun ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
        ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, fun m' hm' => ErasesM.toMR_nr hN (h7 m' hm'), h8, h9⟩))

theorem ErasesDepsM.toMR_nr (hN : NoNatRec σ) (hK : NoNatRecKn σ) {t : LBTerm} (h : ErasesDepsM E B σ lenv t) :
    ErasesDepsMR E B σ lenv t := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | const h1 h2 h3 _ ih => exact .const h1 h2 (ErasesDeclM.toMR_nr hN h3) ih (hK _ _ h1)
  | construct h1 h2 _ ih => exact .construct h1 h2 ih
  | case h1 h2 _ _ ih1 ih2 => exact .case h1 h2 ih1 ih2
  | proj h1 h2 _ ih => exact .proj h1 h2 ih
  | fix _ ih => exact .fix ih
  | prim => exact .prim
  | natRec h1 h2 h3 h4 h5 => exact .natRec h1 h2 h3 h4 h5

/-- Without a recursor of `Nat` the pinned motive gives the corrected one. -/
theorem simM_toMR (hN : NoNatRec σ) {e v : Lean.Expr} (h : SimM E B lps σ lenv e v) :
    MachineMR.SimM E B lps σ lenv e v := by
  intro t tb htr hty her hdeps
  obtain ⟨vb, h1, h2, h3⟩ := h htr hty her.toM (ErasesDepsMR.toM hdeps)
  exact ⟨vb, ErasesM.toMR_nr hN h1, h2, h3⟩

/-- Without a recursor of `Nat` the corrected motive gives the pinned one. -/
theorem simM_ofMR (hN : NoNatRec σ) (hK : NoNatRecKn σ) {e v : Lean.Expr} (h : MachineMR.SimM E B lps σ lenv e v) :
    SimM E B lps σ lenv e v := by
  intro t tb htr hty her hdeps
  obtain ⟨vb, h1, h2, h3⟩ := h htr hty (ErasesM.toMR_nr hN her) (ErasesDepsM.toMR_nr hN hK hdeps)
  exact ⟨vb, h1.toM, h2, h3⟩

/-- **`OpenCasesMA7` implies `OpenCasesMR7` without a recursor of `Nat`** and without a
declaration at its kername (`NoNatRecKn`). -/
theorem OpenCasesMA7.toMR7 (hN : NoNatRec σ) (hK : NoNatRecKn σ) (O : OpenCasesMA7 E B lps σ lenv) :
    MachineMR.OpenCasesMR7 E B lps σ lenv where
  recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 i1 i2 i3 i4 :=
    simM_toMR hN (O.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 (fun i a w ha hw => simM_ofMR hN hK (i1 i a w ha hw)) (simM_ofMR hN hK i2)
      (fun i a w ha hw => simM_ofMR hN hK (i3 i a w ha hw)) (simM_ofMR hN hK i4))
  recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
      h25 i1 i2 i3 i4 :=
    simM_toMR hN (O.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
      h20 h21 h22 h23 h24 h25 (fun i a w ha hw => simM_ofMR hN hK (i1 i a w ha hw)) (simM_ofMR hN hK i2)
      (fun i h a w hh ha hw => simM_ofMR hN hK (i3 i h a w hh ha hw)) (simM_ofMR hN hK i4))

/-- **The satisfiability witness**: without recursors, the fields of `OpenCasesMR7` are vacuous. -/
theorem openCasesMR7_of_noRec (h : ∀ c rv, findDecl σ.decls c ≠ some (.recInfo rv)) :
    MachineMR.OpenCasesMR7 E B lps σ lenv where
  recIota h1 := absurd h1 (h _ _)
  recIotaMut h1 := absurd h1 (h _ _)

/-- The witness at the environment without declarations. -/
theorem openCasesMR7_nil :
    MachineMR.OpenCasesMR7 E B lps ⟨List.nil, fun _ => false, fun _ => none⟩ lenv :=
  openCasesMR7_of_noRec fun c rv h => by simp [findDecl] at h

end EraseProof.Machine
