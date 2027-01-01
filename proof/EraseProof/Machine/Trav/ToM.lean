import EraseProof.Machine.NatRecSat

/-!
# `.peano`-free erasure derivations are `.machine` derivations

`Erases`, the relation of the `.peano` erasure, and
`ErasesMR`/`ErasesM` (`Machine/NatRecSat.lean`, `Pipeline/Spec/Machine.lean`), the relations of the
`.machine` erasure, share every rule except those about `Nat`: `Erases` has two literal rules
(Peano constructors), `ErasesM` the `.machine` rules (`litSmall`, `litBig`,
`litVal`, `natZero`, `natSucc`, `casesNat`, `natRec`), and `ErasesM.ctor`, `.cases`, `.recLet`,
`.recFix` exclude `Nat` by a premise. On a closure without the inductive `Nat` and without a
recursor of `Nat` (`NatFreeEnv`), each rule of `Erases` is the rule of the same name of `ErasesMR`
(the premises excluding `Nat` follow from `IndIdOf σ ``Nat = none`, the literal rules are
impossible), so a derivation of `Erases` is one of `ErasesMR` and of `ErasesM` (`Erases.toMR`,
`Erases.toM`), and the same for the alternatives, the declarations and the erasure relation on the dependencies.

Counterpart: none (MetaRocq has one erasure relation, `MR E/Extract.v:88 erases`; the
`.machine` encoding of `Nat` has no counterpart there).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Trav

/-- **A closure without `Nat`** (as far as the erasure relations distinguish it): the inductive
`Nat` is not declared (so neither its constructors nor its `casesOn` have an inductive id), no
recursor has the block `[Nat]`, and `Nat.add` and `Nat.shiftLeft` have no compiled pre-definition (a block of several functions with
one of them has no fixpoint in `ErasesMR`). Decidable for a concrete closure. -/
structure NatFreeEnv (σ : EvalEnv) : Prop where
  ind : IndIdOf σ ``Nat = none
  natRec : ∀ c rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat]
  noSplit : NoSplitPre σ

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}

theorem NatFreeEnv.ne_nat (hN : NatFreeEnv σ) {T : Name} {iid : InductiveId}
    (h : IndIdOf σ T = some iid) : T ≠ ``Nat := by
  rintro rfl
  rw [hN.ind] at h
  cases h

theorem Erases.toMR_and (hN : NatFreeEnv σ) :
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
      {t : LBTerm}, Erases E B lps σ Γ Δ e t → ErasesMR E B lps σ Γ Δ e t) ∧
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {k : Nat}
      {e : Lean.Expr} {r : List BinderName × LBTerm},
      ErasesAlt E B lps σ Γ Δ k e r → ErasesAltMR E B lps σ Γ Δ k e r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Erases.rec (motive_1 := fun Γ Δ e t _ => ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · apply ErasesMR.bvar
    · apply ErasesMR.fvar
    · apply ErasesMR.lam <;> assumption
    · apply ErasesMR.letE <;> assumption
    · apply ErasesMR.app <;> assumption
    · apply ErasesMR.const <;> assumption
    · apply ErasesMR.fixVar <;> assumption
    · apply ErasesMR.constFix <;> first | assumption | exact FixBlockC.toBlock ‹_› hN.noSplit
    · apply ErasesMR.ctor <;> first | assumption | exact hN.ne_nat ‹IndIdOf σ _ = some _›
    · apply ErasesMR.cases <;> first | assumption | exact hN.ne_nat ‹IndIdOf σ _ = some _›
    · apply ErasesMR.casesReduced <;> assumption
    · apply ErasesMR.eta <;> assumption
    · apply ErasesMR.proj <;> assumption
    · exact absurd hN.ind (by simp_all)
    · exact absurd hN.ind (by simp_all)
    · apply ErasesMR.quotMk <;> assumption
    · apply ErasesMR.quotLift <;> assumption
    · apply ErasesMR.recLet <;> first | assumption | exact hN.natRec _ _ ‹findDecl σ.decls _ = some (.recInfo _)›
    · apply ErasesMR.recFix <;> first | assumption | exact hN.natRec _ _ ‹findDecl σ.decls _ = some (.recInfo _)›
    · apply ErasesMR.mdata; assumption
    · apply ErasesMR.box; assumption
    · apply ErasesAltMR.done; assumption
    · apply ErasesAltMR.lam <;> assumption
    · apply ErasesAltMR.intro <;> assumption
  · refine ErasesAlt.rec (motive_1 := fun Γ Δ e t _ => ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals intros
    · apply ErasesMR.bvar
    · apply ErasesMR.fvar
    · apply ErasesMR.lam <;> assumption
    · apply ErasesMR.letE <;> assumption
    · apply ErasesMR.app <;> assumption
    · apply ErasesMR.const <;> assumption
    · apply ErasesMR.fixVar <;> assumption
    · apply ErasesMR.constFix <;> first | assumption | exact FixBlockC.toBlock ‹_› hN.noSplit
    · apply ErasesMR.ctor <;> first | assumption | exact hN.ne_nat ‹IndIdOf σ _ = some _›
    · apply ErasesMR.cases <;> first | assumption | exact hN.ne_nat ‹IndIdOf σ _ = some _›
    · apply ErasesMR.casesReduced <;> assumption
    · apply ErasesMR.eta <;> assumption
    · apply ErasesMR.proj <;> assumption
    · exact absurd hN.ind (by simp_all)
    · exact absurd hN.ind (by simp_all)
    · apply ErasesMR.quotMk <;> assumption
    · apply ErasesMR.quotLift <;> assumption
    · apply ErasesMR.recLet <;> first | assumption | exact hN.natRec _ _ ‹findDecl σ.decls _ = some (.recInfo _)›
    · apply ErasesMR.recFix <;> first | assumption | exact hN.natRec _ _ ‹findDecl σ.decls _ = some (.recInfo _)›
    · apply ErasesMR.mdata; assumption
    · apply ErasesMR.box; assumption
    · apply ErasesAltMR.done; assumption
    · apply ErasesAltMR.lam <;> assumption
    · apply ErasesAltMR.intro <;> assumption

/-- **An `Erases` derivation is an `ErasesMR` derivation** on a closure without `Nat`. -/
theorem Erases.toMR (hN : NatFreeEnv σ) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm} (h : Erases E B lps σ Γ Δ e t) :
    ErasesMR E B lps σ Γ Δ e t :=
  (Erases.toMR_and hN).1 h

theorem ErasesAlt.toMR (hN : NatFreeEnv σ) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {k : Nat} {e : Lean.Expr} {r : List BinderName × LBTerm}
    (h : ErasesAlt E B lps σ Γ Δ k e r) : ErasesAltMR E B lps σ Γ Δ k e r :=
  (Erases.toMR_and hN).2 h

/-- **An `Erases` derivation is an `ErasesM` derivation** on a closure without `Nat`. -/
theorem Erases.toM (hN : NatFreeEnv σ) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm} (h : Erases E B lps σ Γ Δ e t) :
    ErasesM E B lps σ Γ Δ e t :=
  ErasesMR.toM (Erases.toMR hN h)

theorem ErasesAlt.toM (hN : NatFreeEnv σ) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {k : Nat} {e : Lean.Expr} {r : List BinderName × LBTerm}
    (h : ErasesAlt E B lps σ Γ Δ k e r) : ErasesAltM E B lps σ Γ Δ k e r :=
  ErasesAltMR.toM (ErasesAlt.toMR hN h)

/-- The erased declarations: the erasure relation on declarations gives `ErasesDeclM` on a closure
without `Nat`. -/
theorem ErasesDecl.toM (hN : NatFreeEnv σ) {ci : ConstantInfo} {cb : ConstantBody}
    (h : ErasesDecl E B σ ci cb) : ErasesDeclM E B σ ci cb := by
  unfold ErasesDecl at h
  unfold ErasesDeclM
  split at h
  · rename_i hv
    simp only [hv]
    exact h
  · rename_i v hv
    simp only [hv]
    rcases h with h | ⟨h1, h2, b', h3, h4⟩ | ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, h7, h8⟩
    · exact .inl h
    · exact .inr (.inl ⟨h1, h2, b', h3, Erases.toM hN h4⟩)
    · exact .inr (.inr ⟨h1, pre, ms, i, m, h2, h3, h4.toBlock hN.noSplit, h5, h6, fun m' hm' => Erases.toM hN (h7 m' hm'), h8⟩)

/-- **The erasure relation on the dependencies gives `ErasesDepsM`** on a closure without `Nat` (its
rules are rules of `ErasesDepsM`, the declarations erased as above). -/
theorem ErasesDeps.toM (hN : NatFreeEnv σ) {lenv : GlobalDeclarations} {t : LBTerm}
    (h : ErasesDeps E B σ lenv t) : ErasesDepsM E B σ lenv t := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | const h1 h2 h3 _ ih => exact .const h1 h2 (ErasesDecl.toM hN h3) ih
  | construct h1 h2 _ ih => exact .construct h1 h2 ih
  | case h1 h2 _ _ ih1 ih2 => exact .case h1 h2 ih1 ih2
  | proj h1 h2 _ ih => exact .proj h1 h2 ih
  | fix _ ih => exact .fix ih

end EraseProof.Machine.Trav
