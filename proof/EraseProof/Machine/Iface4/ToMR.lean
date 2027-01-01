import EraseProof.Machine.Iface4.FragSNWfW
import EraseProof.Machine.Iface4.SideWitness

/-!
# From `ErasesM` to the corrected relation on closures without the recursor of `Nat`

`ErasesMR` (`NatRecSat.lean`) is `ErasesM` (`Pipeline/Spec/Machine.lean`) with two more premises
on the rule `natRec` (the spine's saturation and the motive's `□`); every other rule is the same.
In an environment whose closure declares no recursor of `Nat` (`findDecl σ.decls c` is never the
`recInfo` of a recursor of the block `[Nat]`), the rule `natRec` does not apply, and the two
relations agree:

* `ErasesM.toMR_and`, `ErasesM.toMR`: an `ErasesM` erasure is an `ErasesMR` erasure (the converse
  of `ErasesMR.toM`);
* `ErasesDeclM.toMR`, `ErasesDepsM.toMR`: the same for the declarations and the dependencies, when
  moreover no collected declaration has the kername of `Nat.rec` (the rule `const` of
  `ErasesDepsMR` excludes it);
* `noNatRecB` (decidable, on the collected declarations) gives both conditions
  (`noNatRec_of_B`); it holds at `5` and fails at the `Nat.casesOn` test program and the recursive
  test program, whose closures declare `Nat.rec` (reached through the definitions of `Nat.casesOn` and of the structural
  recursion; kernel).

With them, the traversal's fragment theorem with `Nat.casesOn` spines (in the form over
`CasesNatOracleMW`, `erasePureD_fragSN_wfW`) gives the conjuncts of `TravMRStatement` but
`EntriesMR` on its fragment, at the corrected relations (`erasePureD_erasesMR_fragSNW`).

Counterpart: none (one erasure relation in MetaRocq).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

theorem ErasesM.toMR_and
    (hNR : ∀ (c : Name) (rv : RecursorVal), findDecl σ.decls c = some (.recInfo rv) →
      rv.all ≠ [``Nat]) :
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
      {t : LBTerm}, ErasesM E B lps σ Γ Δ e t → ErasesMR E B lps σ Γ Δ e t) ∧
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {k : Nat}
      {e : Lean.Expr} {r : List BinderName × LBTerm},
      ErasesAltM E B lps σ Γ Δ k e r → ErasesAltMR E B lps σ Γ Δ k e r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ErasesM.rec (motive_1 := fun Γ Δ e t _ => ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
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
    · rename_i hf hall _ _ _
      exact absurd hall (hNR _ _ hf)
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
      (motive_2 := fun Γ Δ k e r _ => ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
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
    · rename_i hf hall _ _ _
      exact absurd hall (hNR _ _ hf)
    · apply ErasesMR.quotMk <;> assumption
    · apply ErasesMR.quotLift <;> assumption
    · apply ErasesMR.recLet <;> assumption
    · apply ErasesMR.recFix <;> assumption
    · apply ErasesMR.mdata; assumption
    · apply ErasesMR.box; assumption
    · apply ErasesAltMR.done; assumption
    · apply ErasesAltMR.lam <;> assumption
    · apply ErasesAltMR.intro <;> assumption


/-- **`ErasesM` is `ErasesMR` on closures without the recursor of `Nat`.** Counterpart: none. -/
theorem ErasesM.toMR
    (hNR : ∀ (c : Name) (rv : RecursorVal), findDecl σ.decls c = some (.recInfo rv) →
      rv.all ≠ [``Nat]) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm} (h : ErasesM E B lps σ Γ Δ e t) :
    ErasesMR E B lps σ Γ Δ e t :=
  (ErasesM.toMR_and hNR).1 h

/-- The declaration relations agree on closures without the recursor of `Nat`. -/
theorem ErasesDeclM.toMR
    (hNR : ∀ (c : Name) (rv : RecursorVal), findDecl σ.decls c = some (.recInfo rv) →
      rv.all ≠ [``Nat]) {ci : ConstantInfo} {cb : ConstantBody}
    (h : ErasesDeclM E B σ ci cb) : ErasesDeclMR E B σ ci cb := by
  unfold ErasesDeclM at h
  unfold ErasesDeclMR
  split at h <;> rename_i heq <;> simp only [heq]
  · exact h
  · exact h.imp id (Or.imp (fun ⟨h1, h2, b', h3, h4⟩ => ⟨h1, h2, b', h3, ErasesM.toMR hNR h4⟩)
      (fun ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
        ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, fun m' hm' => ErasesM.toMR hNR (h7 m' hm'), h8, h9⟩))

/-- **The dependency relations agree** on closures without the recursor of `Nat` whose
declarations do not have the kername of `Nat.rec`. Counterpart: none. -/
theorem ErasesDepsM.toMR
    (hNR : ∀ (c : Name) (rv : RecursorVal), findDecl σ.decls c = some (.recInfo rv) →
      rv.all ≠ [``Nat])
    (hKR : ∀ (c : Name) (ci : ConstantInfo), findDecl σ.decls c = some ci →
      toKername c ≠ toKername ``Nat.rec) {t : LBTerm}
    (h : ErasesDepsM E B σ lenv t) : ErasesDepsMR E B σ lenv t := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ihv ihb => exact .letIn ihv ihb
  | app _ _ ihf iha => exact .app ihf iha
  | const hc hl hd _ ih => exact .const hc hl (ErasesDeclM.toMR hNR hd) ih (hKR _ _ hc)
  | construct hi hind _ ih => exact .construct hi hind ih
  | case hi hind _ _ ihd ihb => exact .case hi hind ihd ihb
  | proj hi hind _ ihd => exact .proj hi hind ihd
  | fix _ ih => exact .fix ih
  | prim => exact .prim
  | natRec h1 h2 h3 h4 h5 => exact .natRec h1 h2 h3 h4 h5

end

/-- **No recursor of `Nat` and no kername of `Nat.rec` among the collected declarations**
(decidable). -/
def noNatRecB (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => (match ci with
    | .recInfo rv => rv.all != [``Nat]
    | _ => true) && (toKername ci.name != toKername ``Nat.rec)

theorem noNatRec_of_B {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (h : noNatRecB decls = true) :
    (∀ (c : Name) (rv : RecursorVal), findDecl (evalEnvOf view cfg decls).decls c =
      some (.recInfo rv) → rv.all ≠ [``Nat]) ∧
    (∀ (c : Name) (ci : ConstantInfo), findDecl (evalEnvOf view cfg decls).decls c = some ci →
      toKername c ≠ toKername ``Nat.rec) := by
  unfold noNatRecB at h
  rw [List.all_eq_true] at h
  refine ⟨fun c rv hf => ?_, fun c ci hf => ?_⟩
  · obtain ⟨hm, -⟩ := findDecl_eq_some hf
    have := h _ hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this.1
  · obtain ⟨hm, hn⟩ := findDecl_eq_some hf
    have := h _ hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    rw [← hn]
    exact this.2

/-- `noNatRecB` on the closure of a main term. -/
def noNatRecFB (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match collectDepsMachine view cfg e with
  | .ok decls => noNatRecB decls
  | .error _ => false

section
open EraseProof.Machine.NV EraseProof.MachineEnv Middle.FrontProg.Inst Middle.FrontProg.Closed
  EraseProof.Test

theorem five_noNatRecB : noNatRecFB allS.view cfgK eFive = true := by decide +kernel

/-- The closure of the `Nat.casesOn` program declares `Nat.rec` (reached through `Nat.casesOn`'s definition):
the condition fails there (kernel). -/
theorem cases_noNatRecB : noNatRecFB casesS.view cfgK eCases = false := by decide +kernel

/-- The closure of the recursive program declares `Nat.rec` (kernel). -/
theorem rec_noNatRecB : noNatRecFB recS.view cfgK eRec = false := by decide +kernel

end

end EraseProof.Machine

namespace EraseProof.Machine.Trav.M

open EraseProof.Machine Steps

/-- **The fragment with `Nat.casesOn` spines at the corrected relations**: under the
fragment's conditions (`CondSMNW`) and `noNatRecB` of the closure, the conjuncts of
`TravMRStatement` but `EntriesMR`: an untyped output with an `ErasesMR` erasure of the main term,
`ErasesDepsMR`, `LenvClosed`, `MachineLenv` and `AxResOK` (`erasePureD_fragSN_wfW` with
`ErasesM.toMR`, `ErasesDepsM.toMR`). Counterpart: none. -/
theorem erasePureD_erasesMR_fragSNW {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (h : CondSMNW E B P decls view cfg Q) (hnr : noNatRecB decls = true)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls)) (hN : NatOpsAxM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {p : Program} {inl : List Kername}
    {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  obtain ⟨hNR, hKR⟩ := noNatRec_of_B (view := view) (cfg := cfg) hnr
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, -, -, -, -, -, -, hres⟩ :=
    erasePureD_fragSN_wfW h hbd hnpB hdec hdd hN hsc hcE hQ he hty hrun
  exact ⟨lenv, tb, rfl, ErasesM.toMR hNR her, ErasesDepsM.toMR hNR hKR hdeps, hcl, hml, hres⟩

end EraseProof.Machine.Trav.M
