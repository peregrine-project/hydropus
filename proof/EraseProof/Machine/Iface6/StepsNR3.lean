import EraseProof.Machine.Iface6.StepsNR2

/-!
# The `let` and projection steps at every fuel

`StepsNR` (`Iface6/StepsN.lean`) asks each step in one shape: from the induction hypothesis
`StepIHNR` at `fuel`, the specification `ExprSpecNR` at `fuel + 1`. `stepsNR_letE` and
`stepsNR_proj` are the `let` and projection steps in this shape. At fuel `1` the run of the visitor
at fuel `0` fails; above, they follow from `exprSpecNR_letE` and `exprSpecNR_proj`.

Counterpart: the `tLetIn` and `tProj` cases of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The literal step at the restricted hypothesis** (`exprSpecN_lit`): a string
literal has no translation; a `Nat` literal at most `machineMaxLiteral` is its `primInt`; a larger
one is the erasure of its limb split, from the restricted specification up to `fuel` of the limb
split, which is in the fragment, has its fix-variable occurrences at the context's levels and has a
typed translation (`hsplit`). Counterpart: none. -/
theorem exprSpecNR_lit (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    {fuel : Nat}
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ m ≤ fuel, ExprSpecNR E B view cfg decls R Q m (natLimbSplit k)) ∧
        Q (natLimbSplit k) ∧ FixUs tc lps (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    {l : Literal} :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.lit l) := by
  intro lps n Γ Δ tc t hq _ he ht st ps r st' ps' hctx hok hR hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = .natVal k := by
    cases l with
    | natVal k => exact ⟨k, rfl⟩
    | strVal s =>
      exfalso
      generalize hx : Lean.Expr.lit (.strVal s) = x at he
      cases he with
      | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
      | _ => cases hx
  have hm' : tc.config.nat = .machine := by rw [hctx.config]; exact hm
  cases fuel with
  | zero => rw [visitLiteral] at hrun; cases hrun
  | succ f =>
  by_cases hk : k ≤ machineMaxLiteral
  · obtain ⟨rfl, rfl, rfl⟩ := visitLiteral_small_run hm' hk hrun
    exact ⟨.litSmall hk, .prim, hok, LenvExt.refl, Nat.le_refl _⟩
  · have hk' : machineMaxLiteral < k := by omega
    have hb := visitLiteral_big_run hm' hk' hrun
    obtain ⟨ihs, hqs, hfs, t', he', ht'⟩ := hsplit (tc := tc) hk' hq he ht
    obtain ⟨her, hdeps, hok', hx, hn⟩ := ihs f (Nat.le_succ _) hqs hfs he' ht' hctx hok hR hb
    exact ⟨.litBig hk' her, hdeps, hok', hx, hn⟩

/-- **The `let` step in the shape of `StepsNR.letE`**: at fuel `1` the value would be visited by
`visitLet 0`, whose run fails; above, `exprSpecNR_letE`. Counterpart: the `tLetIn` case of MetaRocq's
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_letE (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {fuel : Nat} {x : Name} {T v b : Lean.Expr} {nd : Bool}
    (ih : StepIHNR E B view cfg decls R Q fuel) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.letE x T v b nd) :=
  match fuel, ih with
  | 0, _ => by
    intro lps n Γ Δ tc t _ _ he ht st ps r st' ps' hctx hok _ hrun
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    rw [visitLet] at hrun
    cases hrun
  | k + 1, ih => exprSpecNR_letE hG hD hQv hQb hRk (ih.expr k (by omega))

/-- **The `proj` step in the shape of `StepsNR.proj`**: at fuel `1` the run of `visitProj 0`
fails; above, `exprSpecNR_proj`. Counterpart: the `tProj` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_proj (hG : CoreEnvM E B P decls view cfg)
    (hQ : ∀ {s i b}, Q (.proj s i b) → Q b)
    (hRc : ∀ st st' fv, st'.constants = st.constants → R st fv → R st' fv)
    {fuel : Nat} {s : Name} {i : Nat} {b : Lean.Expr}
    (ih : StepIHNR E B view cfg decls R Q fuel) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.proj s i b) :=
  match fuel, ih with
  | 0, _ => by
    intro lps n Γ Δ tc t _ _ he ht st ps r st' ps' hctx hok _ hrun
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    rw [visitProj] at hrun
    cases hrun
  | k + 1, ih => exprSpecNR_proj hG hQ hRc (ih.expr k (by omega))

/-- **The literal step in the shape of `StepsNR.lit`** (`exprSpecNR_lit` with the specification
of the limb split from the induction hypothesis). Counterpart: none. -/
theorem stepsNR_lit (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ FixUs tc lps (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    {fuel : Nat} {l : Literal} (ih : StepIHNR E B view cfg decls R Q fuel) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) (.lit l) :=
  exprSpecNR_lit hG hm (fun hk hq he ht => ⟨fun m hm => ih.expr m hm _, hsplit hk hq he ht⟩)

/-- **The fields of `StepsNR` not proved in `Iface6/`**: the applications by their head (plain,
constructor, recognized `casesOn`, quotient, recursor) and the `MutualDecl` step. -/
structure StepsNRRest (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo)
    (view : EnvView) (cfg : ErasureConfig)
    (R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop) (Q : Lean.Expr → Prop) :
    Prop where
  plain : ∀ {fuel : Nat} {e : Lean.Expr}, StepIHNR E B view cfg decls R Q fuel →
    (e.isApp || e.isConst) = true →
    (∀ c us, e.getAppFn = .const c us →
      casesInfo? decls c = none ∧ ctorArity? decls c = none ∧
        (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) ∧
        ∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  ctor : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = some k →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  cases : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = some ci →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  quot : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.quotInfo qv) → (quotEvalArity qv.kind).isSome →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  recr : ∀ {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal},
    StepIHNR E B view cfg decls R Q fuel →
    e.getAppFn = .const c us → casesInfo? decls c = none → ctorArity? decls c = none →
    findDecl decls c = some (.recInfo rv) →
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e
  mutDeclStep : ∀ {fuel c}, StepIHNR E B view cfg decls R Q fuel →
    MutualSpecNR E B view cfg decls R (fuel + 1) c

/-- **`StepsNR` from the remaining fields**: the `let`, literal and `proj` steps are
`stepsNR_letE`, `stepsNR_lit` and `stepsNR_proj`, under the fragment's closure conditions (`hQ…`),
the limb split's premise (`hsplit`) and the state predicate's invariance (`hRk`, `hRc`).
Counterpart: none (the induction's assembly, `StepsMI`). -/
theorem stepsNR_of_rest (hG : CoreEnvM E B P decls view cfg)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine)
    (hQm : ∀ {d e}, Q (.mdata d e) → Q e)
    (hQl : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    (hQp : ∀ {s i b}, Q (.proj s i b) → Q b)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ FixUs tc lps (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRc : ∀ st st' fv, st'.constants = st.constants → R st fv → R st' fv)
    (h : StepsNRRest E B decls view cfg R Q) : StepsNR E B decls view cfg R Q where
  mdataQ := hQm
  lamQ := hQl
  letE ih := stepsNR_letE hG hD hQv hQb hRk ih
  lit ih := stepsNR_lit hG hm hsplit ih
  proj ih := stepsNR_proj hG hQp hRc ih
  plain := h.plain
  ctor := h.ctor
  cases := h.cases
  quot := h.quot
  recr := h.recr
  mutDeclStep := h.mutDeclStep

end

end EraseProof.Machine.Iface6
