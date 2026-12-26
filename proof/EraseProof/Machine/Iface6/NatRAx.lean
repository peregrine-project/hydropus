import EraseProof.Machine.Iface6.NatRInst
import EraseProof.Machine.Iface6.MutualAxP

/-!
# The realised operations: registered, or erased as axioms

`NatIntX` is the set of constants that the arms of `visitExpr` build, and `natAxNames` lists its
members that `declareNatMachineDeps` registers as axioms at the start of the run.

* `natR_reg`: in a state with the predicate `NatR`, the operations of `natAxNames` are registered.
* `natR_ax`: the condition "is not `Nat.rec`, and has no value or is remapped" on every member of
  `NatIntX ∪ {Nat.rec}` outside `natAxNames` that emits a declaration, from the same condition on
  the five names `Int.neg`, `Nat.succ`, `Nat.ble`, `_inhabitedExprDummy` and `Nat.rec`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The `MutualDecl` step at every constant, with the realised operations as axioms**: outside
`NatIntX ∪ {Nat.rec}` by `mutualSpecNR_of_ordered`; inside, a constant of `natAxNames` is already
registered (`hXreg`) and another one that emits a declaration is erased as an axiom (`hXax`,
`visitMutualN_axiomP`: with or without a compiled pre-definition). Counterpart: `erase_global_deps`
(`MR E/ErasureFunction.v:1602`); the `None` case of `erase_constant_body`
(`MR E/ErasureFunction.v:1309`). -/
theorem mutDeclStepNR_ax {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hRv : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (hRf : ∀ (c : Name) st st' fv y, ¬ NatIntX c → c ≠ ``Nat.rec →
      st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv →
      R st' (some (Erasure.AssocMap.ofList [(c, y)])))
    (hinj : KernameInj decls)
    (hXreg : ∀ st fv c, R st fv → c ∈ natAxNames → st.constants[c]? ≠ none)
    (hXax : ∀ c, NatIntX c ∨ c = ``Nat.rec → c ∉ natAxNames → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true))
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    {fuel : Nat} {c : Name} (ih : StepIHNR E B view cfg decls R Q fuel) :
    MutualSpecNR E B view cfg decls R (fuel + 1) c := by
  by_cases h : NatIntX c ∨ c = ``Nat.rec
  · by_cases hm : c ∈ natAxNames
    · intro st tc ps st' ps' _ _ _ _ _ hR hnew _
      exact absurd hnew (hXreg st tc.fixvars c hR hm)
    · intro st tc ps st' ps' hcfg hnt _ ⟨ci, hci, hem⟩ hok _ hnew hrun
      obtain ⟨hcr, hax0⟩ := hXax c h hm ci hci hem
      exact visitMutualN_axiomP hG hinj hci hem hnt hcr hax0 hcfg hok hnew hrun
  · exact mutualSpecNR_of_ordered hG hM hD hRv hRf hnat hirr hrax hall hint hdum0
      (ih.expr fuel le_rfl) (fun h' => h (.inl h')) (fun h' => h (.inr h'))

/-- `NatR` registers the operations of `natAxNames`. Counterpart: none. -/
theorem natR_reg : ∀ st fv c, NatR st fv → c ∈ natAxNames → st.constants[c]? ≠ none :=
  fun _ _ c ⟨hI, _, _⟩ hc => by rw [hI c hc]; exact Option.some_ne_none _

/-- A constant of `NatIntX ∪ {Nat.rec}` outside `natAxNames` that emits a declaration is not
`Nat.rec`, and has no value or is remapped, if this holds at the five names outside `natAxNames`.
Counterpart: none. -/
theorem natR_ax
    (hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true)) :
    ∀ c, NatIntX c ∨ c = ``Nat.rec → c ∉ natAxNames → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true) := by
  intro c hc hm
  apply hnx c
  rcases hc with h | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [natAxNames]) hm
    · exact absurd (by simp [natAxNames]) hm
    · exact absurd (by simp [natAxNames]) hm
    · exact absurd (by simp [natAxNames]) hm
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **The open step's conclusion at `R := NatR`, with the realised operations as axioms**
(`erasePureD_travMR_natR` with `mutDeclStepNR_ax`): a constant of `NatIntX ∪ {Nat.rec}` outside
`natAxNames` with a declaration that emits one is no `Nat.rec`, has no compiled pre-definition and
is erased as an axiom (`hnx`, weaker than `erasePureD_travMR_natR`'s). Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natRAx (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true))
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
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hnoRec : ∀ e c us rv, Q e → e.getAppFn = .const c us → findDecl decls c ≠ some (.recInfo rv))
    (hF : FragLAM Q) (hC : FragCasesNM cfg Q)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hO : CasesNatOracleM decls Q)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdd : Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0} (hq : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl))
    (hns : ∀ lenv tb, p = .untyped lenv tb → NoShadow lenv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
      EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv :=
  erasePureD_travMR_of_stepsNR hG
    (stepsNR_of_rest hG hD hm hQm hQl hQv hQb hQp hsplit (natR_keep hinj) natR_congr
      { plain := fun ih hae hpl => exprSpecNR_plain hG (natR_keep hinj) hQapp hhead ih hae hpl
        ctor := fun ih hfn hci hca =>
          exprSpecNR_ctor hG (natR_keep hinj) hQfv hQapp hQctor hnatC ih hfn hci hca
        cases := fun ih hc hci => stepsNR_cases_of_satR hG hQfvapp
          (fun ih hci j hj => hsat_of_ofN hG (natR_keep hinj) (fun _ _ h => h) hF hQfvapp hC hNE hNv
            hO hinj hm hD hbd ih hci j hj) ih hc hci
        quot := fun ih hfn hci hca hqv hqs =>
          exprSpecNR_quot hG (natR_keep hinj) hQfv hQapp ih hfn hci hca hqv hqs
        recr := fun ih hfn hci hca hrv => stepsNR_recr_of_noRec hnoRec ih hfn hci hca hrv
        mutDeclStep := fun ih => mutDeclStepNR_ax hG hM hD natR_none
          (fun c st st' fv y hcX _ => natR_fix c st st' fv y hcX) hinj natR_reg
          (natR_ax hnx) hm hirr hrax hall hint hdum0 ih })
    hinj hax hm hpa hirr hbd hnpB hdd hq (natR_declare hG hinj hax hm hpa hirr) he hty hkd hrun
    hns

end

end EraseProof.Machine.Iface6
