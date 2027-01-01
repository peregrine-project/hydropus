import EraseProof.Machine.Iface4.MutualFixN

/-!
# The registration scope of the runs of `visitExpr`

A run of `visitExpr` registers constants in the state of the traversal. When `visitMutual` erases
the value of a constant `c`, the run on the value must not register `c` itself. This file states a
bound on the registered constants from which that fact follows.

* `NatRegX`:the constants a run registers besides the dependencies of the erased term:
  `Nat.add`, `Nat.shiftLeft`, `Nat.beq`, `Nat.sub` (`natMachineDeps`, the literal split and the
  `casesNat` branch) and `Nat.rec` with `Nat.beq`, `Nat.sub` (`addNatRecMachine`).
* `RegScopeN C fuel e S`: every constant a run of `visitExpr fuel e` from a state with `StateOKMX`,
  in a context satisfying `C`, registers is in `S`.
* `stay_of_regScope`: a constant outside `S` that is unregistered before such a run is unregistered
  after it.

This file does not prove `RegScopeN` for the runs of the traversal; `RegIn.lean` has the tools for
that proof.

Counterpart: MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`): the
declarations are erased in the order of the environment, so erasing a declaration's body does not
add the declaration.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface5

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- The traversal context binds `c` as a fix variable. -/
def FixBound (tc : TravCtx) (c : Name) : Prop := (tc.fixvars.bind fun m => m[c]?).isSome = true

/-- **The constants a run registers besides the dependencies of the erased term**: the operations
of `natMachineDeps` (`Nat.add`, `Nat.shiftLeft` for the literal split, `Nat.beq`, `Nat.sub` for the
`casesNat` branch) and `Nat.rec` (`ensureNatRecMachine`, which registers `Nat.beq` and `Nat.sub`
too). Counterpart: none. -/
def NatRegX (c : Name) : Prop :=
  c = ``Nat.add ∨ c = ``Nat.shiftLeft ∨ c = ``Nat.beq ∨ c = ``Nat.sub ∨ c = ``Nat.rec

/-- **The registration scope of the runs of `visitExpr fuel e`** in the contexts `C`: every
constant that a run from a state with `StateOKMX` registers is in `S`. Counterpart:
MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
def RegScopeN (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (C : TravCtx → Prop) (fuel : Nat) (e : Lean.Expr)
    (S : Name → Prop) : Prop :=
  ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
    C tc' → StateOKMX E B (evalEnvOf view cfg decls) sb →
    (visitExpr (m := PureM) fuel e).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
    ∀ d kn, sb.constants[d]? = none → st₂.constants[d]? = some kn → S d

/-- A constant outside the registration scope stays unregistered. -/
theorem stay_of_regScope {C : TravCtx → Prop} {fuel : Nat} {e : Lean.Expr} {S : Name → Prop}
    {c : Name} (h : RegScopeN E B view cfg decls C fuel e S) (hc : ¬ S c)
    {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm} (hC : C tc')
    (hok : StateOKMX E B (evalEnvOf view cfg decls) sb) (hnew : sb.constants[c]? = none)
    (hrun : (visitExpr (m := PureM) fuel e).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂)) :
    st₂.constants[c]? = none := by
  cases h2 : st₂.constants[c]? with
  | none => rfl
  | some kn => exact absurd (h hC hok hrun c kn hnew h2) hc

/-- **`mutualSpecN_of` with the scope fact split by branch**: the value run at the contexts of the
configuration, the pre-definition run at those that also bind the constant as a fix variable. Counterpart:
`erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem mutualSpecN_ofT (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none)
    (hval : ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel v).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none)
    (hpre : ∀ p, preDef? view cfg ci = some p →
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      FixBound tc' c → tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel p).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  intro st tc ps st' ps' hcfg hok hnew hrun
  rcases hpd : preDef? view cfg ci with _ | p
  · exact visitMutualN_value hG hM.inj hci hem hnt hcr hpd hcs hD
      (fun ci' h x hx => hM.readQ ci' h (fun h => h) x hx) ih hval hcfg hok hnew hrun
  · exact visitMutualN_fix hG hM hD ih hcfg hcs hci hpd hok hnew hcr
      (fun hb hc hn hr hw => hpre p hpd hb hc hn hr hw) hrun

/-- **`MutualSpecN` from the registration scope of the runs** (no `hstay`): for a constant outside
`NatRegX`, from the registration scopes `S' ∪ NatRegX` of the value run (at the contexts of the
configuration) and of the pre-definition run (at those with `FixBound`), for every closed scope
`S'` that holds
the term's constants (the pre-definition's other than `c`); `valueScopeMR` and `preScopeMR` give
such an `S'` without `c`. For a constant of `NatRegX` other than `Nat.rec`, the axiom branch.
Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_regScope (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none)
    (hx : ¬ NatRegX c ∨ (preDef? view cfg ci = none ∧
      (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true)))
    (hRv : ∀ v, ci.value? (allowOpaque := true) = some v → ∀ S', Trav.M.ScopeOK view cfg decls S' →
      (∀ d, nameOccurs d v = true → S' d) →
      RegScopeN E B view cfg decls (fun tc => tc.config = cfg) fuel v
        (fun d => S' d ∨ NatRegX d))
    (hRp : ∀ p, preDef? view cfg ci = some p → ∀ S', Trav.M.ScopeOK view cfg decls S' →
      (∀ d, nameOccurs d p = true → d = c ∨ S' d) →
      RegScopeN E B view cfg decls (fun tc => FixBound tc c ∧ tc.config = cfg) fuel p
        (fun d => S' d ∨ NatRegX d)) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  rcases hx with hx | ⟨hpd, hax0⟩
  · have hthm : IsThm ci = false := by
      cases ci with
      | thmInfo v => exact absurd hci (hnt v)
      | _ => rfl
    refine mutualSpecN_ofT hG hM hD ih hci hem hnt hcr hcs ?_ ?_
    · intro v hv sb st₂ tc' p₀ p₂ t hc hok hnew hrun
      obtain ⟨S', hS'ok, hocc, hnS'⟩ := valueScopeMR hG hdc hM hci hv hthm hcs
      exact stay_of_regScope (hRv v hv S' hS'ok hocc) (fun h => h.elim hnS' hx) hc hok hnew hrun
    · intro p hp sb st₂ tc' p₀ p₂ t hfb hc hok hnew hrun
      obtain ⟨S', hS'ok, hocc, hnS'⟩ := preScopeMR hG hdc hM hci hp hcs
      exact stay_of_regScope (hRp p hp S' hS'ok hocc) (fun h => h.elim hnS' hx) ⟨hfb, hc⟩ hok hnew
        hrun
  · exact visitMutualN_axiom hG hM.inj hci hem hnt hcr hpd hax0

/-- `Nat.beq` and `Nat.sub` are in `NatRegX`, and so in the scope set of every value run: a value
run that reaches `Nat.rec` or a `Nat.casesOn` may register them. -/
theorem natRegX_beq_sub_rec : NatRegX ``Nat.beq ∧ NatRegX ``Nat.sub ∧ NatRegX ``Nat.rec :=
  ⟨.inr (.inr (.inl rfl)), .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr rfl)))⟩

end

end EraseProof.Machine.Iface5
