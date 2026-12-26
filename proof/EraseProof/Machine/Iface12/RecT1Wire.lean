import EraseProof.Machine.Iface11.RecT

/-!
# The recursor step of the traversal at heads with `RecSimpleT1`

`RecSimpleT1` (`Iface11/RecT.lean`) admits recursors of a single inductive whose induction
hypotheses are about any fields. The traversal's step at such a recursor
(`Iface11/RecT.lean`) assumes that the arguments of the minors which the traversal reaches are typed. The eraser does not
compute this, so it is a premise about each program. `HRecQR` is the condition that every recursor
head of the fragment is `Nat.rec` or satisfies `RecSimple`.

* `HRecQT`: `HRecQR` with `RecSimpleT1` as a third alternative; `hRecQT_of_hRecQR`.
* `stepsNR_recr_natRecT`: the recursor step at `HRecQT`, with the typing of the minors' arguments
  (`htm`) as a premise.

`TravT.lean` and `HookT.lean` use the wider condition `HRecQTI`.

Counterpart: none in MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface12

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame EraseProof.Machine.Iface10

/-- **The fragment condition on recursor heads with `RecSimpleT1`**: a recursor head of the
fragment on which the oracle answers `false` is `Nat.rec` with an erasable motive (at a spine of any
length, as in `HRecQR`), a recursor in the simple shape (`RecSimple`), or a recursor of a single inductive whose
induction hypotheses are about any fields (`RecSimpleT1`). Counterpart: none (the fragment
condition of the chain). -/
def HRecQT (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (Q : Lean.Expr → Prop) : Prop :=
  ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
    findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
    (c = ``Nat.rec ∧
      (∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → Iface14.motOKB decls m = true) ∧
      ((Steps.spineArgs e).length ≤ rv.numParams → Iface14.NatRecMotiveTy rv)) ∨
    RecSimple view cfg decls c rv ∨ Iface11.RecSimpleT1 view cfg decls c rv

/-- `HRecQR` gives `HRecQT`. Counterpart: none. -/
theorem hRecQT_of_hRecQR {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {Q : Lean.Expr → Prop} (h : HRecQR view cfg decls Q) : HRecQT view cfg decls Q :=
  fun e c us rv ls hq hfn hrv hor => (h e c us rv ls hq hfn hrv hor).elim .inl (fun h => .inr (.inl h))

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The recursor step at `HRecQT`**: at a `Nat.rec` head the `.machine` step, at a `RecSimple`
head the step for recursors in the simple shape, at a `RecSimpleT1` head the step for
induction hypotheses about any fields under `htm` (the arguments of the minors are typed), a
premise about the program. Counterpart: none. -/
theorem stepsNR_recr_natRecT (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : HRecQT view cfg decls Q) (htm : MinorCheck.TravMinorsTyped E B decls)
    (htypR : ∀ e us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const ``Nat.rec us →
      findDecl decls ``Nat.rec = some (.recInfo rv) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      E[Γ] ⊢ ok → TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hrun0 := hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, -⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rcases hrecQ e c us rv tc.locals hq hfn hrv hor with ⟨rfl, hmot, hty⟩ | hS | hS
  · obtain ⟨hr, hall, ivs, cvs, hblk, hstay⟩ := hNR rv hrv
    exact Iface14.exprSpecNR_natRecG hG hRk hRrec hinj hax hcl hm hQfv hQapp ih hrv hnb hci hr hall
      hblk hstay hfn hmot hty (htypR _ us rv tc.locals hq hfn hrv hor) hq hfu he ht hctx hok hR hrun0
  · exact exprSpecNR_recS hG hRk hQfv hQapp ih hfn hci hca hrv hS hq hfu he ht hctx hok hR hrun0
  · exact Iface11.exprSpecNR_recT1 hG hRk hQfv hQapp ih hfn hci hca hrv hS htm hq hfu he ht hctx
      hok hR hrun0

end

end EraseProof.Machine.Iface12
