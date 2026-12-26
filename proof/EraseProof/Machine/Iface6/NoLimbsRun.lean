import EraseProof.Machine.Iface6.NoLimbsCex
import EraseProof.Machine.Iface6.NoShadowAx

/-!
# `noLimbs` at the binding sites of the traversal

`noLimbs t` says that no λ of the λ□ term `t` has the binder `limbs`. The machine encoding of
literals reserves this binder. This file treats the steps of the traversal that build a binder or
extend the λ□ environment:

* `noLimbs_mkLambda_run`, `noLimbs_mkLetIn_run`: a run of `mkLambda`/`mkLetIn` names its binder by
  `binderNameOf` (`fvar_to_name`), never `limbs`, and abstracts the body (`noLimbs_abstract`);
* `envNoLimbsB_cons_none`, `envNoLimbsB_cons_some`, `envNoLimbsB_addAxiom`: an axiom's entry has no
  body, a definition's entry has its body checked.

This file does not treat a whole run of the traversal.

Counterpart: none (the λ□ binder names of the machine encoding).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 Steps TravFrame

/-- A run of `fvar_to_name` returns `binderNameOf` of a local's name and keeps the state. -/
theorem fvar_to_name_ok {tc : TravCtx} {pc : PureCtx} {st st' : ErasureState} {ps ps' : PureState}
    {x : FVarId} {nm : BinderName}
    (h : (fvar_to_name (m := PureM) x).runPure st tc pc ps = .ok ((nm, st'), ps')) :
    ∃ n, nm = binderNameOf n ∧ st' = st ∧ ps' = ps := by
  cases hf : tc.locals.find? (·.fvarId == x) with
  | some l =>
    rw [fvar_to_name_run hf] at h
    cases h
    exact ⟨_, rfl, rfl, rfl⟩
  | none =>
    unfold fvar_to_name at h
    have hr : (read : EraseT PureM TravCtx).runPure st tc pc ps = .ok ((tc, st), ps) := rfl
    rw [runPure_bind, hr, ok_bind'] at h
    simp only [getOrFail, hf] at h
    cases h

/-- **`mkLambda` keeps `noLimbs`**: its binder is named by `binderNameOf`. Counterpart: none. -/
theorem noLimbs_mkLambda_run {tc : TravCtx} {pc : PureCtx} {st st' : ErasureState}
    {ps ps' : PureState} {x : FVarId} {body r : LBTerm}
    (h : (Erasure.mkLambda (m := PureM) x body).runPure st tc pc ps = .ok ((r, st'), ps')) :
    noLimbs r = noLimbs body := by
  unfold Erasure.mkLambda at h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨nm, st₁⟩, ps₁⟩, hn, h⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨n, rfl, -, -⟩ := fvar_to_name_ok hn
  cases h
  simp [noLimbs, isLimbs_binderNameOf, noLimbs_abstract]

/-- **`mkLetIn` keeps `noLimbs`**: its binder is named by `binderNameOf`. Counterpart: none. -/
theorem noLimbs_mkLetIn_run {tc : TravCtx} {pc : PureCtx} {st st' : ErasureState}
    {ps ps' : PureState} {x : FVarId} {val body r : LBTerm}
    (h : (mkLetIn (m := PureM) x val body).runPure st tc pc ps = .ok ((r, st'), ps')) :
    noLimbs r = (noLimbs val && noLimbs body) := by
  unfold mkLetIn at h
  rw [runPure_bind] at h
  obtain ⟨⟨⟨nm, st₁⟩, ps₁⟩, hn, h⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨n, rfl, -, -⟩ := fvar_to_name_ok hn
  cases h
  simp [noLimbs, noLimbs_abstract]

/-- An entry without a body keeps `envNoLimbsB`. Counterpart: none. -/
theorem envNoLimbsB_cons_none (kn : Kername) (L : GlobalDeclarations) :
    envNoLimbsB ((kn, .constantDecl ⟨none⟩) :: L) = envNoLimbsB L := by
  simp [envNoLimbsB]

/-- A definition's entry: its body and the rest. Counterpart: none. -/
theorem envNoLimbsB_cons_some (kn : Kername) (b : LBTerm) (L : GlobalDeclarations) :
    envNoLimbsB ((kn, .constantDecl ⟨some b⟩) :: L) = (noLimbs b && envNoLimbsB L) := by
  simp [envNoLimbsB]

/-- **`addAxiom` keeps `envNoLimbsB`**: the entry has no body. Counterpart: none. -/
theorem envNoLimbsB_addAxiom {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx}
    {ps ps' : PureState} {c : Name} (hnew : st.constants[c]? = none)
    (hrun : (addAxiom (m := PureM) c).runPure st tc pc ps = .ok (((), st'), ps')) :
    envNoLimbsB st'.gdecls = envNoLimbsB st.gdecls := by
  rw [addAxiom_run hnew] at hrun
  cases hrun
  exact envNoLimbsB_cons_none _ _

end EraseProof.Machine.Iface6
