import EraseProof.Machine.Iface4.StateXReg
import EraseProof.Machine.Trav.M.Mutual

/-!
# Registering a constant as a λ□ axiom

* `StateOKMX.congr`: the state invariant `StateOKMX` reads only the registered constants and inductive
  types and the λ□ environment;
* `addAxiom_okX`: `addAxiom` registers a constant without value, or a remapped one, with an empty body
  and keeps `StateOKMX`. The constant is not `Nat.rec`, whose registration is `addNatRecMachine`'s
  (`StateXNat.lean`).

The branches of `visitMutual` that register a body are not treated in this file.

Counterpart: the `None` case of MetaRocq's `erase_constant_body` (`MR E/ErasureFunction.v:1309`); the
remapped case of MetaRocq's `erases_constant_body`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- `StateOKMX` reads only the registered constants and inductive types and the λ□ environment.
Counterpart: none. -/
theorem StateOKMX.congr {st st' : ErasureState} (h : StateOKMX E B σ st)
    (hc : st'.constants = st.constants) (hi : st'.inductives = st.inductives)
    (hg : st'.gdecls = st.gdecls) : StateOKMX E B σ st' := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  exact ⟨⟨by rw [hc, hg]; exact h1, by rw [hi, hg]; exact h2, by rw [hc, hi, hg]; exact h3,
    by rw [hi]; exact h4, by rw [hg]; exact h5⟩, h6.congr hc⟩

/-- **`addAxiom` over `StateOKMX`**: on an
unregistered constant of the closure other than `Nat.rec` that has no value or is remapped, it
registers the constant with an empty body, keeps `StateOKMX`, and extends the λ□ environment.
Counterpart: the `None` case of MetaRocq's `erase_constant_body` (`MR E/ErasureFunction.v:1309`); the
remapped case of MetaRocq's `erases_constant_body`. -/
theorem addAxiom_okX {st : ErasureState} {tc : TravCtx} {pc : PureCtx} {ps : PureState} {c : Name}
    {ci : ConstantInfo} (hok : StateOKMX E B σ st) (hinj : KernameInj σ.decls)
    (hc : findDecl σ.decls c = some ci) (hnb : KnNotBlock σ c)
    (hnew : st.constants[c]? = none) (hcr : c ≠ ``Nat.rec) (hal : ci.all.length = 1)
    (hax : ci.value? (allowOpaque := true) = none ∨ σ.axiomatized ci = true) :
    ∃ st', (addAxiom (m := PureM) c).runPure st tc pc ps = .ok (((), st'), ps) ∧
      st'.constants = st.constants.insert c (toKername c) ∧
      StateOKMX E B σ st' ∧ LenvExt st.gdecls st'.gdecls := by
  have hd : ErasesDeclMR E B σ ci ⟨none⟩ := by
    unfold ErasesDeclMR
    split
    · rfl
    · rename_i hv
      rcases hax with hax | hax
      · rw [hax] at hv
        cases hv
      · exact .inl ⟨hax, rfl⟩
  have hmem : ¬ c ∈ st.constants := by
    rw [Erasure.AssocMap.mem_iff_isSome_getElem?, hnew]
    exact Bool.false_ne_true
  refine ⟨_, ?_, rfl,
    Trav.M.StateOKMX.register hok hinj hc hnb hnew hcr (.of_eq hc hal) hd fun b hb => nomatch hb⟩
  simp only [EraseT.runPure, addAxiom, Erasure.AssocMap.contains_iff_mem, StateT.run_bind,
    StateT.run_get, pure_bind, hmem, ↓reduceIte, StateT.run_modify, ReaderT.run_pure,
    StateT.run_pure]
  rfl

end

end EraseProof.Machine.Iface4
