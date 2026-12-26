import EraseProof.Machine.Trav.M.Mutual
import EraseProof.Machine.Trav.KeepsAx
import EraseProof.Machine.Trav.M.App

/-!
# Registrations are kept

The pieces of the registration invariant that need no change of
the `.machine` induction's statements:

* `GrowsM.keepReg`: a constant registered in the start state of a run is registered, with the
  same kername, in its end state: its λ□ entry stays (`LenvExt`), and an unregistered constant has
  no entry (a clause of the invariant of the traversal's state).
* `visitConstM_reg`: `visitConst` on a registered constant that is no fix variable returns the λ□
  constant of its kername and keeps the state (the registered branch of `get_constant_kername`).

With them, an invariant "the operations of `natMachineDeps` are registered" passes from the start
state of a run to every intermediate state, and the `Nat.succ` branch's `visitConst` on `Nat.add`
returns `.const (toKername Nat.add)` without a scope premise.

Counterpart: `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`), the
environment only grows.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **Registrations are kept by every run** (`GrowsM`). -/
theorem GrowsM.keepReg {S : Name → Prop} {st st' : ErasureState} {ps ps' : PureState}
    (hok : StateOKM E B σ st) (h : GrowsM E B σ S st st' ps ps') (hinj : KernameInj σ.decls)
    {c : Name} {kn : Kername} (hreg : st.constants[c]? = some kn) :
    st'.constants[c]? = some (toKername c) := by
  obtain ⟨rfl, ci, cb, hci, hnb, hl, -⟩ := hok.registered c kn hreg
  have hl' := lookupConst_of_lenvExt h.ext hl
  cases hc' : st'.constants[c]? with
  | none =>
    have hf := StateOKM.fresh h.inv hinj hci hnb hc'
    unfold lookupConst at hl'
    rw [hf] at hl'
    cases hl'
  | some kn' =>
    obtain ⟨rfl, -⟩ := h.inv.registered c kn' hc'
    rfl

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`visitConst` on a registered constant** that is no fix variable: the λ□ constant of its
kername, the state kept. -/
theorem visitConstM_reg {j : Nat} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r : LBTerm} {c : Name} {us : List Level} {kn : Kername}
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hfx : (tc.fixvars.bind fun m => m[c]?) = none) (hreg : st.constants[c]? = some kn)
    (hrun : (visitConst (m := PureM) j (.const c us)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    r = .const (toKername c) ∧ st' = st ∧ ps' = ps ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls r := by
  cases j with
  | zero => rw [visitConst] at hrun; cases hrun
  | succ i =>
  rw [visitConst] at hrun
  rw [runPure_read_bind] at hrun
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn₁, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [get_constant_kername] at hk; cases hk
  | succ h =>
  obtain ⟨hcase, huniq⟩ := get_constant_kername_ok hk
  rcases hcase with ⟨hreg', rfl, rfl⟩ | ⟨hnew, -⟩
  · obtain ⟨rfl, hdeps⟩ := StateOKM.kername hok hreg'
    exact ⟨rfl, rfl, rfl, hdeps⟩
  · rw [hreg] at hnew
    cases hnew

end

end EraseProof.Machine.Trav.M
