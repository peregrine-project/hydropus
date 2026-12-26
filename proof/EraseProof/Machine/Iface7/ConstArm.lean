import EraseProof.Machine.Iface7.ResConstApp

/-!
# The constant step in the two frames

`visitConst` returns a fix variable or the kername of the constant, after `get_constant_kername`
has run `visitMutual` on a constant the state does not register. So the constant step keeps an
invariant when the runs of `visitMutual` from states without the constant do:

* `InvIn.visitConstI`: for any invariant;
* `ResIn.visitConstNL`: for the result frame of `noLimbs`: the result `.fvar` or `.const`
  has no λ, and `NoLimbsI` is what `visitMutual` keeps.

Both theorems have the fact about `visitMutual` as a premise.

Counterpart: the `tConst` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop}

/-- **The constant step keeps an invariant that the runs of `visitMutual` keep** from the
states that do not register the constant. Counterpart: the `tConst` case of MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConstI {I : ErasureState → Prop} {j : Nat} {c : Name} {us : List Level}
    (hM : ∀ i, i + 2 ≤ j → ∀ st tc ps st' ps', C tc → I st → st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc pc ps = .ok (((), st'), ps') → I st') :
    InvIn pc C I (Erasure.visitConst (m := PureM) j (.const c us)) := by
  intro st tc ps r st' ps' hC hs hrun
  cases j with
  | zero => rw [Erasure.visitConst] at hrun; cases hrun
  | succ i =>
  rw [Erasure.visitConst] at hrun
  rw [runPure_read_bind] at hrun
  cases hfx : (tc.fixvars.bind fun m => m[c]?) with
  | some id =>
    rw [hfx] at hrun
    dsimp only at hrun
    cases hrun
    exact hs
  | none =>
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [Erasure.get_constant_kername] at hk; cases hk
  | succ i =>
  rcases (get_constant_kername_ok hk).1 with ⟨-, rfl, -⟩ | ⟨hn, hv⟩
  · exact hs
  · exact hM i (by omega) _ _ _ _ _ hC hs hn hv

/-- **The constant step returns a term without a λ named `limbs`** and keeps `NoLimbsI` when
the runs of `visitMutual` keep `NoLimbsI`. Counterpart: none. -/
theorem ResIn.visitConstNL {j : Nat} {c : Name} {us : List Level}
    (hM : ∀ i, i + 2 ≤ j → ∀ st tc ps st' ps', C tc → NoLimbsI st → st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc pc ps = .ok (((), st'), ps') → NoLimbsI st') :
    ResIn pc C NoLimbsI (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) j (.const c us)) := by
  intro st tc ps r st' ps' hC hs hrun
  refine ⟨?_, InvIn.visitConstI hM st tc ps r st' ps' hC hs hrun⟩
  cases j with
  | zero => rw [Erasure.visitConst] at hrun; cases hrun
  | succ i =>
  rw [Erasure.visitConst] at hrun
  rw [runPure_read_bind] at hrun
  cases hfx : (tc.fixvars.bind fun m => m[c]?) with
  | some id =>
    rw [hfx] at hrun
    dsimp only at hrun
    cases hrun
    rfl
  | none =>
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  rfl

end

end EraseProof.Machine.Iface7
