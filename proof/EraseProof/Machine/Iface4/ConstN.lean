import EraseProof.Machine.Iface4.StateXDecl
import EraseProof.Machine.Trav.M.App

/-!
# Registered constants, and the specification of `visitMutual`

* `StateOKMX.kername`: in a state with the invariant `StateOKMX`, a registered constant is registered
  with its own kername, and its λ□ constant has erased dependencies (`ErasesDepsMR`), given that its
  kername differs from that of `Nat.rec` when it is another constant (`toKername` is not proved
  injective; the premise is decided at a concrete name);
* `MutualSpecN`: the statement about `visitMutual` that the induction on the traversal uses: a
  successful run on a constant that is not registered keeps `StateOKMX`, extends the λ□ environment
  and registers the constant. This file only defines it.

Counterpart: the `tConst` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`) and
MetaRocq's `erase_global_erases_deps` (`MR E/ErasureFunctionProperties.v:172`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **The λ□ constant of a registered constant over `StateOKMX`**: its kername is its own and its dependencies are erased by `ErasesDepsMR`,
when its kername is not that of `Nat.rec` unless it is `Nat.rec`.
Counterpart: the `tConst` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem StateOKMX.kername {st : ErasureState} {c : Name} {kn : Kername}
    (hok : StateOKMX E B σ st) (h : st.constants[c]? = some kn)
    (hkn : c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) :
    kn = toKername c ∧ ErasesDepsMR E B σ st.gdecls (.const kn) := by
  obtain ⟨rfl, ci, cb, hf, -, hl, hd, hb⟩ := hok.registered c kn h
  rcases hd with ⟨hne, hd⟩ | ⟨rfl, hd⟩
  · exact ⟨rfl, .const hf hl hd hb (hkn hne)⟩
  · exact ⟨rfl, hd⟩

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The specification of `visitMutual` over `StateOKMX`**: a successful run from a state
with `StateOKMX` in which `c` is not registered ends in a state with `StateOKMX` that extends the
λ□ environment and registers `c`. Counterpart: MetaRocq's `erase_global_deps`
(`MR E/ErasureFunction.v:1602`) with MetaRocq's `erase_global_erases_deps`
(`MR E/ErasureFunctionProperties.v:172`). -/
def MutualSpecN (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (fuel : Nat) (c : Name) : Prop :=
  ∀ ⦃st : ErasureState⦄ ⦃tc : TravCtx⦄ ⦃ps : PureState⦄ ⦃st' : ErasureState⦄ ⦃ps' : PureState⦄,
    tc.config = cfg → StateOKMX E B (evalEnvOf view cfg decls) st → st.constants[c]? = none →
    (visitMutual (m := PureM) fuel c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ ∃ kn, st'.constants[c]? = some kn

/-- **The constant step over `StateOKMX`** (`visitConstM_specI` at the corrected
relation): from `MutualSpecN` at the fuels up to `j`, a successful run of `visitConst j` on a
constant that is no fix variable returns its `tConst`, with dependencies erased by
`ErasesDepsMR`, keeps `StateOKMX`, extends the λ□ environment and does not decrease the counter.
Counterpart: the `tConst` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tConst` (`MR E/Extract.v:104`). -/
theorem visitConst_specN {j : Nat} {c : Name} {us : List Level}
    (ihM : ∀ m ≤ j, MutualSpecN E B view cfg decls m c)
    (hkn : c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec)
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (hcfg : tc.config = cfg) (hfx : (tc.fixvars.bind fun m => m[c]?) = none)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConst (m := PureM) j (.const c us)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    r = .const (toKername c) ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  cases j with
  | zero => rw [visitConst] at hrun; cases hrun
  | succ i =>
  rw [visitConst] at hrun
  rw [runPure_read_bind] at hrun
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [get_constant_kername] at hk; cases hk
  | succ h =>
  obtain ⟨hcase, huniq⟩ := get_constant_kername_ok hk
  rcases hcase with ⟨hreg, rfl, rfl⟩ | ⟨hnew, hmut⟩
  · obtain ⟨rfl, hdeps⟩ := StateOKMX.kername hok hreg hkn
    exact ⟨rfl, hdeps, hok, LenvExt.refl, Nat.le_refl _⟩
  · obtain ⟨hok', hx, hn, kn', hkn'⟩ := ihM h (by omega) hcfg hok hnew hmut
    cases huniq kn' hkn'
    obtain ⟨rfl, hdeps⟩ := StateOKMX.kername hok' hkn' hkn
    exact ⟨rfl, hdeps, hok', hx, hn⟩

end

end EraseProof.Machine.Iface4
