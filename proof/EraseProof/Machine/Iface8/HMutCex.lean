import EraseProof.Machine.Iface7.KnAll
import EraseProof.Machine.Iface7.KnMut
import EraseProof.MachineEnv.Eval

/-!
# The axiom branch of `visitMutual` keeps `KnI`

`KnI` is the invariant for distinct kernames (`Iface7/KnFrame.lean`). It asks a registered constant
to have a kername that is no block name (`KnNotBlock`). `InvIn.visitMutual_axiomK`: a run of
`visitMutual` keeps `KnI` at a declared constant that takes the axiom branch (`AxBranch`) and whose
kername is no block name, when the kernames of the closure are injective.

The condition `KnNotBlock` excludes an inductive such as `Bool`: it has no value, so `visitMutual`
would take the axiom branch and register its name, which is also the name of its block. The
traversal does not run `visitMutual` on it, since an inductive is a type and the oracle erases it.

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Inst

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Iface7 EraseProof.Machine.Trav

/-- **The premise `hmut`** (the field of `NRPremisesF` … `NRPremisesK`). -/
def HMut (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Prop :=
  ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
    ∀ c st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
    st.constants[c]? = none →
    (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    KnI (evalEnvOf view cfg decls) st'

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

/-- **The runs of `visitExpr` at fuel `0` and `1` keep every invariant**: at fuel `1` every arm
runs at fuel `0`, where it fails. Counterpart: none. -/
theorem invIn_visitExpr_le_one : ∀ j ≤ 1, ∀ x, InvIn pc C I (visitExpr (m := PureM) j x) := by
  intro j hj x
  cases j with
  | zero => exact InvIn.visitExpr_zero
  | succ k =>
    obtain rfl : k = 0 := by omega
    exact InvIn.visitExpr_succ (fun _ _ _ => InvIn.visitApp_zero) (fun _ _ _ => InvIn.visitApp_zero)
      (fun _ _ _ _ => InvIn.visitProj_zero) (fun _ _ _ => InvIn.visitExpr_zero)
      (fun _ _ _ _ _ => InvIn.visitLambda_zero) (fun _ _ _ _ _ _ => InvIn.visitLet_zero)
      (fun _ _ => InvIn.visitLiteral_zero)

end

/-- The run of `visitMutual 1 Bool` from the empty state over the closure of `Nat.ble 1 2`
registers `Bool`. -/
def bleMutBoolB : Bool :=
  match (visitMutual (m := PureM) 1 ``Bool).runPure {} { «config» := cfgK } ⟨ble_decls, viewBle⟩ {} with
  | .ok ((_, s), _) => (s.constants[``Bool]?).isSome
  | .error _ => false

/-- `Bool` is a single inductive of the closure. -/
def boolBlockB : Bool :=
  match findDecl ble_decls ``Bool with
  | some (.inductInfo iv) => iv.all == [``Bool]
  | _ => false

/-- **`hmut` is false on the closure of `Nat.ble 1 2`** (kernel evaluation of `visitMutual 1 Bool`
from the empty state, which registers `Bool`, a block name). Counterpart: none. -/
theorem not_hmut_ble : ¬ HMut ble_decls viewBle cfgK := by
  intro h
  have hrun : bleMutBoolB = true := by decide +kernel
  have hb : boolBlockB = true := by decide +kernel
  unfold bleMutBoolB at hrun
  split at hrun
  · rename_i u s ps' heq
    have hK := h 1 invIn_visitExpr_le_one ``Bool {} { «config» := cfgK } {} s ps' rfl (knI_empty _)
      rfl (by cases u; exact heq)
    obtain ⟨kn, hkn⟩ := Option.isSome_iff_exists.1 hrun
    obtain ⟨-, -, hnb⟩ := hK.registered _ _ hkn
    unfold boolBlockB at hb
    split at hb
    · rename_i iv hiv
      have hall : iv.all = [``Bool] := by simpa using hb
      refine hnb iv ⟨_, (findDecl_eq_some hiv).1, rfl⟩ ?_
      unfold blockKername
      rw [hall]
      rfl
    · cases hb
  · cases hrun

/-- **The corrected premise `hmut`**: `HMut` at the constants that are no block name. The runs of
`visitConst` that the traversal reaches from the fragment are at such constants (an inductive's
name is a type, erased by the oracle; the missing lemma of the frame, A19). Counterpart: none. -/
def HMutA (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Prop :=
  ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
    ∀ c, KnNotBlock (evalEnvOf view cfg decls) c →
    ∀ st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
    st.constants[c]? = none →
    (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    KnI (evalEnvOf view cfg decls) st'

/-- `HMut` gives `HMutA`. -/
theorem hMutA_of_hMut {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (h : HMut decls view cfg) : HMutA decls view cfg :=
  fun i ih c _ st tc ps st' ps' hC hK hn hr => h i ih c st tc ps st' ps' hC hK hn hr

open EraseProof.Machine.Iface6 in
/-- **`visitMutual` at a constant of the closure that takes the axiom branch and is no block
name keeps `KnI`**.
Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.visitMutual_axiomK {pc : PureCtx} {cfg : ErasureConfig} {σ : EvalEnv}
    (hinj : KernameInj σ.decls) {fuel : Nat} {name : Name}
    (hax : AxBranch pc cfg name) (hc : (findDecl σ.decls name).isSome)
    (hnb : KnNotBlock σ name) (hal : Iface4.RegAlone σ name) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitMutual (m := PureM) (fuel + 1) name) := by
  have hadd := InvIn.addAxiom (pc := pc) (C := fun tc => tc.config = cfg) hinj hc hnb hal
  rw [Erasure.visitMutual]
  refine InvIn.read_bind fun tc hC => ?_
  dsimp only
  refine InvIn.bind_run InvIn.liftM fun o ho => ?_
  refine InvIn.bind_run (InvIn.getOrFail _ _) fun ci hci => ?_
  have hci' : ∃ ps ps', ((Backend.declInfo? (m := PureM) cfg name).run pc).run ps =
      .ok (some ci, ps') := by
    obtain ⟨st, tc', ps, st', ps', -, h⟩ := ho
    obtain ⟨-, ps₁, ps₁', h1⟩ := EraseProof.Machine.RunsP.liftM (tc := tc') (pc := pc) ⟨ps, ps', h⟩
    obtain ⟨st₂, tc₂, ps₂, st₂', ps₂', -, h2⟩ := hci
    obtain ⟨-, rfl⟩ := RegisterInd.HT.getOrFail (tc := tc₂) (pc := pc) (I := fun _ => True) o _
      st₂ ps₂ ci st₂' ps₂' trivial h2
    rw [hC] at h1
    exact ⟨_, _, h1⟩
  obtain ⟨ps₀, ps₀', hd⟩ := hci'
  obtain ⟨hlen, hval⟩ := hax ci ps₀ ps₀' hd
  clear ho hci hd
  refine InvIn.bind InvIn.liftM fun _ => InvIn.bind InvIn.liftM fun _ => ?_
  have hl1 : (ci.all.length == 1) = true := by simp [hlen]
  simp only [hl1, ↓reduceIte]
  refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
  · refine InvIn.bind InvIn.liftM fun _ => ?_
    refine InvIn.bind (InvIn.of_keepsCG (knI_reads σ) (Steps.KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩))
      fun _ => ?_
    refine InvIn.bind_run InvIn.liftM fun b hb => ?_
    have hb' := isExtern_of_run hb
    clear hb
    refine InvIn.read_bind fun tc' hC' => ?_
    split
    · exact InvIn.bind InvIn.liftM fun _ => hadd
    · exfalso
      rcases hval with h | ⟨h1, -⟩ <;> simp_all
    · exact InvIn.bind InvIn.liftM fun _ => hadd
    · exfalso
      rcases hval with h | ⟨-, h2⟩ <;> simp_all
  · refine InvIn.bind_run InvIn.liftM fun b hb => ?_
    have hb' := isExtern_of_run hb
    clear hb
    refine InvIn.read_bind fun tc' hC' => ?_
    split
    · exact InvIn.bind InvIn.liftM fun _ => hadd
    · exfalso
      rcases hval with h | ⟨h1, -⟩ <;> simp_all
    · exact InvIn.bind InvIn.liftM fun _ => hadd
    · exfalso
      rcases hval with h | ⟨-, h2⟩ <;> simp_all

end EraseProof.Machine.Iface8
