import EraseProof.Machine.Iface7.KnRec
import EraseProof.Machine.Iface6.ScopeT

/-!
# Pieces of the `visitMutual` sub-arm of `KnI`

`visitMutual` registers its constant as an axiom (no value, or `@[extern]` under
`preferAxiom`), or pushes the erasure of its value, or the members of a fixpoint block after
their bodies are visited. The pushes need the constant unregistered after the visit of the
bodies, which is the acyclicity of the program's order (not proved here). The pieces here:

* `knNotBlock_of_emits`: a declaration of the closure that emits a constant is no block name
  (`BlockNamesInj`);
* `InvIn.addAxiomE`: registering such a declaration as an axiom keeps `KnI`;
* `InvIn.visitMutual_axiom`: `visitMutual` at a constant that takes the axiom branch
  (`AxBranch`) keeps `KnI`.

Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6

/-- **A declaration of the closure that emits a constant is no block name** (`BlockNamesInj`).
Counterpart: none. -/
theorem knNotBlock_of_emits {σ : EvalEnv} (hbn : BlockNamesInj σ.decls) {ci : ConstantInfo}
    (hci : ci ∈ σ.decls) (he : EmitsConst ci = true) : KnNotBlock σ ci.name := by
  intro iv hiv
  exact (hbn iv iv hiv hiv).2 ci hci he

/-- **Registering a declaration of the closure that emits a constant as an axiom keeps `KnI`**
(`InvIn.addAxiom` with `knNotBlock_of_emits`). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.addAxiomE {pc : PureCtx} {C : TravCtx → Prop} {σ : EvalEnv}
    (hinj : KernameInj σ.decls) (hbn : BlockNamesInj σ.decls) {c : Name} {ci : ConstantInfo}
    (hc : findDecl σ.decls c = some ci) (he : EmitsConst ci = true) (hal : RegAlone σ c) :
    InvIn pc C (KnI σ) (Erasure.addAxiom (m := PureM) c) := by
  have hmem := (findDecl_eq_some hc).1
  have hn : ci.name = c := (findDecl_eq_some hc).2
  have hnb := knNotBlock_of_emits hbn hmem he
  rw [hn] at hnb
  exact InvIn.addAxiom hinj (by rw [hc]; rfl) hnb hal

/-- A constant that takes the axiom branch of `visitMutual` is alone in its block. -/
theorem regAlone_of_axBranch {pc : PureCtx} {cfg : ErasureConfig} {σ : EvalEnv} (hdecls : pc.decls = σ.decls)
    {c : Name} (hax : AxBranch pc cfg c) : RegAlone σ c := by
  refine .inr (.inr fun d hd => ?_)
  have := (hax (TravFrame.declView pc.view cfg (.defnInfo d)) ⟨0⟩ ⟨0⟩ (by
    show Except.ok ((findConst pc.decls c).map (TravFrame.declView pc.view cfg), _) = _
    rw [hdecls, show findConst σ.decls c = findDecl σ.decls c from rfl, hd]
    rfl)).1
  rwa [(TravFrame.declView_name_all pc.view cfg _).2] at this

/-- **`visitMutual` at a constant that takes the axiom branch keeps `KnI`**, for a declaration of
the closure that emits a constant (with `InvIn.addAxiomE` at the end). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.visitMutual_axiom {pc : PureCtx} {cfg : ErasureConfig} {σ : EvalEnv}
    (hinj : KernameInj σ.decls) (hbn : BlockNamesInj σ.decls) {fuel : Nat} {name : Name}
    (hax : AxBranch pc cfg name) {ci₀ : ConstantInfo} (hc : findDecl σ.decls name = some ci₀)
    (he : EmitsConst ci₀ = true) (hal : RegAlone σ name) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitMutual (m := PureM) (fuel + 1) name) := by
  have hadd := InvIn.addAxiomE (pc := pc) (C := fun tc => tc.config = cfg) hinj hbn hc he hal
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

end EraseProof.Machine.Iface7
