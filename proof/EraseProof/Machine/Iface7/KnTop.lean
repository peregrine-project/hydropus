import EraseProof.Machine.Iface7.KnFrame
import EraseProof.Machine.Iface6.NoShadowDecl

/-!
# `NoShadow` of the eraser's output from the invariant frame

`noShadow_of_visitG` asks that the visit keep the kernames distinct (`KnNodup`) from the state the
declare phase leaves. With the frame of `KnFrame.lean`:

* `knI_of_stateOKMX`: a state with `StateOKMX` and distinct kernames satisfies `KnI` (the name
  parts of `StateOKMX`'s fields);
* `noShadow_of_invIn`: `NoShadow` of the output from the
  frame statement `InvIn … (KnI σ) (visitExpr travFuel e)` at the configuration's contexts: the
  declare phase leaves a `StateOKMX` state (`declare_okX`) with distinct kernames
  (`knNodup_declare`), hence `KnI`, which the visit keeps.

The frame statement itself is a premise here; `Iface8/KnAllI.lean` proves it under further
conditions (`InvIn.visitExpr_allKE`).

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **`StateOKMX` with distinct kernames gives `KnI`.** Counterpart: none. -/
theorem knI_of_stateOKMX {σ : EvalEnv} {st : ErasureState} (hok : StateOKMX E B σ st)
    (hn : KnNodup st.gdecls) : KnI σ st where
  nodup := hn
  entries := hok.entries
  registered c kn hc := by
    obtain ⟨hk, ci, cb, hf, hnb, -⟩ := hok.registered c kn hc
    exact ⟨hk, by rw [hf]; rfl, hnb⟩
  inductives T r hT := by
    obtain ⟨hid, -, iv, hfT, -⟩ := hok.inductives T r hT
    refine ⟨iv, hfT, ?_⟩
    unfold IndIdOf at hid
    rw [hfT] at hid
    obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 hid
    rw [← hj]
    rfl
  whole T r hT iv hfT n hn' := by
    obtain ⟨r', hr'⟩ := hok.whole T r hT iv hfT n hn'
    rw [hr']
    rfl
  blocks := hok.blocks

/-- **`NoShadow` of the eraser's output from the invariant frame of the visit**: it
holds when every run of `visitExpr travFuel e` at the configuration's
contexts keeps `KnI`. Counterpart: MetaRocq's `fresh_global`
(`MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_invIn {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {e : Lean.Expr} (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hI : InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (visitExpr (m := PureM) travFuel e)) :
    ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv := by
  refine noShadow_of_visitG hG hm hpa hirr ?_
  intro u st₁ t st' hd hk hv
  have hok₁ := (declare_okX (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKMX.empty hd).1
  obtain ⟨ps, ps', hv'⟩ := hv
  exact (hI _ _ _ _ _ _ rfl (knI_of_stateOKMX hok₁ hk) hv').nodup

end

end EraseProof.Machine.Iface7
