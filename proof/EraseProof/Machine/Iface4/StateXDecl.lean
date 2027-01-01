import EraseProof.Machine.Iface4.StateXNat

/-!
# The start of the run over `StateOKMX`

`StateOKMX.empty`, `declare_okX`: `StateOKM.empty` and `declare_okM`
(`Trav/M/State.lean`) for `StateOKMX`: `declareNatMachineDeps` keeps `StateOKMX` when the closure
declares the four operations as λ□ axioms (`AxDeclOKM`), so the traversal over `StateOKMX`
starts from the state after it.

Counterpart: the `ConstantDecl` and `InductiveDecl` steps of MetaRocq's `erase_global_deps`
(`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM ErasesDeclM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open StateLemmas Steps EraseProof.Machine.Iface4

theorem StateOKMX.empty {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} :
    StateOKMX E B σ {} where
  registered c kn h := by simp at h
  inductives T r h := by simp at h
  entries _ h := nomatch h
  whole T r h := by simp at h
  closed _ _ _ h := nomatch h
  blocks := .empty

/-- The four operations of `natAxNames` are not `Nat.rec`. -/
theorem natAx_ne_rec {n : Name} (hn : n ∈ natAxNames) : n ≠ ``Nat.rec := by
  simp only [natAxNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx}

/-- **`declareNatMachineDeps` keeps `StateOKMX`** and grows the λ□ environment freshly,
when the closure declares the four operations as λ□ axioms (`AxDeclOKM`); under `.machine` it
declares `Bool`'s block, and `Decidable`'s if the closure has it. -/
theorem declare_okX {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ) (hok : StateOKMX E B σ s)
    (h : RunsP tc pc (declareNatMachineDeps (m := PureM)) s u s') :
    StateOKMX E B σ s' ∧ LenvExt s.gdecls s'.gdecls := by
  have hfd : ∀ {n : Name} {ci : ConstantInfo}, findConst pc.decls n = some ci →
      findDecl σ.decls n = some ci := fun h => by rw [← hdecls]; exact h
  have hiv : ∀ {n : Name} {iv : InductiveVal}, findConst pc.decls n = some (.inductInfo iv) →
      findDecl σ.decls iv.name = some (.inductInfo iv) := fun {n iv} h => by
    have h' := hfd h
    have hn : iv.name = _ := (findDecl_eq_some h').2
    rw [hn]
    exact h'
  have hA : ∀ n ∈ natAxNames, ∀ {s₁ u₁ s₂}, StateOKMX E B σ s₁ →
      RunsP tc pc (ensureAxiom (m := PureM) n) s₁ u₁ s₂ →
      StateOKMX E B σ s₂ ∧ LenvExt s₁.gdecls s₂.gdecls :=
    fun n hn _ _ _ hok h => ensureAxiom_okX hok hinj (natAx_ne_rec hn) (.inl hn) (hax n hn) h
  unfold declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  swap
  · obtain ⟨-, rfl⟩ := k1.pure
    exact ⟨hok, Steps.LenvExt.refl⟩
  obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.read
  split at k2
  · obtain ⟨u1, s3, h3, k3⟩ := k2.bind
    obtain ⟨o3, e3⟩ := hA _ (by simp [natAxNames]) hok h3
    obtain ⟨u2, s4, h4, k4⟩ := k3.bind
    obtain ⟨o4, e4⟩ := hA _ (by simp [natAxNames]) o3 h4
    dsimp only at k4
    suffices H : StateOKMX E B σ s' ∧ LenvExt s4.gdecls s'.gdecls from
      ⟨H.1, Steps.LenvExt.trans e3 (Steps.LenvExt.trans e4 H.2)⟩
    obtain ⟨u3, s5, h5, k5⟩ := k4.bind
    obtain ⟨o5, e5⟩ := hA _ (by simp [natAxNames]) o4 h5
    obtain ⟨u4, s6, h6, k6⟩ := k5.bind
    obtain ⟨o6, e6⟩ := hA _ (by simp [natAxNames]) o5 h6
    obtain ⟨ci, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, hci⟩ := h7.getConst
    split at k7
    · rename_i bool
      obtain ⟨u5, s8, h8, k8⟩ := k7.bind
      obtain ⟨r1, h8'⟩ := h8.discard
      obtain ⟨o8, e8⟩ := register_okX henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okX henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact ⟨o9, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 (Steps.LenvExt.trans e8 e9))⟩
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact ⟨o8, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 e8)⟩
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h
  · dsimp only at k2
    obtain ⟨u3, s5, h5, k5⟩ := k2.bind
    obtain ⟨o5, e5⟩ := hA _ (by simp [natAxNames]) hok h5
    obtain ⟨u4, s6, h6, k6⟩ := k5.bind
    obtain ⟨o6, e6⟩ := hA _ (by simp [natAxNames]) o5 h6
    obtain ⟨ci, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, hci⟩ := h7.getConst
    split at k7
    · rename_i bool
      obtain ⟨u5, s8, h8, k8⟩ := k7.bind
      obtain ⟨r1, h8'⟩ := h8.discard
      obtain ⟨o8, e8⟩ := register_okX henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okX henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact ⟨o9, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 (Steps.LenvExt.trans e8 e9))⟩
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact ⟨o8, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 e8)⟩
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h

end

end EraseProof.Machine.Trav.M
