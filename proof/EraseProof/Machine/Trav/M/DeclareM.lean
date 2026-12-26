import EraseProof.Machine.Trav.M.State

/-!
# `declareNatMachineDeps` declares `Bool`, with the `.machine` invariant

`declare_boolM`, `declare_decM`: the forms of `declare_bool`, `declare_dec` (`Trav/Declare.lean`)
for the invariant of the traversal's state and `AxDeclOKM`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open EraseProof.Machine.Trav

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx}

/-- **`declareNatMachineDeps` declares `Bool`** at `.machine` (`declare_bool` with the
`.machine` state invariant): after it the λ□ environment holds the
erasure of `Bool`'s block (`ErasesInd`). -/
theorem declare_boolM {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ) (hok : StateOKM E B σ s)
    (hm : tc.config.nat = .machine)
    (h : RunsP tc pc (declareNatMachineDeps (m := PureM)) s u s') :
    ErasesInd E B σ s'.gdecls ``Bool := by
  have hfd : ∀ {n : Name} {ci : ConstantInfo}, findConst pc.decls n = some ci →
      findDecl σ.decls n = some ci := fun h => by rw [← hdecls]; exact h
  have hiv : ∀ {n : Name} {iv : InductiveVal}, findConst pc.decls n = some (.inductInfo iv) →
      findDecl σ.decls iv.name = some (.inductInfo iv) := fun {n iv} h => by
    have h' := hfd h
    have hn : iv.name = _ := (findDecl_eq_some h').2
    rw [hn]
    exact h'
  have hA : ∀ n ∈ natAxNames, ∀ {s₁ u₁ s₂}, StateOKM E B σ s₁ →
      RunsP tc pc (ensureAxiom (m := PureM) n) s₁ u₁ s₂ →
      StateOKM E B σ s₂ ∧ LenvExt s₁.gdecls s₂.gdecls :=
    fun n hn _ _ _ hok h => ensureAxiom_okM hok hinj (hax n hn) h
  unfold declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  swap
  · rename_i hnm
    exact absurd (by rw [hm]; rfl) hnm
  obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.read
  split at k2
  · obtain ⟨u1, s3, h3, k3⟩ := k2.bind
    obtain ⟨o3, e3⟩ := hA _ (by simp [natAxNames]) hok h3
    obtain ⟨u2, s4, h4, k4⟩ := k3.bind
    obtain ⟨o4, e4⟩ := hA _ (by simp [natAxNames]) o3 h4
    dsimp only at k4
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
      obtain ⟨o8, e8⟩ := register_okM henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      have hEI8 : ErasesInd E B σ s8.gdecls ``Bool := by
        obtain ⟨ps8, ps8', hr8⟩ := h8'
        have hmem := Steps.register_inductive_mem henv hsub hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph (hiv hci) hr8
        have hbn' : bool.name = ``Bool := (findDecl_eq_some (hfd hci)).2
        have := (o8.inductives _ _ hmem).2.1
        rwa [hbn'] at this
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okM henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact StateLemmas.ErasesInd.ext e9 hEI8
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact hEI8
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
      obtain ⟨o8, e8⟩ := register_okM henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      have hEI8 : ErasesInd E B σ s8.gdecls ``Bool := by
        obtain ⟨ps8, ps8', hr8⟩ := h8'
        have hmem := Steps.register_inductive_mem henv hsub hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph (hiv hci) hr8
        have hbn' : bool.name = ``Bool := (findDecl_eq_some (hfd hci)).2
        have := (o8.inductives _ _ hmem).2.1
        rwa [hbn'] at this
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okM henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact StateLemmas.ErasesInd.ext e9 hEI8
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact hEI8
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h

/-- **`declareNatMachineDeps` declares `Decidable`** at `.machine` when the closure has it: after it
the λ□ environment holds the erasure of `Decidable`'s block (`ErasesInd`). -/
theorem declare_decM {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ) (hok : StateOKM E B σ s)
    (hm : tc.config.nat = .machine) {dec₀ : InductiveVal}
    (hdec : findConst pc.decls ``Decidable = some (.inductInfo dec₀))
    (h : RunsP tc pc (declareNatMachineDeps (m := PureM)) s u s') :
    ErasesInd E B σ s'.gdecls ``Decidable := by
  have hfd : ∀ {n : Name} {ci : ConstantInfo}, findConst pc.decls n = some ci →
      findDecl σ.decls n = some ci := fun h => by rw [← hdecls]; exact h
  have hiv : ∀ {n : Name} {iv : InductiveVal}, findConst pc.decls n = some (.inductInfo iv) →
      findDecl σ.decls iv.name = some (.inductInfo iv) := fun {n iv} h => by
    have h' := hfd h
    have hn : iv.name = _ := (findDecl_eq_some h').2
    rw [hn]
    exact h'
  have hA : ∀ n ∈ natAxNames, ∀ {s₁ u₁ s₂}, StateOKM E B σ s₁ →
      RunsP tc pc (ensureAxiom (m := PureM) n) s₁ u₁ s₂ →
      StateOKM E B σ s₂ ∧ LenvExt s₁.gdecls s₂.gdecls :=
    fun n hn _ _ _ hok h => ensureAxiom_okM hok hinj (hax n hn) h
  unfold declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  swap
  · rename_i hnm
    exact absurd (by rw [hm]; rfl) hnm
  obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.read
  split at k2
  · obtain ⟨u1, s3, h3, k3⟩ := k2.bind
    obtain ⟨o3, e3⟩ := hA _ (by simp [natAxNames]) hok h3
    obtain ⟨u2, s4, h4, k4⟩ := k3.bind
    obtain ⟨o4, e4⟩ := hA _ (by simp [natAxNames]) o3 h4
    dsimp only at k4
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
      obtain ⟨o8, e8⟩ := register_okM henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      have hEI8 : ErasesInd E B σ s8.gdecls ``Bool := by
        obtain ⟨ps8, ps8', hr8⟩ := h8'
        have hmem := Steps.register_inductive_mem henv hsub hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph (hiv hci) hr8
        have hbn' : bool.name = ``Bool := (findDecl_eq_some (hfd hci)).2
        have := (o8.inductives _ _ hmem).2.1
        rwa [hbn'] at this
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okM henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        obtain ⟨ps9, ps9', hr9⟩ := k9'
        have hmem := Steps.register_inductive_mem henv hsub hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph (hiv hdec) hr9
        have hdn : dec.name = ``Decidable := (findDecl_eq_some (hfd hdec)).2
        have := (o9.inductives _ _ hmem).2.1
        rwa [hdn] at this
      · rename_i hnd
        exact absurd hdec (by simpa using hnd dec₀)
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
      obtain ⟨o8, e8⟩ := register_okM henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      have hEI8 : ErasesInd E B σ s8.gdecls ``Bool := by
        obtain ⟨ps8, ps8', hr8⟩ := h8'
        have hmem := Steps.register_inductive_mem henv hsub hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph (hiv hci) hr8
        have hbn' : bool.name = ``Bool := (findDecl_eq_some (hfd hci)).2
        have := (o8.inductives _ _ hmem).2.1
        rwa [hbn'] at this
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okM henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        obtain ⟨ps9, ps9', hr9⟩ := k9'
        have hmem := Steps.register_inductive_mem henv hsub hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph (hiv hdec) hr9
        have hdn : dec.name = ``Decidable := (findDecl_eq_some (hfd hdec)).2
        have := (o9.inductives _ _ hmem).2.1
        rwa [hdn] at this
      · rename_i hnd
        exact absurd hdec (by simpa using hnd dec₀)
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h

end EraseProof.Machine.Trav.M
