import EraseProof.Machine.Trav.KeepsAx
import EraseProof.Machine.Trav.ToMP

/-!
# The state invariant after `declareNatMachineDeps`

`erasePureD` runs `declareNatMachineDeps` (the axioms `Nat.add`, `Nat.shiftLeft`, `Nat.beq`,
`Nat.sub`, the inductives `Bool` and `Decidable`) before the traversal. When the closure declares
the four operations with entries that erase to λ□ axioms (`AxDeclOK`: a Lean axiom, or an
`@[extern]` definition under `extern := .preferAxiom`), the state after the declarations keeps the
invariant `StateOK` of the `.peano` proof and the λ□ environment grows freshly (`declare_ok`), so
the induction of that proof can start from it.

Counterpart: the `ConstantDecl` and `InductiveDecl` steps of `erase_global_deps`
(`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx}

/-- **The four operations are declared as λ□ axioms by the closure**: each is a declaration of
the closure whose λ□ axiom erases it (the erasure relation on declarations, with no body) and whose kername is no block
name. -/
def AxDeclOK (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) : Prop :=
  ∀ n ∈ natAxNames, ∃ ci, findDecl σ.decls n = some ci ∧ ErasesDecl E B σ ci ⟨none⟩ ∧
    KnNotBlock σ n

theorem ensureAxiom_ok {n : Name} {s u s'} (hok : StateOK E B σ s) (hinj : KernameInj σ.decls)
    (hn : ∃ ci, findDecl σ.decls n = some ci ∧ ErasesDecl E B σ ci ⟨none⟩ ∧ KnNotBlock σ n)
    (h : RunsP tc pc (ensureAxiom (m := PureM) n) s u s') :
    StateOK E B σ s' ∧ LenvExt s.gdecls s'.gdecls := by
  obtain ⟨ci, hc, hd, hnb⟩ := hn
  unfold ensureAxiom at h
  obtain ⟨st, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  cases hcn : s1.constants.contains n
  · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at k1
    unfold addAxiom at k1
    obtain ⟨st, s2, h2, k2⟩ := k1.bind
    obtain ⟨rfl, rfl⟩ := h2.get
    simp only [hcn, Bool.false_eq_true, ↓reduceIte] at k2
    have := k2.modify
    subst this
    have hnew : s2.constants[n]? = none := by
      rw [AssocMap.contains_eq_isSome_getElem?] at hcn
      exact Option.not_isSome_iff_eq_none.1 (by rw [hcn]; decide)
    exact StateOK.register hok hinj hc hnb hnew hd (fun b hb => by cases hb) hd.alone_of_none
  · simp only [hcn, ↓reduceIte] at k1
    obtain ⟨-, rfl⟩ := k1.pure
    exact ⟨hok, Steps.LenvExt.refl⟩

theorem register_ok {P : List ConstantInfo} {iv : InductiveVal} {s r s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hok : StateOK E B σ s)
    (hdecls : pc.decls = σ.decls) (hirr : tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    (h : RunsP tc pc (register_inductive (m := PureM) iv) s r s') :
    StateOK E B σ s' ∧ LenvExt s.gdecls s'.gdecls := by
  obtain ⟨ps, ps', hr⟩ := h
  obtain ⟨h1, h2, -⟩ := EraseProof.register_inductive_ok henv hE hsub hok hdecls hirr hph hbn hiv hr
  exact ⟨h1, h2⟩

/-- **`declareNatMachineDeps` keeps the state invariant** and grows the λ□ environment freshly,
when the closure declares the four operations as λ□ axioms (`AxDeclOK`). -/
theorem declare_ok {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOK E B σ) (hok : StateOK E B σ s)
    (h : RunsP tc pc (declareNatMachineDeps (m := PureM)) s u s') :
    StateOK E B σ s' ∧ LenvExt s.gdecls s'.gdecls := by
  have hfd : ∀ {n : Name} {ci : ConstantInfo}, findConst pc.decls n = some ci →
      findDecl σ.decls n = some ci := fun h => by rw [← hdecls]; exact h
  have hiv : ∀ {n : Name} {iv : InductiveVal}, findConst pc.decls n = some (.inductInfo iv) →
      findDecl σ.decls iv.name = some (.inductInfo iv) := fun {n iv} h => by
    have h' := hfd h
    have hn : iv.name = _ := (findDecl_eq_some h').2
    rw [hn]
    exact h'
  have hA : ∀ n ∈ natAxNames, ∀ {s₁ u₁ s₂}, StateOK E B σ s₁ →
      RunsP tc pc (ensureAxiom (m := PureM) n) s₁ u₁ s₂ →
      StateOK E B σ s₂ ∧ LenvExt s₁.gdecls s₂.gdecls :=
    fun n hn _ _ _ hok h => ensureAxiom_ok hok hinj (hax n hn) h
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
    suffices H : StateOK E B σ s' ∧ LenvExt s4.gdecls s'.gdecls from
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
      obtain ⟨o8, e8⟩ := register_ok henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_ok henv hE hsub o8 hdecls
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
      obtain ⟨o8, e8⟩ := register_ok henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_ok henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact ⟨o9, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 (Steps.LenvExt.trans e8 e9))⟩
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact ⟨o8, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 e8)⟩
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h

/-- **`declareNatMachineDeps` declares `Bool`** at `.machine`: after it the λ□ environment holds the
erasure of `Bool`'s block (`ErasesInd`). -/
theorem declare_bool {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOK E B σ) (hok : StateOK E B σ s)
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
  have hA : ∀ n ∈ natAxNames, ∀ {s₁ u₁ s₂}, StateOK E B σ s₁ →
      RunsP tc pc (ensureAxiom (m := PureM) n) s₁ u₁ s₂ →
      StateOK E B σ s₂ ∧ LenvExt s₁.gdecls s₂.gdecls :=
    fun n hn _ _ _ hok h => ensureAxiom_ok hok hinj (hax n hn) h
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
      obtain ⟨o8, e8⟩ := register_ok henv hE hsub o6 hdecls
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
        obtain ⟨o9, e9⟩ := register_ok henv hE hsub o8 hdecls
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
      obtain ⟨o8, e8⟩ := register_ok henv hE hsub o6 hdecls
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
        obtain ⟨o9, e9⟩ := register_ok henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact StateLemmas.ErasesInd.ext e9 hEI8
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact hEI8
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h

/-- **`declareNatMachineDeps` declares `Decidable`** at `.machine` when the closure has it: after it
the λ□ environment holds the erasure of `Decidable`'s block (`ErasesInd`). -/
theorem declare_dec {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOK E B σ) (hok : StateOK E B σ s)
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
  have hA : ∀ n ∈ natAxNames, ∀ {s₁ u₁ s₂}, StateOK E B σ s₁ →
      RunsP tc pc (ensureAxiom (m := PureM) n) s₁ u₁ s₂ →
      StateOK E B σ s₂ ∧ LenvExt s₁.gdecls s₂.gdecls :=
    fun n hn _ _ _ hok h => ensureAxiom_ok hok hinj (hax n hn) h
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
      obtain ⟨o8, e8⟩ := register_ok henv hE hsub o6 hdecls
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
        obtain ⟨o9, e9⟩ := register_ok henv hE hsub o8 hdecls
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
      obtain ⟨o8, e8⟩ := register_ok henv hE hsub o6 hdecls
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
        obtain ⟨o9, e9⟩ := register_ok henv hE hsub o8 hdecls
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

end EraseProof.Machine.Trav
