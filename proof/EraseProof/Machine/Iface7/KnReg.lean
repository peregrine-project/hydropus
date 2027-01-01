import EraseProof.Machine.Iface7.KnFrame

/-!
# `register_inductive` keeps the invariant for distinct kernames

`InvIn.register_inductive`: `register_inductive iv` keeps `KnI` (`KnFrame.lean`). It returns the
registered block, or registers every member of `iv`'s block and pushes the block's entry
(`RegisterInd.register_inductive_run`). The block name is fresh: an entry with it would be a
registered constant's (excluded by `KnNotBlock`) or the block of a registered inductive, whose
block is `iv`'s by `BlockNamesInj` and is registered whole, so `iv` would have been registered.
A member registered before the run would likewise make `iv` registered (`KnI.whole`), so the run
changes the inductives only at unregistered members.

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 Steps TravFrame

section
variable {pc : PureCtx}

/-- **`register_inductive` keeps `KnI`**, under the premises of
`RegisterInd.register_inductive_run` and the block facts of the closure: `iv` is the
declaration of its name, a member of its block, whose members are declared with the same block
(`ProgEnv.ind_all`), and block names are injective (`BlockNamesInj`). Counterpart: `fresh_global`
(MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.register_inductive {cfg : ErasureConfig} {σ : EvalEnv} {iv : InductiveVal}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false) (hnd : iv.all.Nodup)
    (hbn : BlockNamesInj σ.decls) (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    (hmem : iv.name ∈ iv.all)
    (hblk : ∀ n ∈ iv.all, ∀ ivn, findDecl σ.decls n = some (.inductInfo ivn) → ivn.all = iv.all) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (register_inductive (m := PureM) iv) := by
  intro st tc ps r st' ps' hC hs hr
  subst hC
  rcases RegisterInd.register_inductive_run (tc := tc) (pc := pc) hdecls hirr hext hnd st
      st ps r st' ps' rfl hr with ⟨-, rfl⟩ | ⟨hnew, s₁, bodies, hreg, -, -, rfl⟩
  · exact hs
  obtain ⟨hc, hg, hother, hmembers⟩ := hreg
  -- a registered member of `iv`'s block would make `iv` registered
  have hnotT : ∀ (T : Name) (r' : InductiveId × InductiveArgMasks), st.inductives[T]? = some r' →
      T ∉ iv.all := by
    intro T r' hT hTm
    obtain ⟨ivT, hfT, -⟩ := hs.inductives T r' hT
    have hall := hblk T hTm ivT hfT
    have := hs.whole T r' hT ivT hfT iv.name (by rw [hall]; exact hmem)
    rw [hnew] at this
    cases this
  have hpre : ∀ T : Name, T ∉ iv.all → ∀ p ∈ iv.all.zipIdx, p.1 ≠ T := by
    intro T hT p hp heq
    apply hT
    rw [← heq]
    exact (List.mem_zipIdx hp).2.2 ▸ List.getElem_mem _
  have hkeep : ∀ (T : Name) (r' : InductiveId × InductiveArgMasks), st.inductives[T]? = some r' →
      s₁.inductives[T]? = some r' := by
    intro T r' hT
    rw [hother T (hpre T (hnotT T r' hT))]
    exact hT
  have hmemb : ∀ n ∈ iv.all, ∃ ivn masks j, findDecl σ.decls n = some (.inductInfo ivn) ∧
      s₁.inductives[n]? = some (⟨mutualBlockKername iv.all, j⟩, masks) := by
    intro n hn
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hn
    obtain ⟨ivn, masks, hfn, hin, -⟩ := hmembers (n, j) (List.mem_zipIdx_iff_getElem?.2 hj)
    exact ⟨ivn, masks, j, hfn, hin⟩
  -- the block's kername is fresh
  have hfresh : ∀ d ∈ st.gdecls, d.1 ≠ mutualBlockKername iv.all := by
    intro d hd heq
    rcases hs.entries d hd with ⟨c', hc'⟩ | ⟨T, r', hT, hbl⟩
    · obtain ⟨hk, -, hnb⟩ := hs.registered c' d.1 hc'
      exact hnb iv ⟨_, (findDecl_eq_some hiv).1, rfl⟩ (by rw [← hk, heq]; rfl)
    · obtain ⟨ivT, hfT, hbnT⟩ := hs.inductives T r' hT
      have hall : ivT.all = iv.all :=
        (hbn ivT iv ⟨_, (findDecl_eq_some hfT).1, rfl⟩ ⟨_, (findDecl_eq_some hiv).1, rfl⟩).1
          (by rw [← hbnT, hbl, heq])
      have := hs.whole T r' hT ivT hfT iv.name (by rw [hall]; exact hmem)
      rw [hnew] at this
      cases this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hs.blocks.congr hc⟩
  · show KnNodup ((mutualBlockKername iv.all, _) :: s₁.gdecls)
    rw [hg]
    exact KnNodup.cons hs.nodup hfresh
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · right
      obtain ⟨ivn, masks, j, -, hin⟩ := hmemb iv.name hmem
      exact ⟨iv.name, _, hin, rfl⟩
    · rw [hg] at hd'
      rcases hs.entries d hd' with ⟨c', hc'⟩ | ⟨T, r', hT, hbl⟩
      · left
        exact ⟨c', by show s₁.constants[c']? = _; rw [hc]; exact hc'⟩
      · right
        exact ⟨T, r', hkeep T r' hT, hbl⟩
  · intro c' kn hc'
    have hc'' : st.constants[c']? = some kn := by
      have : s₁.constants[c']? = some kn := hc'
      rwa [hc] at this
    exact hs.registered c' kn hc''
  · intro T r' hT
    have hT' : s₁.inductives[T]? = some r' := hT
    by_cases hTm : T ∈ iv.all
    · obtain ⟨ivn, masks, j, hfn, hin⟩ := hmemb T hTm
      rw [hin] at hT'
      cases hT'
      exact ⟨ivn, hfn, by rw [hblk T hTm ivn hfn]⟩
    · rw [hother T (hpre T hTm)] at hT'
      exact hs.inductives T r' hT'
  · intro T r' hT ivT hfT n hn
    have hT' : s₁.inductives[T]? = some r' := hT
    show (s₁.inductives[n]?).isSome = true
    by_cases hTm : T ∈ iv.all
    · rw [hblk T hTm ivT hfT] at hn
      obtain ⟨ivn, masks, j, -, hin⟩ := hmemb n hn
      rw [hin]
      rfl
    · rw [hother T (hpre T hTm)] at hT'
      have := hs.whole T r' hT' ivT hfT n hn
      obtain ⟨r'', hr''⟩ := Option.isSome_iff_exists.1 this
      rw [hkeep n r'' hr'']
      rfl

end

end EraseProof.Machine.Iface7
