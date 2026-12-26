import EraseProof.Machine.Iface6.NoShadowAx
import EraseProof.Machine.Iface6.TravNR

/-!
# Distinct kernames after the declare phase

The start of the invariant `KnNodup` of the traversal's λ□ environment
(`Iface6/NoShadow.lean`): the environment that `declareNatMachineDeps` leaves
(`declare_run`: mutual blocks with root kernames on top of the four axioms `natAxEntries`)
has distinct kernames as soon as its blocks have (`knNodup_append_natAx`), since the axioms'
kernames are distinct (`knNodup_natAxEntries`) and none of them is a root kername; its blocks,
`Bool`'s and `Decidable`'s, have distinct kernames by `BlockNamesInj` (`knNodup_declare`).
`NoShadow` of the output follows when the visit keeps the kernames distinct
(`noShadow_of_visit`, `noShadow_of_visitG`).

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`), the freshness
of each declaration added by MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav.M

/-- **The four axioms of the declare phase have distinct kernames.** Counterpart: none. -/
theorem knNodup_natAxEntries : KnNodup natAxEntries := by
  unfold KnNodup natAxEntries
  decide

/-- **No kername of the four axioms is a root kername.** Counterpart: none. -/
theorem natAxEntries_not_root : ∀ d ∈ natAxEntries, d.1.mp ≠ .MPfile [] := by
  unfold natAxEntries
  decide

/-- **Root-kername entries on top of the four axioms keep the kernames distinct**: the shape of
`declare_run`'s output. Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem knNodup_append_natAx {bs : GlobalDeclarations} (hbs : ∀ e ∈ bs, e.1.mp = .MPfile [])
    (h : KnNodup bs) : KnNodup (bs ++ natAxEntries) := by
  unfold KnNodup at h ⊢
  rw [List.map_append, List.nodup_append]
  refine ⟨h, knNodup_natAxEntries, ?_⟩
  intro a ha b hb hab
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hb
  exact natAxEntries_not_root d' hd' (hab ▸ hbs d hd)

section
variable {tc : TravCtx} {pc : PureCtx}

/-- **`register_inductive` leaves the environment or pushes its block** on an unregistered
inductive, after which every member of the block is registered (`register_inductive_run`).
Counterpart: none. -/
theorem register_runB {iv : InductiveVal} (hirr : tc.config.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl pc.decls cn = some (.ctorInfo cv) →
      tc.config.1 = .preferAxiom → pc.view.isExtern cn = false)
    (hnd : iv.all.Nodup) {s r s'} (h : RunsP tc pc (register_inductive (m := PureM) iv) s r s') :
    s'.gdecls = s.gdecls ∨ (s.inductives[iv.name]? = none ∧
      (∃ g, s'.gdecls = (mutualBlockKername iv.all, g) :: s.gdecls) ∧
      ∀ T ∈ iv.all, (s'.inductives[T]?).isSome) := by
  obtain ⟨ps, ps', hr⟩ := h
  have := RegisterInd.register_inductive_run (tc := tc) (pc := pc)
    (σ := ⟨pc.decls, fun _ => false, fun _ => none⟩) rfl hirr hext hnd s s ps r s' ps' rfl hr
  rcases this with ⟨-, rfl⟩ | ⟨hn, s1, bodies, ⟨-, hg, -, hreg⟩, -, -, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨hn, ⟨.inductiveDecl { npars := iv.numParams, bodies }, ?_⟩, fun T hT => ?_⟩
    · show List.cons _ s1.gdecls = _
      rw [hg]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hT
      obtain ⟨ivn, masks, -, hin, -⟩ := hreg (T, i) (List.mem_zipIdx_iff_getElem?.2 hi)
      show (s1.inductives[T]?).isSome = true
      rw [hin]
      rfl

/-- **The declare phase leaves distinct kernames**: `declareNatMachineDeps` from the empty state
pushes the four axioms, `Bool`'s block and `Decidable`'s block (when it is a new block); the two
blocks have distinct kernames by `BlockNamesInj`, since a block holding both would have registered
`Decidable` with `Bool`. Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem knNodup_declare (hm : tc.config.nat = .machine) (hpa : tc.config.extern = .preferAxiom)
    (hirr : tc.config.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl pc.decls cn = some (.ctorInfo cv) →
      tc.config.1 = .preferAxiom → pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbn : BlockNamesInj pc.decls)
    (hmem : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → n ∈ iv.all) {u s'}
    (h : RunsP tc pc (declareNatMachineDeps (m := PureM)) {} u s') : KnNodup s'.gdecls := by
  unfold declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  simp only [hm, Config.Nat.isMachine, ↓reduceIte] at k1
  obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.read
  simp only [hpa] at k2
  obtain ⟨u1, s3, h3, k3⟩ := k2.bind
  obtain ⟨g3, c3⟩ := ensureAxiom_run (by simp) h3
  obtain ⟨u2, s4, h4, k4⟩ := k3.bind
  obtain ⟨g4, c4⟩ := ensureAxiom_run (by rw [c3]; rfl) h4
  obtain ⟨u3, s5, h5, k5⟩ := k4.bind
  obtain ⟨g5, c5⟩ := ensureAxiom_run (by rw [c4, c3]; rfl) h5
  obtain ⟨u4, s6, h6, k6⟩ := k5.bind
  obtain ⟨g6, c6⟩ := ensureAxiom_run (by rw [c5, c4, c3]; rfl) h6
  have hax : s6.gdecls = natAxEntries := by
    rw [g6, g5, g4, g3]; rfl
  obtain ⟨ci, s7, h7, k7⟩ := k6.bind
  obtain ⟨rfl, hci⟩ := h7.getConst
  split at k7
  · rename_i bool
    obtain ⟨u5, s8, h8, k8⟩ := k7.bind
    obtain ⟨r1, h8'⟩ := h8.discard
    have hB := register_runB hirr hext (hnd _ _ hci) h8'
    -- the environment after `Bool`'s block
    have hk8 : KnNodup s8.gdecls ∧ (∀ d ∈ s8.gdecls, d.1.mp = .MPfile [] →
        d.1 = mutualBlockKername bool.all ∧ ∀ T ∈ bool.all, (s8.inductives[T]?).isSome) := by
      rcases hB with hg | ⟨-, ⟨g, hg⟩, hreg⟩
      · rw [hg, hax]
        exact ⟨knNodup_natAxEntries, fun d hd hr => absurd hr (natAxEntries_not_root d hd)⟩
      · rw [hg, hax]
        refine ⟨knNodup_append_natAx (bs := [(mutualBlockKername bool.all, g)])
          (fun e he => by
            rw [List.mem_singleton] at he
            subst he
            rfl) (by simp [KnNodup]), fun d hd hr => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨rfl, hreg⟩
        · exact absurd hr (natAxEntries_not_root d hd)
    obtain ⟨d, s9, h9, k9⟩ := k8.bind
    obtain ⟨rfl, rfl⟩ := h9.findConst
    split at k9
    · rename_i dec hdec
      obtain ⟨r2, k9'⟩ := k9.discard
      rcases register_runB hirr hext (hnd _ _ hdec) k9' with hg | ⟨hnew, ⟨g, hg⟩, -⟩
      · rw [hg]
        exact hk8.1
      · rw [hg]
        refine KnNodup.cons hk8.1 fun d hd heq => ?_
        have hr : d.1.mp = .MPfile [] := by
          rw [heq]
          rfl
        obtain ⟨hbk, hall⟩ := hk8.2 d hd hr
        have hdn : dec.name = ``Decidable := (findDecl_eq_some hdec).2
        have hbn' := (hbn bool dec ⟨_, (findDecl_eq_some hci).1, rfl⟩
          ⟨_, (findDecl_eq_some hdec).1, rfl⟩).1 (by rw [← hbk, heq])
        have hD := hall _ (hbn' ▸ hmem _ _ hdec)
        rw [← hdn, hnew] at hD
        cases hD
    · obtain ⟨rfl, rfl⟩ := k9.pure
      exact hk8.1
  · obtain ⟨-, ps, ps', h⟩ := k7.liftM
    cases h

/-- **`register_inductive` keeps the kernames distinct** from a state with `StateOKMX`: it leaves
the environment, or pushes the block of an unregistered inductive, whose kername is fresh
(`blockKername_fresh`). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem knNodup_register {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {st : ErasureState} (hok : StateOKMX E B σ st) (hbn : BlockNamesInj σ.decls)
    {iv : InductiveVal} (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    (hmem : iv.name ∈ iv.all) (hirr : tc.config.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl pc.decls cn = some (.ctorInfo cv) →
      tc.config.1 = .preferAxiom → pc.view.isExtern cn = false)
    (hnd : iv.all.Nodup) {r s'} (h : RunsP tc pc (register_inductive (m := PureM) iv) st r s')
    (hk : KnNodup st.gdecls) : KnNodup s'.gdecls := by
  rcases register_runB hirr hext hnd h with hg | ⟨hnew, ⟨g, hg⟩, -⟩
  · rw [hg]
    exact hk
  · rw [hg]
    exact knNodup_pushBlock hok hbn hiv hmem hnew hk g

/-- **`NoShadow` of the eraser's output from the visit alone**: the output of
`erasePureD` has `NoShadow` as soon as the visit, from a state the declare phase leaves,
keeps the kernames distinct (`knNodup_declare` gives them distinct at the start). Counterpart:
`fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_visit {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {e : Lean.Expr} (hm : cfg.nat = .machine) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) →
      cfg.1 = .preferAxiom → view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbn : BlockNamesInj decls)
    (hmem : ∀ n iv, findConst decls n = some (.inductInfo iv) → n ∈ iv.all)
    (hvisit : ∀ u st₁ t st', RunsP { «config» := cfg } ⟨decls, view⟩
        (declareNatMachineDeps (m := PureM)) {} u st₁ → KnNodup st₁.gdecls →
      RunsP { «config» := cfg } ⟨decls, view⟩ (visitExpr (m := PureM) travFuel e) st₁ t st' →
      KnNodup st'.gdecls) :
    ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv := by
  intro pr inl hrun lenv tb hpr
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  cases hpr
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  exact noShadow_of_nodup (hvisit u st₁ r st' ⟨_, _, hd⟩
    (knNodup_declare (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr hext hnd hbn
      hmem ⟨_, _, hd⟩) ⟨_, _, hvis⟩)

/-- **`NoShadow` of the eraser's output from the visit alone, under `CoreEnvM`**
(`noShadow_of_visit` with the constructor, block and membership facts from `CoreEnvM`).
Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_visitG {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hvisit : ∀ u st₁ t st', RunsP { «config» := cfg } ⟨decls, view⟩
        (declareNatMachineDeps (m := PureM)) {} u st₁ → KnNodup st₁.gdecls →
      RunsP { «config» := cfg } ⟨decls, view⟩ (visitExpr (m := PureM) travFuel e) st₁ t st' →
      KnNodup st'.gdecls) :
    ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv := by
  refine noShadow_of_visit hm hpa hirr ?_ ?_ hG.bn ?_ hvisit
  · intro cn cv hc hcfg
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  · intro n iv hc
    exact (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).1
  · intro n iv hc
    exact (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).2.1

end

end EraseProof.Machine.Iface6
