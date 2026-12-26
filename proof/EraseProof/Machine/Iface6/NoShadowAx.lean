import EraseProof.Machine.Iface6.NoShadow

/-!
# Distinct kernames through `addAxiom`

The first step of the invariant `KnNodup` of the traversal's λ□ environment
(`Iface6/NoShadow.lean`): `addAxiom` on an unregistered emitted constant of the closure keeps the
kernames distinct (`knNodup_addAxiom`, from the freshness of the new kername and
`KnNodup.cons`), and so keeps
`NoShadow` (`noShadow_addAxiom`); the entry of any unregistered emitted constant
(`knNodup_pushConst`, the sites of `visitMutual`) and of the block of an unregistered inductive
(`blockKername_fresh`, `knNodup_pushBlock`, the site of `register_inductive`) keep them distinct.
Open: the frame over the traversal (the intermediate states of `visitMutual`'s fixpoint loop and
of `register_inductive` are no `StateOKMX` states; the sites need it at the push).

Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`), the freshness of
each declaration added by `erase_global_deps` (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **`addAxiom` keeps the kernames distinct**: on an unregistered emitted constant of the closure,
in a state with `StateOKMX`, the new entry's kername is fresh. Counterpart:
`fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem knNodup_addAxiom {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx} {ps ps' : PureState}
    (hok : StateOKMX E B σ st) (hinj : KernameInj σ.decls) (hbn : BlockNamesInj σ.decls)
    {c : Name} {ci : ConstantInfo} (hc : findDecl σ.decls c = some ci) (hem : EmitsConst ci = true)
    (hnew : st.constants[c]? = none) (h : KnNodup st.gdecls)
    (hrun : (addAxiom (m := PureM) c).runPure st tc pc ps = .ok (((), st'), ps')) :
    KnNodup st'.gdecls := by
  rw [addAxiom_run hnew] at hrun
  cases hrun
  exact KnNodup.cons h (toKername_fresh hok hinj hbn hc hem hnew)

/-- **`addAxiom` keeps `NoShadow`** when the kernames were distinct (`noShadow_of_nodup`).
Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_addAxiom {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx}
    {ps ps' : PureState} (hok : StateOKMX E B σ st) (hinj : KernameInj σ.decls)
    (hbn : BlockNamesInj σ.decls) {c : Name} {ci : ConstantInfo} (hc : findDecl σ.decls c = some ci)
    (hem : EmitsConst ci = true) (hnew : st.constants[c]? = none) (h : KnNodup st.gdecls)
    (hrun : (addAxiom (m := PureM) c).runPure st tc pc ps = .ok (((), st'), ps')) :
    NoShadow st'.gdecls :=
  noShadow_of_nodup (knNodup_addAxiom hok hinj hbn hc hem hnew h hrun)


/-- **The block name of an unregistered inductive is fresh** in a state with `StateOKMX`: an entry
with that kername would be the entry of a registered constant (`KnNotBlock` excludes it) or of a registered inductive block with the same name, the same block by `BlockNamesInj`,
whose members are all registered (`StateOKMX.whole`), the inductive among them. Counterpart:
`fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem blockKername_fresh {st : ErasureState} (hok : StateOKMX E B σ st)
    (hbn : BlockNamesInj σ.decls) {iv : InductiveVal}
    (hiv : findDecl σ.decls iv.name = some (.inductInfo iv)) (hmem : iv.name ∈ iv.all)
    (hnew : st.inductives[iv.name]? = none) :
    ∀ d ∈ st.gdecls, d.1 ≠ mutualBlockKername iv.all := by
  intro d hd heq
  have hmi := (findDecl_eq_some hiv).1
  rcases hok.entries d hd with ⟨c', hc'⟩ | ⟨T, r, hT, hbl⟩
  · obtain ⟨hk, ci', cb, -, hnb, -⟩ := hok.registered c' d.1 hc'
    exact hnb iv ⟨_, hmi, rfl⟩ (by rw [← hk, heq]; rfl)
  · obtain ⟨hid, -, ivT, hfT, -⟩ := hok.inductives T r hT
    unfold IndIdOf at hid
    rw [hfT] at hid
    obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 hid
    have hmT := (findDecl_eq_some hfT).1
    have hall : ivT.all = iv.all := (hbn ivT iv ⟨_, hmT, rfl⟩ ⟨_, hmi, rfl⟩).1 (by
      rw [← heq, ← hbl, ← hj]; rfl)
    obtain ⟨r', hr'⟩ := hok.whole T r hT ivT hfT iv.name (by rw [hall]; exact hmem)
    rw [hnew] at hr'
    cases hr'

/-- **A constant's entry keeps the kernames distinct**: the entry `(toKername c, g)` of an
unregistered emitted constant of the closure, pushed on the environment of a state with
`StateOKMX` (the registration sites of `visitMutual`'s value and fixpoint branches and of
`addAxiom`). Counterpart: `fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem knNodup_pushConst {st : ErasureState} (hok : StateOKMX E B σ st)
    (hinj : KernameInj σ.decls) (hbn : BlockNamesInj σ.decls) {c : Name} {ci : ConstantInfo}
    (hc : findDecl σ.decls c = some ci) (hem : EmitsConst ci = true)
    (hnew : st.constants[c]? = none) (h : KnNodup st.gdecls) (g : GlobalDecl) :
    KnNodup ((toKername c, g) :: st.gdecls) :=
  KnNodup.cons h (toKername_fresh hok hinj hbn hc hem hnew)

/-- **A block's entry keeps the kernames distinct**: the entry `(mutualBlockKername iv.all, g)` of
an unregistered inductive, pushed on the environment of a state with `StateOKMX` (the
registration site of `register_inductive`). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem knNodup_pushBlock {st : ErasureState} (hok : StateOKMX E B σ st)
    (hbn : BlockNamesInj σ.decls) {iv : InductiveVal}
    (hiv : findDecl σ.decls iv.name = some (.inductInfo iv)) (hmem : iv.name ∈ iv.all)
    (hnew : st.inductives[iv.name]? = none) (h : KnNodup st.gdecls) (g : GlobalDecl) :
    KnNodup ((mutualBlockKername iv.all, g) :: st.gdecls) :=
  KnNodup.cons h (blockKername_fresh hok hbn hiv hmem hnew)

/-- **The kername of an unregistered constant that is no block name is fresh** (the premise is
`KnNotBlock`, not an emitted declaration; e.g. `Nat.rec`, a recursor, at
`ensureNatRecMachine`). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem toKername_freshNB {st : ErasureState} (hok : StateOKMX E B σ st)
    (hinj : KernameInj σ.decls) {c : Name} (hc : (findDecl σ.decls c).isSome)
    (hnb : KnNotBlock σ c) (hnew : st.constants[c]? = none) :
    ∀ d ∈ st.gdecls, d.1 ≠ toKername c := by
  intro d hd heq
  rcases hok.entries d hd with ⟨c', hc'⟩ | ⟨T, r, hT, hbl⟩
  · obtain ⟨hk, ci', cb, hf', -⟩ := hok.registered c' d.1 hc'
    have hcc : c' = c := hinj c' c (by rw [hf']; rfl) hc (hk ▸ heq)
    subst hcc
    rw [hnew] at hc'
    cases hc'
  · obtain ⟨hid, -, iv, hfT, -⟩ := hok.inductives T r hT
    unfold IndIdOf at hid
    rw [hfT] at hid
    obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 hid
    exact hnb iv ⟨_, (findDecl_eq_some hfT).1, rfl⟩ (by rw [← heq, ← hbl, ← hj])

/-- **A constant's entry keeps the kernames distinct** when the constant is no block name
(`toKername_freshNB`; the site of `ensureNatRecMachine`). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem knNodup_pushConstNB {st : ErasureState} (hok : StateOKMX E B σ st)
    (hinj : KernameInj σ.decls) {c : Name} (hc : (findDecl σ.decls c).isSome)
    (hnb : KnNotBlock σ c) (hnew : st.constants[c]? = none) (h : KnNodup st.gdecls)
    (g : GlobalDecl) : KnNodup ((toKername c, g) :: st.gdecls) :=
  KnNodup.cons h (toKername_freshNB hok hinj hc hnb hnew)

end

end EraseProof.Machine.Iface6
