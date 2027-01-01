import EraseProof.Machine.Iface4.StateXReg

/-!
# The registration of `Nat.rec` over `StateOKMX`

`addNatRecMachine_okX`: from `StateOKMX` without `Nat.rec` registered, the run of
`addNatRecMachine` keeps `StateOKMX`, extends the λ□ environment freshly and relates the λ□
constant `Nat.rec` by `ErasesDepsMR.natRec`. The proof uses the state lemmas of `StateXReg.lean`.
`ensureNatRecMachine_okX`: every run of `ensureNatRecMachine` keeps `StateOKMX`, and registers
`Nat.rec` when called at it under `.machine`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx}

/-- In a state with `StateOKMX`, a registered operation of `natAxNames` other than `Nat.rec` has
the λ□ axiom as entry. -/
theorem lookup_natAx_of_regX {st : ErasureState} (hok : StateOKMX E B σ st)
    (hax : AxDeclOKM E B σ) {n : Name} (hn : n ∈ natAxNames) (hnr : n ≠ ``Nat.rec) {kn : Kername}
    (hc : st.constants[n]? = some kn) :
    lookupConst st.gdecls (toKername n) = some ⟨none⟩ := by
  obtain ⟨rfl, ci, cb, hf, -, hl, hd, -⟩ := hok.registered n kn hc
  obtain ⟨ci', hf', hd', -⟩ := hax n hn
  rw [hf] at hf'
  cases hf'
  rcases hd with ⟨-, hd⟩ | ⟨he, -⟩
  · rw [hl, cb_eq_none_of_erasesDeclM hd' hd.toM]
  · exact absurd he hnr

/-- **`addNatRecMachine` from `StateOKMX`**. Counterpart: none. -/
theorem addNatRecMachine_okX {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ) (hok : StateOKMX E B σ s)
    {cr : ConstantInfo} (hcr : findDecl σ.decls ``Nat.rec = some cr) (hnb : KnNotBlock σ ``Nat.rec)
    (hnew : s.constants[``Nat.rec]? = none)
    (h : RunsP tc pc (addNatRecMachine (m := PureM)) s u s') :
    StateOKMX E B σ s' ∧ LenvExt s.gdecls s'.gdecls ∧
      ErasesDepsMR E B σ s'.gdecls (.const (toKername ``Nat.rec)) ∧
      s'.constants[``Nat.rec]? = some (toKername ``Nat.rec) := by
  have hfd : ∀ {n : Name} {ci : ConstantInfo}, findConst pc.decls n = some ci →
      findDecl σ.decls n = some ci := fun h => by rw [← hdecls]; exact h
  unfold addNatRecMachine at h
  obtain ⟨u1, s1, h1, k1⟩ := h.bind
  obtain ⟨o1, e1⟩ := ensureAxiom_okX hok hinj (fun h => natRec_ne_beq h.symm) (.inl beq_mem_natAxNames)
    (hax _ beq_mem_natAxNames) h1
  obtain ⟨⟨kb, hkb⟩, hc1⟩ := ensureAxiom_constants h1
  obtain ⟨u2, s2, h2, k2⟩ := k1.bind
  obtain ⟨o2, e2⟩ := ensureAxiom_okX o1 hinj (fun h => natRec_ne_sub h.symm) (.inl sub_mem_natAxNames)
    (hax _ sub_mem_natAxNames) h2
  obtain ⟨⟨ks, hks⟩, hc2⟩ := ensureAxiom_constants h2
  obtain ⟨ci, s3, h3, k3⟩ := k2.bind
  obtain ⟨rfl, hci⟩ := h3.getConst
  split at k3
  swap
  · obtain ⟨-, ps, ps', h⟩ := k3.liftM
    cases h
  rename_i bool
  have hbool : findDecl σ.decls bool.name = some (.inductInfo bool) := by
    have h' := hfd hci
    have hn : bool.name = ``Bool := (findDecl_eq_some h').2
    rw [hn]
    exact h'
  have hbn' : bool.name = ``Bool := (findDecl_eq_some (hfd hci)).2
  have hirrB := hirr _ ⟨_, (findDecl_eq_some hbool).1, rfl⟩
  obtain ⟨r, s4, h4, k4⟩ := k3.bind
  obtain ⟨ps4, ps4', hr4⟩ := h4
  obtain ⟨o4, e4, hcs4, hid4, -⟩ :=
    register_inductive_okX henv hE hsub o2 hdecls hirrB hph hbn hbool hr4
  have hmem := Steps.register_inductive_mem henv hsub hdecls hirrB hph hbool hr4
  have hEI4 : ErasesInd E B σ s4.gdecls ``Bool := by
    have := (o4.inductives _ _ hmem).2.1
    rwa [hbn'] at this
  obtain ⟨bid, masks⟩ := r
  dsimp only at k4
  have hm := k4.modify
  subst hm
  have hnew4 : s4.constants[``Nat.rec]? = none := by
    rw [hcs4, hc2 _ natRec_ne_sub, hc1 _ natRec_ne_beq, hnew]
  have hkb4 : s4.constants[``Nat.beq]? = some kb := by
    rw [hcs4, hc2 _ (by decide)]
    exact hkb
  have hks4 : s4.constants[``Nat.sub]? = some ks := by
    rw [hcs4]
    exact hks
  have hx : LenvExt s4.gdecls (natRecEntry bid :: s4.gdecls) := by
    refine ⟨[natRecEntry bid], rfl, fun kn hkn => ?_⟩
    rw [List.map_cons, List.map_nil, List.mem_singleton] at hkn
    rw [hkn]
    exact StateOKMX.fresh o4 hinj hcr hnb hnew4
  have hlq := lookupConst_ext hx
    (lookup_natAx_of_regX o4 hax beq_mem_natAxNames (fun h => natRec_ne_beq h.symm) hkb4)
  have hls := lookupConst_ext hx
    (lookup_natAx_of_regX o4 hax sub_mem_natAxNames (fun h => natRec_ne_sub h.symm) hks4)
  have hid : IndIdOf σ ``Bool = some bid := by rw [← hbn']; exact hid4
  have hEI : ErasesInd E B σ (natRecEntry bid :: s4.gdecls) ``Bool := ErasesInd.ext hx hEI4
  have hd : ErasesDepsMR E B σ (natRecEntry bid :: s4.gdecls) (.const (toKername ``Nat.rec)) :=
    .natRec lookupConst_cons_self hid hEI hlq hls
  obtain ⟨cbq, hfq, hdq, -⟩ := hax _ beq_mem_natAxNames
  obtain ⟨csb, hfs, hds, -⟩ := hax _ sub_mem_natAxNames
  have hbody := erasesDepsMR_natRecMachineBody hfq (erasesDeclMR_none_of_M hdq) hlq hfs
    (erasesDeclMR_none_of_M hds) hls hid hEI
  have hins : ∀ c' kn, (s4.constants.insert ``Nat.rec (toKername ``Nat.rec))[c']? = some kn →
      (``Nat.rec = c' ∧ kn = toKername ``Nat.rec) ∨ s4.constants[c']? = some kn := by
    intro c' kn h
    rw [AssocMap.getElem?_insert] at h
    split at h
    · rename_i hcc
      cases h
      exact .inl ⟨beq_iff_eq.1 hcc, rfl⟩
    · exact .inr h
  refine ⟨⟨⟨fun c' kn h => ?_, fun T r h => ?_, fun d hd' => ?_, o4.whole, fun kn cb b' hl hb' => ?_⟩,
      o4.blocks.insert (.inr (.inl rfl))⟩,
    LenvExt.trans e1 (LenvExt.trans e2 (LenvExt.trans e4 hx)), hd, AssocMap.getElem?_insert_self⟩
  · rcases hins c' kn h with ⟨rfl, rfl⟩ | h
    · exact ⟨rfl, cr, _, hcr, hnb, lookupConst_cons_self, .inr ⟨rfl, hd⟩, fun b' hb' => by
        cases hb'
        exact hbody⟩
    · obtain ⟨hk, ci', cb', hf, hnb', hl, hd', hb''⟩ := o4.registered c' kn h
      exact ⟨hk, ci', cb', hf, hnb', lookupConst_ext hx hl,
        hd'.imp id (fun h => ⟨h.1, ErasesDepsMR.ext hx h.2⟩), fun b h => ErasesDepsMR.ext hx (hb'' b h)⟩
  · obtain ⟨h1, h2, h3⟩ := o4.inductives T r h
    exact ⟨h1, ErasesInd.ext hx h2, h3⟩
  · rcases List.mem_cons.1 hd' with rfl | hd'
    · exact .inl ⟨``Nat.rec, AssocMap.getElem?_insert_self⟩
    · rcases o4.entries d hd' with ⟨c', hc'⟩ | h
      · refine .inl ⟨c', ?_⟩
        show (s4.constants.insert ``Nat.rec (toKername ``Nat.rec))[c']? = some d.1
        rw [AssocMap.getElem?_insert]
        split
        · rename_i hcc
          rw [← beq_iff_eq.1 hcc, hnew4] at hc'
          cases hc'
        · exact hc'
      · exact .inr h
  · rcases lookupConst_cons hl with ⟨rfl, hcd⟩ | ⟨-, hl'⟩
    · cases hcd
      cases hb'
      exact natRecMachineBody_closed bid
    · exact o4.closed kn cb b' hl' hb'

/-- **`ensureNatRecMachine` keeps `StateOKMX`**, and registers `Nat.rec` when called at it under
`.machine`. Counterpart: none. -/
theorem ensureNatRecMachine_okX {P : List ConstantInfo} {r : RecursorVal} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ)
    {cr : ConstantInfo} (hcr : findDecl σ.decls ``Nat.rec = some cr) (hnb : KnNotBlock σ ``Nat.rec)
    (hok : StateOKMX E B σ s)
    (h : RunsP tc pc (ensureNatRecMachine (m := PureM) r) s u s') :
    StateOKMX E B σ s' ∧ LenvExt s.gdecls s'.gdecls ∧
      (r.name = ``Nat.rec → tc.config.nat.isMachine = true →
        s'.constants[``Nat.rec]? = some (toKername ``Nat.rec)) := by
  unfold ensureNatRecMachine at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  swap
  · rename_i hc
    obtain ⟨-, rfl⟩ := k1.pure
    exact ⟨hok, LenvExt.refl, fun hr hm => absurd (by simp [hr, hm]) hc⟩
  obtain ⟨st, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.get
  cases hcn : s2.constants.contains ``Nat.rec
  · simp only [hcn] at k2
    have hnew : s2.constants[``Nat.rec]? = none := by
      rw [AssocMap.contains_eq_isSome_getElem?] at hcn
      exact Option.not_isSome_iff_eq_none.1 (by rw [hcn]; decide)
    obtain ⟨o, e, -, hreg⟩ := addNatRecMachine_okX henv hE hsub hinj hdecls hirr hph hbn hax
      hok hcr hnb hnew k2
    exact ⟨o, e, fun _ _ => hreg⟩
  · simp only [hcn] at k2
    obtain ⟨-, rfl⟩ := k2.pure
    refine ⟨hok, LenvExt.refl, fun _ _ => ?_⟩
    rw [AssocMap.contains_eq_isSome_getElem?] at hcn
    obtain ⟨kn, hkn⟩ := Option.isSome_iff_exists.1 hcn
    rw [hkn, (hok.natRec hkn).1]

end EraseProof.Machine.Iface4
