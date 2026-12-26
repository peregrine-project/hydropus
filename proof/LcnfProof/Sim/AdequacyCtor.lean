import LcnfProof.Sim.AdequacyGlobalsRec
import LcnfProof.Sim.AdequacyEnv

/-!
# The clause `ctor` of `EnvOk`, from the translation

`ctor_lookup_of_inv`: the constructors of a registered inductive are in the environment of the
state, with the parameters and fields of the inductive and `propositional` as the oracle
`isPropFormerType` computes it (the invariant `Inv` records the content of every block entry, and
the first entry for the kername of a block is that block: two blocks with the same kername are the
same block (`BlocksOk`), and no translated constant has the kername of a block).

`envCtor_of`: the constructors of `Γ.C` are those of the inductives that the code of the components
meets (`Meets`: constructor applications, `Bool` for a `cases` on `Nat`, the inductive of a
`cases` on another inductive that is not proposition-like); the translation registers
these inductives (`codeTerm_spec`, kept in the final state by the clause `met` of `Inv`), so their
constructors are in the λ□ environment. That the oracle calls these inductives not propositional is
the hypothesis `hProp`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

variable {pc : PureCtx} {ic : Bool}

theorem ctor_lookup_of_inv {F K GD P0} {X : InvX} {s : ErasureState} (hI : Inv F K GD P0 X s)
    (hB : BlocksOk F)
    (hkb : ∀ m, K m → ∀ n iv, F n = some (.inductInfo iv) → mutualBlockKername iv.all ≠ toKername m)
    {n : Name} (hreg : Reg s n) {iv : InductiveVal} (hiv : F n = some (.inductInfo iv))
    {c : Name} {cidx : Nat} (hcidx : iv.ctors[cidx]? = some c) :
    ∃ mib oib cb, lookupCtor s.gdecls ⟨mutualBlockKername iv.all, iv.all.idxOf n⟩ cidx =
        some (mib, oib, cb) ∧
      mib.npars = iv.numParams ∧ cb.nargs = ctorFields F c ∧
      Pure.isPropFormerType ⟨X.decls⟩ oracleFuel [] iv.type = .ok oib.propositional := by
  obtain ⟨p, hp⟩ := hreg
  obtain ⟨mib0, hmem⟩ := hI.blkIn n p hp iv hiv
  obtain ⟨-, hself, -, -⟩ := hB n iv hiv
  cases hf : s.gdecls.find? (·.1 == mutualBlockKername iv.all) with
  | none => exact absurd (List.find?_eq_none.mp hf _ hmem) (by simp [kername_beq_self])
  | some e0 =>
    have he0 := List.mem_of_find?_eq_some hf
    have hk0 := kername_eq_of_beq
      (List.find?_some (p := fun (x : Kername × GlobalDecl) => x.fst == mutualBlockKername iv.all) hf)
    rcases hI.gd e0 he0 with ⟨n', iv', mib, hn', rfl, hbo⟩ | ⟨m, hm, hkm, -⟩
    · simp only at hk0
      have hall' : iv.all = iv'.all := (hB n' iv' hn').2.2.2 n iv hiv hk0.symm
      have hget : iv'.all[iv.all.idxOf n]? = some n := by
        rw [← hall', List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hself),
          List.getElem_idxOf]
      obtain ⟨hnp, oib, hbody, hctors, hprop⟩ := hbo _ n iv hget hiv
      have hcb : ∃ cb, oib.ctors[cidx]? = some cb ∧ cb.nargs = ctorFields F c := by
        have := congrArg (·[cidx]?) hctors
        simp only [List.getElem?_map, hcidx, Option.map_some] at this
        cases hc : oib.ctors[cidx]? with
        | none => rw [hc] at this; cases this
        | some cb => rw [hc] at this; exact ⟨cb, rfl, Option.some.inj this⟩
      obtain ⟨cb, hcb, hna⟩ := hcb
      refine ⟨mib, oib, cb, ?_, hnp, hna, hprop⟩
      simp [lookupCtor, lookupInd, ← hall', hf, hbody, hcb]
    · exact absurd (hk0 ▸ hkm) (hkb m hm n iv hiv)

/-- The constructor `c` is a constructor of an inductive that the code of a component meets. -/
def CtorMet (F : Name → Option ConstantInfo) (comps : List Component) (c : Name) : Prop :=
  ∃ ci, F c = some (.ctorInfo ci) ∧ ∃ m, CompMet F comps m ci.induct

/-- **The clause `ctor` of `EnvOk`**, from the success of the translation. -/
theorem envCtor_ofX {Γ : Ctx} {Xc : Name → Prop} (hE : EnvWfX pc Xc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hH : HeadsRecX Γ Xc comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hC : CompsOk pc comps ic) (hNP : NoPure comps) (hCC : CompsC (findConst pc.decls) Γ comps)
    (hkb : ∀ m, KAll pc comps m → ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      mutualBlockKername iv.all ≠ toKername m)
    (hCs : ∀ c, Γ.C c → CtorMet (findConst pc.decls) comps c)
    (hProp : ∀ m n iv, CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type = .ok false)
    (hXn : ∀ c, Xc c → c ∉ comps.flatten.map (·.1))
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    EnvCtorOk Γ lenv := by
  obtain ⟨s, rfl, hI⟩ := globals_run_recX hE hΓF hH hD hbool hC hNP hCC hXn htr
  intro c ind cidx np nf hc htab _ _
  obtain ⟨ci, hci, m, hmet⟩ := hCs c hc
  obtain ⟨iv, hiv, hcidx, hnp⟩ := hE.ctor _ _ hci
  rw [hΓF, ctorTab_of hci hiv] at htab
  simp only [Option.some.injEq, Prod.mk.injEq] at htab
  obtain ⟨rfl, rfl, rfl, rfl⟩ := htab
  have hmem : m ∈ comps.flatten.map (·.1) := by
    obtain ⟨d, body, hm, -⟩ := hmet
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  obtain ⟨kn, hkn⟩ := hI.pres m hmem
  have hreg := hI.met m kn hkn _ hmet
  obtain ⟨mib, oib, cb, hlook, hnp', hna, hprop⟩ := ctor_lookup_of_inv hI hE.blocks hkb hreg hiv hcidx
  refine ⟨mib, oib, cb, hlook, hnp'.trans hnp.symm, by simp [hna, ctorFields, hci], ?_⟩
  have := hProp m _ iv hmet hiv
  simp only at hprop
  rw [this] at hprop
  exact (Except.ok.inj hprop).symm

/-- `envCtor_ofX` without extern constructors. -/
theorem envCtor_of {Γ : Ctx} (hE : EnvWf pc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hH : HeadsRec Γ comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hC : CompsOk pc comps ic) (hNP : NoPure comps) (hCC : CompsC (findConst pc.decls) Γ comps)
    (hkb : ∀ m, KAll pc comps m → ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      mutualBlockKername iv.all ≠ toKername m)
    (hCs : ∀ c, Γ.C c → CtorMet (findConst pc.decls) comps c)
    (hProp : ∀ m n iv, CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type = .ok false)
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    EnvCtorOk Γ lenv :=
  envCtor_ofX hE hΓF hH hD hbool hC hNP hCC hkb hCs hProp (fun _ h => h.elim) htr

end LcnfProof.Sim.Adequacy
