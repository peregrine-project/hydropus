import LcnfProof.Sim.AdequacyGlobals

/-!
# The environment facts of `EnvOk` that are facts about `pc.decls`

`envOk_of`: `EnvOk` from its clause `ctor` (`EnvCtorOk`, every constructor of `Γ.C` is in the
λ□ environment; derived from the translation in `Sim/AdequacyCtor.lean`) and `EnvWf`. The other clauses (`ctorMem`, `natNotProp`, `boolFalse`,
`boolTrue`) hold for a well-formed environment.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

/-- The clause `ctor` of `EnvOk`: every constructor of `Γ.C`, except `Nat.zero` and `Nat.succ`, is
in the λ□ environment with its parameters and fields, in a non-propositional inductive. -/
def EnvCtorOk (Γ : Ctx) (lenv : GlobalDeclarations) : Prop :=
  ∀ c ind cidx np nf, Γ.C c → ctorTab Γ.F c = some (ind, cidx, np, nf) → c ≠ ``Nat.zero →
    c ≠ ``Nat.succ → ∃ mib oib cb, lookupCtor lenv ind cidx = some (mib, oib, cb) ∧
      mib.npars = np ∧ cb.nargs = nf ∧ oib.propositional = false

theorem envOk_of {pc : PureCtx} {Γ : Ctx} {Xc : Name → Prop} {lenv : GlobalDeclarations}
    (hF : Γ.F = findConst pc.decls) (hE : EnvWfX pc Xc)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hc : EnvCtorOk Γ lenv) : EnvOk Γ lenv where
  ctor := hc
  ctorMem c ci iv hci hiv := by
    rw [hF] at hci hiv
    obtain ⟨iv', hiv', hidx, -⟩ := hE.ctor _ _ hci
    rw [hiv] at hiv'; cases hiv'
    exact List.mem_of_getElem? hidx
  natNotProp := by
    obtain ⟨z, hz, hzi, -, -⟩ := hE.natZero
    obtain ⟨sc, hsc, hsi, -, -⟩ := hE.natSucc
    obtain ⟨iv, hiv, hzidx, -⟩ := hE.ctor _ _ hz
    obtain ⟨iv', hiv', hsidx, -⟩ := hE.ctor _ _ hsc
    rw [hzi] at hiv; rw [hsi, hiv] at hiv'; cases hiv'
    obtain ⟨hn, -⟩ := hE.ctors _ _ hiv
    have hz' := List.mem_of_getElem? hzidx
    have hs' := List.mem_of_getElem? hsidx
    have h2 : iv.ctors.length ≠ 1 := by
      intro h1
      match h : iv.ctors, h1 with
      | [a], _ =>
        rw [h] at hz' hs'
        simp only [List.mem_singleton] at hz' hs'
        exact absurd (hs'.trans hz'.symm) (by decide)
    simp [propLike, inductOf, hF, hiv, hn, h2]
  boolFalse := by
    obtain ⟨cf, ct, hf, hfi, hf0, ht, hti, ht1, hfp, hfn, htp, htn⟩ := hE.boolCtors
    unfold indIdOf at hbool
    split at hbool
    · rename_i iv hiv
      simp only [Option.some.injEq] at hbool
      rw [← hbool, hF, ctorTab_of hf (hfi ▸ hiv), hfi, hf0, hfp, hfn]
    · cases hbool
  boolTrue := by
    obtain ⟨cf, ct, hf, hfi, hf0, ht, hti, ht1, hfp, hfn, htp, htn⟩ := hE.boolCtors
    unfold indIdOf at hbool
    split at hbool
    · rename_i iv hiv
      simp only [Option.some.injEq] at hbool
      rw [← hbool, hF, ctorTab_of ht (hti ▸ hiv), hti, ht1, htp, htn]
    · cases hbool

end LcnfProof.Sim.Adequacy
