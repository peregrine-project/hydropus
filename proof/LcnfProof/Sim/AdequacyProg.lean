import LcnfProof.Sim.Adequacy

/-!
# The source program agrees with the constructor table (`ProgOk`)

`progOk_of`: the program `progOfComps` of components in the fragment, over a well-formed
environment (`EnvWf`), satisfies `ProgOk`: its constructors are those of `ctorTab` except
`Nat.succ`, `Nat.zero` has no parameters and no fields, and `Nat.succ` is the builtin.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

theorem progOk_of {pc : PureCtx} {Γ : Ctx} {Xc : Name → Prop} (hF : Γ.F = findConst pc.decls) (hE : EnvWfX pc Xc)
    {comps : List Component} (hfrag : InFragment comps) :
    ProgOk Γ (progOfComps Γ.F comps) where
  ctor c np nf h := by
    simp only [progOfComps] at h
    split at h
    · cases h
    · rename_i hs
      refine ⟨by simpa using hs, ?_⟩
      split at h
      · rename_i ci hci
        cases h
        rw [hF] at hci ⊢
        obtain ⟨iv, hiv, -, -⟩ := hE.ctor _ _ hci
        exact ⟨_, _, ctorTab_of hci hiv⟩
      · cases h
  ctorOf c ind cidx np nf h hs := by
    simp only [progOfComps, show (c == ``Nat.succ) = false by simpa using hs]
    simp only [ctorTab] at h
    split at h
    · rename_i ci hci
      split at h
      · cases h; simp [hci]
      · cases h
    · cases h
  zero := by
    obtain ⟨ci, hci, -, h1, h2⟩ := hE.natZero
    simp [progOfComps, hF, hci, h1, h2]
  succDecl := by
    simp only [progOfComps]
    cases h : comps.flatten.find? (·.1 == ``Nat.succ) with
    | none => rfl
    | some p =>
      have hp := List.find?_some h
      have hm := List.mem_of_find?_eq_some h
      simp only [beq_iff_eq] at hp
      rcases hfrag p hm with ⟨-, hne, -⟩ | ⟨hb, -⟩
      · exact absurd hp hne
      · rw [hp] at hb; simp [builtinNames] at hb
  succPrim := rfl

end LcnfProof.Sim.Adequacy
