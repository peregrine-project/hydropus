import EraseProof.Partial.DepsEval8

/-!
# Erased dependencies along an inclusion of λ□ environments

`erasesDeps_mono9`: a λ□ term whose dependencies are erasures in `L` has them in
every λ□ environment `L'` that holds `L`'s constant and inductive entries
(`erasesInd_mono9` for the inductive blocks). With `erasesDeps_eval8` it gives the dependencies of
the argument values that the implementation's simulation receives in the larger environment
`lenvI` (the form of `ImplEnvC.argsDeps` in `lenvI`).

Counterpart: MetaRocq's `erases_deps_weaken` (`MR E/ESubstitution.v`).
-/

open Lean Erasure

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {L L' : GlobalDeclarations}

/-- `ErasesInd` along an inclusion of the inductive entries. -/
theorem erasesInd_mono9 (hI : ∀ i r, lookupInd L i = some r → lookupInd L' i = some r)
    {T : Name} (h : ErasesInd E B σ L T) : ErasesInd E B σ L' T := by
  obtain ⟨iv, hiv, hall⟩ := h
  refine ⟨iv, hiv, fun j n hn => ?_⟩
  obtain ⟨iv', mib, ob, h1, h2, h3⟩ := hall j n hn
  exact ⟨iv', mib, ob, h1, hI _ _ h2, h3⟩

/-- **Erased dependencies along an inclusion of λ□ environments** (MetaRocq's `erases_deps_weaken`). -/
theorem erasesDeps_mono9 (hC : ∀ c d, lookupConst L c = some d → lookupConst L' c = some d)
    (hI : ∀ i r, lookupInd L i = some r → lookupInd L' i = some r)
    {t : LBTerm} (h : ErasesDeps E B σ L t) : ErasesDeps E B σ L' t := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ihv ihb => exact .letIn ihv ihb
  | app _ _ ihf iha => exact .app ihf iha
  | const hci hlk hd _ ih => exact .const hci (hC _ _ hlk) hd ih
  | construct hT hind _ ih => exact .construct hT (erasesInd_mono9 hI hind) ih
  | case hT hind _ _ ihd ihb => exact .case hT (erasesInd_mono9 hI hind) ihd ihb
  | proj hT hind _ ihd => exact .proj hT (erasesInd_mono9 hI hind) ihd
  | fix _ ih => exact .fix ih

/-- **The dependencies of a λ□ value in the larger environment**: a term with dependencies in `L`,
evaluated in `L'` that holds `L`'s entries, has a value with dependencies in `L'`
(`erasesDeps_mono9` with `erasesDeps_eval8`). -/
theorem erasesDeps_eval_mono9 (hC : ∀ c d, lookupConst L c = some d → lookupConst L' c = some d)
    (hI : ∀ i r, lookupInd L i = some r → lookupInd L' i = some r) {fl : WcbvFlags}
    {t v : LBTerm} (hdeps : ErasesDeps E B σ L t) (hev : LBEval fl L' t v) :
    ErasesDeps E B σ L' v :=
  erasesDeps_eval8 hev (erasesDeps_mono9 hC hI hdeps)

end

end EraseProof.Partial
