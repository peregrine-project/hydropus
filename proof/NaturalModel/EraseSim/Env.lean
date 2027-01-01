import NaturalModel.EraseSim.Terms
import EraseProof.Bridge.WkEnv
import EraseProof.Bridge.ProgEnv
import EraseProof.Relation.Extend

/-!
# The environment

The λ□ environment `lenv` that the pipeline emits is related to the erasure parameters `Ep`
constant by constant (`GoodK`): a λ□ constant `k = toKername c`, where `c` is bound to
the Metalean definition `η`, is related to `Ep.cst η`. With `Ep.cst η = erG Ep (E.get η).defValue`
(the erasure parameters that `defs_model` constructs, `ADefModel.erases`, read through
`er_instL`), this holds for every constant reachable in the erasure's dependency relation, by
induction on its derivation: the constant's λ□ body is an erasure of its Lean value,
whose translation is the definition's body (`ProgEnv.lookup_def`), and the term lemma relates the
two given the relation for the constants of the body (the induction hypothesis).

Per-run hypotheses on the emitted environment (decidable on the program): every λ□ constant has a
body (`hbody`: no axioms or `@[extern]` remappings), every body is in the core (`hcore`: in
particular no fixpoint, so no definition erased through its compiled pre-definition), and the
declarations with λ□ constants are definitions (`hdefs`).
-/

namespace NaturalModel.EraseSim

open Lean EraseProof NaturalModel.Asm NaturalModel.SetModel.Real

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lenv : GlobalDeclarations} {Ep : ErParams ζ}

/-- The per-run hypotheses on the emitted λ□ environment and the program. -/
structure EnvHyps (P : List ConstantInfo) (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) (Ep : ErParams ζ) : Prop where
  henv : ProgEnv P ζ E B
  hsub : SubEnv σ.decls P
  /-- `toKername` is injective on the names the program binds (`KernameInj` over `P`). -/
  hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂
  hbody : ∀ kn cb, lookupConst lenv kn = some cb → cb.cst_body.isSome = true
  hcore : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → coreOK b = true
  hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
    ∃ v, ci = .defnInfo v
  /-- The erasure parameters for definitions (`ADefModel.erases`, via `er_instL`). -/
  hEp : ∀ {nl : Nat} (η : Metalean.Head ζ (.const .def nl)), Ep.cst η = erG Ep (E.get η).defValue
  hpb : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → PB lenv b

private theorem findDecl_isSome_of_mem' {P : List ConstantInfo} {c : Name} (h : c ∈ P.map (·.name)) :
    (findDecl P c).isSome = true := by
  induction P with
  | nil => simp at h
  | cons ci P ih =>
    rw [findDecl_cons]
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm (by simpa using hne)
      · exact ih h

/-- Every λ□ constant reachable in the erasure's dependency relation satisfies the environment
relation. -/
theorem deps_good (H : EnvHyps P E B σ lenv Ep) (O : ∀ lps, ErasesSimOpen E B lps σ lenv Ep)
    {tb : LBTerm} (hd : ErasesDeps E B σ lenv tb) : ∀ k, HasConst k tb → GoodK B lenv Ep k := by
  induction hd with
  | box | bvar | fvar => intro k hk; exact hk.elim
  | lambda _ ih => intro k hk; exact ih k hk
  | letIn _ _ ihv ihb => intro k hk; rcases hk with hk | hk; exacts [ihv k hk, ihb k hk]
  | app _ _ ihf iha => intro k hk; rcases hk with hk | hk; exacts [ihf k hk, iha k hk]
  | construct | case | proj | fix => intro k hk; exact hk.elim
  | @const c ci cb hci hlk hdecl hbd ih =>
    intro k hk
    simp only [HasConst] at hk
    subst hk
    intro c' kind nl η hkc hB
    -- the declaration is a definition, bound to a Metalean definition
    obtain ⟨v, rfl⟩ := H.hdefs c ci hci (by rw [hlk]; rfl)
    obtain ⟨η', hB', htr⟩ := H.henv.lookup_def (Extend.findDecl_sub H.hsub hci)
    -- `c'` is `c`
    have hc' : c' = c := H.hinjB c' c (by rw [hB]; simp) (by rw [hB']; simp) hkc
    subst hc'
    rw [hB'] at hB
    cases hB
    -- its λ□ body
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (H.hbody _ _ hlk)
    have hcb := H.hcore _ _ _ hlk hb
    unfold ErasesDecl at hdecl
    simp only [ConstantInfo.value?] at hdecl
    rcases hdecl with ⟨-, hnone⟩ | ⟨-, -, b', hb', her⟩ | ⟨-, pre, ms, i, m, -, hfix, -⟩
    · rw [hb] at hnone; cases hnone
    · rw [hb] at hb'
      cases hb'
      have hrel := erases_errel (O v.levelParams) (n := 0) (Γ := .nil) her (ih b hb) (hbd b hb) (H.hpb _ _ _ hlk hb) .nil _ htr hcb
      rw [← H.hEp] at hrel
      exact .delta hlk hb hrel
    · rw [hb] at hfix
      cases hfix
      simp [coreOK] at hcb

end NaturalModel.EraseSim
