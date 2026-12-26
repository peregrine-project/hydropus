import EraseProof.Partial.QuotLiftX7

/-!
# The `proj` case at a structure in `Prop`, over `SrcEvalDC`

`fundC7_projP`: an erasure by the `proj` rule of a projection out of a structure whose block is in
`Prop` satisfies `FundC7`. The typed image of the static instance is the recursor term of the
projection, whose major is typed at the structure's inductive type (`trM_proj_major_ind7`). The
runs of the value instance are `proj` and `projProp` (`srcEvalDC_proj_inv7`); both evaluate the
major. The major's motive relates its value to a λ□ value at the inductive type, and at an
inductive type of a `Prop` block the λ□ value is `□`: by the first disjunct of the value relation, or by
its clause on `Prop` blocks. So the λ□ projection runs to `□`
(`LBEval.projProp`, the λ□ environment marking the block as propositional, `hLP`), and the
projection's static type is erased (`SimInd.projOfProp_isErasable`: a projection out of a `Prop`
structure is typed only at a proof field), so `□` is related to the run's value.

A projection out of a structure that is not in `Prop` (never-zero level) stays a field of
`FundC7Open`: the field's static type against the projection's type is missing.

Counterpart: the `eval_proj` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`) at
a propositional inductive, λ□'s `eval_proj_prop` (`MR E/EWcbvEval.v:238`); the typed proof has
the corresponding cases in `Simulation/Ind.lean`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- Iterated instantiation commutes with a projection (a substitution fact, no counterpart). -/
theorem instL_proj7 {S : Name} {i : Nat} : ∀ (γ : List Lean.Expr) (e : Lean.Expr),
    instL γ (.proj S i e) = .proj S i (instL γ e)
  | [], _ => rfl
  | a :: γ, e => instL_proj7 γ (e.instantiate1' a)

/-- Iterated closed substitution commutes with a λ□ projection (`MR E/ECSubst.v`, `substl`). -/
theorem substl_proj7 {p : ProjectionInfo} : ∀ (ts : List LBTerm) (t : LBTerm),
    substl ts (.proj p t) = .proj p (substl ts t)
  | [], _ => rfl
  | u :: ts, t => substl_proj7 ts (csubst u 0 t)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The major premise of a typed projection is typed at the structure's inductive type**
(`SimInd.trM_proj_major` with the type: `recr_major` on the projection's recursor term). -/
theorem trM_proj_major_ind7 {S : Name} {i : Nat} {e : Lean.Expr}
    {t T : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil [] (.proj S i e) t) (ht : E[.nil] ⊢ t : T) :
    ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Metalean.Level lps.length)
      (ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0)
      (is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0)
      (e₀ : Metalean.Expr ζ lps.length 0),
      B S = some (.ind η s) ∧ TrM E B lps .nil [] e e₀ ∧ E[.nil] ⊢ e₀ : .ind η s ls ps is := by
  generalize hx : Lean.Expr.proj S i e = x at he
  cases he with
  | projStruct hst hi hS he' =>
    cases hx
    exact ⟨_, _, _, _, _, _, _, hS, he', recr_major (by rw [← hst.projTerm_eq_recr]; exact ht)⟩
  | projProof hi hS hs hc hr hf hns he' =>
    cases hx
    exact ⟨_, _, _, _, _, _, _, hS, he', recr_major (by rw [projProofTerm] at ht; exact ht)⟩
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **The `proj` case at a structure in `Prop`**, relative to the λ□ environment marking the
block as propositional (`hLP`) and to the rule's conclusions being constant spines (`hhc`). -/
theorem fundC7_projP (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {S : Name} {iid : InductiveId} {iv : InductiveVal} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {e' : LBTerm} {i : Nat} (hP : PropInductive E B S)
    (hLP : indIsPropAndPars L iid = some (true, iv.numParams))
    (ih : FundC7 E B lps Rule σ C L K Γ Δ e e') :
    FundC7 E B lps Rule σ C L K Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e') := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v m hm hv
  rw [instL_proj7] at ht hv
  rw [substl_proj7]
  obtain ⟨ι, η, s, ls, ps, is, e₀, hBS, he₀, he₀T⟩ := trM_proj_major_ind7 ht hty
  have hEr : ErasedTy E lps T₀ := by
    obtain ⟨T', hT', hk'⟩ := SimInd.projOfProp_isErasable hP ht hty
    exact erasedTy_conv hE (Metalean.Defeq.uniqTy hE .nil hT' hty) hk'
  obtain ⟨ι₁, η₁, s₁, hB₁, hz⟩ := hP
  rw [hBS] at hB₁
  cases hB₁
  have key : ∀ (c1 : Nat) (mv : Lean.Expr), c1 + 1 ≤ k →
      SrcEvalDC Rule σ C c1 (instL γ e) mv →
      LBEval defaultFlags L (.proj ⟨iid, iv.numParams, i⟩ (substl γb e')) .box := by
    intro c1 mv hc1 hrun
    obtain ⟨mb, hme, hmr⟩ := ih k hkK γs γ γb hT hR e₀ _ he₀ he₀T mv c1 (by omega) hrun
    obtain ⟨k', hk'⟩ : ∃ k', k - c1 = k' + 1 := ⟨k - c1 - 1, by omega⟩
    rw [hk', ValRelC7] at hmr
    have hmb : mb = .box := by
      rcases hmr with ⟨-, rfl⟩ | ⟨-, -, -, hprop⟩
      · rfl
      · exact hprop ι η s ls ps is (Metalean.Defeq.uniqTy hE .nil he₀T he₀T) hz
    subst hmb
    exact .projProp rfl hme hLP
  rcases srcEvalDC_proj_inv7 hhc hv with ⟨c1, mv, fs, rfl, hrun, -, -⟩ |
    ⟨c1, mv, rfl, -, hrun, -, -⟩
  · exact ⟨.box, key c1 mv hm hrun, valRelC7_box hEr⟩
  · exact ⟨.box, key c1 mv hm hrun, valRelC7_box hEr⟩

end

end EraseProof.Partial
