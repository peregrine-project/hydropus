import EraseProof.Machine.CasesCtor

/-!
# The simulation for machine naturals: `Quot.mk`

`ErasesM.quot_inv`: inversion of the erasure of a `Quot.mk` or `Quot.lift` spine. `simM_quotMk`: the
case `SrcEvalM.quotMk` of the simulation. An element of a quotient is represented by an element of
the type.
Counterpart: none in MetaRocq (Rocq has no quotients); the `eval_construct` case of
`erases_correct` for the constructor `Quot.mk`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **An erasure of a `Quot.mk` or `Quot.lift` spine** with at least its arity (`Erases.quot_inv`). -/
theorem ErasesM.quot_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {qv : QuotVal}
    {us : List Level} {as : List Lean.Expr} {ar : Nat}
    {tb : LBTerm} (hc : findDecl σ.decls c = some (.quotInfo qv))
    (har : quotEvalArity qv.kind = some ar) (hle : ar ≤ as.length)
    (h : ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
    (∃ α r a extra a' extra', qv.kind = .ctor ∧ as = [α, r, a] ++ extra ∧
      ErasesM E B lps σ Γ Δ a a' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' →
        ErasesM E B lps σ Γ Δ x x') ∧
      tb = mkApps a' extra') ∨
    (∃ α r β f h q extra f' q' extra', qv.kind = .lift ∧ as = [α, r, β, f, h, q] ++ extra ∧
      ErasesM E B lps σ Γ Δ f f' ∧ ErasesM E B lps σ Γ Δ q q' ∧ extra.length = extra'.length ∧
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' →
        ErasesM E B lps σ Γ Δ x x') ∧
      tb = mkApps f' (q' :: extra')) := by
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray →
        c = c' ∧ us = us' ∧ as = as' := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  have hfn0 := SrcDefeq.getAppFn_mkAppN_const c us as
  have hsa : specialArity σ c = some ar := by
    unfold specialArity; rw [hc]; exact har
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ hfn0
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | quotMk hc' hk ha hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hc'; cases hc'
    exact .inr (.inl ⟨_, _, _, _, _, _, hk, rfl, ha, hlex, hext, rfl⟩)
  | quotLift hc' hk hf hq hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [hc] at hc'; cases hc'
    exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, hk, rfl, hf, hq, hlex, hext, rfl⟩)
  | ctor hc' | recLet hc' | recFix hc' | natRec hc' =>
    obtain ⟨rfl, -, -⟩ := inj hx
    rw [hc] at hc'; cases hc'
  | cases hco | casesReduced hco | casesNat hco =>
    obtain ⟨rfl, -, -⟩ := inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hc] at hd; cases hd
  | app hns =>
    exact absurd ⟨c, us, hfn, .inr (.inr (.inl ⟨qv, hc, by rw [har]; rfl⟩))⟩ hns
  | const _ hsa' =>
    cases hfn
    rw [hsa] at hsa'
    cases hsa'
  | fixVar | constFix | natZero =>
    obtain ⟨rfl, -, rfl⟩ := SrcDefeq.spine_const hx
    cases hk : qv.kind <;> rw [hk] at har <;> simp only [quotEvalArity, reduceCtorEq,
      Option.some.injEq] at har <;> simp only [List.length_nil] at hle <;> omega
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    rw [hc] at hcv; cases hcv
  | eta heta =>
    obtain ⟨rfl, -, rfl⟩ := inj hx
    obtain ⟨ar', har', hlt⟩ := SimCases.etaSpine?_lt heta
    rw [hsa] at har'
    cases har'
    omega
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

/-- **`Quot.mk α r a`** (`SrcEvalM.quotMk`). -/
theorem simM_quotMk (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {qv : QuotVal} {α r a a' : Lean.Expr}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor)
    (ha : SrcEvalM σ (SrcConv E B lps) a a') (iha : SimM E B lps σ lenv a a') :
    SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray)
      (mkAppN (.const c us) ([α, r, a'] : List Lean.Expr).toArray) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hev : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray)
      (mkAppN (.const c us) ([α, r, a'] : List Lean.Expr).toArray) := .quotMk hc hk ha
  have hnl : ∀ x, mkAppN (Lean.Expr.const c us) ([α, r, a'] : List Lean.Expr).toArray ≠
      .lit (.natVal x) := fun x h =>
    CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) h.symm
  rcases ErasesM.quot_inv H hc (by rw [hk]; rfl) (by simp) her with ⟨rfl, hbx⟩ |
    ⟨_, _, a₁, extra, a'', extra', -, hl₁, ha'', hlex, -, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hk₂, -⟩
  · exact simM_box H sr hev hbx
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₁
    obtain ⟨-, -, rfl, rfl⟩ := hl₁
    obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlex.symm)
    obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
    rw [hk] at hB
    simp only [quotKindOf] at hB
    obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
    cases hsat with
    | quotEta _ hlt => simp [quotArity] at hlen hlt; omega
    | @quotMk _ α₀ r₀ a₀ rest _ u hu =>
    obtain rfl : rest = List.nil := by simpa using hlen
    have ha₀ : TrM E B lps .nil List.nil a a₀ := hargs 2 a a₀ rfl rfl
    have ht' : E[.nil] ⊢ Metalean.Expr.quotMk η u α₀ r₀ a₀ : T := ht
    obtain ⟨_, _, _, -, -, haT, -⟩ := ht'.quotMk_prem
    obtain ⟨vb, hvb, hevb, -⟩ := iha ha₀ ⟨_, haT.right⟩ ha'' hdeps
    exact ⟨vb, .quotMk (extra := List.nil) (extra' := List.nil) hc hk hvb rfl
      (fun _ _ _ h => by simp at h), hevb, fun x hx => absurd hx (hnl x)⟩
  · rw [hk] at hk₂; cases hk₂

end EraseProof.Machine
