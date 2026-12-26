import Pipeline.Spec.RiskCases
import Pipeline.Spec.Statements

/-!
# Application spines of constants and the recognized `Nat.casesOn`

* `spineArgs e`: the arguments of an application spine. `mkAppN_const_inj'`: two equal spines headed
  by constants have the same constant, levels and arguments.
* `NatCasesIV iv`: the recognized `casesOn` of `Nat` has no parameter, no index and two
  constructors, as in Lean's `Init`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N

namespace Pipeline.Spec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- The arguments of an application spine, outermost last. -/
def spineArgs : Lean.Expr → List Lean.Expr
  | .app f a => spineArgs f ++ [a]
  | _ => []

theorem spineArgs_foldl (f : Lean.Expr) :
    ∀ as : List Lean.Expr, spineArgs (as.foldl .app f) = spineArgs f ++ as
  | [] => (List.append_nil _).symm
  | a :: as => by
    rw [List.foldl_cons, spineArgs_foldl _ as, spineArgs, List.append_assoc, List.singleton_append]

theorem mkAppN_const_inj' {c c' : Name} {us us' : List Level} {as as' : List Lean.Expr}
    (h : mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray) :
    c = c' ∧ us = us' ∧ as = as' := by
  have h1 := congrArg Lean.Expr.getAppFn h
  have h2 := congrArg spineArgs h
  rw [getAppFn_mkAppN_const', getAppFn_mkAppN_const'] at h1
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl, spineArgs_foldl, spineArgs_foldl] at h2
  cases h1
  exact ⟨rfl, rfl, by simpa [spineArgs] using h2⟩

theorem spineArgs_mkAppN (c : Name) (us : List Level) (as : List Lean.Expr) :
    spineArgs (mkAppN (.const c us) as.toArray) = as := by
  rw [mkAppN_eq_foldl, spineArgs_foldl]; rfl

/-- The recognized `casesOn` of `Nat` as in Lean: no parameter, no index, two constructors. -/
structure NatCasesIV (iv : InductiveVal) : Prop where
  name : iv.name = ``Nat
  params : iv.numParams = 0
  indices : iv.numIndices = 0
  ctors : iv.ctors.length = 2

/-- **The erasure of a saturated `Nat.casesOn` spine** is `□` or the rule `casesNat`, under locals
without a fix variable. -/
theorem ErasesM.casesNat_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} {iv : InductiveVal}
    {as : List Lean.Expr} {tb : LBTerm} (hc : σ.casesOn? c = some iv) (hiv : NatCasesIV iv)
    (hlen : as.length = casesArity iv) (hΔ : ∀ y, Δ.findFix y = none)
    (h : ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
      ∃ mot d z s d' z' s' nn, as = [mot, d, z, s] ∧ tb = casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 s') ∧
        ErasesM E B lps σ Γ Δ d d' ∧ ErasesM E B lps σ Γ Δ z z' ∧ ErasesM E B lps σ Γ Δ s s' := by
  have h4 : as.length = 4 := by
    rw [hlen, casesArity, casesMajor, hiv.params, hiv.indices, hiv.ctors]
  have hsa := specialArity_isSome_casesOn hc
  obtain ⟨dv, hdv⟩ := EraseProof.SrcDefeq.casesOn?_defn hc
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  have hfn : x.getAppFn = .const c us := hx ▸ getAppFn_mkAppN_const' c us as
  have hargs : spineArgs x = as := hx ▸ spineArgs_mkAppN c us as
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | casesNat hco _ hd hz hs hl hall =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    rw [hc] at hco; cases hco
    rename_i extra extra' _
    have he : extra.length = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h4; omega
    obtain rfl := List.eq_nil_of_length_eq_zero he
    obtain rfl := List.eq_nil_of_length_eq_zero (hl.symm.trans he)
    exact .inr ⟨_, _, _, _, _, _, _, _, List.append_nil _, rfl, hd, hz, hs⟩
  | cases hco hne =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj' hx
    rw [hc] at hco; cases hco
    exact absurd hiv.name hne
  | casesReduced hco _ hcs =>
    obtain ⟨rfl, rfl, -⟩ := mkAppN_const_inj' hx
    rw [hc] at hco; cases hco
    have := hiv.ctors; rw [hcs] at this; cases this
  | eta heta =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
    obtain ⟨ar, har, hlt⟩ : ∃ ar, specialArity σ c = some ar ∧ as.length < ar := by
      unfold EvalEnv.etaSpine? at heta
      split at heta
      · rename_i ar _ har
        split at heta
        · exact ⟨ar, har, by assumption⟩
        · cases heta
      · cases heta
    have : specialArity σ c = some (casesArity iv) := by simp [specialArity, hdv, hc]
    rw [this] at har; cases har; omega
  | ctor hcv | quotMk hcv | quotLift hcv | recLet hcv | recFix hcv | natRec hcv =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hdv] at hcv; cases hcv
  | app hns =>
    exact absurd ⟨c, us, by simpa [Lean.Expr.getAppFn] using hfn, .inr (.inl (by rw [hc]; rfl))⟩ hns
  | const _ hsa' => cases hfn; rw [hsa'] at hsa; cases hsa
  | fixVar _ _ hF => rw [hΔ] at hF; cases hF
  | constFix _ _ hco => cases hfn; rw [hc] at hco; cases hco
  | natZero => simp only [spineArgs] at hargs; subst hargs; simp at h4
  | natSucc => simp only [spineArgs, List.nil_append] at hargs; subst hargs; simp at h4
  | bvar | fvar | lam | letE | proj | mdata | litSmall | litBig | litVal => cases hfn

/-- **`Nat.casesOn` on `0`** (`SrcEvalM.casesLitZero`): from the number form of the induction
hypothesis on the discriminant and the induction hypothesis on the zero alternative. -/
theorem erasesM_case_casesNat_zero {c : Name} {us : List Level} {iv : InductiveVal}
    {as : List Lean.Expr} {m alt v : Lean.Expr} {tb : LBTerm} (hc : σ.casesOn? c = some iv)
    (hiv : NatCasesIV iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (halt : as[casesMajor iv + 1]? = some alt)
    (hne : ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray))
    (H : CasesEnvS defaultFlags lenv)
    (h : ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) tb)
    (ihm : ∀ td, ErasesM E B lps σ .nil List.nil m td →
      LBEvalS RNatS defaultFlags lenv td (enc 0))
    (iha : ∀ tz, ErasesM E B lps σ .nil List.nil alt tz →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv tz vb) :
    ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv tb vb := by
  rcases ErasesM.casesNat_inv hc hiv hlen findFix_nil h with ⟨-, hb⟩ |
    ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, hz, -⟩
  · exact absurd hb hne
  · have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
    rw [h1] at hm halt
    cases hm; cases halt
    obtain ⟨vb, hv, hzv⟩ := iha _ hz
    exact ⟨vb, hv, evalS_casesNat_zero H (ihm _ hd) hzv⟩

/-- **`Nat.casesOn` on `k + 1`** (`SrcEvalM.casesLitSucc`): the successor alternative `s` applied
to the literal `k` erases by `ErasesM.app` (no special spine) and `litVal`; the induction
hypothesis on `s k` gives the value. -/
theorem erasesM_case_casesNat_succ {c : Name} {us : List Level} {iv : InductiveVal}
    {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat} {tb : LBTerm}
    (hc : σ.casesOn? c = some iv) (hiv : NatCasesIV iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (halt : as[casesMajor iv + 2]? = some alt)
    (hne : ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray))
    (hns : ¬ SpecialSpine σ alt) (H : CasesEnvS defaultFlags lenv)
    (h : ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) tb)
    (ihm : ∀ td, ErasesM E B lps σ .nil List.nil m td →
      LBEvalS RNatS defaultFlags lenv td (enc (k + 1)))
    (iha : ∀ ts, ErasesM E B lps σ .nil List.nil (.app alt (.lit (.natVal k))) ts →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv ts vb) :
    ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv tb vb := by
  rcases ErasesM.casesNat_inv hc hiv hlen findFix_nil h with ⟨-, hb⟩ |
    ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact absurd hb hne
  · have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
    rw [h1] at hm halt
    cases hm; cases halt
    obtain ⟨vb, hv, hsv⟩ := iha _ (.app hns hs .litVal)
    exact ⟨vb, hv, evalS_casesNat_succ H (ihm _ hd) hsv⟩

/-! ## The `Bool` results -/

/-- **The source value of a `Bool` result erases to its λ□ result** (`Nat.beq`, `Nat.ble`), when
`σ` declares `Bool` as Lean does (`BoolDecl`) and `Bool` is not a proposition. -/
theorem erasesM_res_bool (hB : BoolDecl σ) (hp : ¬ PropInductive E B ``Bool) (b : Bool)
    {v : Lean.Expr} (hv : resExpr (.bool b) = some v) :
    ErasesM E B lps σ .nil List.nil v (NatRes.bool b).toLB := by
  obtain ⟨hid, ⟨cf, hf, hf0, hfi, hfp, hff⟩, ⟨ct, ht, ht1, hti, htp, htf⟩⟩ := hB
  cases hv
  cases b
  · have h := ErasesM.ctor (E := E) (B := B) (lps := lps) (Γ := .nil) (Δ := List.nil)
      (us := List.nil) (as := List.nil) (as' := List.nil) hf (by rw [hfi]; decide) (hfi ▸ hp)
      (hfi ▸ hid) (by simp [hfp, hff]) rfl (by simp)
    rw [hf0] at h
    exact h
  · have h := ErasesM.ctor (E := E) (B := B) (lps := lps) (Γ := .nil) (Δ := List.nil)
      (us := List.nil) (as := List.nil) (as' := List.nil) ht (by rw [hti]; decide) (hti ▸ hp)
      (hti ▸ hid) (by simp [htp, htf]) rfl (by simp)
    rw [ht1] at h
    exact h

end Pipeline.Spec
