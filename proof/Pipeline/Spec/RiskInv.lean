import Pipeline.Spec.Risk

/-!
# Inversion of `ErasesM` at literals and table constants

An arbitrary derivation of
`ErasesM` at a literal or at a spine of a table constant is one of the rules the eraser uses
there (or `□`), so that the target-side lemmas of `Pipeline/Spec/Risk.lean` apply.

* `ErasesM.lit_inv`: a literal erases by `litSmall`, `litBig`, `litVal` or `box`.
* `ErasesM.plain_inv`: a term whose head is a plain constant (no special arity, not `Nat.zero`
  nor `Nat.succ`, axiomatized) erases by `app`, `const` or `box`, under locals without a fix
  variable. Counterpart: MetaRocq's inversions of `erases` at `tApp` and `tConst`
  (`E/Extract.v:101`, `:104`) and MetaRocq's `erases_mkApps_inv` (`E/ErasureProperties.v:105`).
-/

open Lean Erasure EraseProof AsmNat

namespace Pipeline.Spec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}

theorem getAppFn_mkAppN_const' (c : Name) (us : List Level) (as : List Lean.Expr) :
    (mkAppN (.const c us) as.toArray).getAppFn = .const c us := by
  rw [mkAppN_eq_foldl]
  induction as using List.reverseRecOn with
  | nil => rfl
  | append_singleton as a ih => simp [List.foldl_append, Expr.getAppFn, ih]

theorem specialArity_isSome_ctor {c : Name} {cv : ConstructorVal}
    (h : findDecl σ.decls c = some (.ctorInfo cv)) : (specialArity σ c).isSome := by
  simp [specialArity, h]

theorem specialArity_isSome_rec {c : Name} {rv : RecursorVal}
    (h : findDecl σ.decls c = some (.recInfo rv)) : (specialArity σ c).isSome := by
  simp [specialArity, h]

theorem specialArity_isSome_quot {c : Name} {qv : QuotVal}
    (h : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor ∨ qv.kind = .lift) :
    (specialArity σ c).isSome := by
  rcases hk with hk | hk <;> simp [specialArity, h, hk, quotEvalArity]

theorem specialArity_isSome_casesOn {c : Name} {iv : InductiveVal}
    (h : σ.casesOn? c = some iv) : (specialArity σ c).isSome := by
  obtain ⟨d, hd⟩ := EraseProof.SrcDefeq.casesOn?_defn h
  simp [specialArity, hd, h]

theorem specialArity_isSome_eta {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (h : σ.etaSpine? c us as = some e') : (specialArity σ c).isSome := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i ar _ har
    rw [har]; rfl
  · cases h

/-- **A literal erases by `litSmall`, `litBig`, `litVal` or `box`.** -/
theorem ErasesM.lit_inv {k : Nat} {tb : LBTerm}
    (h : ErasesM E B lps σ Γ Δ (.lit (.natVal k)) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (.lit (.natVal k))) ∨
      (k ≤ machineMaxLiteral ∧ tb = primN k) ∨
      (machineMaxLiteral < k ∧ ErasesM E B lps σ Γ Δ (natLimbSplit k) tb) ∨ tb = enc k := by
  generalize hx : Lean.Expr.lit (.natVal k) = x at h
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | litSmall h1 => cases hx; exact .inr (.inl ⟨h1, rfl⟩)
  | litBig h1 h2 => cases hx; exact .inr (.inr (.inl ⟨h1, h2⟩))
  | litVal => cases hx; exact .inr (.inr (.inr rfl))
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | mdata | natZero
    | natSucc => cases hx
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exfalso
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [getAppFn_mkAppN_const'] at h1
    cases h1

/-- A plain constant: no special arity (not a constructor, recognized `casesOn`, quotient or
recursor), not `Nat.zero` or `Nat.succ`, and axiomatized in `σ` (no compiled pre-definition is
erased for it; an `@[extern]` operation under `extern := .preferAxiom`). The constants of
`kernelOps` are plain in the environments of the `.machine` front. -/
structure PlainC (σ : EvalEnv) (c : Name) : Prop where
  arity : specialArity σ c = none
  zero : c ≠ ``Nat.zero
  succ : c ≠ ``Nat.succ
  ax : ∀ ci, findDecl σ.decls c = some ci → σ.axiomatized ci = true

/-- **A term whose head is a plain constant erases by `app`, `const` or `box`**, under locals
without a fix variable. -/
theorem ErasesM.plain_inv {c : Name} {e : Lean.Expr} {us : List Level} {tb : LBTerm}
    (hc : PlainC σ c) (hfn : e.getAppFn = .const c us) (hΔ : ∀ y, Δ.findFix y = none)
    (h : ErasesM E B lps σ Γ Δ e tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ e) ∨
      (∃ f a f' a', e = .app f a ∧ tb = .app f' a' ∧ ErasesM E B lps σ Γ Δ f f' ∧
        ErasesM E B lps σ Γ Δ a a') ∨
      (∃ us', e = .const c us' ∧ tb = .const (toKername c)) := by
  have hsp : ∀ c' us' (as : List Lean.Expr), e = mkAppN (.const c' us') as.toArray →
      (specialArity σ c').isSome → False := by
    intro c' us' as he hs
    rw [he, getAppFn_mkAppN_const'] at hfn
    cases hfn
    rw [hc.arity] at hs
    cases hs
  cases h with
  | box hb => exact .inl ⟨rfl, hb⟩
  | app _ hf ha => exact .inr (.inl ⟨_, _, _, _, rfl, rfl, hf, ha⟩)
  | const => cases hfn; exact .inr (.inr ⟨_, rfl, rfl⟩)
  | fixVar _ _ hF => rw [hΔ] at hF; cases hF
  | constFix hci _ _ _ hax =>
    cases hfn
    rw [hc.ax _ hci] at hax
    cases hax
  | natZero => cases hfn; exact absurd rfl hc.zero
  | natSucc => cases hfn; exact absurd rfl hc.succ
  | ctor hcv => exact (hsp _ _ _ rfl (specialArity_isSome_ctor hcv)).elim
  | cases hco => exact (hsp _ _ _ rfl (specialArity_isSome_casesOn hco)).elim
  | casesReduced hco => exact (hsp _ _ _ rfl (specialArity_isSome_casesOn hco)).elim
  | casesNat hco => exact (hsp _ _ _ rfl (specialArity_isSome_casesOn hco)).elim
  | eta heta => exact (hsp _ _ _ rfl (specialArity_isSome_eta heta)).elim
  | quotMk hq hk => exact (hsp _ _ _ rfl (specialArity_isSome_quot hq (.inl hk))).elim
  | quotLift hq hk => exact (hsp _ _ _ rfl (specialArity_isSome_quot hq (.inr hk))).elim
  | recLet hr => exact (hsp _ _ _ rfl (specialArity_isSome_rec hr)).elim
  | recFix hr => exact (hsp _ _ _ rfl (specialArity_isSome_rec hr)).elim
  | natRec hr => exact (hsp _ _ _ rfl (specialArity_isSome_rec hr)).elim
  | bvar | fvar | lam | letE | proj | mdata | litSmall | litBig | litVal => cases hfn

end Pipeline.Spec
