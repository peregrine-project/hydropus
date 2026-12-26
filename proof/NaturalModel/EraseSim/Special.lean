import NaturalModel.EraseSim.Ctor

/-!
# Special heads used as plain constants or applied

`ErasesSimOpen.constSpecial` and `ErasesSimOpen.special` from the per-run hypotheses of
`EnvHyps` (`hdefs`: the declarations with λ□ constants are definitions; `hinjB`): a λ□ constant
reached through the erasure's dependencies is a definition, hence bound to a Metalean constant, never to a special
binding (`const_not_special`); a spine whose head is bound to a special binding but is not
special for evaluation (`¬ SpecialSpine`) erases, in the core, to `□` (`spine_box`), so an
application of it is not in the core.
-/

namespace NaturalModel.EraseSim

open Lean EraseProof NaturalModel.Asm NaturalModel.SetModel.Real

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations} {Ep : ErParams ζ}

/-- A λ□ constant reached through the erasure's dependencies names a Lean constant bound to a Metalean constant. -/
theorem const_not_special (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    {c : Name} {b : MBinding ζ} (hB : B c = some b) (hsp : b.isSpecial = true)
    (hd : ErasesDeps E B σ lenv (.const (toKername c))) : False := by
  generalize hk : toKername c = kn at hd
  cases hd with
  | @const c' ci cb hci hlk _ _ =>
    obtain ⟨v, rfl⟩ := hdefs c' ci hci (by rw [hlk]; rfl)
    obtain ⟨η', hB', -⟩ := henv.lookup_def (Extend.findDecl_sub hsub hci)
    have hc : c = c' := hinjB c c' (by rw [hB]; simp) (by rw [hB']; simp) hk
    subst hc
    rw [hB'] at hB
    cases hB
    simp [MBinding.isSpecial] at hsp

theorem specialSpine_of_specialArity {e : Expr} {c : Name} {us : List Level}
    (he : e.getAppFn = .const c us) (h : (specialArity σ c).isSome = true) : SpecialSpine σ e := by
  unfold specialArity at h
  split at h
  · rename_i cv hf; exact ⟨c, us, he, .inl ⟨cv, hf⟩⟩
  · rename_i qv hf; exact ⟨c, us, he, .inr (.inr (.inl ⟨qv, hf, h⟩))⟩
  · rename_i rv hf; exact ⟨c, us, he, .inr (.inr (.inr ⟨rv, hf⟩))⟩
  · exact ⟨c, us, he, .inr (.inl (by simpa using h))⟩

theorem specialSpine_app {f a : Expr} (h : SpecialSpine σ f) : SpecialSpine σ (.app f a) := by
  obtain ⟨c, us, hf, h⟩ := h
  exact ⟨c, us, by simpa [Expr.getAppFn] using hf, h⟩

theorem coreOK_app_box {g a : LBTerm} (hg : g = .box) : coreOK (.app g a) = false := by
  subst hg; rfl

/-- A spine whose head is bound to a special binding and is not special for evaluation erases,
in the core, to `□`. -/
theorem spine_box (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Expr}
    {tb : LBTerm} (h : Erases E B lps σ Γ Δ e tb) :
    ∀ c us, e.getAppFn = .const c us → ¬ SpecialSpine σ e → coreOK tb = true →
      ErasesDeps E B σ lenv tb → ∀ b, B c = some b → b.isSpecial = true → tb = .box := by
  refine Erases.rec
    (motive_1 := fun {n} Γ Δ e tb _ => ∀ c us, e.getAppFn = .const c us → ¬ SpecialSpine σ e →
      coreOK tb = true → ErasesDeps E B σ lenv tb → ∀ b, B c = some b → b.isSpecial = true →
      tb = .box)
    (motive_2 := fun _ _ _ _ _ _ => True)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case done | alam | intro => intros; trivial
  case bvar | fvar | lam | letE | proj | litZero | litSucc | mdata =>
    intros; rename_i he _ _ _ _ _ _
    simp [Expr.getAppFn] at he
  case app =>
    intro f n Γ Δ f' a a' _ _ _ ihf _ c us he hns hc hd b hB hsp
    simp only [coreOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases hd with
    | app hdf _ =>
      have := ihf c us (by simpa [Expr.getAppFn] using he)
        (fun h => hns (specialSpine_app h)) hc.1.2 hdf b hB hsp
      subst this
      simp [isBoxT] at hc
  case const =>
    intro c n Γ Δ us _ _ _ c' us' he _ _ hd b hB hsp
    simp only [Expr.getAppFn, Expr.const.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (const_not_special henv hsub hinjB hdefs hB hsp hd).elim
  case fixVar | constFix => intros; rename_i hc _ _ _ _; simp [coreOK] at hc
  case ctor =>
    intro c cv iid n Γ Δ us as as' h₁ _ _ _ _ _ _ c' us' he hns
    exact (hns ⟨c, us, mkAppN_const_getAppFn _ _ _, .inl ⟨cv, h₁⟩⟩).elim
  case cases =>
    intro c iv us iid n Γ Δ maj maj' pre alts extra brs extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns ⟨c, us, mkAppN_const_getAppFn _ _ _, .inr (.inl (by rw [h₁]; rfl))⟩).elim
  case casesReduced =>
    intro c iv cn cv n Γ Δ alt alt' us maj pre extra extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns ⟨c, us, mkAppN_const_getAppFn _ _ _, .inr (.inl (by rw [h₁]; rfl))⟩).elim
  case eta =>
    intro c us e' n Γ Δ t as h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (etaSpine_isSome h₁))).elim
  case quotMk =>
    intro c qv n Γ Δ a a' us α r extra extra' h₁ h₂
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁, h₂, quotEvalArity]))).elim
  case quotLift =>
    intro c qv n Γ Δ f f' q q' us α r β hh extra extra' h₁ h₂
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁, h₂, quotEvalArity]))).elim
  case recLet =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra mins' is' extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁]))).elim
  case recFix =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra ws is' extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁]))).elim
  case box => intros; rfl

/-- `ErasesSimOpen` from the per-run hypotheses and the constructor encoding (`CtorEnc`): only the `casesOn`-reduced case and the spines with an evaluation arity
(`casesOn`, recursors, quotient constants, η-expansions, literals) remain. -/
theorem erasesSimOpen_of_env (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    (hnpI : ∀ C cv iid, findDecl σ.decls C = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid →
      npOf lenv iid = cv.numParams)
    (henc : CtorEnc B σ lenv Ep)
    (casesReduced : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {e : Expr} {tb : LBTerm}
      {t : Metalean.Expr ζ lps.length n}, Erases E B lps σ Γ (lamCtx n) e tb →
      (∃ c us iv, e.getAppFn = .const c us ∧ σ.casesOn? c = some iv) →
      TrM E B lps Γ' (lamCtx n) e t → coreOK tb = true → ErRel lenv tb (erG Ep t))
    (spine : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {e : Expr} {tb : LBTerm}
      {t : Metalean.Expr ζ lps.length n}, Erases E B lps σ Γ (lamCtx n) e tb →
      ((∃ c us, e.getAppFn = .const c us ∧ (specialArity σ c).isSome) ∨ (∃ k, e = .lit (.natVal k))) →
      TrM E B lps Γ' (lamCtx n) e t → coreOK tb = true → ErRel lenv tb (erG Ep t)) :
    ErasesSimOpen E B lps σ lenv Ep where
  constSpecial := fun _ _ _ hB hsp hd _ =>
    (const_not_special henv hsub hinjB hdefs hB hsp hd).elim
  special := by
    intro n Γ Γ' f a f' a' t hns hf _ hsh hd _ hc
    obtain ⟨c, us, b, hfn, hB, hsp⟩ := hsh
    simp only [coreOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases hd with
    | app hdf _ =>
      have := spine_box henv hsub hinjB hdefs hf c us hfn hns hc.1.2 hdf b hB hsp
      subst this
      simp [isBoxT] at hc
  ctor := ctor_field henv hsub hnpI henc
  casesReduced := casesReduced
  spine := spine

end NaturalModel.EraseSim
