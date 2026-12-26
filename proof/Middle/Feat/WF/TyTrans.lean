import EraseProof.Simulation.RecPre

/-!
# Typed transport along application spines

`TyTrans E B lps a b`: every typed translation of `a` gives a translation of `b` at the same type.
It is the part of the conversion premise `SrcConv` that the simulation of a recursive call uses
(`erases_correct_deltaEq` in `Card.lean`). `tyTrans_apps`: it is a congruence for application spines whose
heads have no saturating binding, from Metalean's inversion of application typing (`app_inv`) and
the uniqueness of types (`Defeq.uniqTy`). Counterpart: PCUIC's `type_mkApps` with the
uniqueness of principal types (`PCUICPrincipality.v`).
-/

open Lean Erasure EraseProof Metalean

namespace Middle.Feat.WF

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- A typed translation of `a` gives one of `b` at the same type. -/
def TyTrans (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (a b : Lean.Expr) : Prop :=
  ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil a t → E[.nil] ⊢ t : T →
    ∃ t', TrM E B lps .nil List.nil b t' ∧ E[.nil] ⊢ t' : T

/-- Application at a Π-type. -/
theorem app_typed' {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {f a t : Metalean.Expr ζ ℓ n}
    {t' : Metalean.Expr ζ ℓ (n + 1)} (hf : E[Γ] ⊢ f : .forallE t t') (ha : E[Γ] ⊢ a : t) :
    E[Γ] ⊢ .app f a : t'.inst a := by
  have ⟨_, hT⟩ := hf.regular
  have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hT.forallE_inv
  exact .appDF ht ht' hf ha (ht'.inst_congr ha)

/-- **Replacing the head of a typed application spine by a term of the same type.** -/
theorem appList_head_replace (hE : EnvWF E) {ℓ : Nat} {f g F : Metalean.Expr ζ ℓ 0}
    (hf : E[.nil] ⊢ f : F) (hg : E[.nil] ⊢ g : F) :
    ∀ (args : List (Metalean.Expr ζ ℓ 0)) {T : Metalean.Expr ζ ℓ 0},
      E[.nil] ⊢ f.appList args : T → E[.nil] ⊢ g.appList args : T := by
  intro args
  induction args using List.reverseRecOn with
  | nil =>
    intro T h
    exact (Defeq.uniqTy hE .nil hf h).conv hg
  | append_singleton as x ih =>
    intro T h
    rw [TrApps.appList_append] at h ⊢
    obtain ⟨t₁, t', hfa, hx, hT⟩ := h.app_inv
    exact hT.symm.conv (app_typed' (ih hfa) hx)

/-- A typed translation of an application spine with a non-special head: the translation of the
head, typed, applied to translations of the arguments. -/
theorem spine_decomp (hE : EnvWF E) {h : Lean.Expr}
    (hns : ∀ l : List Lean.Expr, ¬ SpecialHead B (mkAppN h l.toArray)) :
    ∀ (as : List Lean.Expr) {t T : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil (mkAppN h as.toArray) t → E[.nil] ⊢ t : T →
      ∃ th as' F, TrM E B lps .nil List.nil h th ∧
        List.Forall₂ (TrM E B lps .nil List.nil) as as' ∧ t = th.appList as' ∧
        E[.nil] ⊢ th : F := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro t T he ht; exact ⟨t, List.nil, T, he, .nil, rfl, ht⟩
  | append_singleton as a ih =>
    intro t T he ht
    rw [SimRecPre.mkAppN_snoc'] at he
    obtain ⟨f', a', hf', ha', rfl, ⟨F', hF'⟩, -⟩ :=
      TrM.wf_app hE SrcDefeq.nil_ok (hns as) he ht
    obtain ⟨th, as', F, hth, has, rfl, hF⟩ := ih hf' hF'
    refine ⟨th, as' ++ [a'], F, hth, List.rel_append has (.cons ha' .nil), ?_, hF⟩
    rw [TrApps.appList_append]; rfl

/-- **`TyTrans` is a congruence for application spines** whose heads have no saturating
binding. -/
theorem tyTrans_apps (hE : EnvWF E) {h h' : Lean.Expr}
    (hns : ∀ l : List Lean.Expr, ¬ SpecialHead B (mkAppN h l.toArray))
    (hh : TyTrans E B lps h h') (vs : List Lean.Expr) :
    TyTrans E B lps (mkAppN h vs.toArray) (mkAppN h' vs.toArray) := by
  intro t T he ht
  obtain ⟨th, as', F, hth, has, rfl, hF⟩ := spine_decomp hE hns vs he ht
  obtain ⟨th', hth', hF'⟩ := hh hth hF
  have hT' := appList_head_replace hE hF hF' as' ht
  obtain ⟨t', ht', hred⟩ := TrM.apps hth' has
  exact ⟨t', ht', (WHRedS.defeq hE SrcDefeq.nil_ok hred hT').right⟩

/-- **The head of a recursive call**: at its own levels the definition's constant and its
pre-definition have typed translations at one type (`hdecl`); then at every instance of the levels
`TyTrans` holds from the constant to the pre-definition. -/
theorem tyTrans_const_pre {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c : Name} {d : DefinitionVal} {us : List Level}
    {pre : Lean.Expr} (hc : findDecl σ.decls c = some (.defnInfo d))
    (hdecl : ∃ (t₀ T₀ p : Metalean.Expr ζ d.levelParams.length 0),
      TrM E B d.levelParams .nil List.nil (.const c (d.levelParams.map .param)) t₀ ∧
      E[.nil] ⊢ t₀ : T₀ ∧ TrM E B d.levelParams .nil List.nil pre p ∧ E[.nil] ⊢ p : T₀) :
    TyTrans E B lps (.const c us) (Pure.instLevels d.levelParams us pre) := by
  intro t T he ht
  obtain ⟨t₀, T₀, p, ht₀, hty₀, hp, hpT⟩ := hdecl
  obtain ⟨η, hB, -⟩ := henv.lookup_def (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨ls, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB he
  have hnd : d.levelParams.Nodup :=
    henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hc)).1
  have hlu : us.length = d.levelParams.length :=
    RelLevels.TrM.lvlOK henv hE hsub he _ hc (.inr (.inl ⟨_, rfl⟩))
  have ht₁ : TrM E B lps .nil List.nil (.const c us) (t₀{ls}) := by
    have hm : List.map (Pure.instLevel d.levelParams us ∘ Lean.Level.param) d.levelParams = us := by
      rw [← List.map_map]; exact SimRecPre.map_param_instLevel hnd hlu
    have := TrM.instL hls ht₀
    simpa [MLCtx.instL, Pure.instLevels, hm] using this
  obtain ⟨ls', h1, hls'⟩ := SrcDefeq.trM_const_inv' hB ht₁
  rw [hls] at hls'
  cases hls'
  have hT₀ := Defeq.instLevel ls hty₀
  have hpT' := Defeq.instLevel ls hpT
  rw [h1] at hT₀
  refine ⟨p{ls}, ?_, (Defeq.uniqTy hE .nil hT₀ ht).conv hpT'⟩
  have := TrM.instL hls hp
  simpa [MLCtx.instL] using this

end Middle.Feat.WF
