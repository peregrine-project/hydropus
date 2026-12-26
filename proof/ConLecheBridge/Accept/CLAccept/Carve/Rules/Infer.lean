import CLAccept.Carve.Rules.WPT
import CLAccept.Carve.MathlibBase

/-!
# The inference rules (`Infer`, both grades)

One lemma per rule of `ConLeche.RulesG.Infer`, each an implication between instances of the motives
of `Statement.lean` (MetaRocq: the cases of `infer_sound`). The io grade differs only where the
checker skips a check; there the missing fact comes from the premise that the term is typed, by
Metalean's inversion lemmas (`Defeq.lam_inv`, `letE_inv`, `app_inv`, `forallE_ty_inv`) and
uniqueness of types (`Defeq.uniqTy`, `TypeEq.forallE_inj`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF SubstWF)
open ConLeche.RulesG

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} {env : ConLeche.Env}

theorem TrX.fvTys_zero {n : Nat} {e : CExpr} {x : Expr ζ lps.ℓ n}
    (h : TrX B lps 0 n e x) (tys : Nat → CExpr) (d : Nat) : FvTys tys d e := by
  induction h with
  | fvar hi => exact absurd hi (Nat.not_lt_zero _)
  | bvar | sort | const | lit => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ ihA ihb => exact ⟨ihA, ihb⟩
  | forallE _ _ ihA ihb => exact ⟨ihA, ihb⟩
  | letE _ _ _ ihT ihv ihb => exact ⟨ihT, ihv, ihb⟩
  | proj _ _ _ ihm => exact ihm

theorem trL_succ {u : CLevel} {l : Metalean.Level lps.ℓ} (h : TrL lps u = some l) :
    TrL lps (.succ u) = some l.succ := by simp [TrL, h]

theorem trL_imax {u v : CLevel} {l m : Metalean.Level lps.ℓ} (hu : TrL lps u = some l)
    (hv : TrL lps v = some m) : TrL lps (.imax u v) = some (l.imax m) := by
  simp [TrL, hu, hv]

/-- The translation of a sort is a sort. -/
theorem TrX.sort_inv {d n : Nat} {u : CLevel} {x : Expr ζ lps.ℓ n}
    (h : TrX B lps d n (.sort u) x) : ∃ l, TrL lps u = some l ∧ x = .sort l := by
  cases h with | sort _ hl => exact ⟨_, hl, rfl⟩

/-- A term typed at the translation of a sort, after a reduction of its type to that sort. -/
theorem typed_sort_of_red {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    (hΓ : CtxOK E B lps Γ tys) {s : CExpr} {u : CLevel} (hred : RedML E B lps d s (.sort u))
    (hfv : FvTys tys d s) {x s' : Expr ζ lps.ℓ d} (hs : TrX B lps d d s s')
    (hx : E[Γ] ⊢ x : s') : ∃ l, TrL lps u = some l ∧ E[Γ] ⊢ x : .sort l := by
  obtain ⟨k, hk⟩ := hx.regular
  obtain ⟨y, hy, -, hsy⟩ := hred Γ tys hΓ hfv s' (.sort k) hs hk
  obtain ⟨l, hl, rfl⟩ := hy.sort_inv
  exact ⟨l, hl, .defeqDF hsy hx⟩

/-- **sort**. -/
theorem infer_sort {g : Grade} {d : Nat} {u : CLevel} :
    InferML E B lps g d (.sort u) (.sort (.succ u)) := by
  intro Γ tys hΓ hfv x hx _ _
  obtain ⟨l, hl, rfl⟩ := hx.sort_inv
  exact ⟨.sort l.succ, .sort (Nat.le_refl d) (trL_succ hl), trivial, .sortDF⟩

/-- **fvar**. -/
theorem infer_fvar {g : Grade} {d idx : Nat} {ty : CExpr} (_hidx : idx < d) :
    InferML E B lps g d (.fvar idx ty) ty := by
  intro Γ tys hΓ hfv x hx _ _
  cases hx with
  | fvar hi hn =>
    obtain ⟨-, rfl⟩ := hfv
    exact ⟨_, hΓ.ty idx hi, hΓ.fv idx hi, hΓ.wf.var _⟩

/-- **const**, from the environment correspondence. -/
theorem infer_const (hEC : EnvCorr E B lps env) {g : Grade} {d : Nat} {n : CName}
    {us : List CLevel} {ci : ConLeche.ConstantInfo} (hfind : env.find? n = some ci)
    (hlen : us.length = ci.toConstantVal.levelParams.length) :
    InferML E B lps g d (.const n us)
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  intro Γ tys hΓ hfv x hx _ _
  cases hx with
  | const _ hB hls =>
    obtain ⟨T, hT, hty⟩ := hEC.const hfind hB hls hlen
    exact ⟨_, hT.closed d, hT.fvTys_zero tys d, Defeq.wkClosed hty⟩

/-- The binder rules' domain: typed at a sort. -/
theorem forallE_parts {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {A : Expr ζ lps.ℓ d}
    {b : Expr ζ lps.ℓ (d + 1)} {X : Expr ζ lps.ℓ d} (h : E[Γ] ⊢ .forallE A b : X) :
    E[Γ] ⊢ A typ ∧ E[Γ.snoc A] ⊢ b typ := by
  obtain ⟨l₁, l₂, h1, h2, -⟩ := h.forallE_ty_inv
  exact ⟨⟨l₁, h1⟩, ⟨l₂, h2⟩⟩

/-- **forallE**. -/
theorem infer_forallE {g : Grade} {d : Nat} {ty body s bs : CExpr} {u v : CLevel}
    (hty : InferML E B lps g d ty s) (hs : RedML E B lps d s (.sort u))
    (hbody : InferML E B lps g (d + 1) (body.instantiate1 (.fvar d ty)) bs)
    (hbs : RedML E B lps (d + 1) bs (.sort v)) :
    InferML E B lps g d (.forallE ty body) (.sort (.imax u v)) := by
  intro Γ tys hΓ hfv x hx hio hwp
  cases hx with
  | @forallE _ _ _ A' b' hA hb =>
    obtain ⟨s', hs', hsfv, hAs⟩ := hty Γ tys hΓ hfv.1 A' hA
      (fun hg => by
        obtain ⟨X, hX⟩ := hio hg; obtain ⟨l, h⟩ := (forallE_parts hX).1; exact ⟨_, h⟩)
      (fun hg => (hwp hg).forallE_inv.1)
    obtain ⟨l, hl, hAl⟩ := typed_sort_of_red hΓ hs hsfv hs' hAs
    have hΓ' := hΓ.snoc hA hfv.1 ⟨l, hAl⟩
    obtain ⟨bs', hbs', hbsfv, hbt⟩ := hbody _ _ hΓ' hfv.2.open1 b' (hb.open1 ty)
      (fun hg => by
        obtain ⟨X, hX⟩ := hio hg; obtain ⟨l, h⟩ := (forallE_parts hX).2; exact ⟨_, h⟩)
      (fun hg => (hwp hg).forallE_inv.2)
    obtain ⟨m, hm, hbm⟩ := typed_sort_of_red hΓ' hbs hbsfv hbs' hbt
    exact ⟨_, .sort (Nat.le_refl d) (trL_imax hl hm), trivial, .forallEDF hAl hbm hbm⟩

/-- **lam** (the io grade skips the domain check). -/
theorem infer_lam {g : Grade} {d : Nat} {ty body s bt : CExpr} {u : CLevel}
    (hty : g = .full → InferML E B lps .full d ty s)
    (hs : g = .full → RedML E B lps d s (.sort u))
    (hbody : InferML E B lps g (d + 1) (body.instantiate1 (.fvar d ty)) bt) :
    InferML E B lps g d (.lam ty body) (.forallE ty (bt.abstract1 d)) := by
  intro Γ tys hΓ hfv x hx hio hwp
  cases hx with
  | @lam _ _ _ A' b' hA hb =>
    -- the domain is a type: checked at the full grade, by inversion at the io grade
    have hAty : E[Γ] ⊢ A' typ := by
      cases g with
      | full =>
        obtain ⟨s', hs', hsfv, hAs⟩ := hty rfl Γ tys hΓ hfv.1 A' hA (fun h => nomatch h)
          (fun _ => ((hwp rfl).lam_inv hΓ.wf).1)
        obtain ⟨l, -, hAl⟩ := typed_sort_of_red hΓ (hs rfl) hsfv hs' hAs
        exact ⟨l, hAl⟩
      | io =>
        obtain ⟨X, hX⟩ := hio rfl
        obtain ⟨t', -, -, hXt⟩ := hX.lam_inv
        obtain ⟨k, hk⟩ := hXt.right
        exact (forallE_parts hk).1
    have hΓ' := hΓ.snoc hA hfv.1 hAty
    obtain ⟨bt', hbt', hbtfv, hbbt⟩ := hbody _ _ hΓ' hfv.2.open1 b' (hb.open1 ty)
      (fun hg => by
        obtain ⟨X, hX⟩ := hio hg
        obtain ⟨t', -, hb't', -⟩ := hX.lam_inv
        exact ⟨t', hb't'⟩)
      (fun hg => ((hwp hg).lam_inv hΓ.wf).2)
    obtain ⟨l₁, hAl⟩ := hAty
    obtain ⟨l₂, hbtl⟩ := hbbt.regular
    refine ⟨.forallE A' bt', .forallE hA hbt'.abstract1, ⟨hfv.1, hbtfv.close 0⟩, ?_⟩
    exact .lamDF hAl hbtl hbtl hbbt hbbt

/-- **letE** (the io grade skips the checks of the type and the value). -/
theorem infer_letE {g : Grade} {d : Nat} {ty v body s tv t : CExpr} {u : CLevel}
    (hty : g = .full → InferML E B lps .full d ty s)
    (hs : g = .full → RedML E B lps d s (.sort u))
    (hv : g = .full → InferML E B lps .full d v tv)
    (htv : g = .full → DefEqML E B lps d tv ty)
    (hbody : InferML E B lps g d (body.instantiate1 v) t) (hE : Metalean.EnvWF E) :
    InferML E B lps g d (.letE ty v body) t := by
  intro Γ tys hΓ hfv x hx hio hwp
  cases hx with
  | @letE _ _ _ _ T' v' b' hT hv' hb =>
    have hparts : E[Γ] ⊢ T' typ ∧ E[Γ] ⊢ v' : T' := by
      cases g with
      | full =>
        obtain ⟨s', hs', hsfv, hTs⟩ := hty rfl Γ tys hΓ hfv.1 T' hT (fun h => nomatch h)
          (fun _ => ((hwp rfl).letE_inv hΓ.wf).1)
        obtain ⟨l, -, hTl⟩ := typed_sort_of_red hΓ (hs rfl) hsfv hs' hTs
        obtain ⟨tv', htv', htvfv, hvtv⟩ := hv rfl Γ tys hΓ hfv.2.1 v' hv' (fun h => nomatch h)
          (fun _ => ((hwp rfl).letE_inv hΓ.wf).2.1)
        obtain ⟨k, hk⟩ := hvtv.regular
        have hconv := htv rfl Γ tys hΓ htvfv hfv.1 tv' T' _ _ htv' hT hk hTl
        exact ⟨⟨l, hTl⟩, .defeqDF (ConvOK.ofSort hE hΓ.wf hconv hk) hvtv⟩
      | io =>
        obtain ⟨X, hX⟩ := hio rfl
        obtain ⟨r, hT', hv'', -, -⟩ := hX.letE_inv
        exact ⟨hT', hv''⟩
    have hinst := hb.inst hv'
    obtain ⟨t', ht', htfv, hbt⟩ := hbody Γ tys hΓ (FvTys.instantiate1 hfv.2.1 hfv.2.2 0)
      _ hinst (fun hg => by
        obtain ⟨X, hX⟩ := hio hg
        obtain ⟨r, -, -, hr, -⟩ := hX.letE_inv
        rw [Expr.inst_wk] at hr
        exact ⟨r, hr⟩)
      (fun hg => by
        have h3 := ((hwp hg).letE_inv hΓ.wf).2.2
        rwa [Expr.inst_wk] at h3)
    obtain ⟨⟨l₁, hTl⟩, hvT⟩ := hparts
    obtain ⟨l₂, ht'l⟩ := hbt.regular
    exact ⟨t', ht', htfv,
      (Defeq.zeta (e' := (b'.inst v').wk) hTl hvT ht'l (by rw [Expr.inst_wk]; exact hbt)).left⟩

/-- The translation of a Π type is a Π type. -/
theorem TrX.forallE_inv {d n : Nat} {ty body : CExpr} {x : Expr ζ lps.ℓ n}
    (h : TrX B lps d n (.forallE ty body) x) :
    ∃ A' b', TrX B lps d n ty A' ∧ TrX B lps d (n + 1) body b' ∧ x = .forallE A' b' := by
  cases h with | forallE hA hb => exact ⟨_, _, hA, hb, rfl⟩

/-- **app** (the io grade skips the argument check). -/
theorem infer_app {g : Grade} {d : Nat} {f a tf ty body ta : CExpr}
    (hf : InferML E B lps g d f tf) (htf : RedML E B lps d tf (.forallE ty body))
    (ha : g = .full → InferML E B lps .full d a ta)
    (hta : g = .full → DefEqML E B lps d ta ty) (hE : Metalean.EnvWF E) :
    InferML E B lps g d (.app f a) (body.instantiate1 a) := by
  intro Γ tys hΓ hfv x hx hio hwp
  cases hx with
  | @app _ _ _ f' a' hf' ha' =>
    obtain ⟨tf', htf', htffv, hftf⟩ := hf Γ tys hΓ hfv.1 f' hf'
      (fun hg => by
        obtain ⟨X, hX⟩ := hio hg
        obtain ⟨t₁, t', hft, -, -⟩ := hX.app_inv
        exact ⟨_, hft⟩)
      (fun hg => (hwp hg).app_inv.1)
    obtain ⟨k, hk⟩ := hftf.regular
    obtain ⟨y, hy, hyfv, htfy⟩ := htf Γ tys hΓ htffv tf' (.sort k) htf' hk
    obtain ⟨ty', body', hty', hbody', rfl⟩ := hy.forallE_inv
    have hfPi : E[Γ] ⊢ f' : .forallE ty' body' := .defeqDF htfy hftf
    obtain ⟨l₁, l₂, hty'l, hbody'l, -⟩ := htfy.right.forallE_ty_inv
    have haty : E[Γ] ⊢ a' : ty' := by
      cases g with
      | full =>
        obtain ⟨ta', hta', htafv, hata⟩ := ha rfl Γ tys hΓ hfv.2 a' ha' (fun h => nomatch h)
          (fun _ => (hwp rfl).app_inv.2)
        obtain ⟨k', hk'⟩ := hata.regular
        have hconv := hta rfl Γ tys hΓ htafv hyfv.1 ta' ty' _ _ hta' hty' hk' hty'l
        exact .defeqDF (ConvOK.ofSort hE hΓ.wf hconv hk') hata
      | io =>
        obtain ⟨X, hX⟩ := hio rfl
        obtain ⟨t₁, t', hft, hat, -⟩ := hX.app_inv
        have hPi := Defeq.uniqTy hE hΓ.wf hft hfPi
        obtain ⟨h1, -, -⟩ := TypeEq.forallE_inj hE hΓ.wf hPi
        exact h1.conv hat
    have hres : E[Γ] ⊢ body'.inst a' : .sort l₂ := by
      have := hbody'l.substitution (SubstWF.inst hΓ.wf haty)
      simpa [Expr.inst] using this
    exact ⟨_, hbody'.inst ha', FvTys.instantiate1 hfv.2 hyfv.2 0,
      .appDF hty'l hbody'l hfPi haty hres⟩

/-- The literal rules, from the environment correspondence. -/
theorem infer_lit (hEC : EnvCorr E B lps env) {g : Grade} {d : Nat} {l : ConLeche.Literal}
    {T : CExpr} (hT : litType l = T) : InferML E B lps g d (.lit l) T := by
  intro Γ tys hΓ hfv x hx _ _
  cases hx with
  | lit _ hB =>
    obtain ⟨T', hT', hty⟩ := hEC.lit hB
    subst hT
    exact ⟨_, hT'.closed d, hT'.fvTys_zero tys d, Defeq.wkClosed hty⟩

theorem infer_natLit (hEC : EnvCorr E B lps env) {g : Grade} {d n : Nat} :
    InferML E B lps g d (.lit (.natVal n)) (.const ConLeche.natName []) :=
  infer_lit hEC rfl

theorem infer_strLit (hEC : EnvCorr E B lps env) {g : Grade} {d : Nat} {s : String} :
    InferML E B lps g d (.lit (.strVal s)) (.const ConLeche.stringName []) :=
  infer_lit hEC rfl

end CLAccept
