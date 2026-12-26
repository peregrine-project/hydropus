import CLAccept.Carve.Rules.Infer
import CLAccept.Carve.MathlibBase

/-!
# The reduction rules (`Red`)

One lemma per rule of `ConLeche.RulesG.Red`: subject reduction of the checker's head steps
(MetaRocq: `subject_reduction` used by `infer_sound` after `hnf`), from Metalean's
`WHRed.defeq` (β, ζ) and, for δ, from the environment correspondence. `appFn` is Metalean's
application congruence after inversion (`Defeq.app_inv`, `appDF`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF SubstWF
  WHRed)
open ConLeche.RulesG

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} {env : ConLeche.Env}

theorem red_refl {d : Nat} {e : CExpr} : RedML E B lps d e e := by
  intro Γ tys hΓ hfv x T hx hxT
  exact ⟨x, hx, hfv, hxT⟩

theorem red_trans {d : Nat} {e₁ e₂ e₃ : CExpr} (h₁ : RedML E B lps d e₁ e₂)
    (h₂ : RedML E B lps d e₂ e₃) : RedML E B lps d e₁ e₃ := by
  intro Γ tys hΓ hfv x T hx hxT
  obtain ⟨x₂, hx₂, hfv₂, h12⟩ := h₁ Γ tys hΓ hfv x T hx hxT
  obtain ⟨x₃, hx₃, hfv₃, h23⟩ := h₂ Γ tys hΓ hfv₂ x₂ T hx₂ h12.right
  exact ⟨x₃, hx₃, hfv₃, h12.trans h23⟩

/-- Application congruence in the function position, after inversion. -/
theorem app_congr_fn {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {f a T : Expr ζ lps.ℓ d}
    (h : E[Γ] ⊢ .app f a : T) (hΓ : E[Γ] ⊢ ok) {f' : Expr ζ lps.ℓ d}
    (hf : ∀ U, E[Γ] ⊢ f : U → E[Γ] ⊢ f ≡ f' : U) : E[Γ] ⊢ .app f a ≡ .app f' a : T := by
  obtain ⟨t₁, t', hft, hat, hT⟩ := h.app_inv
  obtain ⟨k, hk⟩ := hft.regular
  obtain ⟨l₁, l₂, ht₁, ht', -⟩ := hk.forallE_ty_inv
  have hres : E[Γ] ⊢ t'.inst a : .sort l₂ := by
    have := ht'.substitution (SubstWF.inst hΓ hat)
    simpa [Expr.inst] using this
  exact hT.symm.conv (.appDF ht₁ ht' (hf _ hft) hat hres)

theorem red_appFn (hE : Metalean.EnvWF E) {d : Nat} {f f' a : CExpr}
    (h : RedML E B lps d f f') :
    RedML E B lps d (.app f a) (.app f' a) := by
  intro Γ tys hΓ hfv x T hx hxT
  cases hx with
  | @app _ _ _ fx ax hf ha =>
    obtain ⟨t₁, t', hft, -, -⟩ := hxT.app_inv
    obtain ⟨fx', hfx', hfv', hff'⟩ := h Γ tys hΓ hfv.1 fx _ hf hft
    refine ⟨.app fx' ax, .app hfx' ha, ⟨hfv', hfv.2⟩, app_congr_fn hxT hΓ.wf fun U hU => ?_⟩
    exact Defeq.retype hE hΓ.wf hff' hU

/-- **β**. -/
theorem red_beta (hE : Metalean.EnvWF E) {d : Nat} {ty body a : CExpr} :
    RedML E B lps d (.app (.lam ty body) a) (body.instantiate1 a) := by
  intro Γ tys hΓ hfv x T hx hxT
  cases hx with
  | @app _ _ _ fx ax hf ha =>
    cases hf with
    | @lam _ _ _ A' b' hA hb =>
      exact ⟨_, hb.inst ha, FvTys.instantiate1 hfv.2 hfv.1.2 0,
        WHRed.defeq hE WHRed.beta hΓ.wf hxT⟩

/-- **ζ**. -/
theorem red_zeta (hE : Metalean.EnvWF E) {d : Nat} {ty v body : CExpr} :
    RedML E B lps d (.letE ty v body) (body.instantiate1 v) := by
  intro Γ tys hΓ hfv x T hx hxT
  cases hx with
  | @letE _ _ _ _ T' v' b' hT hv hb =>
    have hz := WHRed.defeq hE (WHRed.zeta (t := T') (v := v') (e' := (b'.inst v').wk)) hΓ.wf hxT
    rw [Expr.inst_wk] at hz
    exact ⟨_, hb.inst hv, FvTys.instantiate1 hfv.2.1 hfv.2.2 0, hz⟩

theorem mkAppN_append_one (v a : CExpr) :
    ∀ (l : List CExpr), ConLeche.Expr.mkAppN v (l ++ [a]) = .app (ConLeche.Expr.mkAppN v l) a
  | [] => rfl
  | b :: l => by
    simp only [List.cons_append, ConLeche.Expr.mkAppN]
    exact mkAppN_append_one (.app v b) a l

theorem unfoldDefinition_app (f a : CExpr) :
    ConLeche.unfoldDefinition env (.app f a) =
      (ConLeche.unfoldDefinition env f).map (.app · a) := by
  simp only [ConLeche.unfoldDefinition, ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs]
  split
  · split
    · split
      · simp [mkAppN_append_one]
      · rfl
    · rfl
  · rfl

/-- **δ** (the head of a spine unfolded), from the environment correspondence. -/
theorem red_delta (hEC : EnvCorr E B lps env) {d : Nat} :
    ∀ {e e' : CExpr}, ConLeche.unfoldDefinition env e = some e' → RedML E B lps d e e'
  | .app f a, e', h => by
    rw [unfoldDefinition_app] at h
    obtain ⟨f', hf', rfl⟩ := Option.map_eq_some_iff.mp h
    exact red_appFn hEC.wf (red_delta hEC hf')
  | .const c us, e', h => by
    simp only [ConLeche.unfoldDefinition, ConLeche.Expr.getAppFn] at h
    split at h
    · rename_i cv value hints hfind
      split at h
      · rename_i hlen
        cases h
        intro Γ tys hΓ hfv x T hx hxT
        cases hx with
        | const _ hB hls =>
          obtain ⟨V, T₀, hV, hdef⟩ := hEC.delta hfind hB hls hlen
          exact ⟨_, hV.closed d, hV.fvTys_zero tys d,
            Defeq.retype hEC.wf hΓ.wf (Defeq.wkClosed hdef) hxT⟩
      · cases h
    · cases h
  | .bvar _, _, h | .fvar _ _, _, h | .sort _, _, h | .lam _ _, _, h | .forallE _ _, _, h
  | .letE _ _ _, _, h | .lit _, _, h | .proj _ _ _, _, h => by
    simp [ConLeche.unfoldDefinition, ConLeche.Expr.getAppFn] at h

/-- **Reduction of a projection's major**: the projection term's congruence in its
major (`IsStructure.projTerm_congr`), at the parameters the major's typing fixes
(`projTerm_inv`). -/
theorem red_projArg (hE : Metalean.EnvWF E) (hPB : ProjB E B) {d : Nat} {sn : CName} {i : Nat}
    {e e' : CExpr} (h : RedML E B lps d e e') :
    RedML E B lps d (.proj sn i e) (.proj sn i e') := by
  intro Γ tys hΓ hfv x T hx hxT
  cases hx with
  | @proj _ _ _ _ hd ls ps m hi hB hm =>
    obtain ⟨ι, η, I, s, c, hst⟩ := hd
    have hI : (E.get η).block = I := hPB hB
    subst hI
    obtain ⟨q, hq, hmq⟩ := projTerm_inv hst hxT
    obtain ⟨m', hm', hfv', hmm'⟩ := h Γ tys hΓ hfv m _ hm hmq
    refine ⟨hst.projTerm η ls ps ⟨i, hi⟩ m', .proj hi hB hm', hfv', ?_⟩
    have hBwf := (hE.entryWF η).block
    have X1 := hst.projTerm_congr hBwf ⟨i, hi⟩ hq hmq
    have X2 := hst.projTerm_congr hBwf ⟨i, hi⟩ hq hmm'
    exact Defeq.retype hE hΓ.wf (X1.symm.trans X2) hxT

end CLAccept
