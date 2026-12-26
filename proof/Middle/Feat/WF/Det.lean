import Middle.Feat.WF.Card

/-!
# Determinism of the translation

`TrM` (`EraseProof/Spec.lean:348`) is a relation. Its rules are syntax directed except at
constant spines (`special` against `app` and `const`, separated by `SpecialHead` and
`MBinding.isSpecial`), at the saturating bindings (`SatTr`: the saturated and the η-expanded rule
of each binding, separated by the arity) and at projections (`projStruct`, `projProof`), whose
result `projTerm η ls ps i e'` carries the levels and parameters of a *typing* of the major
(`TypedExt`), determined only up to definitional equality. On terms without projections
(`noProjB`) the translation is a function: `TrM.det`.
-/

open Lean Erasure EraseProof Metalean

namespace Middle.Feat.WF

/-- The Lean term has no projection node. Decidable scope condition of `TrM.det`. -/
def noProjB : Lean.Expr → Bool
  | .proj .. => false
  | .app f a => noProjB f && noProjB a
  | .lam _ t b _ | .forallE _ t b _ => noProjB t && noProjB b
  | .letE _ t v b _ => noProjB t && noProjB v && noProjB b
  | .mdata _ e => noProjB e
  | _ => true

theorem noProjB_mkAppN {f : Lean.Expr} : ∀ {as : List Lean.Expr},
    noProjB (mkAppN f as.toArray) = true → noProjB f = true ∧ ∀ a ∈ as, noProjB a = true := by
  intro as
  induction as generalizing f with
  | nil => simp [mkAppN]
  | cons a as ih =>
    intro h
    rw [mkAppN_eq_foldl, List.foldl_cons, ← mkAppN_eq_foldl] at h
    obtain ⟨h1, h2⟩ := ih h
    simp only [noProjB, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.2
    · exact h2 b hb

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {lps : List Name}

theorem trLevels_det {us : List Level} {k : Nat} {ls ls' : Fin k → Metalean.Level lps.length}
    (h : TrLevels lps us k = some ls) (h' : TrLevels lps us k = some ls') : ls = ls' := by
  rw [h] at h'; exact Option.some.inj h'

theorem recrLevels_det {ι : Metalean.IndSig} {I : Metalean.Inductive ζ ι} {us us₁ us₂ : List Level}
    {l₁ l₂ : Metalean.Level lps.length}
    (h₁ : RecrLevels I lps us l₁ us₁) (h₂ : RecrLevels I lps us l₂ us₂) : l₁ = l₂ ∧ us₁ = us₂ := by
  rcases h₁ with ⟨hL, u, rfl, hu⟩ | ⟨hL, rfl, rfl⟩ <;>
    rcases h₂ with ⟨hL', u', h', hu'⟩ | ⟨hL', rfl, rfl⟩
  · cases h'
    rw [hu] at hu'
    exact ⟨Option.some.inj hu', rfl⟩
  · exact absurd hL hL'
  · exact absurd hL' hL
  · exact ⟨rfl, rfl⟩

/-- **`SatTr` is a function of the binding, the levels and the arguments.** -/
theorem SatTr.det {n : Nat} {b : MBinding ζ} {us : List Level}
    {as₁ as₂ : List (Metalean.Expr ζ lps.length n)} {t₁ t₂ : Metalean.Expr ζ lps.length n}
    (h₁ : SatTr E lps b us as₁ t₁) (h₂ : SatTr E lps b us as₂ t₂) (has : as₁ = as₂) :
    t₁ = t₂ := by
  cases h₁ with
  | indSat ps is rest hl =>
    cases h₂ with
    | indSat ps' is' rest' hl' =>
      obtain ⟨h1, rfl⟩ := List.append_inj has (by simp)
      obtain ⟨h2, h3⟩ := List.append_inj h1 (by simp)
      rw [List.ofFn_inj] at h2 h3
      subst h2 h3
      rw [trLevels_det hl hl']
    | indEta hl' hlt => subst has; simp at hlt
  | indEta hl hlt =>
    cases h₂ with
    | indSat ps' is' rest' hl' => subst has; simp at hlt
    | indEta hl' hlt' => subst has; rw [trLevels_det hl hl']
  | ctorSat ps fs rest fds recFds hl hfs hord hperm =>
    cases h₂ with
    | ctorSat ps' fs' rest' fds' recFds' hl' hfs' hord' hperm' =>
      obtain ⟨h1, rfl⟩ := List.append_inj has (by simp [hfs, hfs'])
      obtain ⟨h2, rfl⟩ := List.append_inj h1 (by simp)
      rw [List.ofFn_inj] at h2
      subst h2
      have happ : Fin.append fds recFds = Fin.append fds' recFds' := by
        funext o
        obtain ⟨j, a, hj, ha, he⟩ := hperm o
        obtain ⟨j', a', hj', ha', he'⟩ := hperm' o
        rw [hj] at hj'; cases hj'
        rw [ha] at ha'; cases ha'
        rw [he, he']
      have hf : fds = fds' := funext fun i => by
        simpa [Fin.append_left] using congrFun happ (Fin.castAdd _ i)
      have hr : recFds = recFds' := funext fun i => by
        simpa [Fin.append_right] using congrFun happ (Fin.natAdd _ i)
      subst hf hr
      rw [trLevels_det hl hl']
    | ctorEta hl' hlt hc => subst has; simp [hfs] at hlt
  | ctorEta hl hlt hc =>
    cases h₂ with
    | ctorSat ps' fs' rest' fds' recFds' hl' hfs' hord' hperm' =>
      subst has; simp [hfs'] at hlt
    | ctorEta hl' hlt' hc' =>
      subst has
      rw [trLevels_det hl hl'] at hc
      rw [hc] at hc'
      cases hc'
      rfl
  | recrSat mo A rest mins hRL hl hmo hmins =>
    cases h₂ with
    | recrSat mo' A' rest' mins' hRL' hl' hmo' hmins' =>
      obtain ⟨h1, rfl⟩ := List.append_inj has (by simp)
      rw [List.ofFn_inj] at h1
      subst h1
      obtain ⟨rfl, rfl⟩ := recrLevels_det hRL hRL'
      have hls := trLevels_det hl hl'
      subst hls
      have hm : mo = mo' := funext fun t => funext fun c => by
        have := (hmo t c).symm.trans (hmo' t c)
        exact Option.some.inj this
      subst hm
      have hmi : mins = mins' := funext fun t => funext fun c => by
        have := (hmins t c).symm.trans (hmins' t c)
        exact Except.ok.inj this
      subst hmi
      rfl
    | recrEta mo' hRL' hl' hmo' hlt hr => subst has; simp at hlt
  | recrEta mo hRL hl hmo hlt hr =>
    cases h₂ with
    | recrSat mo' A' rest' mins' hRL' hl' hmo' hmins' => subst has; simp at hlt
    | recrEta mo' hRL' hl' hmo' hlt' hr' =>
      subst has
      obtain ⟨rfl, rfl⟩ := recrLevels_det hRL hRL'
      have hls := trLevels_det hl hl'
      subst hls
      have hm : mo = mo' := funext fun t => funext fun c => by
        have := (hmo t c).symm.trans (hmo' t c)
        exact Option.some.inj this
      subst hm
      rw [hr] at hr'
      cases hr'
      rfl
  | quotType hu =>
    cases h₂ with
    | quotType hu' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at has
      obtain ⟨rfl, rfl, rfl⟩ := has
      rw [hu] at hu'; cases hu'; rfl
    | quotEta hu' hlt hq => subst has; simp [quotArity] at hlt
  | quotMk hu =>
    cases h₂ with
    | quotMk hu' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at has
      obtain ⟨rfl, rfl, rfl, rfl⟩ := has
      rw [hu] at hu'; cases hu'; rfl
    | quotEta hu' hlt hq => subst has; simp [quotArity] at hlt; omega
  | quotLift hu =>
    cases h₂ with
    | quotLift hu' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at has
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := has
      rw [hu] at hu'; cases hu'; rfl
    | quotEta hu' hlt hq => subst has; simp [quotArity] at hlt; omega
  | quotInd hu =>
    cases h₂ with
    | quotInd hu' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at has
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := has
      rw [hu] at hu'; cases hu'; rfl
    | quotEta hu' hlt hq => subst has; simp [quotArity] at hlt; omega
  | quotEta hu hlt hq =>
    cases h₂ with
    | quotType hu' => subst has; simp [quotArity] at hlt
    | quotMk hu' => subst has; simp [quotArity] at hlt; omega
    | quotLift hu' => subst has; simp [quotArity] at hlt; omega
    | quotInd hu' => subst has; simp [quotArity] at hlt; omega
    | quotEta hu' hlt' hq' =>
      subst has
      rw [hu] at hu'; cases hu'
      rw [hq] at hq'; cases hq'
      rfl

end

/-- A term whose head is no constant is no constant spine. -/
theorem ne_spine {e : Lean.Expr} {c : Name} {us : List Level} {as : List Lean.Expr}
    (hx : e = mkAppN (.const c us) as.toArray) (hne : ∀ c' us', e.getAppFn ≠ .const c' us') :
    False := by
  have h := congrArg Expr.getAppFn hx
  rw [SrcDefeq.getAppFn_mkAppN_const] at h
  exact hne c us h

/-- **The translation is deterministic on terms without projections.** Counterpart: none in
MetaRocq (PCUIC terms are not translated); lean4lean's `TrExprS` is unique up to definitional
equality (`TrExprS.uniq`). -/
theorem TrM.det {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t₁ t₂ : Metalean.Expr ζ lps.length n} (hp : noProjB e = true)
    (h₁ : TrM E B lps Γ Δ e t₁) (h₂ : TrM E B lps Γ Δ e t₂) : t₁ = t₂ := by
  induction h₁ with
  | bvar h =>
    generalize hx : Lean.Expr.bvar _ = x at h₂
    cases h₂ with
    | bvar h' => cases hx; exact Option.some.inj (h.symm.trans h')
    | special => exact (ne_spine hx (by simp [Expr.getAppFn])).elim
    | _ => cases hx
  | fvar h =>
    generalize hx : Lean.Expr.fvar _ = x at h₂
    cases h₂ with
    | fvar h' => cases hx; exact Option.some.inj (h.symm.trans h')
    | special => exact (ne_spine hx (by simp [Expr.getAppFn])).elim
    | _ => cases hx
  | sort h =>
    generalize hx : Lean.Expr.sort _ = x at h₂
    cases h₂ with
    | sort h' => cases hx; rw [h] at h'; cases h'; rfl
    | special => exact (ne_spine hx (by simp [Expr.getAppFn])).elim
    | _ => cases hx
  | const hB hl =>
    generalize hx : Lean.Expr.const _ _ = x at h₂
    cases h₂ with
    | const hB' hl' => cases hx; rw [hB] at hB'; cases hB'; rw [hl] at hl'; cases hl'; rfl
    | special hB' hs =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (as := []) hx
      rw [hB] at hB'; cases hB'; cases hs
    | _ => cases hx
  | @special c us _ _ _ as as₁ b t hB hs hlen hargs hsat ih =>
    have hpa := (noProjB_mkAppN hp).2
    generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h₂
    cases h₂ with
    | special hB' hs' hlen' hargs' hsat' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
      rw [hB] at hB'; cases hB'
      refine SatTr.det hsat hsat' (List.ext_getElem (hlen.symm.trans hlen') fun i h1 h2 => ?_)
      have hi : i < as.length := by omega
      exact ih i as[i] _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h1)
        (hpa _ (List.getElem_mem hi))
        (hargs' i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h2))
    | const hB' hl' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hx
      rw [hB] at hB'; cases hB'; cases hs
    | app hns hf ha =>
      refine (hns ⟨c, us, b, ?_, hB, hs⟩).elim
      have h := congrArg Lean.Expr.getAppFn hx
      rw [SrcDefeq.getAppFn_mkAppN_const] at h
      simpa [Lean.Expr.getAppFn] using h.symm
    | _ => exact (ne_spine hx.symm (by simp [Lean.Expr.getAppFn])).elim
  | app hns hf ha ihf iha =>
    simp only [noProjB, Bool.and_eq_true] at hp
    generalize hx : Lean.Expr.app _ _ = x at h₂
    cases h₂ with
    | app hns' hf' ha' =>
      cases hx
      rw [ihf hp.1 hf', iha hp.2 ha']
    | special hB' hs' =>
      have h := congrArg Lean.Expr.getAppFn hx
      rw [SrcDefeq.getAppFn_mkAppN_const] at h
      simp only [Lean.Expr.getAppFn] at h
      exact (hns ⟨_, _, _, h, hB', hs'⟩).elim
    | _ => cases hx
  | lam hA hb ihA ihb =>
    simp only [noProjB, Bool.and_eq_true] at hp
    generalize hx : Lean.Expr.lam _ _ _ _ = x at h₂
    cases h₂ with
    | lam hA' hb' =>
      cases hx
      obtain rfl := ihA hp.1 hA'
      rw [ihb hp.2 hb']
    | special => exact (ne_spine hx (by simp [Lean.Expr.getAppFn])).elim
    | _ => cases hx
  | forallE hA hb ihA ihb =>
    simp only [noProjB, Bool.and_eq_true] at hp
    generalize hx : Lean.Expr.forallE _ _ _ _ = x at h₂
    cases h₂ with
    | forallE hA' hb' =>
      cases hx
      obtain rfl := ihA hp.1 hA'
      rw [ihb hp.2 hb']
    | special => exact (ne_spine hx (by simp [Lean.Expr.getAppFn])).elim
    | _ => cases hx
  | letE hT hv hb ihT ihv ihb =>
    simp only [noProjB, Bool.and_eq_true] at hp
    generalize hx : Lean.Expr.letE _ _ _ _ _ = x at h₂
    cases h₂ with
    | letE hT' hv' hb' =>
      cases hx
      obtain rfl := ihT hp.1.1 hT'
      obtain rfl := ihv hp.1.2 hv'
      rw [ihb hp.2 hb']
    | special => exact (ne_spine hx (by simp [Lean.Expr.getAppFn])).elim
    | _ => cases hx
  | mdata h ih =>
    generalize hx : Lean.Expr.mdata _ _ = x at h₂
    cases h₂ with
    | mdata h' => cases hx; exact ih (by simpa [noProjB] using hp) h'
    | special => exact (ne_spine hx (by simp [Expr.getAppFn])).elim
    | _ => cases hx
  | lit hN hz hs =>
    generalize hx : Lean.Expr.lit _ = x at h₂
    cases h₂ with
    | lit hN' => cases hx; rw [hN] at hN'; cases hN'; rfl
    | special => exact (ne_spine hx (by simp [Expr.getAppFn])).elim
    | _ => cases hx
  | projStruct => simp [noProjB] at hp
  | projProof => simp [noProjB] at hp

end Middle.Feat.WF
