import NaturalModel.EraseSim4.TypedOpen
import NaturalModel.EraseSim3.FixApp

/-!
# Fixpoints and `case` in the typed relation

* `vrt_fix`: two fixpoints (principal argument `0`) are related *as values* at `Π A B` at every
  index, when their unfolded bodies send arguments related at `A` to applications related at `B`,
  given the relation of the fixpoints themselves at smaller indices (the recursive calls). At
  `A = ind I ps` the left argument is never `□` (`vrt_ind_ne_box`), so the condition `P` of
  `cr_fixApp` is part of the relation.
* `vrt_fixLam`: a left fixpoint against a right λ (structural recursion).
* `crt_case`: `case` on discriminants related at `ind I ps`; the branches are related at the
  fields of the constructor, at their skeletons.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- The continuation of a fixpoint (principal argument `0`) applied to a value. -/
theorem appK_fix0 {m : List (@FixDef LBTerm)} {fn wa r : LBTerm} {n : Nat}
    (hu : cunfoldFix m 0 = some (0, fn)) (h : AppK fl lenv (.fix m 0) wa r n) :
    LBEvalN fl lenv (.app fn wa) r n := by
  generalize e : LBTerm.fix m 0 = W at h
  cases h with
  | fix _ hu₂ h₃ =>
    obtain ⟨rfl, e'⟩ := mkApps_eq_fix e.symm
    cases e'
    rw [hu] at hu₂; cases hu₂; exact h₃
  | fixValue _ hu₂ hl =>
    obtain ⟨rfl, e'⟩ := mkApps_eq_fix e.symm
    cases e'
    rw [hu] at hu₂; cases hu₂; simp at hl
  | fix' _ hu₂ h₃ => cases e; rw [hu] at hu₂; cases hu₂; exact h₃
  | box => cases e
  | beta _ => cases e
  | construct _ _ _ =>
    have := congrArg headOf e
    simp [headOf_mkApps, headOf] at this
  | appCong hn =>
    subst e
    cases hg : fl.with_guarded_fix <;> simp [hg, isFixApp, isFixT, isLambdaT, isBoxT, headOf] at hn

/-- A fixpoint (principal argument `0`) applied to a value evaluates through its unfolding. -/
theorem lbeval_fix0_app {m : List (@FixDef LBTerm)} {fn va u : LBTerm}
    (hu : cunfoldFix m 0 = some (0, fn)) (hva : LBEval fl lenv va va)
    (h : LBEval fl lenv (.app fn va) u) : LBEval fl lenv (.app (.fix m 0) va) u := by
  cases hg : fl.with_guarded_fix
  · exact .fix' hg (.atom rfl) hu hva h
  · exact .fix hg (argsv := []) (.atom rfl) hva (by rw [hu]; rfl) h

/-- **Typed fixpoints**: two fixpoints are related as values at `Π A B` at every index. -/
theorem vrt_fix {m m' : List (@FixDef LBTerm)} {fn fn' : LBTerm} {A B : TyC}
    (hu : cunfoldFix m 0 = some (0, fn)) (hu' : cunfoldFix m' 0 = some (0, fn'))
    (hc : closedn 0 (.fix m 0) = true) (hc' : closedn 0 (.fix m' 0) = true)
    (hrz : T.rz (.pi A B) (.fix m' 0))
    (hbody : ∀ j, (∀ j', j' ≤ j → VRT fl lenv T j' (.pi A B) (.fix m 0) (.fix m' 0)) →
      ∀ va wa, CV fl lenv va wa → VRT fl lenv T j A va wa →
        CRT fl lenv T j B (.app fn va) (.app fn' wa)) :
    ∀ k, VRT fl lenv T k (.pi A B) (.fix m 0) (.fix m' 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  refine vrt_pi_intro ⟨hc, hc', .atom rfl, .atom rfl⟩ hrz fun j hj va wa hcv hr i hi r hk => ?_
  obtain ⟨u, hu₁, hru⟩ := hbody j (fun j' hj' => ih j' (by omega)) va wa hcv hr i hi r
    (appK_fix0 hu' hk)
  exact ⟨u, lbeval_fix0_app hu hcv.2.2.1 hu₁, hru⟩

/-- `vrt_fix` up to a bound `K` on the index (the bodies are needed only below `K`, so the
minors substituted in them need only be related at `K`). -/
theorem vrt_fixK {m m' : List (@FixDef LBTerm)} {fn fn' : LBTerm} {A B : TyC} (K : Nat)
    (hu : cunfoldFix m 0 = some (0, fn)) (hu' : cunfoldFix m' 0 = some (0, fn'))
    (hc : closedn 0 (.fix m 0) = true) (hc' : closedn 0 (.fix m' 0) = true)
    (hrz : T.rz (.pi A B) (.fix m' 0))
    (hbody : ∀ j, j < K → (∀ j', j' ≤ j → VRT fl lenv T j' (.pi A B) (.fix m 0) (.fix m' 0)) →
      ∀ va wa, CV fl lenv va wa → VRT fl lenv T j A va wa →
        CRT fl lenv T j B (.app fn va) (.app fn' wa)) :
    ∀ k, k ≤ K → VRT fl lenv T k (.pi A B) (.fix m 0) (.fix m' 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hkK
  refine vrt_pi_intro ⟨hc, hc', .atom rfl, .atom rfl⟩ hrz fun j hj va wa hcv hr i hi r hk => ?_
  obtain ⟨u, hu₁, hru⟩ := hbody j (by omega) (fun j' hj' => ih j' (by omega) (by omega)) va wa hcv
    hr i hi r (appK_fix0 hu' hk)
  exact ⟨u, lbeval_fix0_app hu hcv.2.2.1 hu₁, hru⟩

/-- **A left fixpoint against a right λ** (structural recursion): related as values at `Π A B`
at every index when the unfolded left body and the right body are related at related
arguments, given the relation of the pair at smaller indices. -/
theorem vrt_fixLam {m : List (@FixDef LBTerm)} {fn : LBTerm} {na : BinderName} {b' : LBTerm}
    {A B : TyC} (hu : cunfoldFix m 0 = some (0, fn))
    (hc : closedn 0 (.fix m 0) = true) (hc' : closedn 0 (.lambda na b') = true)
    (hrz : T.rz (.pi A B) (.lambda na b'))
    (hbody : ∀ j, (∀ j', j' ≤ j → VRT fl lenv T j' (.pi A B) (.fix m 0) (.lambda na b')) →
      ∀ va wa, CV fl lenv va wa → VRT fl lenv T j A va wa →
        CRT fl lenv T j B (.app fn va) (csubst wa 0 b')) :
    ∀ k, VRT fl lenv T k (.pi A B) (.fix m 0) (.lambda na b') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  refine vrt_pi_intro ⟨hc, hc', .atom rfl, .atom rfl⟩ hrz fun j hj va wa hcv hr i hi r hk => ?_
  obtain ⟨u, hu₁, hru⟩ := hbody j (fun j' hj' => ih j' (by omega)) va wa hcv hr i hi r
    (appK_lambda hk)
  exact ⟨u, lbeval_fix0_app hu hcv.2.2.1 hu₁, hru⟩

/-- **Typed `case`**: on discriminants related at `ind I ps`, with branches related at the fields
of each constructor. No condition on the left discriminant beyond the relation. -/
theorem crt_case (hfl : fl.with_constructor_as_block = false) {k : Nat} {I : InductiveId}
    {ps : List TyC} {pars : Nat} {d d' : LBTerm} {brs brs' : List (List BinderName × LBTerm)}
    {B : TyC} (hd : CRT fl lenv T k (.ind I ps) d d')
    (hbr : ∀ (c : Nat) (brr : List BinderName × LBTerm) (fts : List TyC), brs'[c]? = some brr →
      T.sig I ps c = some fts → ∃ brl, brs[c]? = some brl ∧ brl.1.length = brr.1.length ∧
        ∀ j, j ≤ k → ∀ ls rs : List LBTerm, ls.length = fts.length → rs.length = fts.length →
          (∀ (i : Nat) (l r : LBTerm), ls[i]? = some l → rs[i]? = some r → CV fl lenv l r) →
          (∀ (i : Nat) (A : TyC) (l r : LBTerm), fts[i]? = some A → ls[i]? = some l →
            rs[i]? = some r → VRT fl lenv T j A l r) →
          CRT fl lenv T j B (substl ls.reverse brl.2) (substl rs.reverse brr.2)) :
    CRT fl lenv T k B (.case (I, pars) d brs) (.case (I, pars) d' brs') := by
  intro i hi r hr
  cases hr with
  | @iota _ _ c args n₁ _ cdecl₀ _ br _ n₂ _ h₁ hpp hbr' hlen1 hlen2 h₂ =>
    obtain ⟨v, hv, hvw⟩ := hd n₁ (by omega) _ h₁
    obtain ⟨c₀, fts, mdecl, idecl, cdecl, pl, pr, ls, rs, hsig, hlk, hfl₁, hpl, hpr, hls, hrs,
      rfl, hw, hcv, hrel⟩ := vrt_ind_inv hvw
    obtain ⟨-, rfl, rfl⟩ := mkApps_construct_inj hw
    have hnp : mdecl.npars = pars := ctor_npars hpp mdecl idecl cdecl hlk
    have hcd : cdecl₀ = cdecl := by
      simp only [ctorIsPropParsDecl, hlk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpp
      exact hpp.2.2.symm
    subst hcd
    have hprl := hpr.length_eq
    have hdr : (pr ++ rs).drop pars = rs := by rw [← hnp, ← hpl, hprl]; simp
    have hdl : (pl ++ ls).drop pars = ls := by rw [← hnp, ← hpl]; simp
    obtain ⟨brl, hbrl, hbl, H⟩ := hbr c br fts hbr' hsig
    rw [hdr] at hlen2
    have hlen2' : ((pl ++ ls).drop pars).length = brl.1.length := by
      rw [hdl, hbl, ← hlen2, hls, hrs]
    obtain ⟨u, hu, hru⟩ := H (k - n₁) (by omega) ls rs hls hrs hcv hrel n₂ (by omega) r
      (by unfold iotaRed at h₂; rw [hdr] at h₂; exact h₂)
    refine ⟨u, .iota hfl hv hpp hbrl (by simp; omega) hlen2'
      (by unfold iotaRed; rw [hdl]; exact hu), vrt_mono hru (by omega)⟩
  | iotaSing _ h₁ _ _ _ =>
    obtain ⟨v, _, hvw⟩ := hd _ (by omega) _ h₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ := vrt_ind_inv hvw
    exact absurd hw.symm (mkApps_construct_ne_box _)
  | atom h => simp [lbAtom] at h

end NaturalModel.EraseSim4
