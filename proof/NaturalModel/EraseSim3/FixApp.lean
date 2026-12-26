import NaturalModel.EraseSim3.RecLets

/-!
# Fixpoints applied to restricted arguments

`vrel_fix` relates two fixpoints at every pair of `VRel`-related arguments. For the
fixpoint of a recursor this is false in the untyped relation: `VRel` relates a left `□` to every
right value, and the left fixpoint applied to `□` reaches a `case` on `□` of a non-propositional
inductive, which is stuck, while the right one computes. `cr_fixApp` relates the applications of
two fixpoints (principal argument `0`) to arguments whose left values satisfy a predicate `P`, by
strong induction on the index; the induction hypothesis is the relation at smaller indices, which
the unfolded bodies use at their recursive calls. `cr_beta`: a β-redex with value arguments.
-/

namespace NaturalModel.EraseSim3

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem lbevalN_fix {m : List (@FixDef LBTerm)} {idx : Nat} {w : LBTerm} {i : Nat}
    (h : LBEvalN fl lenv (.fix m idx) w i) : w = .fix m idx ∧ i = 0 := by
  cases h with
  | atom => exact ⟨rfl, rfl⟩

theorem mkApps_eq_fix : ∀ {f : LBTerm} {args : List LBTerm} {m : List (@FixDef LBTerm)} {idx : Nat},
    mkApps f args = .fix m idx → args = [] ∧ f = .fix m idx
  | _, [], _, _, h => ⟨rfl, h⟩
  | f, a :: as, _, _, h => by
    have := (mkApps_eq_fix (f := .app f a) (args := as) h).2
    cases this

/-- A β-redex whose argument is a closed value. -/
theorem cr_beta {j : Nat} {na na' : BinderName} {b b' v w : LBTerm}
    (hv : LBEval fl lenv v v) (hw : LBEval fl lenv w w)
    (h : CR fl lenv j (csubst v 0 b) (csubst w 0 b')) :
    CR fl lenv j (.app (.lambda na b) v) (.app (.lambda na' b') w) := by
  intro i hi r hr
  have nlam : ∀ {n₁ : Nat} {w₁ : LBTerm}, LBEvalN fl lenv (.lambda na' b') w₁ n₁ →
      w₁ = .lambda na' b' := fun h => (lbevalN_lambda h).1
  cases hr with
  | beta h₁ h₂ h₃ =>
    obtain ⟨he, rfl⟩ := lbevalN_lambda h₁
    cases he
    obtain rfl := Test.LBEval.deterministic h₂.toEval hw
    obtain ⟨v', hv', hrel⟩ := h _ (by omega) r h₃
    exact ⟨v', .beta (lbeval_lambda_self _ _) hv hv', vrel_mono hrel (by omega)⟩
  | box h₁ _ => cases nlam h₁
  | fix _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fixValue _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fix' _ h₁ _ _ _ => cases nlam h₁
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (nlam h₁)
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hnot _ => rw [nlam h₁] at hnot; simp [isLambdaT] at hnot
  | atom h => simp [lbAtom] at h

variable (fl lenv) in
/-- Applications of the fixpoints `m`, `m'` (entry `0`) to `CR j`-related closed arguments whose
left values satisfy `P` are `CR j`-related. -/
def FixAppRel (P : LBTerm → Prop) (m m' : List (@FixDef LBTerm)) (j : Nat) : Prop :=
  ∀ a a', closedn 0 a = true → closedn 0 a' = true → CR fl lenv j a a' →
    (∀ v, LBEval fl lenv a v → P v) → CR fl lenv j (.app (.fix m 0) a) (.app (.fix m' 0) a')

/-- **Fixpoints at restricted arguments**: if the unfolded bodies, applied to `VRel j`-related
closed values whose left one satisfies `P`, are `CR j`-related as soon as the applications of the
fixpoints are related at `j` (the recursive calls), then the applications are related at every
index. The principal argument of both entries is `0`. -/
theorem cr_fixApp (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {m m' : List (@FixDef LBTerm)} {fn fn' : LBTerm} {P : LBTerm → Prop}
    (hu : cunfoldFix m 0 = some (0, fn)) (hu' : cunfoldFix m' 0 = some (0, fn'))
    (K : Nat)
    (hbody : ∀ j, j < K → (∀ j', j' ≤ j → FixAppRel fl lenv P m m' j') → ∀ v w, closedn 0 v = true → closedn 0 w = true →
      LBEval fl lenv v v → LBEval fl lenv w w → VRel fl lenv j v w → P v →
      CR fl lenv j (.app fn v) (.app fn' w)) :
    ∀ k, k ≤ K → FixAppRel fl lenv P m m' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hkK a a' hca hca' hcr hP i hi r hr
  -- the right evaluation unfolds the fixpoint after evaluating the argument
  have step : ∀ {n₂ n₃ : Nat} {w : LBTerm}, LBEvalN fl lenv a' w n₂ →
      LBEvalN fl lenv (.app fn' w) r n₃ → n₂ + n₃ + 1 ≤ i →
      ∃ v res, LBEval fl lenv a v ∧ LBEval fl lenv (.app fn v) res ∧
        VRel fl lenv (k - i) res r := by
    intro n₂ n₃ w h₂ h₃ hn
    obtain ⟨v, hv, hvw⟩ := hcr n₂ (by omega) w h₂
    have hcv : closedn 0 v = true := LBEval.closed hcl hfl hv hca
    have hcw : closedn 0 w = true := LBEval.closed hcl hfl h₂.toEval hca'
    have hj : k - n₂ - 1 < k := by omega
    obtain ⟨res, hres, hrel⟩ := hbody (k - n₂ - 1) (by omega) (fun j' hj' => ih j' (by omega) (by omega)) v w hcv hcw hv.idem h₂.toEval.idem
      (vrel_mono hvw (by omega)) (hP v hv) n₃ (by omega) r h₃
    exact ⟨v, res, hv, hres, vrel_mono hrel (by omega)⟩
  cases hr with
  | fix hg h₁ h₂ h₃ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    obtain ⟨rfl, he⟩ := mkApps_eq_fix he
    cases he
    rw [hu'] at h₃
    cases h₃
    obtain ⟨v, res, hv, hres, hrel⟩ := step h₂ h₄ (by omega)
    exact ⟨res, .fix hg (argsv := []) (.atom rfl) hv (by rw [hu]; rfl) hres, hrel⟩
  | fix' hg h₁ h₃ h₂ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    cases he
    rw [hu'] at h₃
    cases h₃
    obtain ⟨v, res, hv, hres, hrel⟩ := step h₂ h₄ (by omega)
    exact ⟨res, .fix' hg (.atom rfl) hu hv hres, hrel⟩
  | fixValue _ h₁ _ h₃ h₄ =>
    obtain ⟨he, rfl⟩ := lbevalN_fix h₁
    obtain ⟨rfl, he⟩ := mkApps_eq_fix he
    cases he
    rw [hu'] at h₃
    cases h₃
    simp at h₄
  | box h₁ _ => cases (lbevalN_fix h₁).1
  | beta h₁ _ _ => cases (lbevalN_fix h₁).1
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (lbevalN_fix h₁).1
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hnot _ =>
    rw [(lbevalN_fix h₁).1] at hnot
    cases hg : fl.with_guarded_fix <;> simp [hg, isFixApp, isFixT, isLambdaT, isBoxT, headOf] at hnot
  | atom h => simp [lbAtom] at h

/-- **`case` on related closed values** whose left one is not `□`: the branch of the
constructor, at the fields of the left value, against the right branch at fields related to them. -/
theorem cr_case_val (hfl : fl.with_constructor_as_block = false) {j : Nat} {ind : InductiveId}
    {pars : Nat} {v w : LBTerm} {brs brs' : List (List BinderName × LBTerm)}
    (hv : LBEval fl lenv v v) (hw : LBEval fl lenv w w) (hvw : VRel fl lenv j v w)
    (hnb : v ≠ .box) (hlen : brs.length = brs'.length)
    (hbr : ∀ (c : Nat) (brl brr : List BinderName × LBTerm), brs[c]? = some brl →
      brs'[c]? = some brr → brl.1.length = brr.1.length ∧
      ∀ argsl, v = mkApps (.construct ind c List.nil) argsl → ∀ j', j' ≤ j → ∀ ys,
        VRels fl lenv j' (argsl.drop pars) ys → (argsl.drop pars).length = brl.1.length →
        CR fl lenv j' (substl (argsl.drop pars).reverse brl.2) (substl ys.reverse brr.2)) :
    CR fl lenv j (.case (ind, pars) v brs) (.case (ind, pars) w brs') := by
  intro i hi r hr
  cases hr with
  | @iota _ _ c args n₁ _ cdecl _ br _ n₂ _ h₁ hpp hbr' hlen1 hlen2 h₂ =>
    have e := Test.LBEval.deterministic h₁.toEval hw
    subst e
    rcases vrel_inv_ctorApp hvw with rfl | ⟨argsl, rfl, hargs, hpos⟩
    · exact absurd rfl hnb
    · have hcl : c < brs.length := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.mp hbr').1
      obtain ⟨brl, hbrl⟩ : ∃ brl, brs[c]? = some brl := ⟨_, List.getElem?_eq_getElem hcl⟩
      obtain ⟨hbl, H⟩ := hbr c brl br hbrl hbr'
      have hl := hargs.length_eq
      have hdl : (argsl.drop pars).length = brl.1.length := by
        rw [List.length_drop, hl, ← List.length_drop, hlen2, hbl]
      obtain ⟨v', hv', hr⟩ := H argsl rfl (j - n₁ - 1) (by omega) (args.drop pars)
        (forall₂_fields hargs hpos (ctor_npars hpp) (by omega)) hdl n₂ (by omega) r h₂
      exact ⟨v', .iota hfl hv hpp hbrl (by rw [hl]; exact hlen1) hdl hv', vrel_mono hr (by omega)⟩
  | iotaSing _ h₁ _ _ _ =>
    have e := Test.LBEval.deterministic h₁.toEval hw
    subst e
    exfalso
    rcases vrel_cases hvw with h | ⟨_, _, _, _, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact hnb h
    · cases h
    · simp [isConstructApp, headOf] at h
    · simp [isFixApp, headOf, isFixT] at h
  | atom h => simp [lbAtom] at h

end NaturalModel.EraseSim3
