import NaturalModel.EraseSim2.StepEval
import EraseProof.TargetLift

/-!
# Closedness lemmas for λ□ evaluation

A λ□ term is closed at depth `k` when its loose indices are below `k` (`closedn k`). The lemmas
give closedness of application spines (`cl_mkApps`), of the branches of a `case` (`cl_getB`), of the
bodies of a fixpoint (`cl_getD`) and of its unfolding (`cl_cunfoldFix`). They are the cases of
MetaRocq's theorem `eval_closed` (`E/EWcbvEval.v`): evaluation keeps terms closed.
-/

namespace NaturalModel.EraseSim2

open EraseProof EraseProof.TargetLift

theorem cl_mkApps {k : Nat} : ∀ {f : LBTerm} {as : List LBTerm},
    closedn k (mkApps f as) = true ↔ closedn k f = true ∧ ∀ a ∈ as, closedn k a = true
  | _, [] => by simp [mkApps]
  | _, a :: as => by
    rw [mkApps, cl_mkApps]
    simp only [closedn, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem cl_getB {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, closednB k brs = true → brs[c]? = some br →
    closedn (k + br.1.length) br.2 = true
  | [], _, _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [closednB, Bool.and_eq_true] at hc
    exact hc.1
  | (ns, b) :: bs, c + 1, br, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [closednB, Bool.and_eq_true] at hc
    exact cl_getB hc.2 h

theorem cl_getD {k : Nat} : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    closednD k ds = true → ds[i]? = some d → closedn k d.body = true
  | [], _, _, _, h => by simp at h
  | ⟨nm, b, r⟩ :: ds, 0, d, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [closednD, Bool.and_eq_true] at hc
    exact hc.1
  | ⟨nm, b, r⟩ :: ds, i + 1, d, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [closednD, Bool.and_eq_true] at hc
    exact cl_getD hc.2 h

theorem cl_cunfoldFix {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {fn : LBTerm}
    (hc : closedn 0 (.fix mfix idx) = true) (h : cunfoldFix mfix idx = some (narg, fn)) :
    closedn 0 fn = true := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  simp only [closedn, Nat.zero_add] at hc
  apply closedn_substl
  · intro t ht
    simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [closedn] using hc
  · simp only [fixSubst, List.length_map, List.length_reverse, List.length_range, Nat.zero_add]
    exact cl_getD hc hd

theorem cl_replicate_box (n : Nat) : ∀ t ∈ List.replicate n LBTerm.box, closedn 0 t = true := by
  intro t ht
  rw [List.eq_of_mem_replicate ht]
  rfl

theorem LBEval.closed {fl : WcbvFlags} {lenv : GlobalDeclarations} (hcl : LenvClosed lenv)
    (hfl : fl.with_constructor_as_block = false)
    {t v : LBTerm} (h : LBEval fl lenv t v) : closedn 0 t = true → closedn 0 v = true := by
  induction h using LBEval.ind with
  | box => intro _; rfl
  | beta _ _ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := ih₁ hc.1
    have ha := ih₂ hc.2
    exact ih₃ (closedn_csubst ha _ 0 0 hf (Nat.le_refl _))
  | zeta _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    exact ih₂ (closedn_csubst (ih₁ hc.1) _ 0 0 hc.2 (Nat.le_refl _))
  | iota _ _ _ h₄ _ h₆ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hd := cl_mkApps.mp (ih₁ hc.1)
    apply ih₂
    apply closedn_substl
    · intro t ht
      exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
    · rw [List.length_reverse, h₆, Nat.zero_add]
      simpa using cl_getB hc.2 h₄
  | iotaBlock h₁ => intro _; rw [hfl] at h₁; cases h₁
  | iotaSing _ _ _ h₄ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    subst h₄
    apply ih₂
    apply closedn_substl _ _ _ (cl_replicate_box _)
    simpa using cl_getB (c := 0) hc.2 rfl
  | fix _ _ _ h₄ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (ih₁ hc.1)
    have hfn := cl_cunfoldFix hf.1 h₄
    apply ih₃
    simp only [closedn, Bool.and_eq_true]
    exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, ih₂ hc.2⟩
  | fixValue _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | fix' _ _ h₃ _ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    apply ih₃
    simp only [closedn, Bool.and_eq_true]
    exact ⟨cl_cunfoldFix (ih₁ hc.1) h₃, ih₂ hc.2⟩
  | delta h₁ h₂ _ ih => intro _; exact ih (hcl _ _ _ h₁ h₂).1
  | proj _ _ _ _ h₅ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn] at hc
    exact ih₂ ((cl_mkApps.mp (ih₁ hc)).2 _ (List.mem_of_getElem? h₅))
  | projBlock h₁ => intro _; rw [hfl] at h₁; cases h₁
  | projProp => intro _; rfl
  | construct _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | constructBlock h₁ => intro _; rw [hfl] at h₁; cases h₁
  | appCong _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | prim => intro h; exact h
  | atom => intro h; exact h

end NaturalModel.EraseSim2
