import NaturalModel.EraseSim3.Proj
import NaturalModel.EraseSim3.RecLet

/-!
# The closed-head form `recHead` of the encoding

The interface `ARecr` asks `substl σ (Ep.recr η s ms m) = Ep.recr η s (ms.map (substl σ))
(substl σ m)` for every `σ`, which holds for a closed head applied to the arguments
(`ARecr.ofEnc`), not for the nested form `recApps` (its later arguments are lifted under binders,
and `csubst` does not commute with lifts at open terms). `recHeadEnc` is the closed-head form
`mkApps (recHead N 0 F) (ms ++ [m])` (`AsmRecrLB.lean`). `lbevalN_recHead`: its right evaluation
gives an evaluation of the nested form with at most as many steps, so relatedness to the nested
form gives relatedness to the closed-head form (`or_recHead`).
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- The head of a spine evaluated first: if every value of the head evaluates to itself in zero
steps, the spine evaluates with the head replaced by its value, in the remaining steps. -/
theorem lbevalN_mkApps_head_inv {h : LBTerm}
    (hat : ∀ hv j, LBEvalN fl lenv h hv j → LBEvalN fl lenv hv hv 0) :
    ∀ (args : List LBTerm) (r : LBTerm) (i : Nat), LBEvalN fl lenv (mkApps h args) r i →
      ∃ hv j, LBEvalN fl lenv h hv j ∧ j ≤ i ∧ LBEvalN fl lenv (mkApps hv args) r (i - j) := by
  refine es_rev_ind ?_ ?_
  · intro r i hr
    exact ⟨r, i, hr, Nat.le_refl _, by simpa [mkApps] using hat r i hr⟩
  · intro args a ih r i hr
    simp only [mkApps_snoc_] at hr ⊢
    cases hr with
    | box h₁ h₂ =>
      obtain ⟨hv, j, hh, hj, h'⟩ := ih _ _ h₁
      refine ⟨hv, j, hh, by omega, ?_⟩
      convert LBEvalN.box h' h₂ using 1
      omega
    | beta h₁ h₂ h₃ =>
      obtain ⟨hv, j, hh, hj, h'⟩ := ih _ _ h₁
      refine ⟨hv, j, hh, by omega, ?_⟩
      convert LBEvalN.beta h' h₂ h₃ using 1
      omega
    | fix hg h₁ h₂ h₃ h₄ =>
      obtain ⟨hv, j, hh, hj, h'⟩ := ih _ _ h₁
      refine ⟨hv, j, hh, by omega, ?_⟩
      convert LBEvalN.fix hg h' h₂ h₃ h₄ using 1
      omega
    | fixValue hg h₁ h₂ h₃ h₄ =>
      obtain ⟨hv, j, hh, hj, h'⟩ := ih _ _ h₁
      refine ⟨hv, j, hh, by omega, ?_⟩
      convert LBEvalN.fixValue hg h' h₂ h₃ h₄ using 1
      omega
    | fix' hg h₁ h₃ h₂ h₄ =>
      obtain ⟨hv, j, hh, hj, h'⟩ := ih _ _ h₁
      refine ⟨hv, j, hh, by omega, ?_⟩
      convert LBEvalN.fix' hg h' h₃ h₂ h₄ using 1
      omega
    | construct hb hl h₁ h₂ h₃ =>
      obtain ⟨hv, j, hh, hj, h'⟩ := ih _ _ h₁
      refine ⟨hv, j, hh, by omega, ?_⟩
      convert LBEvalN.construct hb hl h' h₂ h₃ using 1
      omega
    | appCong h₁ hnot h₂ =>
      obtain ⟨hv, j, hh, hj, h'⟩ := ih _ _ h₁
      refine ⟨hv, j, hh, by omega, ?_⟩
      convert LBEvalN.appCong h' hnot h₂ using 1
      omega
    | atom h => simp [lbAtom] at h

theorem lbevalN_beta_inv' {na : BinderName} {b e r : LBTerm} {n : Nat}
    (h : LBEvalN fl lenv (.app (.lambda na b) e) r n) :
    ∃ e' n₁ n₂, LBEvalN fl lenv e e' n₁ ∧ LBEvalN fl lenv (csubst e' 0 b) r n₂ ∧ n₁ + n₂ + 1 = n := by
  have nlam : ∀ {n₁ : Nat} {w₁ : LBTerm}, LBEvalN fl lenv (.lambda na b) w₁ n₁ →
      w₁ = .lambda na b := fun h => (lbevalN_lambda h).1
  cases h with
  | beta h₁ h₂ h₃ =>
    obtain ⟨he, rfl⟩ := lbevalN_lambda h₁
    cases he
    exact ⟨_, _, _, h₂, h₃, by omega⟩
  | box h₁ _ => cases nlam h₁
  | fix _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fixValue _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fix' _ h₁ _ _ _ => cases nlam h₁
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (nlam h₁)
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hnot _ => rw [nlam h₁] at hnot; simp [isLambdaT] at hnot
  | atom h => simp [lbAtom] at h

/-- A λ-telescope over a fixpoint evaluates only to itself, in zero steps. -/
theorem lams_fix_stable : ∀ (n : Nat) {defs : List (@FixDef LBTerm)} {idx : Nat} {hv : LBTerm} {j : Nat},
    LBEvalN fl lenv (lams n (.fix defs idx)) hv j → hv = lams n (.fix defs idx) ∧ j = 0
  | 0, _, _, _, _, h => lbevalN_fix h
  | n + 1, _, _, _, _, h => by rw [lams_succ] at h ⊢; exact lbevalN_lambda h

theorem csubst_fix_eq (u : LBTerm) (k : Nat) (defs : List (@FixDef LBTerm)) (idx : Nat) :
    ∃ defs', csubst u k (.fix defs idx) = .fix defs' idx := ⟨_, rfl⟩

theorem recApps_closed_eq : ∀ (es : List LBTerm) (d d' : Nat) (b : LBTerm),
    (∀ e ∈ es, closedn 0 e = true) → recApps d es b = recApps d' es b
  | [], _, _, _, _ => rfl
  | e :: es, d, d', b, he => by
    simp only [recApps]
    rw [recApps_closed_eq es (d + 1) (d' + 1) b (fun x hx => he x (List.mem_cons_of_mem _ hx)),
      TargetLift.lbLift_closedn d e 0 (he e List.mem_cons_self),
      TargetLift.lbLift_closedn d' e 0 (he e List.mem_cons_self)]

/-- Substituting a closed term into the nested form. -/
theorem csubst_recApps {u : LBTerm} (hu : closedn 0 u = true) :
    ∀ (es : List LBTerm) (d k : Nat) (b : LBTerm),
      csubst u (k + d) (recApps d es b) = recApps d (es.map (csubst u k)) (csubst u (k + d + es.length) b)
  | [], d, k, b => by simp [recApps]
  | e :: es, d, k, b => by
    simp only [recApps, csubst, List.map_cons, List.length_cons]
    rw [show k + d + 1 = k + (d + 1) by omega, csubst_recApps hu es (d + 1) k b,
      TargetLift.csubst_lbLift hu d e k 0 (Nat.zero_le _),
      show k + (d + 1) + es.length = k + d + (es.length + 1) by omega]

theorem lams_fix_atom : ∀ (n : Nat) (defs : List (@FixDef LBTerm)) (idx : Nat),
    LBEvalN fl lenv (lams n (.fix defs idx)) (lams n (.fix defs idx)) 0
  | 0, _, _ => .atom rfl
  | n + 1, _, _ => by rw [lams_succ]; exact .atom rfl

/-- **The closed-head spine evaluates through the nested form**, with at most as many steps. -/
theorem lbevalN_recHead (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) :
    ∀ (es : List LBTerm) (defs : List (@FixDef LBTerm)) (idx : Nat)
    (m r : LBTerm) (i : Nat), (∀ e ∈ es, closedn 0 e = true) → closedn 0 m = true →
    LBEvalN fl lenv (mkApps (lams es.length (.fix defs idx)) (es ++ [m])) r i →
    ∃ i', i' ≤ i ∧ LBEvalN fl lenv (recApps 0 es (.app (.fix defs idx) m)) r i'
  | [], defs, idx, m, r, i, _, _, h => ⟨i, Nat.le_refl _, by simpa [recApps, lams, mkApps] using h⟩
  | e :: es, defs, idx, m, r, i, hes, hm, h => by
    have hce : closedn 0 e = true := hes e List.mem_cons_self
    have hes' : ∀ x ∈ es, closedn 0 x = true := fun x hx => hes x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, lams_succ, List.cons_append, mkApps] at h
    have hcs : ∀ e', csubst e' 0 (lams es.length (.fix defs idx)) =
        lams es.length (.fix (csubstD e' (es.length + defs.length) defs) idx) := by
      intro e'; rw [csubst_lams, Nat.zero_add]; rfl
    obtain ⟨hv, j, hh, hj, h'⟩ := lbevalN_mkApps_head_inv (fl := fl) (lenv := lenv) (by
      intro hv j hh
      obtain ⟨e', n₁, n₂, -, hb, -⟩ := lbevalN_beta_inv' hh
      rw [hcs] at hb
      obtain ⟨rfl, -⟩ := lams_fix_stable _ hb
      exact lams_fix_atom _ _ _) (es ++ [m]) r i h
    obtain ⟨e', n₁, n₂, he, hb, hj'⟩ := lbevalN_beta_inv' hh
    rw [hcs] at hb
    obtain ⟨rfl, rfl⟩ := lams_fix_stable _ hb
    obtain ⟨i', hi', h''⟩ := lbevalN_recHead hcl hfl es _ idx m r (i - j) hes' hm h'
    refine ⟨n₁ + i' + 1, by omega, ?_⟩
    have hce' : closedn 0 e' = true := by
      exact LBEval.closed hcl hfl he.toEval hce
    simp only [recApps, lbLift_zero]
    have := LBEvalN.beta (.atom rfl : LBEvalN fl lenv (.lambda .anon
      (recApps 1 es (.app (.fix defs idx) m))) _ 0) he (res := r) (n₃ := i') ?_
    · simpa using this
    · rw [recApps_closed_eq es 1 0 _ hes']
      have hc := csubst_recApps hce' es 0 0 (.app (.fix defs idx) m)
      simp only [Nat.zero_add] at hc
      rw [hc, List.map_congr_left (fun x hx => TargetSubst.csubst_closedn e' x 0 0 (hes' x hx)
        (Nat.le_refl _)), List.map_id']
      simp only [csubst, TargetSubst.csubst_closedn e' m 0 es.length hm (Nat.zero_le _)]
      exact h''

theorem substl_recApps : ∀ (σ : List LBTerm) (es : List LBTerm) (b : LBTerm),
    (∀ u ∈ σ, closedn 0 u = true) →
    substl σ (recApps 0 es b) = recApps 0 (es.map (substl σ)) (substlK es.length σ b)
  | [], es, b, _ => by
    have h1 : (substl List.nil : LBTerm → LBTerm) = id := funext fun _ => rfl
    rw [h1, List.map_id]; rfl
  | u :: σ, es, b, hσ => by
    show substl σ (csubst u 0 (recApps 0 es b)) = _
    have hc := csubst_recApps (hσ u List.mem_cons_self) es 0 0 b
    simp only [Nat.zero_add] at hc
    rw [hc, substl_recApps σ _ _ (fun x hx => hσ x (List.mem_cons_of_mem _ hx)), List.map_map,
      List.length_map]
    rfl

theorem substlK_lift : ∀ (N : Nat) (σ : List LBTerm) (t : LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
    substlK N σ (lbLift N 0 t) = lbLift N 0 (substl σ t)
  | _, [], _, _ => rfl
  | N, u :: σ, t, hσ => by
    show substlK N σ (csubst u N (lbLift N 0 t)) = lbLift N 0 (substl σ (csubst u 0 t))
    have := TargetLift.csubst_lbLift (hσ u List.mem_cons_self) N t 0 0 (Nat.le_refl _)
    rw [Nat.zero_add] at this
    rw [this]
    exact substlK_lift N σ _ (fun x hx => hσ x (List.mem_cons_of_mem _ hx))

/-- **From the nested form to the closed-head form**, under substitutions. -/
theorem or_recHead (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    {a m : LBTerm} {es : List LBTerm} {defs : List (@FixDef LBTerm)} {idx : Nat}
    (hF : closedn es.length (.fix defs idx) = true) (hes : ∀ e ∈ es, closedn nr e = true)
    (hm : closedn nr m = true)
    (h : OR fl lenv S a (recApps 0 es (.app (.fix defs idx) (lbLift es.length 0 m)))) :
    OR fl lenv S a (mkApps (lams es.length (.fix defs idx)) (es ++ [m])) := by
  intro k σl σr hσ i hi r hr
  have cr := hS.closedR hσ
  have hlen := (hS.right hσ).1
  have hcl0 : closedn 0 (lams es.length (.fix defs idx)) = true := by
    rw [closedn_lams, Nat.zero_add]; exact hF
  rw [EraseSim2.substl_mkApps, substl_closed _ _ hcl0, List.map_append, List.map_singleton] at hr
  have hes' : ∀ e ∈ es.map (substl σr), closedn 0 e = true := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact inst_closed cr hlen (hes x hx)
  have hm' : closedn 0 (substl σr m) = true := inst_closed cr hlen hm
  obtain ⟨i', hi', h'⟩ := lbevalN_recHead hcl hfl (es.map (substl σr)) defs idx (substl σr m) r i hes' hm'
    (by simpa using hr)
  have e : substl σr (recApps 0 es (.app (.fix defs idx) (lbLift es.length 0 m))) =
      recApps 0 (es.map (substl σr)) (.app (.fix defs idx) (substl σr m)) := by
    rw [substl_recApps σr es _ cr, substlK_app, substlK_closed _ _ _ hF, substlK_lift _ _ _ cr,
      TargetLift.lbLift_closedn _ _ 0 hm']
  obtain ⟨v, hv, hrel⟩ := h k σl σr hσ i' (by omega) r (by rw [e]; exact h')
  exact ⟨v, hv, vrel_mono hrel (by omega)⟩

end NaturalModel.EraseSim3
