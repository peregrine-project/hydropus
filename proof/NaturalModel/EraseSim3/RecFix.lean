import NaturalModel.EraseSim3.RecHeadEnc

/-!
# Recursor spines with the minors substituted into the fixpoint

A recursor spine is emitted with let-bound minors (`recLets`). The λ□ evaluation of these bindings
produces the fixpoint with closed minor values `ws` substituted, applied to the major. The let-spine over closed values that
evaluate only to themselves evaluates to what the substituted form evaluates to
(`lbeval_recLets_vals`), so every relation of the let-spine gives one of the substituted form
(`orelD_recFix_of_recLet`).
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem recLets_closed_eq : ∀ (L : List (LBTerm × Erasure.RecMinor)) (d d' : Nat) (b : LBTerm),
    (∀ p ∈ L, closedn 0 p.1 = true) → recLets d L b = recLets d' L b
  | [], _, _, _, _ => rfl
  | (e, mi) :: L, d, d', b, he => by
    simp only [recLets]
    rw [recLets_closed_eq L (d + 1) (d' + 1) b (fun x hx => he x (List.mem_cons_of_mem _ hx)),
      TargetLift.lbLift_closedn d e 0 (he _ List.mem_cons_self),
      TargetLift.lbLift_closedn d' e 0 (he _ List.mem_cons_self)]

theorem csubst_recLets {u : LBTerm} (hu : closedn 0 u = true) :
    ∀ (L : List (LBTerm × Erasure.RecMinor)) (k : Nat) (b : LBTerm),
      (∀ p ∈ L, closedn 0 p.1 = true) →
      csubst u k (recLets 0 L b) = recLets 0 L (csubst u (k + L.length) b)
  | [], k, b, _ => by simp [recLets]
  | (e, mi) :: L, k, b, he => by
    have he' : ∀ p ∈ L, closedn 0 p.1 = true := fun x hx => he x (List.mem_cons_of_mem _ hx)
    simp only [recLets, csubst, lbLift_zero, List.length_cons]
    rw [TargetSubst.csubst_closedn u e 0 k (he _ List.mem_cons_self) (Nat.zero_le _),
      recLets_closed_eq L 1 0 b he', csubst_recLets hu L (k + 1) b he',
      recLets_closed_eq L 0 1 _ he', show k + 1 + L.length = k + (L.length + 1) by omega]

theorem substl_recLets : ∀ (σ : List LBTerm) (L : List (LBTerm × Erasure.RecMinor)) (b : LBTerm),
    (∀ u ∈ σ, closedn 0 u = true) → (∀ p ∈ L, closedn 0 p.1 = true) →
    substl σ (recLets 0 L b) = recLets 0 L (substlK L.length σ b)
  | [], L, b, _, _ => rfl
  | u :: σ, L, b, hσ, hL => by
    show substl σ (csubst u 0 (recLets 0 L b)) = _
    rw [csubst_recLets (hσ u List.mem_cons_self) L 0 b hL, Nat.zero_add,
      substl_recLets σ L _ (fun x hx => hσ x (List.mem_cons_of_mem _ hx)) hL]
    rfl

/-- **A let-spine over stable closed values** evaluates as the substituted body. -/
theorem lbeval_recLets_vals : ∀ (L : List (LBTerm × Erasure.RecMinor)) (X v : LBTerm),
    (∀ p ∈ L, closedn 0 p.1 = true ∧ ∀ y, LBEval fl lenv p.1 y → y = p.1) →
    LBEval fl lenv (recLets 0 L X) v → LBEval fl lenv (substl (L.map Prod.fst).reverse X) v
  | [], X, v, _, h => by simpa [recLets, substl] using h
  | (w, mi) :: L, X, v, hL, h => by
    have hw := hL (w, mi) List.mem_cons_self
    have hL' : ∀ p ∈ L, closedn 0 p.1 = true ∧ ∀ y, LBEval fl lenv p.1 y → y = p.1 :=
      fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hLc : ∀ p ∈ L, closedn 0 p.1 = true := fun x hx => (hL' x hx).1
    simp only [recLets, lbLift_zero] at h
    cases h with
    | zeta h₁ h₂ =>
      rw [hw.2 _ h₁] at h₂
      rw [recLets_closed_eq L 1 0 X hLc, csubst_recLets hw.1 L 0 X hLc, Nat.zero_add] at h₂
      have := lbeval_recLets_vals L _ v hL' h₂
      rw [List.map_cons, List.reverse_cons, ← substl_substlK _ ([w]) X L.length (by simp)
        (fun t ht => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht); exact (hL' p hp).1)
        (by simpa using hw.1)]
      exact this
    | atom h => simp [lbAtom] at h

variable {ζ : Metalean.Sigs}

/-- **From let-bound to substituted minors**: a relation of the let-spine over closed stable minor
values gives one of the substituted fixpoint applied to the major. -/
theorem orelD_recFix_of_recLet {Ep : ErParams ζ} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n}
    {ws : List LBTerm} {minors : List Erasure.RecMinor} {F maj' : LBTerm}
    {t : Metalean.Expr ζ ℓ n} (hlen : minors.length = ws.length)
    (hws : ∀ w ∈ ws, closedn 0 w = true ∧ ∀ y, LBEval fl lenv w y → y = w)
    (hF : closedn ws.length F = true) (hmaj : closedn Δ.length maj' = true)
    (h : ORelD fl lenv Ep Δ (recLets 0 (ws.zip minors) (.app F (lbLift ws.length 0 maj'))) t) :
    ORelD fl lenv Ep Δ (mkApps (substl ws.reverse F) (List.nil ++ [maj'] ++ List.nil)) t := by
  have hwc : ∀ w ∈ ws.reverse, closedn 0 w = true := fun w hw => (hws w (List.mem_reverse.mp hw)).1
  have hcF : closedn 0 (substl ws.reverse F) = true := inst_closed hwc (by simp) hF
  have hfst : (ws.zip minors).map Prod.fst = ws := List.map_fst_zip (by omega)
  have hL : ∀ p ∈ ws.zip minors, closedn 0 p.1 = true ∧ ∀ y, LBEval fl lenv p.1 y → y = p.1 :=
    fun p hp => hws p.1 (List.of_mem_zip hp).1
  have hLc : ∀ p ∈ ws.zip minors, closedn 0 p.1 = true := fun p hp => (hL p hp).1
  have hzl : (ws.zip minors).length = ws.length := by simp [hlen]
  refine ⟨?_, ?_⟩
  · simp only [List.nil_append, List.append_nil, mkApps, closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono _ 0 _ hcF (Nat.zero_le _), hmaj⟩
  · intro k σl σr hσ i hi r hr
    have cl := (SD.ok (fl := fl) (lenv := lenv) (Ep := Ep) Δ).closedL hσ
    simp only [List.nil_append, List.append_nil, mkApps, substl_app, substl_closed _ _ hcF] at hr ⊢
    obtain ⟨v, hv, hrel⟩ := h.2 k σl σr hσ i hi r hr
    refine ⟨v, ?_, hrel⟩
    rw [substl_recLets σl _ _ cl hLc, hzl, substlK_app, substlK_closed _ _ _ hF,
      substlK_lift _ _ _ cl] at hv
    have := lbeval_recLets_vals _ _ v hL hv
    rw [hfst, substl_app, show lbLift ws.length 0 (substl σl maj') =
      lbLift ws.reverse.length 0 (substl σl maj') by simp, substl_lift_self] at this
    exact this

end NaturalModel.EraseSim3
