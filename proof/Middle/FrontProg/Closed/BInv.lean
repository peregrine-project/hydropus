import Middle.FrontProg.Closed.BRel
import Middle.FrontProg.Inv

/-!
# Inversions of `NRB` from the binary side

`NRB T LM v w` relates a term `v` of the unary program to a term `w` of the binary program. The
theorems read off the shape of `v` from the shape of `w`. The rules for builtin operations add two cases: a
binary constant is related to itself or, for a builtin, to its unary body (`NRB.inv_const`); a
binary application may be the value of a builtin applied to one argument (`NRB.inv_app`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg.Closed

open Middle (mkApps_snoc')
open Middle.FrontProg

variable {T : ImplTab} {LM : GlobalDeclarations}

/-! ## `NRB T LM` from the binary side -/

theorem NRB.inv_box {v w : LBTerm} (h : NRB T LM v w) (hw : w = .box) : v = .box := by
  cases h <;> first | rfl | cases hw | exact absurd hw (enc_ne_box _)

theorem NRB.inv_lam {v w : LBTerm} {na : BinderName} {b : LBTerm} (h : NRB T LM v w)
    (hw : w = .lambda na b) :
    (∃ nb pb, v = .lambda nb pb ∧ NRB T LM pb b ∧ notLimbs na = true) ∨
      (∃ n, v = numP n ∧ enc n = .lambda na b) := by
  cases h with
  | lam hn hb => cases hw; exact .inl ⟨_, _, rfl, hb, hn⟩
  | num n => exact .inr ⟨n, rfl, hw⟩
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NRB.inv_prim {v w : LBTerm} {pr : PrimVal} (h : NRB T LM v w) (hw : w = .prim pr) :
    ∃ n, v = numP n ∧ enc n = .prim pr := by
  cases h with
  | num n => exact ⟨n, rfl, hw⟩
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NRB.inv_const {v w : LBTerm} {c : Kername} (h : NRB T LM v w) (hw : w = .const c) :
    (v = .const c ∧ RNatS c = none) ∨ (v = .const c ∧ RNatS c ≠ none ∧ (T c).isSome = true) ∨
      ∃ na nb b, UVal v na nb b ∧ T c = some (na, nb, b) ∧ closedn 2 b = true := by
  cases h with
  | const hc => cases hw; exact .inl ⟨rfl, hc⟩
  | bconst hc ht => cases hw; exact .inr (.inl ⟨rfl, hc, ht⟩)
  | bval0 ht hcb hu => cases hw; exact .inr (.inr ⟨_, _, _, hu, ht, hcb⟩)
  | num n => exact absurd hw (enc_ne_const n c)
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NRB.inv_app {v w : LBTerm} {f a : LBTerm} (h : NRB T LM v w) (hw : w = .app f a) :
    (∃ pf pa, v = .app pf pa ∧ NRB T LM pf f ∧ NRB T LM pa a) ∨
      (∃ pm mm, v = .app (.construct natIndP 1 List.nil) pm ∧ NRB T LM pm mm ∧
        f = .app (.const (kNat ``Nat.add)) mm ∧ a = primN 1) ∨
      (∃ c na nb b p, v = .lambda nb (EraseProof.csubst p 1 b) ∧ f = .const c ∧ T c = some (na, nb, b) ∧
        closedn 2 b = true ∧ NRB T LM p a ∧ closedn 0 p = true ∧ closedn 0 a = true ∧
        LBEvalS RNatS defaultFlags LM a a) ∨
      (∃ z z' s s' t na nb nr nt nn, v = .letIn na z (.letIn nb (lbLift 1 0 s)
          (.app (fixU nr nt nn) (lbLift 2 0 t))) ∧
        f = .app (.app (.app (.const natRecK) .box) z') s' ∧ NRB T LM z z' ∧ NRB T LM s s' ∧
        NRB T LM t a) := by
  cases h with
  | app hf ha => cases hw; exact .inl ⟨_, _, rfl, hf, ha⟩
  | recLet hz hs ht =>
    simp only [LBTerm.app.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, hz, hs, ht⟩))
  | num n => exact absurd hw (enc_ne_app n f a)
  | succ hm =>
    simp only [app2, LBTerm.app.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact .inr (.inl ⟨_, _, rfl, hm, rfl, rfl⟩)
  | bval1 ht hcb hpm hcp hcm hself =>
    simp only [LBTerm.app.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl, ht, hcb, hpm, hcp, hcm, hself⟩))
  | casesNat => simp [casesM] at hw
  | _ => cases hw

/-- A spine of a realised axiom without a unary implementation is one of `Nat.add` with at least two
arguments (the pattern of `NRB.succ`), whatever the arity of the axiom. -/
theorem NRB.axSpine_ar {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hR : RNatS c = some (ar, g)) (hT : T c = none) :
    ∀ (as : List LBTerm) {v : LBTerm}, NRB T LM v (mkApps (.const c) as) → ar = 2 ∧ 2 ≤ as.length := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro v h
    rcases h.inv_const rfl with ⟨-, hc⟩ | ⟨-, -, hc⟩ | ⟨_, _, _, -, hc, -⟩
    · rw [hR] at hc; cases hc
    · rw [hT] at hc; cases hc
    · rw [hT] at hc; cases hc
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, -, -, he, -⟩ |
      ⟨c₁, _, _, _, _, -, he, ht, -⟩ | ⟨z, z', s, s', _, _, _, _, _, _, -, he, -⟩
    · obtain ⟨rfl, _⟩ := ih hf
      refine ⟨rfl, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
    · obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons mm List.nil) he
      rw [show RNatS (kNat ``Nat.add) = some (2, gS opAdd) from rfl] at hR
      cases hR
      simp
    · obtain ⟨rfl, -⟩ := mkApps_const_inj (vs' := List.nil) he
      rw [hT] at ht; cases ht
    · obtain ⟨rfl, -⟩ := mkApps_const_inj
        (vs' := List.cons .box (List.cons z' (List.cons s' List.nil))) he
      rw [show RNatS natRecK = none from rfl] at hR
      cases hR

theorem NRB.inv_letIn {v w : LBTerm} {na : BinderName} {a b : LBTerm} (h : NRB T LM v w)
    (hw : w = .letIn na a b) :
    (∃ nb pa pb, v = .letIn nb pa pb ∧ NRB T LM pa a ∧ NRB T LM pb b) ∨
      (∃ pd pz pb mz mb x y, v = .case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil)) ∧
        notLimbs y = true ∧ NRB T LM pd a ∧ NRB T LM (lbLift 1 0 pz) mz ∧ NRB T LM (lbLift 1 1 pb) mb ∧
        b = .case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
          (List.cons (List.nil, .app (.lambda y mb) (app2 ``Nat.sub (.bvar 0) (primN 1)))
            (List.cons (List.nil, mz) List.nil))) := by
  cases h with
  | letIn ha hb => cases hw; exact .inl ⟨_, _, _, rfl, ha, hb⟩
  | num n =>
    rcases enc_shape n with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat hy hd hz hb =>
    simp only [casesM, LBTerm.letIn.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    exact .inr ⟨_, _, _, _, _, _, _, rfl, hy, hd, hz, hb, rfl⟩
  | _ => cases hw

theorem NRB.inv_case {v w : LBTerm} {ind : InductiveId} {n : Nat} {d : LBTerm}
    {brs : List (List BinderName × LBTerm)} (h : NRB T LM v w) (hw : w = .case (ind, n) d brs) :
    (ind.mutualBlockName ≠ natK ∧ ∃ pd pbrs, v = .case (ind, n) pd pbrs ∧ NRB T LM pd d ∧ pbrs.length = brs.length ∧
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), pbrs[i]? = some b → brs[i]? = some b' →
        b.1.length = b'.1.length) ∧
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), pbrs[i]? = some b → brs[i]? = some b' →
        NRB T LM b.2 b'.2)) ∨
    (∃ pd md pz mz pb mb x y, ind = boolInd ∧ n = 0 ∧ d = app2 ``Nat.beq md (primN 0) ∧
      brs = List.cons (List.nil, .letIn y (app2 ``Nat.sub md (primN 1)) mb) (List.cons (List.nil, mz) List.nil) ∧
      v = .case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil)) ∧
      NRB T LM pd md ∧ NRB T LM pz mz ∧ NRB T LM pb mb) := by
  cases h with
  | case hi hd hl hbl hb =>
    simp only [LBTerm.case.injEq, Prod.mk.injEq] at hw
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hw
    exact .inl ⟨hi, _, _, rfl, hd, hl, hbl, hb⟩
  | recCase hd hz hb =>
    simp only [LBTerm.case.injEq, Prod.mk.injEq] at hw
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hw
    exact .inr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hd, hz, hb⟩
  | num k =>
    rcases enc_shape k with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NRB.inv_proj {v w : LBTerm} {pr : ProjectionInfo} {d : LBTerm} (h : NRB T LM v w)
    (hw : w = .proj pr d) : pr.indType.mutualBlockName ≠ natK ∧ ∃ pd, v = .proj pr pd ∧ NRB T LM pd d := by
  cases h with
  | proj hi hd => cases hw; exact ⟨hi, _, rfl, hd⟩
  | num k =>
    rcases enc_shape k with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NRB.inv_fix {v w : LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat} (h : NRB T LM v w)
    (hw : w = .fix mfix idx) :
    ∃ pfix, v = .fix pfix idx ∧ NRB T LM (.fix pfix idx) (.fix mfix idx) := by
  cases h with
  | fix hl hr hb => cases hw; exact ⟨_, rfl, .fix hl hr hb⟩
  | num k =>
    rcases enc_shape k with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NRB.inv_ctor {v w : LBTerm} {ind : InductiveId} {c : Nat} (h : NRB T LM v w)
    (hw : w = .construct ind c List.nil) : ind.mutualBlockName ≠ natK ∧ v = .construct ind c List.nil := by
  cases h with
  | construct hi => cases hw; exact ⟨hi, rfl⟩
  | num k =>
    rcases enc_shape k with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

/-- A constructor spine of the binary side is one of the unary side, of an inductive other than
`natIndP`. -/
theorem NRB.inv_ctorSpine {ind : InductiveId} {c : Nat} :
    ∀ (as : List LBTerm) {v : LBTerm}, NRB T LM v (mkApps (.construct ind c List.nil) as) →
      ind.mutualBlockName ≠ natK ∧ ∃ pas, v = mkApps (.construct ind c List.nil) pas ∧ List.Forall₂ (NRB T LM) pas as := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro v h; obtain ⟨hi, rfl⟩ := h.inv_ctor rfl; exact ⟨hi, List.nil, rfl, .nil⟩
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, -, -, he, -⟩ |
      ⟨c', _, _, _, _, -, he, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, -, he, -⟩
    · obtain ⟨hi, pas, rfl, hr⟩ := ih hf
      refine ⟨hi, pas ++ List.cons pa List.nil, by rw [mkApps_snoc'], ?_⟩
      exact List.rel_append hr (.cons ha .nil)
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this

/-- A fixpoint spine of the binary side is one of the unary side. -/
theorem NRB.inv_fixSpine {mfix : List (@FixDef LBTerm)} {idx : Nat} :
    ∀ (as : List LBTerm) {v : LBTerm}, NRB T LM v (mkApps (.fix mfix idx) as) →
      ∃ pfix pas, v = mkApps (.fix pfix idx) pas ∧ NRB T LM (.fix pfix idx) (.fix mfix idx) ∧
        List.Forall₂ (NRB T LM) pas as := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro v h; obtain ⟨pfix, rfl, hx⟩ := h.inv_fix rfl; exact ⟨pfix, List.nil, rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, -, -, he, -⟩ |
      ⟨c', _, _, _, _, -, he, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, -, he, -⟩
    · obtain ⟨pfix, pas, rfl, hx, hr⟩ := ih hf
      exact ⟨pfix, pas ++ List.cons pa List.nil, by rw [mkApps_snoc'], hx, List.rel_append hr (.cons ha .nil)⟩
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this

/-- **A decoded binary value is the encoding of a number, and its unary partner the numeral.** -/
theorem NRB.inv_dec {v u : LBTerm} {x : Nat} (h : NRB T LM v u) (hd : decS u = some x) :
    v = numP x ∧ u = enc x := by
  cases h with
  | num n => rw [decS_enc] at hd; cases hd; exact ⟨rfl, rfl⟩
  | lam hn _ => rw [decS, notLimbs_encLit hn] at hd; cases hd
  | _ => simp [decS, app2, casesM] at hd

/-! ## The heads of related spines -/

/-- The head of a binary spine whose unary partner is headed by a constructor. -/
def CtorHeadM (h : LBTerm) : Prop :=
  (∃ ind c as, h = .construct ind c as) ∨ (∃ pr, h = .prim pr) ∨ (∃ na b, h = .lambda na b) ∨
    h = .const (kNat ``Nat.add)

theorem NRB.head {v w : LBTerm} (h : NRB T LM v w) :
    (isFixT (headOf v) = true →
      isFixT (headOf w) = true ∨ ∃ c, headOf w = .const c ∧ (T c).isSome = true) ∧
    (∀ ind c as, headOf v = .construct ind c as → CtorHeadM (headOf w)) ∧
    (∀ pr, headOf v ≠ .prim pr) := by
  induction h with
  | app _ _ ih _ => exact ih
  | num n =>
    obtain ⟨c, hc⟩ := headOf_numP n
    refine ⟨fun h => ?_, fun _ _ _ _ => ?_, fun pr => ?_⟩
    · rw [hc] at h; simp [isFixT] at h
    · rcases enc_shape n with e | ⟨b, e⟩ <;> rw [e]
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · rw [hc]; simp
  | succ _ _ =>
    refine ⟨fun h => ?_, fun _ _ _ _ => .inr (.inr (.inr rfl)), fun pr => ?_⟩
    · simp [headOf, isFixT] at h
    · simp [headOf]
  | construct _ =>
    refine ⟨fun h => ?_, fun _ _ _ _ => .inl ⟨_, _, _, rfl⟩, fun pr => ?_⟩
    · simp [headOf, isFixT] at h
    · simp [headOf]
  | fix _ _ _ _ =>
    refine ⟨fun _ => .inl rfl, fun _ _ _ h => ?_, fun pr => ?_⟩
    · simp [headOf] at h
    · simp [headOf]
  | bval0 ht _ hu =>
    rcases hu with rfl | ⟨nm, M, rfl, -, -⟩
    · refine ⟨fun h => ?_, fun _ _ _ h => ?_, fun pr => ?_⟩
      all_goals simp [headOf, isFixT] at *
    · refine ⟨fun _ => .inr ⟨_, rfl, by simp [ht]⟩, fun _ _ _ h => ?_, fun pr => ?_⟩
      all_goals simp [headOf] at *
  | _ =>
    refine ⟨fun h => ?_, fun _ _ _ h => ?_, fun pr => ?_⟩
    all_goals simp [headOf, isFixT] at *

end Middle.FrontProg.Closed
