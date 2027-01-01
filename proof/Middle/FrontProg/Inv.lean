import Middle.FrontProg.Rel
import Middle.LBoxNat.PEvalS

/-!
# Inversions for the simulation of `Sim.lean`

* `NR` read from the binary side: what the unary term is when the binary term is a `λ`, a
  constructor or fixpoint spine, a realised-axiom spine, a decoded number (`NR.inv_dec`).
* The binary evaluation `LBEvalS RNatS` of the patterns' pieces: a `λ`, an encoding, an axiom, an
  axiom applied to one and to two arguments.
* `evalS_appHead`: a binary result that is an application is not headed by a `λ`.
* `NR.head`: the heads of related spines.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg

open Middle (mkApps_snoc')

/-! ## Encodings -/

theorem enc_shape (n : Nat) : enc n = primN n ∨ ∃ b, enc n = .lambda limbBinder b := by
  unfold enc
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem primN_ne_app {n : Nat} {f a : LBTerm} : primN n ≠ .app f a := by simp [primN]

theorem enc_ne_app (n : Nat) (f a : LBTerm) : enc n ≠ .app f a := by
  rcases enc_shape n with h | ⟨b, h⟩ <;> rw [h] <;> simp [primN]

theorem enc_ne_box (n : Nat) : enc n ≠ .box := by
  rcases enc_shape n with h | ⟨b, h⟩ <;> rw [h] <;> simp [primN]

theorem enc_ne_const (n : Nat) (c : Kername) : enc n ≠ .const c := by
  rcases enc_shape n with h | ⟨b, h⟩ <;> rw [h] <;> simp [primN]

theorem enc_ne_mkApps (n : Nat) (h : LBTerm) (hh : ∀ k, h ≠ enc k) :
    ∀ as : List LBTerm, enc n ≠ mkApps h as := by
  intro as
  induction as using List.reverseRecOn with
  | nil => exact fun e => hh n e.symm
  | append_singleton init a _ =>
    rw [mkApps_snoc']
    exact enc_ne_app n _ _

theorem notLimbs_encLit {na : BinderName} {b : LBTerm} (h : notLimbs na = true) :
    encLit? (.lambda na b) = none := by
  cases na with
  | anon => rfl
  | named s =>
    simp only [notLimbs, bne_iff_ne, ne_eq] at h
    simp [encLit?, h]

theorem encLit_enc_lambda {n : Nat} {na : BinderName} {b : LBTerm} (h : enc n = .lambda na b) :
    encLit? (.lambda na b) = some n := by
  have := decS_enc n
  rw [h] at this
  simpa [decS] using this

theorem numP_ne_lambda (n : Nat) (na : BinderName) (b : LBTerm) : numP n ≠ .lambda na b := by
  cases n <;> simp [numP]

theorem numP_ne_box (n : Nat) : numP n ≠ .box := by cases n <;> simp [numP]

theorem headOf_numP (n : Nat) : ∃ c, headOf (numP n) = .construct natIndP c List.nil := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n _ => exact ⟨1, rfl⟩

/-! ## `NR` from the binary side -/

theorem NR.inv_box {v w : LBTerm} (h : NR v w) (hw : w = .box) : v = .box := by
  cases h <;> first | rfl | cases hw | exact absurd hw (enc_ne_box _)

theorem NR.inv_lam {v w : LBTerm} {na : BinderName} {b : LBTerm} (h : NR v w)
    (hw : w = .lambda na b) :
    (∃ nb pb, v = .lambda nb pb ∧ NR pb b ∧ notLimbs na = true) ∨
      (∃ n, v = numP n ∧ enc n = .lambda na b) := by
  cases h with
  | lam hn hb => cases hw; exact .inl ⟨_, _, rfl, hb, hn⟩
  | num n => exact .inr ⟨n, rfl, hw⟩
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NR.inv_prim {v w : LBTerm} {pr : PrimVal} (h : NR v w) (hw : w = .prim pr) :
    ∃ n, v = numP n ∧ enc n = .prim pr := by
  cases h with
  | num n => exact ⟨n, rfl, hw⟩
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NR.inv_const {v w : LBTerm} {c : Kername} (h : NR v w) (hw : w = .const c) :
    v = .const c ∧ RNatS c = none := by
  cases h with
  | const hc => cases hw; exact ⟨rfl, hc⟩
  | num n => exact absurd hw (enc_ne_const n c)
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NR.inv_app {v w : LBTerm} {f a : LBTerm} (h : NR v w) (hw : w = .app f a) :
    (∃ pf pa, v = .app pf pa ∧ NR pf f ∧ NR pa a) ∨
      (∃ pm mm, v = .app (.construct natIndP 1 List.nil) pm ∧ NR pm mm ∧
        f = .app (.const (kNat ``Nat.add)) mm ∧ a = primN 1) := by
  cases h with
  | app hf ha => cases hw; exact .inl ⟨_, _, rfl, hf, ha⟩
  | num n => exact absurd hw (enc_ne_app n f a)
  | succ hm =>
    simp only [app2, LBTerm.app.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact .inr ⟨_, _, rfl, hm, rfl, rfl⟩
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NR.inv_letIn {v w : LBTerm} {na : BinderName} {a b : LBTerm} (h : NR v w)
    (hw : w = .letIn na a b) :
    (∃ nb pa pb, v = .letIn nb pa pb ∧ NR pa a ∧ NR pb b) ∨
      (∃ pd pz pb mz mb x y, v = .case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil)) ∧
        notLimbs y = true ∧ NR pd a ∧ NR (lbLift 1 0 pz) mz ∧ NR (lbLift 1 1 pb) mb ∧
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

theorem NR.inv_case {v w : LBTerm} {ind : InductiveId} {n : Nat} {d : LBTerm}
    {brs : List (List BinderName × LBTerm)} (h : NR v w) (hw : w = .case (ind, n) d brs) :
    ind.mutualBlockName ≠ natK ∧ ∃ pd pbrs, v = .case (ind, n) pd pbrs ∧ NR pd d ∧ pbrs.length = brs.length ∧
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), pbrs[i]? = some b → brs[i]? = some b' →
        b.1.length = b'.1.length) ∧
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), pbrs[i]? = some b → brs[i]? = some b' →
        NR b.2 b'.2) := by
  cases h with
  | case hi hd hl hbl hb =>
    simp only [LBTerm.case.injEq, Prod.mk.injEq] at hw
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hw
    exact ⟨hi, _, _, rfl, hd, hl, hbl, hb⟩
  | num k =>
    rcases enc_shape k with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NR.inv_proj {v w : LBTerm} {pr : ProjectionInfo} {d : LBTerm} (h : NR v w)
    (hw : w = .proj pr d) : pr.indType.mutualBlockName ≠ natK ∧ ∃ pd, v = .proj pr pd ∧ NR pd d := by
  cases h with
  | proj hi hd => cases hw; exact ⟨hi, _, rfl, hd⟩
  | num k =>
    rcases enc_shape k with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NR.inv_fix {v w : LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat} (h : NR v w)
    (hw : w = .fix mfix idx) :
    ∃ pfix, v = .fix pfix idx ∧ NR (.fix pfix idx) (.fix mfix idx) := by
  cases h with
  | fix hl hr hb => cases hw; exact ⟨_, rfl, .fix hl hr hb⟩
  | num k =>
    rcases enc_shape k with e | ⟨b', e⟩ <;> rw [e] at hw <;> simp [primN] at hw
  | succ => simp [app2] at hw
  | casesNat => simp [casesM] at hw
  | _ => cases hw

theorem NR.inv_ctor {v w : LBTerm} {ind : InductiveId} {c : Nat} (h : NR v w)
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
theorem NR.inv_ctorSpine {ind : InductiveId} {c : Nat} :
    ∀ (as : List LBTerm) {v : LBTerm}, NR v (mkApps (.construct ind c List.nil) as) →
      ind.mutualBlockName ≠ natK ∧ ∃ pas, v = mkApps (.construct ind c List.nil) pas ∧ List.Forall₂ NR pas as := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro v h; obtain ⟨hi, rfl⟩ := h.inv_ctor rfl; exact ⟨hi, List.nil, rfl, .nil⟩
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, -, -, he, -⟩
    · obtain ⟨hi, pas, rfl, hr⟩ := ih hf
      refine ⟨hi, pas ++ List.cons pa List.nil, by rw [mkApps_snoc'], ?_⟩
      exact List.rel_append hr (.cons ha .nil)
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this

/-- A fixpoint spine of the binary side is one of the unary side. -/
theorem NR.inv_fixSpine {mfix : List (@FixDef LBTerm)} {idx : Nat} :
    ∀ (as : List LBTerm) {v : LBTerm}, NR v (mkApps (.fix mfix idx) as) →
      ∃ pfix pas, v = mkApps (.fix pfix idx) pas ∧ NR (.fix pfix idx) (.fix mfix idx) ∧
        List.Forall₂ NR pas as := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro v h; obtain ⟨pfix, rfl, hx⟩ := h.inv_fix rfl; exact ⟨pfix, List.nil, rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, -, -, he, -⟩
    · obtain ⟨pfix, pas, rfl, hx, hr⟩ := ih hf
      exact ⟨pfix, pas ++ List.cons pa List.nil, by rw [mkApps_snoc'], hx, List.rel_append hr (.cons ha .nil)⟩
    · have := congrArg headOf he
      rw [headOf_mkApps] at this
      cases this

/-- A realised-axiom spine of the binary side is one of `Nat.add` with at least two arguments (the
pattern `Nat.add m 1` of `NR.succ`). -/
theorem NR.inv_axSpine {c : Kername} (hc : RNatS c ≠ none) :
    ∀ (as : List LBTerm) {v : LBTerm}, NR v (mkApps (.const c) as) →
      c = kNat ``Nat.add ∧ 2 ≤ as.length := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro v h; exact absurd (h.inv_const rfl).2 hc
  | append_singleton init a ih =>
    intro v h
    rw [mkApps_snoc'] at h
    rcases h.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, -, -, he, -⟩
    · obtain ⟨rfl, _⟩ := ih hf
      refine ⟨rfl, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
    · cases init using List.reverseRecOn with
      | nil => cases he
      | append_singleton init' b =>
        simp only [List.length_append, List.length_singleton]
        cases init' using List.reverseRecOn with
        | nil => cases he; simp
        | append_singleton init'' x =>
          rw [mkApps_snoc', mkApps_snoc'] at he
          simp only [LBTerm.app.injEq] at he
          obtain ⟨he, -⟩ := he
          cases he

/-- **A decoded binary value is the encoding of a number, and its unary partner the numeral.** -/
theorem NR.inv_dec {v u : LBTerm} {x : Nat} (h : NR v u) (hd : decS u = some x) :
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

theorem NR.head {v w : LBTerm} (h : NR v w) :
    (isFixT (headOf v) = true → isFixT (headOf w) = true) ∧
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
    refine ⟨fun _ => rfl, fun _ _ _ h => ?_, fun pr => ?_⟩
    · simp [headOf] at h
    · simp [headOf]
  | _ =>
    refine ⟨fun h => ?_, fun _ _ _ h => ?_, fun pr => ?_⟩
    all_goals simp [headOf, isFixT] at *

end Middle.FrontProg
