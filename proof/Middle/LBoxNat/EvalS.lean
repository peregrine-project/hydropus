import Middle.Shrink.Eval
import Middle.Peregrine.Params
import LcnfProof.PassBN.EvalS
import LcnfProof.PassBN.Strict
import LcnfProof.PassBN.Kername

/-!
# Helper lemmas for the strict binary semantics `LBEvalS R`

`LBEvalS R` is the λ□ evaluation in which a realizer `R` computes the axioms. Compared with
`LBEval defaultFlags` it has rules for the realised axioms (`axConst`, `axPartial`, `axFull`), its
β-rule is restricted to λs that encode no number, and `appCong` to heads that are not
realised-axiom applications. The simulations of the λ□ passes for `LBEvalS R` use the lemmas of
this file.

* `RClosed R`: the realizer's results are closed (`rNatS_closed`); `evalS_closed`: with such a
  realizer and closed bodies in the environment, the value of a closed term is closed.
* `evalS_ctor_spine`: a constructor spine evaluates, when it evaluates, to a constructor spine of
  the same length.
* `isRAxApp_congr`: `isRAxApp` depends only on the head constant and on which constants of the
  environment are axioms (`AxSame`).
* `decS_some`: a term that the strict realizer decodes is a `primInt` or a limb spine
  (`encLit?`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.PassB.N AsmNat

namespace Middle.LBoxNat

open Middle (BodiesClosed mkApps_snoc')

variable {R : LcnfProof.Sim.Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## Closedness -/

/-- The realizer's results are closed. -/
def RClosed (R : LcnfProof.Sim.Realizer) : Prop :=
  ∀ c ar g ws r, R c = some (ar, g) → g ws = some r → closedn 0 r = true

theorem boolT_closed (b : Bool) (k : Nat) : closedn k (boolT b) = true := by
  simp [boolT, closedn, closednL]

theorem decT_closed (b : Bool) (k : Nat) : closedn k (decT b) = true := by
  simp [decT, mkApps, closedn, closednL, boolT_closed]

theorem natRes_closed (r : NatRes) (k : Nat) : closedn k r.toLB = true := by
  cases r with
  | nat n => exact enc_closed n k
  | bool b => exact boolT_closed b k
  | dec b => exact decT_closed b k

/-- `RNatS`'s results are `NatRes.toLB` of a result. -/
theorem rNatS_res {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm} {ws : List LBTerm}
    {r : LBTerm} (hc : RNatS c = some (ar, g)) (hg : g ws = some r) :
    ∃ (op : NatOp) (xs : List Nat), ws.mapM decS = some xs ∧ r = (op.f xs).toLB := by
  unfold RNatS at hc
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
  obtain ⟨op, -, -, rfl⟩ := hc
  unfold gS at hg
  split at hg
  · simp only [Option.map_eq_some_iff] at hg
    obtain ⟨xs, hxs, rfl⟩ := hg
    exact ⟨op, xs, hxs, rfl⟩
  · cases hg

theorem rNatS_closed : RClosed RNatS := by
  intro c ar g ws r hc hg
  obtain ⟨op, xs, -, rfl⟩ := rNatS_res hc hg
  exact natRes_closed _ 0

theorem closedn_mkApps_const {k : Nat} {c : Kername} {vs : List LBTerm}
    (h : ∀ v ∈ vs, closedn k v = true) : closedn k (mkApps (.const c) vs) = true := by
  induction vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih =>
    rw [mkApps_snoc']
    simp only [closedn, Bool.and_eq_true]
    exact ⟨ih fun v hv => h v (List.mem_append_left _ hv), h a (by simp)⟩

theorem closedn_mkApps_args {k : Nat} {f : LBTerm} {vs : List LBTerm}
    (h : closedn k (mkApps f vs) = true) : ∀ v ∈ vs, closedn k v = true := by
  induction vs using List.reverseRecOn with
  | nil => intro v hv; cases hv
  | append_singleton init a ih =>
    rw [mkApps_snoc'] at h
    simp only [closedn, Bool.and_eq_true] at h
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ih h.1 v hv
    · simp only [List.mem_singleton] at hv; subst hv; exact h.2

/-- **The value of a closed term is closed**, for `LBEvalS R` with closed realizer results and
closed bodies in the environment. -/
theorem evalS_closed (hcl : BodiesClosed lenv) (hR : RClosed R) {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true → closedn 0 v = true := by
  induction h with
  | box => intro _; rfl
  | beta _ _ _ _ ih₁ ih₂ ih₃ =>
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
  | delta h₁ h₂ _ ih => intro _; exact ih (hcl _ _ _ h₁ h₂)
  | proj _ _ _ _ h₅ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn] at hc
    exact ih₂ ((cl_mkApps.mp (ih₁ hc)).2 _ (List.mem_of_getElem? h₅))
  | projProp => intro _; rfl
  | construct _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | appCong _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | prim => intro h; exact h
  | atom => intro h; exact h
  | axConst => intro h; exact h
  | axPartial _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have h1 := closedn_mkApps_args (ih₁ hc.1)
    have h2 := ih₂ hc.2
    apply closedn_mkApps_const
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h1 v hv
    · simp only [List.mem_singleton] at hv; subst hv; exact h2
  | axFull _ _ hc' _ _ hg _ _ => intro _; exact hR _ _ _ _ _ hc' hg

/-! ## Constructor spines -/

theorem mkApps_ctor_ne_constApps {i : InductiveId} {c : Nat} {k : Kername} {xs ys : List LBTerm} :
    mkApps (.construct i c []) xs ≠ mkApps (.const k) ys := by
  intro e
  have := congrArg EraseProof.headOf e
  simp [headOf_mkApps, EraseProof.headOf] at this

/-- A constructor spine evaluates, when it evaluates, to a constructor spine of the same length. -/
theorem evalS_ctor_spine {i : InductiveId} {c : Nat} (xs : List LBTerm) :
    ∀ (v : LBTerm), LBEvalS R defaultFlags lenv (mkApps (.construct i c []) xs) v →
      ∃ ys, v = mkApps (.construct i c []) ys ∧ ys.length = xs.length := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro v h
    cases h with
    | atom => exact ⟨[], rfl, rfl⟩
  | append_singleton init x ih =>
    intro v h
    rw [mkApps_snoc'] at h
    cases h with
    | box h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | beta h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix _ h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fixValue _ h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix' _ h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | construct _ _ h₃ =>
      obtain ⟨ys, e, hl⟩ := ih _ h₃
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      refine ⟨_ ++ [_], by rw [mkApps_snoc'], by simp [hl]⟩
    | appCong h₁ h₂ =>
      obtain ⟨ys, rfl, -⟩ := ih _ h₁
      simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at h₂
    | atom ha => simp [lbAtom] at ha
    | axPartial h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      exact absurd e.symm mkApps_ctor_ne_constApps
    | axFull h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      exact absurd e.symm mkApps_ctor_ne_constApps

theorem ctorSpine_evalS_head {i : InductiveId} {c : Nat} {xs : List LBTerm} {v : LBTerm}
    (h : LBEvalS R defaultFlags lenv (mkApps (.construct i c []) xs) v) :
    ∃ ys, v = mkApps (.construct i c []) ys ∧ ys.length = xs.length :=
  evalS_ctor_spine xs _ h

/-! ## Realised-axiom heads -/

/-- A name is an axiom of `lenv'` exactly when it is an axiom of `lenv`. A name declared only in
`lenv'` is a constant with a body or not a constant. -/
def AxSame (lenv lenv' : GlobalDeclarations) : Prop :=
  ∀ c, (lookupConst lenv' c).any (·.cst_body.isNone) = (lookupConst lenv c).any (·.cst_body.isNone)

theorem isRAxApp_eq_false {L : GlobalDeclarations} {t : LBTerm}
    (h : ∀ c, EraseProof.headOf t ≠ .const c) : isRAxApp R L t = false := by
  unfold isRAxApp
  split
  · rename_i c hc; exact absurd hc (h c)
  · rfl

theorem any_isNone_congr {o o' : Option ConstantBody}
    (h : o'.map (·.cst_body.isNone) = o.map (·.cst_body.isNone)) :
    o'.any (fun d => d.cst_body.isNone) = o.any (fun d => d.cst_body.isNone) := by
  cases o <;> cases o' <;> simp_all

/-- `isRAxApp` depends on the head constant and on which constants are axioms. -/
theorem isRAxApp_congr {t t' : LBTerm} (hA : AxSame lenv lenv')
    (hh : ∀ c, EraseProof.headOf t' = .const c ↔ EraseProof.headOf t = .const c) :
    isRAxApp R lenv' t' = isRAxApp R lenv t := by
  by_cases hc : ∃ c, EraseProof.headOf t = .const c
  · obtain ⟨c, e⟩ := hc
    have e' := (hh c).mpr e
    unfold isRAxApp
    rw [e, e']
    simp only
    rw [hA c]
  · have h1 : ∀ c, EraseProof.headOf t ≠ .const c := fun c e => hc ⟨c, e⟩
    rw [isRAxApp_eq_false h1, isRAxApp_eq_false fun c e => h1 c ((hh c).mp e)]

/-! ## Decoded values -/

theorem decS_some {t : LBTerm} {x : Nat} (h : decS t = some x) :
    (∃ b, t = .prim ⟨.primInt, b⟩) ∨ (∃ na b, t = .lambda na b ∧ encLit? (.lambda na b) = some x) := by
  cases t with
  | prim p =>
    obtain ⟨tg, b⟩ := p
    cases tg
    exact .inl ⟨b, rfl⟩
  | lambda na b => exact .inr ⟨na, b, rfl, h⟩
  | _ => simp [decS] at h

theorem encLit_some {na : BinderName} {b : LBTerm} {x : Nat}
    (h : encLit? (.lambda na b) = some x) : ∃ ds, spine b = some ds := by
  cases na with
  | anon => simp [encLit?] at h
  | named s =>
    simp only [encLit?] at h
    split at h
    · split at h
      · rename_i d ds hs; exact ⟨_, hs⟩
      · cases h
    · cases h

/-- `encLit?` of a λ is determined by its binder and its spine. -/
theorem encLit_of_spine {na : BinderName} {b b' : LBTerm} (h : spine b' = spine b) :
    encLit? (.lambda na b') = encLit? (.lambda na b) := by
  cases na with
  | anon => rfl
  | named s => simp only [encLit?, h]

end Middle.LBoxNat
