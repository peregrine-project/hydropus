import Middle.LBoxNat.Realizer
import Middle.Peregrine.PEval

/-!
# Helpers of the `PSS` simulation over the strict binary semantics

The lemmas that the simulation `ps_evalR` (`PSEvalS.lean`) uses, for `LBEvalS R` with a
well-formed realizer `R` (`RealizerWF`):

* `PEnvR R` (`PEnvS` for `RNatS`): related bodies, the same inductives, the same axioms;
* `RGood R L` (`RGoodS L` for `RNatS`): the results of the realised axioms of `L` evaluate to
  themselves (needed by the rule `cseArg`, whose target evaluates the shared value again);
  `evalS_idem`;
* `SpineFixed`: a value and every prefix of its application spine are fixed (`evalS_spineFixed`;
  this is what the inversions through `cseVal` need, in place of `LBEval.idem`);
* `ncsS L`: a spine whose head is neither a `let`, a `case`, nor a constant with a body in `L`;
  strict values have it (`evalS_ncsS`), the targets of `lift` and `deargC` do not;
* constructor trees, applied lets and cases, constants with a λ body.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS)
open AsmNat (isRAxApp isRAxApp_mkApps mkApps_const_inj)

namespace Middle.LBoxNat

open Middle (HSame HSame.refl BodiesClosed mkApps_snoc' mkApps_fix_ne_lambda mkApps_ctor_ne_lambda
  headOf_eq_lambda csubstB_get)
open Middle.PG (CT idBody IdBrs pushB CT.closedn CT.mkApps_head CT.headOf csubst_app_lift substl_app
  pushB_get iotaRed_push appLet_closed appCase_closed)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## The target environment -/

/-- Related constant bodies, the same inductives, the same axioms. -/
structure PEnvR (R : Realizer) (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ PSS R lenv lenv' b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : AxSame lenv lenv'

/-- `PEnvR` for `RNatS`. -/
abbrev PEnvS (lenv lenv' : GlobalDeclarations) : Prop := PEnvR RNatS lenv lenv'

theorem PEnvR.ctor (hE : PEnvR R lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem PEnvR.ctorIsPropParsDecl (hE : PEnvR R lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem PEnvR.indIsPropAndPars (hE : PEnvR R lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

theorem PEnvR.lbAtom (hE : PEnvR R lenv lenv') (fl : WcbvFlags) (t : LBTerm) :
    EraseProof.lbAtom fl lenv' t = EraseProof.lbAtom fl lenv t := by
  cases t <;> simp only [EraseProof.lbAtom]
  rename_i ind c args
  cases args <;> simp only [hE.ctor]

/-! ## Results that evaluate to themselves -/

/-- `RGood` for `RNatS`: the results of the realised axioms of `L` evaluate to themselves in `L`. -/
abbrev RGoodS (L : GlobalDeclarations) : Prop := RGood RNatS L

/-- **A strict value evaluates to itself** (`LBEvalD.idem` for `LBEvalS R`). -/
theorem evalS_idem {L : GlobalDeclarations} (hR : RGood R L) {s t : LBTerm}
    (h : LBEvalS R defaultFlags L s t) : LBEvalS R defaultFlags L t t := by
  induction h with
  | box => exact .atom rfl
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue h₁ _ _ h₄ h₅ ihf iha => exact .fixValue h₁ ihf iha h₄ h₅
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => exact .atom rfl
  | construct h₁ h₂ _ h₄ _ ihf iha => exact .construct h₁ h₂ ihf h₄ iha
  | appCong _ h₂ _ ihf iha => exact .appCong ihf h₂ iha
  | prim => exact .prim
  | atom ha => exact .atom ha
  | axConst a b c => exact .axConst a b c
  | axPartial _ hl hR' hlt _ ihf iha =>
    have h := LBEvalS.axPartial ihf hl hR' hlt iha
    rw [mkApps_snoc'] at h ⊢
    exact h
  | axFull _ hl hR' _ _ hg _ _ => exact hR _ _ _ _ _ hl hR' hg

/-! ## Spines of fixed prefixes -/

/-- A term and every prefix of its application spine are fixed. -/
def SpineFixed (R : Realizer) (L : GlobalDeclarations) : LBTerm → Prop
  | .app f a => FixedS R L (.app f a) ∧ SpineFixed R L f
  | t => FixedS R L t

theorem SpineFixed.fixed {L : GlobalDeclarations} {t : LBTerm} (h : SpineFixed R L t) :
    FixedS R L t := by
  cases t <;> first | exact h | exact h.1

theorem spineFixed_of_not_app {L : GlobalDeclarations} {t : LBTerm} (h : ∀ f a, t ≠ .app f a)
    (hf : FixedS R L t) : SpineFixed R L t := by
  cases t with
  | app f a => exact absurd rfl (h f a)
  | _ => exact hf

theorem spineFixed_ctorSpine {L : GlobalDeclarations} {i : InductiveId} {c : Nat} :
    ∀ (xs : List LBTerm), (∀ x ∈ xs, FixedS R L x) →
      SpineFixed R L (mkApps (.construct i c []) xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _; exact fixedS_ctorSpine (i := i) (c := c) [] (by simp)
  | append_singleton init x ih =>
    intro hx
    have h1 := fixedS_ctorSpine (i := i) (c := c) (init ++ [x]) hx
    rw [mkApps_snoc'] at h1 ⊢
    exact ⟨h1, ih fun y hy => hx y (List.mem_append_left _ hy)⟩

/-- A realised value has fixed spine prefixes. -/
theorem RVal.spineFixed {I : InductiveId → Bool} {L : GlobalDeclarations} {t : LBTerm}
    (h : RVal I t) : SpineFixed R L t := by
  cases h with
  | prim p => exact fixedS_prim p
  | enc n =>
    simp only [AsmNat.enc]
    split
    · exact fixedS_prim _
    · exact fixedS_lambda _ _
  | box => exact fixedS_box
  | ctor _ hx => exact spineFixed_ctorSpine _ fun x h => (hx x h).fixed

/-- **A strict value has fixed spine prefixes.** -/
theorem evalS_spineFixed [RealizerWF R] {L : GlobalDeclarations} {s v : LBTerm}
    (h : LBEvalS R defaultFlags L s v) : SpineFixed R L v := by
  have hfx := evalS_fixed RealizerWF.fixed h
  induction h with
  | box => exact hfx
  | beta _ _ _ _ _ _ ih => exact ih hfx
  | zeta _ _ _ ih => exact ih hfx
  | iota _ _ _ _ _ _ _ _ ih => exact ih hfx
  | iotaSing _ _ _ _ _ _ ih => exact ih hfx
  | fix _ _ _ _ _ _ _ ih => exact ih hfx
  | fixValue _ h₂ _ _ _ ihf _ => exact ⟨hfx, ihf (evalS_fixed RealizerWF.fixed h₂)⟩
  | fix' _ _ _ _ _ _ _ ih => exact ih hfx
  | delta _ _ _ ih => exact ih hfx
  | proj _ _ _ _ _ _ _ ih => exact ih hfx
  | projProp => exact hfx
  | construct _ _ h₃ _ _ ihf _ => exact ⟨hfx, ihf (evalS_fixed RealizerWF.fixed h₃)⟩
  | appCong h₁ _ _ ihf _ => exact ⟨hfx, ihf (evalS_fixed RealizerWF.fixed h₁)⟩
  | prim => exact hfx
  | atom ha => exact spineFixed_of_not_app (fun f a e => by subst e; simp [lbAtom] at ha) hfx
  | axConst => exact hfx
  | axPartial h₁ _ _ _ _ ihf _ =>
    have := hfx
    rw [mkApps_snoc'] at this ⊢
    exact ⟨this, ihf (evalS_fixed RealizerWF.fixed h₁)⟩
  | axFull _ _ h₃ _ _ h₆ _ _ => exact (RealizerWF.res h₃ h₆).spineFixed

/-! ## Spines without `let`, `case` or a constant with a body -/

/-- The head of the spine is neither a `let`, a `case`, nor a constant with a body in `L`. -/
def ncsS (L : GlobalDeclarations) : LBTerm → Bool
  | .const c => (lookupConst L c).any (·.cst_body.isNone)
  | .letIn .. | .case .. => false
  | .app f _ => ncsS L f
  | _ => true

theorem ncsS_mkApps {L : GlobalDeclarations} : ∀ (h : LBTerm) (as : List LBTerm),
    ncsS L (mkApps h as) = ncsS L h
  | _, [] => rfl
  | h, a :: as => by rw [mkApps, ncsS_mkApps]; rfl

theorem ncsS_const_body {L : GlobalDeclarations} {k : Kername} {cb : ConstantBody} {b : LBTerm}
    (hl : lookupConst L k = some cb) (hb : cb.cst_body = some b) : ncsS L (.const k) = false := by
  simp [ncsS, hl, hb]

/-- A realised value is a spine without `let`, `case` or a constant with a body. -/
theorem RVal.ncsS {I : InductiveId → Bool} {L : GlobalDeclarations} {t : LBTerm} (h : RVal I t) :
    ncsS L t = true := by
  cases h with
  | prim p => rfl
  | enc n => simp only [AsmNat.enc]; split <;> rfl
  | box => rfl
  | ctor _ _ => rw [ncsS_mkApps]; rfl

/-- An evaluation result is a spine without `let`, `case` or a constant with a body. -/
theorem evalS_ncsS [RealizerWF R] {L : GlobalDeclarations} {s v : LBTerm} (h : LBEvalS R defaultFlags L s v) :
    ncsS L v = true := by
  induction h with
  | box => rfl
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => simp only [ncsS, ncsS_mkApps]
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => rfl
  | construct => simp only [ncsS, ncsS_mkApps]
  | appCong _ _ _ ih _ => exact ih
  | prim => rfl
  | atom ha =>
    rename_i t
    cases t <;> first | rfl | simp [lbAtom] at ha
  | axConst h₁ => simp [ncsS, h₁]
  | axPartial _ h₂ => simp [ncsS_mkApps, ncsS, h₂]
  | axFull _ _ h₃ _ _ h₆ _ _ => exact (RealizerWF.res h₃ h₆).ncsS

/-! ## Spines whose arguments are spines without `let`, `case` or a constant with a body -/

/-- `ncsS` of the term and, for an application, of the function and the argument. -/
def NcsDeep (L : GlobalDeclarations) : LBTerm → Prop
  | .app f a => ncsS L (.app f a) = true ∧ NcsDeep L f ∧ NcsDeep L a
  | t => ncsS L t = true

theorem NcsDeep.ncsS {L : GlobalDeclarations} {t : LBTerm} (h : NcsDeep L t) : ncsS L t = true := by
  cases t <;> first | exact h | exact h.1

theorem NcsDeep.mkApps_args {L : GlobalDeclarations} {h : LBTerm} :
    ∀ {as : List LBTerm}, NcsDeep L (mkApps h as) → ∀ a ∈ as, NcsDeep L a := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro _ a ha; cases ha
  | append_singleton init x ih =>
    intro hd a ha
    rw [mkApps_snoc'] at hd
    rcases List.mem_append.mp ha with ha | ha
    · exact ih hd.2.1 a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact hd.2.2

theorem ncsDeep_ctorSpine {L : GlobalDeclarations} {i : InductiveId} {c : Nat} :
    ∀ (xs : List LBTerm), (∀ x ∈ xs, NcsDeep L x) → NcsDeep L (mkApps (.construct i c []) xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton init x ih =>
    intro hx
    rw [mkApps_snoc']
    refine ⟨?_, ih fun y hy => hx y (List.mem_append_left _ hy), hx x (by simp)⟩
    show ncsS L (mkApps (.construct i c []) init) = true
    rw [ncsS_mkApps]; rfl

/-- A realised value satisfies `NcsDeep`. -/
theorem RVal.ncsDeep {I : InductiveId → Bool} {L : GlobalDeclarations} {t : LBTerm} (h : RVal I t) :
    NcsDeep L t := by
  induction h with
  | prim p => rfl
  | enc n => simp only [AsmNat.enc]; split <;> rfl
  | box => rfl
  | ctor _ _ ih => exact ncsDeep_ctorSpine _ ih

/-- **A strict value satisfies `NcsDeep`.** -/
theorem evalS_ncsDeep [RealizerWF R] {L : GlobalDeclarations} {s v : LBTerm}
    (h : LBEvalS R defaultFlags L s v) : NcsDeep L v := by
  induction h with
  | box => rfl
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue _ _ _ _ _ ihf iha => exact ⟨by simp only [ncsS, ncsS_mkApps], ihf, iha⟩
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => rfl
  | construct _ _ _ _ _ ihf iha => exact ⟨by simp only [ncsS, ncsS_mkApps], ihf, iha⟩
  | appCong _ _ _ ihf iha => exact ⟨ihf.ncsS, ihf, iha⟩
  | prim => rfl
  | atom ha =>
    rename_i t
    cases t <;> first | rfl | simp [lbAtom] at ha
  | axConst h₁ => simp [NcsDeep, ncsS, h₁]
  | axPartial h₁ h₂ _ _ _ ihf iha =>
    rw [mkApps_snoc']
    exact ⟨by simp [ncsS_mkApps, ncsS, h₂], ihf, iha⟩
  | axFull _ _ h₃ _ _ h₆ _ _ => exact (RealizerWF.res h₃ h₆).ncsDeep

/-! ## Arguments are fixed -/

theorem RArg.fixed {I : InductiveId → Bool} {L : GlobalDeclarations} {t : LBTerm} (h : RArg I t) :
    FixedS R L t := by
  induction h with
  | dec hx =>
    rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, -⟩
    · exact fixedS_prim _
    · exact fixedS_lambda _ _
  | box => exact fixedS_box
  | prim p => exact fixedS_prim p
  | @ctor i c xs _ _ ih => exact fixedS_ctorSpine xs fun x h => ih x h

theorem RArg.spineFixed {I : InductiveId → Bool} {L : GlobalDeclarations} {t : LBTerm}
    (h : RArg I t) : SpineFixed R L t := by
  cases h with
  | dec hx =>
    rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, -⟩
    · exact fixedS_prim _
    · exact fixedS_lambda _ _
  | box => exact fixedS_box
  | prim p => exact fixedS_prim p
  | ctor _ hx => exact spineFixed_ctorSpine _ fun x h => (hx x h).fixed

/-! ## Constructor trees -/

/-- **A constructor tree evaluates to itself**, and does so in an environment with the same
constructors. -/
theorem ct_evalS (hE : PEnvR R lenv lenv') : ∀ {t v : LBTerm}, CT t = true →
    LBEvalS R defaultFlags lenv t v → v = t ∧ LBEvalS R defaultFlags lenv' t t
  | .construct i c [], v, _, h => by
    cases h with
    | atom ha => exact ⟨rfl, .atom (by rw [hE.lbAtom]; exact ha)⟩
  | .app f a, v, hct, h => by
    simp only [CT, Bool.and_eq_true] at hct
    obtain ⟨hf, ha⟩ := hct
    cases h with
    | box h₁ _ => obtain ⟨e, -⟩ := ct_evalS hE hf h₁; subst e; simp [CT] at hf
    | beta h₁ _ _ _ => obtain ⟨e, -⟩ := ct_evalS hE hf h₁; subst e; simp [CT] at hf
    | fix _ h₁ _ _ _ =>
      obtain ⟨e, -⟩ := ct_evalS hE hf h₁; subst e
      have := CT.mkApps_head hf; simp [CT] at this
    | fixValue _ h₁ _ _ _ =>
      obtain ⟨e, -⟩ := ct_evalS hE hf h₁; subst e
      have := CT.mkApps_head hf; simp [CT] at this
    | fix' h₁ => cases h₁
    | construct h₁ h₂ h₃ h₄ h₅ =>
      obtain ⟨e₁, t₁⟩ := ct_evalS hE hf h₃
      obtain ⟨e₂, t₂⟩ := ct_evalS hE ha h₅
      subst e₂
      rw [← e₁] at t₁ ⊢
      exact ⟨rfl, .construct h₁ (by rw [hE.ctor]; exact h₂) t₁ h₄ t₂⟩
    | appCong h₁ h₂ _ =>
      obtain ⟨e, -⟩ := ct_evalS hE hf h₁; subst e
      obtain ⟨i, c, hh⟩ := CT.headOf hf
      simp [isConstructApp, hh] at h₂
    | atom ha => simp [lbAtom] at ha
    | axPartial h₁ =>
      obtain ⟨e, -⟩ := ct_evalS hE hf h₁; subst e
      have := CT.mkApps_head hf; simp [CT] at this
    | axFull h₁ =>
      obtain ⟨e, -⟩ := ct_evalS hE hf h₁; subst e
      have := CT.mkApps_head hf; simp [CT] at this
  | .construct _ _ (_ :: _), _, h, _ | .box, _, h, _ | .bvar _, _, h, _ | .fvar _, _, h, _
  | .lambda .., _, h, _ | .letIn .., _, h, _ | .const _, _, h, _ | .case .., _, h, _
  | .proj .., _, h, _ | .fix .., _, h, _ | .prim _, _, h, _ => by simp [CT] at h

theorem ct_noLimbs : ∀ {t : LBTerm}, CT t = true → noLimbs t = true
  | .construct _ _ [], _ => rfl
  | .app f a, h => by
    simp only [CT, Bool.and_eq_true] at h
    simp [noLimbs, ct_noLimbs h.1, ct_noLimbs h.2]
  | .construct _ _ (_ :: _), h | .box, h | .bvar _, h | .fvar _, h | .lambda .., h | .letIn .., h
  | .const _, h | .case .., h | .proj .., h | .fix .., h | .prim _, h => by simp [CT] at h

/-- The case of the rule `lift` in the simulation. -/
theorem lift_caseS (hE : PEnvR R lenv lenv') {f a v : LBTerm} {k : Kername} {cb : ConstantBody}
    (hct : CT (.app f a) = true) (hl : lookupConst lenv' k = some cb)
    (hb : cb.cst_body = some (.app f a)) (h : LBEvalS R defaultFlags lenv (.app f a) v) :
    ∃ v', LBEvalS R defaultFlags lenv' (.const k) v' ∧ PSS R lenv lenv' v v' ∧
      HSameS R lenv lenv' v v' := by
  obtain ⟨rfl, h'⟩ := ct_evalS hE hct h
  exact ⟨_, .delta hl hb h', PSS.refl _ (ct_noLimbs hct), HSameS.refl hE.ax _⟩

/-! ## Applied lets -/

/-- **An applied `let` evaluates as the `let` of the application.** -/
theorem app_let_evalS {L : GlobalDeclarations} {na : BinderName} {b f a r : LBTerm}
    (h : LBEvalS R defaultFlags L (.app (.letIn na b f) a) r) :
    LBEvalS R defaultFlags L (.letIn na b (.app f (lbLift 1 0 a))) r := by
  cases h with
  | box h₁ h₂ =>
    cases h₁ with
    | zeta hb hf => exact .zeta hb (by rw [csubst_app_lift]; exact .box hf h₂)
  | beta h₁ hn h₂ h₃ =>
    cases h₁ with
    | zeta hb hf => exact .zeta hb (by rw [csubst_app_lift]; exact .beta hf hn h₂ h₃)
  | fix g h₁ h₂ h₃ h₄ =>
    generalize e : mkApps _ _ = V at h₁
    cases h₁ with
    | zeta hb hf => subst e; exact .zeta hb (by rw [csubst_app_lift]; exact .fix g hf h₂ h₃ h₄)
    | atom ha => simp [lbAtom] at ha
  | fixValue g h₁ h₂ h₃ h₄ =>
    generalize e : mkApps _ _ = V at h₁
    cases h₁ with
    | zeta hb hf =>
      subst e; exact .zeta hb (by rw [csubst_app_lift]; exact .fixValue g hf h₂ h₃ h₄)
    | atom ha => simp [lbAtom] at ha
  | fix' g h₁ h₂ h₃ h₄ =>
    cases h₁ with
    | zeta hb hf => exact .zeta hb (by rw [csubst_app_lift]; exact .fix' g hf h₂ h₃ h₄)
  | construct g h₁ h₂ h₃ h₄ =>
    generalize e : mkApps _ _ = V at h₂
    cases h₂ with
    | zeta hb hf =>
      subst e; exact .zeta hb (by rw [csubst_app_lift]; exact .construct g h₁ hf h₃ h₄)
    | atom ha => simp [lbAtom] at ha
  | appCong h₁ h₂ h₃ =>
    cases h₁ with
    | zeta hb hf => exact .zeta hb (by rw [csubst_app_lift]; exact .appCong hf h₂ h₃)
    | atom ha => simp [lbAtom] at ha
  | atom ha => simp [lbAtom] at ha
  | axPartial h₁ h₂ h₃ h₄ h₅ =>
    generalize e : mkApps _ _ = V at h₁
    cases h₁ with
    | zeta hb hf =>
      subst e; exact .zeta hb (by rw [csubst_app_lift]; exact .axPartial hf h₂ h₃ h₄ h₅)
    | atom ha => simp [lbAtom] at ha
  | axFull h₁ h₂ h₃ h₄ h₅ h₆ =>
    generalize e : mkApps _ _ = V at h₁
    cases h₁ with
    | zeta hb hf =>
      subst e; exact .zeta hb (by rw [csubst_app_lift]; exact .axFull hf h₂ h₃ h₄ h₅ h₆)
    | atom ha => simp [lbAtom] at ha

/-! ## Applied cases -/

/-- A `case` whose value is applied, pushed into the branches. -/
theorem case_pushS {L : GlobalDeclarations} {ip : InductiveId × Nat} {d a F X : LBTerm}
    {brs : List (List BinderName × LBTerm)} (h : LBEvalS R defaultFlags L (.case ip d brs) F)
    (k : ∀ G, LBEvalS R defaultFlags L G F → LBEvalS R defaultFlags L (.app G a) X) :
    LBEvalS R defaultFlags L (.case ip d (pushB a brs)) X := by
  cases h with
  | iota h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    exact .iota h₁ h₂ h₃ (pushB_get h₄) h₅ h₆ (by rw [iotaRed_push h₆]; exact k _ h₇)
  | @iotaSing _ _ _ _ nm f _ h₁ h₂ h₃ h₄ h₅ =>
    subst h₄
    refine .iotaSing h₁ h₂ h₃ rfl ?_
    show LBEvalS R defaultFlags L (substl (List.replicate nm.length LBTerm.box)
      (.app f (lbLift nm.length 0 a))) X
    rw [substl_app]
    have hs := Middle.PG.substl_lift (List.replicate nm.length LBTerm.box) a
    rw [List.length_replicate] at hs
    rw [hs]
    exact k _ h₅
  | atom ha => simp [lbAtom] at ha

/-- **An applied `case` evaluates as the `case` with the argument pushed into its branches.** -/
theorem app_case_evalS {L : GlobalDeclarations} {ip : InductiveId × Nat}
    {d a r : LBTerm} {brs : List (List BinderName × LBTerm)}
    (h : LBEvalS R defaultFlags L (.app (.case ip d brs) a) r) :
    LBEvalS R defaultFlags L (.case ip d (pushB a brs)) r := by
  cases h with
  | box h₁ h₂ => exact case_pushS h₁ fun _ hG => .box hG h₂
  | beta h₁ hn h₂ h₃ => exact case_pushS h₁ fun _ hG => .beta hG hn h₂ h₃
  | fix g h₁ h₂ h₃ h₄ => exact case_pushS h₁ fun _ hG => .fix g hG h₂ h₃ h₄
  | fixValue g h₁ h₂ h₃ h₄ => exact case_pushS h₁ fun _ hG => .fixValue g hG h₂ h₃ h₄
  | fix' g h₁ h₂ h₃ h₄ => exact case_pushS h₁ fun _ hG => .fix' g hG h₂ h₃ h₄
  | construct g h₁ h₂ h₃ h₄ => exact case_pushS h₂ fun _ hG => .construct g h₁ hG h₃ h₄
  | appCong h₁ h₂ h₃ => exact case_pushS h₁ fun _ hG => .appCong hG h₂ h₃
  | atom ha => simp [lbAtom] at ha
  | axPartial h₁ h₂ h₃ h₄ h₅ => exact case_pushS h₁ fun _ hG => .axPartial hG h₂ h₃ h₄ h₅
  | axFull h₁ h₂ h₃ h₄ h₅ h₆ => exact case_pushS h₁ fun _ hG => .axFull hG h₂ h₃ h₄ h₅ h₆

/-! ## Constants whose body is a λ -/

theorem const_lam_evalS {L : GlobalDeclarations} {f : Kername} {cb : ConstantBody}
    {na : BinderName} {b X : LBTerm} (hl : lookupConst L f = some cb)
    (hb : cb.cst_body = some (.lambda na b)) (h : LBEvalS R defaultFlags L (.const f) X) :
    X = .lambda na b := by
  cases h with
  | delta hl₀ hb₀ hev =>
    rw [hl] at hl₀; cases hl₀
    rw [hb] at hb₀; cases hb₀
    exact fixedS_lambda na b X hev
  | atom ha => simp [lbAtom] at ha
  | axConst hl₀ =>
    rw [hl] at hl₀; cases hl₀; cases hb

end Middle.LBoxNat
