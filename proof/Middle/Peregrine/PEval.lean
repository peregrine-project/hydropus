import Middle.Peregrine.Rel
import Middle.Shrink.Eval
import LBBoundary.FoSat
import EraseProof.Test.LBEval

/-!
# Lemmas for the forward simulation of Peregrine's λ□ passes

* Constructor trees: the head of a closed constructor tree is a constructor (`CT.headOf`).
* Identity branches: substituting the fields into the branch that rebuilds its constructor gives
  the constructor application (`substl_idBody`, `iotaRed_idBody`).
* Applied lets and applied cases: an argument lifted over binders is unchanged by the
  substitution for these binders, so it can be moved under the `let` or into the branches
  (`csubst_app_lift`, `substl_app`, `iotaRed_push`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace Middle.PG

open Middle (HSame HSame.refl HSame.app HSame.mkApps_fix HSame.mkApps_ctor BodiesClosed
  eval_closed eval_lambda eval_fixT eval_boxT eval_primT eval_ctor0 mkApps_fix_ne_lambda
  mkApps_ctor_ne_lambda mkApps_snoc' headOf_eq_lambda)

/-- The target environment: every constant body of `lenv` has a related body in `lenv'`, and the
inductive declarations agree. -/
structure PEnv (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ PS lenv lenv' b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i

variable {lenv lenv' : GlobalDeclarations}

theorem PEnv.ctor (hE : PEnv lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem PEnv.ctorIsPropParsDecl (hE : PEnv lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem PEnv.indIsPropAndPars (hE : PEnv lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

theorem PEnv.lbAtom (hE : PEnv lenv lenv') (fl : WcbvFlags) (t : LBTerm) :
    EraseProof.lbAtom fl lenv' t = EraseProof.lbAtom fl lenv t := by
  cases t <;> simp only [EraseProof.lbAtom]
  rename_i ind c args
  cases args <;> simp only [hE.ctor]

/-! ## Spines without constants -/

/-- The term is neither a constant, a `let` nor a `case`, nor an application spine headed by one. -/
def ncs : LBTerm → Bool
  | .const _ | .letIn .. | .case .. => false
  | .app f _ => ncs f
  | _ => true

theorem ncs_mkApps : ∀ (h : LBTerm) (as : List LBTerm), ncs (mkApps h as) = ncs h
  | _, [] => rfl
  | h, a :: as => by rw [mkApps, ncs_mkApps]; rfl

/-- An evaluation result is not a constant spine. -/
theorem eval_ncs {fl : WcbvFlags} {s v : LBTerm} (h : LBEval fl lenv s v) : ncs v = true := by
  induction h using LBEval.ind with
  | box => rfl
  | beta _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaBlock _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => simp only [ncs, ncs_mkApps]
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projBlock _ _ _ _ _ _ _ ih => exact ih
  | projProp => rfl
  | construct => simp only [ncs, ncs_mkApps]
  | constructBlock => rfl
  | appCong _ _ _ ih _ => exact ih
  | prim => rfl
  | atom ha =>
    rename_i t
    cases t <;> first | rfl | simp [lbAtom] at ha

/-! ## Constructor trees -/

theorem CT.mkApps_head {h : LBTerm} {as : List LBTerm} (hc : CT (mkApps h as) = true) :
    CT h = true := by
  induction as generalizing h with
  | nil => exact hc
  | cons a as ih =>
    have := ih hc
    simp only [CT, Bool.and_eq_true] at this
    exact this.1

theorem CT.headOf : ∀ {t : LBTerm}, CT t = true → ∃ i c, EraseProof.headOf t = .construct i c []
  | .construct i c [], _ => ⟨i, c, rfl⟩
  | .app f _, h => by
    simp only [CT, Bool.and_eq_true] at h
    obtain ⟨i, c, e⟩ := CT.headOf h.1
    exact ⟨i, c, by simpa [EraseProof.headOf] using e⟩
  | .construct _ _ (_ :: _), h | .box, h | .bvar _, h | .fvar _, h | .lambda .., h | .letIn .., h
  | .const _, h | .case .., h | .proj .., h | .fix .., h | .prim _, h => by simp [CT] at h

/-- **A constructor tree evaluates to itself**, and does so in an environment with the same
constructors. -/
theorem ct_eval (hE : PEnv lenv lenv') : ∀ {t v : LBTerm}, CT t = true →
    LBEval defaultFlags lenv t v → v = t ∧ LBEval defaultFlags lenv' t t
  | .construct i c [], v, _, h => by
    refine ⟨eval_ctor0 h, ?_⟩
    cases h with
    | constructBlock h₁ => cases h₁
    | atom ha => exact .atom (by rw [hE.lbAtom]; exact ha)
  | .app f a, v, hct, h => by
    simp only [CT, Bool.and_eq_true] at hct
    obtain ⟨hf, ha⟩ := hct
    cases h with
    | box h₁ _ => obtain ⟨e, -⟩ := ct_eval hE hf h₁; subst e; simp [CT] at hf
    | beta h₁ _ _ => obtain ⟨e, -⟩ := ct_eval hE hf h₁; subst e; simp [CT] at hf
    | fix _ h₁ _ _ _ =>
      obtain ⟨e, -⟩ := ct_eval hE hf h₁; subst e
      have := CT.mkApps_head hf; simp [CT] at this
    | fixValue _ h₁ _ _ _ =>
      obtain ⟨e, -⟩ := ct_eval hE hf h₁; subst e
      have := CT.mkApps_head hf; simp [CT] at this
    | fix' h₁ => cases h₁
    | construct h₁ h₂ h₃ h₄ h₅ =>
      obtain ⟨e₁, t₁⟩ := ct_eval hE hf h₃
      obtain ⟨e₂, t₂⟩ := ct_eval hE ha h₅
      subst e₂
      rw [← e₁] at t₁ ⊢
      exact ⟨rfl, .construct h₁ (by rw [hE.ctor]; exact h₂) t₁ h₄ t₂⟩
    | appCong h₁ h₂ _ =>
      obtain ⟨e, -⟩ := ct_eval hE hf h₁; subst e
      obtain ⟨i, c, hh⟩ := CT.headOf hf
      simp [isConstructApp, hh] at h₂
    | atom ha => simp [lbAtom] at ha
  | .construct _ _ (_ :: _), _, h, _ | .box, _, h, _ | .bvar _, _, h, _ | .fvar _, _, h, _
  | .lambda .., _, h, _ | .letIn .., _, h, _ | .const _, _, h, _ | .case .., _, h, _
  | .proj .., _, h, _ | .fix .., _, h, _ | .prim _, _, h, _ => by simp [CT] at h

/-- The case of the rule `lift` in the simulation. -/
theorem lift_case (hE : PEnv lenv lenv') {f a v : LBTerm} {k : Kername} {cb : ConstantBody}
    (hct : CT (.app f a) = true) (hl : lookupConst lenv' k = some cb)
    (hb : cb.cst_body = some (.app f a)) (h : LBEval defaultFlags lenv (.app f a) v) :
    ∃ v', LBEval defaultFlags lenv' (.const k) v' ∧ PS lenv lenv' v v' ∧ HSame v v' := by
  obtain ⟨rfl, h'⟩ := ct_eval hE hct h
  exact ⟨_, .delta hl hb h', PS.refl _, HSame.refl _⟩

/-! ## Identity branches -/

/-- The identity branch with the last `m` fields already substituted (`suf`). -/
def idBodyX (ind : InductiveId) (c n : Nat) (suf : List LBTerm) : LBTerm :=
  mkApps (.construct ind c []) ((List.range n).reverse.map LBTerm.bvar ++ suf)

theorem csubst_mkApps (u : LBTerm) (k : Nat) : ∀ (h : LBTerm) (as : List LBTerm),
    csubst u k (mkApps h as) = mkApps (csubst u k h) (as.map (csubst u k))
  | _, [] => rfl
  | h, a :: as => by rw [mkApps, csubst_mkApps]; rfl

theorem range_succ_reverse (n : Nat) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append]; rfl

theorem csubst_idBodyX {u : LBTerm} (hu : closedn 0 u = true) (ind : InductiveId) (c n : Nat)
    {suf : List LBTerm} (hs : ∀ a ∈ suf, closedn 0 a = true) :
    csubst u 0 (idBodyX ind c (n + 1) suf) = idBodyX ind c n (u :: suf) := by
  unfold idBodyX
  rw [csubst_mkApps]
  congr 1
  rw [List.map_append, List.map_map]
  have e1 : List.map (csubst u 0 ∘ LBTerm.bvar) (List.range (n + 1)).reverse =
      (List.range n).reverse.map LBTerm.bvar ++ [u] := by
    induction n with
    | zero => simp [EraseProof.csubst]
    | succ n ih =>
      rw [range_succ_reverse, List.map_cons, ih, range_succ_reverse, List.map_cons]
      simp [EraseProof.csubst]
  have e2 : suf.map (csubst u 0) = suf := by
    conv => rhs; rw [← List.map_id suf]
    exact List.map_congr_left fun a ha => csubst_closedn u a 0 0 (hs a ha) (Nat.le_refl _)
  rw [e1, e2, List.append_assoc]; rfl

/-- Substituting the fields into the identity branch rebuilds the constructor application. -/
theorem substl_idBody (ind : InductiveId) (c : Nat) : ∀ (args : List LBTerm) (suf : List LBTerm),
    (∀ a ∈ args, closedn 0 a = true) → (∀ a ∈ suf, closedn 0 a = true) →
    substl args.reverse (idBodyX ind c args.length suf) =
      mkApps (.construct ind c []) (args ++ suf) := by
  intro args
  induction args using List.reverseRecOn with
  | nil => intro suf _ _; simp [substl, idBodyX]
  | append_singleton init x ih =>
    intro suf ha hs
    have hx : closedn 0 x = true := ha x (by simp)
    rw [List.reverse_append, List.length_append, List.length_singleton]
    show substl init.reverse (csubst x 0 (idBodyX ind c (init.length + 1) suf)) = _
    have hs' : ∀ a ∈ x :: suf, closedn 0 a = true := by
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact hs a h
    rw [csubst_idBodyX hx _ _ _ hs, ih (x :: suf) (fun a h => ha a (by simp [h])) hs']
    simp

theorem iotaRed_idBody {ind : InductiveId} {c : Nat} {args : List LBTerm}
    {br : List BinderName × LBTerm} (hb : br.2 = idBody ind c br.1.length)
    (hl : args.length = br.1.length) (ha : ∀ a ∈ args, closedn 0 a = true) :
    iotaRed 0 args br = mkApps (.construct ind c []) args := by
  simp only [iotaRed, List.drop_zero, hb, ← hl]
  have := substl_idBody ind c args [] ha (by simp)
  simpa [idBodyX, idBody] using this

/-! ## Inversions of `PS` -/

/-- The source of an application spine of the target, as a value: its head evaluates to itself. -/
theorem eval_app_head {fl : WcbvFlags} {L : GlobalDeclarations} {s V : LBTerm}
    (h : LBEval fl L s V) : ∀ {f a : LBTerm}, V = .app f a → LBEval fl L f f := by
  induction h using LBEval.ind with
  | box => intro f a e; cases e
  | beta _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaBlock _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue _ h₂ => intro f a e; cases e; exact LBEval.idem h₂
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projBlock _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro f a e; cases e
  | construct _ _ h₃ => intro f a e; cases e; exact LBEval.idem h₃
  | constructBlock => intro f a e; cases e
  | appCong h₁ => intro f a e; cases e; exact LBEval.idem h₁
  | prim => intro f a e; cases e
  | atom ha =>
    intro f a e; subst e; simp [lbAtom] at ha

theorem ps_box_inv' : ∀ {t x : LBTerm}, PS lenv lenv' t x → t = .box → x = .box
  | _, _, .box, _ => rfl
  | _, _, .cseVal _ _ hv hp _ _, e => ps_box_inv' hp (by subst e; exact eval_boxT hv)
  | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e | _, _, .letIn _ _, e
  | _, _, .app _ _, e | _, _, .const _, e | _, _, .construct _, e | _, _, .case _ _, e
  | _, _, .proj _, e | _, _, .fix _, e | _, _, .prim _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e => by cases e

theorem ps_box_inv {x : LBTerm} (h : PS lenv lenv' .box x) : x = .box := ps_box_inv' h rfl

theorem ps_prim_inv' {p : PrimVal} : ∀ {t x : LBTerm}, PS lenv lenv' t x → t = .prim p →
    x = .prim p
  | _, _, .prim _, e => e
  | _, _, .cseVal _ _ hv hp _ _, e => ps_prim_inv' hp (by subst e; exact eval_primT hv)
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e
  | _, _, .letIn _ _, e | _, _, .app _ _, e | _, _, .const _, e | _, _, .construct _, e
  | _, _, .case _ _, e | _, _, .proj _, e | _, _, .fix _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e => by cases e

theorem ps_prim_inv {p : PrimVal} {x : LBTerm} (h : PS lenv lenv' (.prim p) x) : x = .prim p :=
  ps_prim_inv' h rfl

theorem ps_fix_inv' {ds : List (@FixDef LBTerm)} {i : Nat} : ∀ {t x : LBTerm},
    PS lenv lenv' t x → t = .fix ds i → ∃ ds', x = .fix ds' i ∧ PSD lenv lenv' ds ds'
  | _, _, .fix hd, e => by cases e; exact ⟨_, rfl, hd⟩
  | _, _, .cseVal _ _ hv hp _ _, e => ps_fix_inv' hp (by subst e; exact eval_fixT hv)
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e
  | _, _, .letIn _ _, e | _, _, .app _ _, e | _, _, .const _, e | _, _, .construct _, e
  | _, _, .case _ _, e | _, _, .proj _, e | _, _, .prim _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e => by cases e

theorem ps_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : PS lenv lenv' (.fix ds i) x) : ∃ ds', x = .fix ds' i ∧ PSD lenv lenv' ds ds' :=
  ps_fix_inv' h rfl

theorem ps_ctor0_inv' {ind : InductiveId} {c : Nat} : ∀ {t x : LBTerm}, PS lenv lenv' t x →
    t = .construct ind c [] → x = .construct ind c []
  | _, _, .construct hl, e => by cases e; cases hl; rfl
  | _, _, .cseVal _ _ hv hp _ _, e => ps_ctor0_inv' hp (by subst e; exact eval_ctor0 hv)
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e
  | _, _, .letIn _ _, e | _, _, .app _ _, e | _, _, .const _, e | _, _, .case _ _, e
  | _, _, .proj _, e | _, _, .fix _, e | _, _, .prim _, e | _, _, .lift .., e
  | _, _, .caseId .., e | _, _, .appLet .., e | _, _, .deargC .., e | _, _, .caseFun .., e
  | _, _, .lamCase .., e | _, _, .appCase .., e | _, _, .cseArg .., e => by cases e

theorem ps_ctor0_inv {ind : InductiveId} {c : Nat} {x : LBTerm}
    (h : PS lenv lenv' (.construct ind c []) x) : x = .construct ind c [] := ps_ctor0_inv' h rfl

/-- Inversion on a nonempty spine whose source is an evaluation result and whose target is not
a constant spine. -/
theorem ps_spine_inv {h : LBTerm} : ∀ {T x : LBTerm}, PS lenv lenv' T x →
    ∀ (init : List LBTerm) (a : LBTerm), T = .app (mkApps h init) a → ncs x = true →
      (∃ s, LBEval defaultFlags lenv s T) →
      ∃ h' as', x = mkApps h' as' ∧ PS lenv lenv' h h' ∧ PSL lenv lenv' (init ++ [a]) as'
  | _, _, .app (f := f) (f' := f') (a := a₀) (a' := a₀') hf ha, init, a, e, hn, hv => by
    injection e with e1 e2
    rcases List.eq_nil_or_concat init with rfl | ⟨init', b, rfl⟩
    · subst e2
      simp only [mkApps] at e1
      subst e1
      exact ⟨_, [_], rfl, hf, .cons ha .nil⟩
    · obtain ⟨s, hs⟩ := hv
      obtain ⟨h', as', e3, hh, hl⟩ := ps_spine_inv hf init' b
        (by rw [e1, List.concat_eq_append, mkApps_snoc'])
        (by simpa [ncs] using hn) ⟨_, eval_app_head hs rfl⟩
      subst e2
      refine ⟨h', as' ++ [a₀'], by rw [e3, mkApps_snoc'], hh, ?_⟩
      rw [List.concat_eq_append]
      exact hl.append (.cons ha .nil)
  | _, _, .lift .., _, _, _, hn, _ => by simp [ncs] at hn
  | _, _, .appLet .., _, _, _, hn, _ => by simp [ncs] at hn
  | _, _, .deargC .., _, _, _, hn, _ => by simp [ncs] at hn
  | _, _, .appCase .., _, _, _, hn, _ => by simp [ncs] at hn
  | _, _, .cseArg .., _, _, _, hn, _ => by simp [ncs] at hn
  | _, _, .cseVal _ _ hv' hp _ _, init, a, e, hn, hv =>
    ps_spine_inv hp init a
      (by obtain ⟨s₀, hs⟩ := hv; exact (EraseProof.Test.LBEval.deterministic hv' (LBEval.idem hs)).trans e)
      hn ⟨_, hv'⟩
  | _, _, .box, _, _, e, _, _ | _, _, .bvar _, _, _, e, _, _ | _, _, .fvar _, _, _, e, _, _ | _, _, .lambda _, _, _, e, _, _
  | _, _, .letIn _ _, _, _, e, _, _ | _, _, .const _, _, _, e, _, _ | _, _, .construct _, _, _, e, _, _ | _, _, .case _ _, _, _, e, _, _
  | _, _, .proj _, _, _, e, _, _ | _, _, .fix _, _, _, e, _, _ | _, _, .prim _, _, _, e, _, _ | _, _, .caseId .., _, _, e, _, _
  | _, _, .caseFun .., _, _, e, _, _ | _, _, .lamCase .., _, _, e, _, _ => by cases e

/-- Inversion on a spine whose source is an evaluation result and whose target is not a constant
spine. -/
theorem ps_mkApps_inv {h : LBTerm} (as : List LBTerm) {x : LBTerm} (hn : ncs x = true)
    (hv : ∃ s, LBEval defaultFlags lenv s (mkApps h as)) (hx : PS lenv lenv' (mkApps h as) x) :
    ∃ h' as', x = mkApps h' as' ∧ PS lenv lenv' h h' ∧ PSL lenv lenv' as as' := by
  rcases List.eq_nil_or_concat as with rfl | ⟨init, a, rfl⟩
  · exact ⟨x, [], rfl, hx, .nil⟩
  · rw [List.concat_eq_append] at hx hv ⊢
    rw [mkApps_snoc'] at hx hv
    exact ps_spine_inv hx init a rfl hn hv

theorem ps_fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (hn : ncs x = true) (hv : ∃ s, LBEval defaultFlags lenv s (mkApps (.fix mfix idx) as))
    (h : PS lenv lenv' (mkApps (.fix mfix idx) as) x) :
    ∃ mfix' as', x = mkApps (.fix mfix' idx) as' ∧ PSD lenv lenv' mfix mfix' ∧
      PSL lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ps_mkApps_inv as hn hv h
  obtain ⟨ds', rfl, hd⟩ := ps_fix_inv hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem ps_ctorApps_inv {ind : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (hn : ncs x = true) (hv : ∃ s, LBEval defaultFlags lenv s (mkApps (.construct ind c []) as))
    (h : PS lenv lenv' (mkApps (.construct ind c []) as) x) :
    ∃ as', x = mkApps (.construct ind c []) as' ∧ PSL lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ps_mkApps_inv as hn hv h
  rw [ps_ctor0_inv hh]
  exact ⟨as', rfl, hs⟩

/-! ## Fixpoint unfolding -/

theorem psL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : PSD lenv lenv' mfix mfix') :
    ∀ l : List Nat, PSL lenv lenv' (l.map fun i => LBTerm.fix mfix i)
      (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (psL_fixSubst hd l)

theorem cunfoldFix_ps {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : PSD lenv lenv' mfix mfix') (hc : closednD (0 + mfix.length) mfix = true)
    (hc' : closednD (0 + mfix'.length) mfix' = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ PS lenv lenv' fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine PS.substl ?_ ?_ ?_ hs
  · simp only [fixSubst, ← PSD.length hd]; exact psL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'

/-! ## Applied lets -/

theorem csubst_app_lift (u f a : LBTerm) :
    csubst u 0 (.app f (lbLift 1 0 a)) = .app (csubst u 0 f) a := by
  simp only [EraseProof.csubst, csubst_lift1']

/-- **An applied `let` evaluates as the `let` of the application.** -/
theorem app_let_eval {fl : WcbvFlags} {L : GlobalDeclarations} {na : BinderName} {b f a r : LBTerm}
    (h : LBEval fl L (.app (.letIn na b f) a) r) :
    LBEval fl L (.letIn na b (.app f (lbLift 1 0 a))) r := by
  cases h with
  | box h₁ h₂ =>
    cases h₁ with
    | zeta hb hf => exact .zeta hb (by rw [csubst_app_lift]; exact .box hf h₂)
  | beta h₁ h₂ h₃ =>
    cases h₁ with
    | zeta hb hf => exact .zeta hb (by rw [csubst_app_lift]; exact .beta hf h₂ h₃)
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

theorem appLet_closed {na : BinderName} {b' f' a' : LBTerm}
    (h : closedn 0 (.letIn na b' (.app f' (lbLift 1 0 a'))) = true) :
    closedn 0 (.letIn na b' f') = true ∧ closedn 0 a' = true := by
  simp only [closedn, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, closedn_of_lbLift 1 a' 0 0 h.2.2 (Nat.le_refl _)⟩

/-! ## Applied cases -/

theorem substl_app : ∀ (us : List LBTerm) (x y : LBTerm),
    substl us (.app x y) = .app (substl us x) (substl us y)
  | [], _, _ => rfl
  | u :: us, x, y => by
    show substl us (csubst u 0 (.app x y)) = _
    simp only [EraseProof.csubst]
    exact substl_app us _ _

theorem pushB_get {a : LBTerm} : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, brs[c]? = some br →
    (pushB a brs)[c]? = some (br.1, .app br.2 (lbLift br.1.length 0 a))
  | [], _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; rfl
  | (ns, b) :: bs, c + 1, br, h => by
    simp only [List.getElem?_cons_succ] at h
    exact pushB_get (brs := bs) h

theorem iotaRed_push {pars : Nat} {args : List LBTerm} {br : List BinderName × LBTerm} {a : LBTerm}
    (h : (args.drop pars).length = br.1.length) :
    iotaRed pars args (br.1, .app br.2 (lbLift br.1.length 0 a)) = .app (iotaRed pars args br) a := by
  simp only [iotaRed]
  rw [substl_app]
  congr 1
  have : br.1.length = (args.drop pars).reverse.length := by rw [List.length_reverse, h]
  rw [this, substl_lift]

/-- A `case` whose value is applied, pushed into the branches. -/
theorem case_push {fl : WcbvFlags} {L : GlobalDeclarations} {ip : InductiveId × Nat} {d a F X : LBTerm}
    {brs : List (List BinderName × LBTerm)} (h : LBEval fl L (.case ip d brs) F)
    (k : ∀ G, LBEval fl L G F → LBEval fl L (.app G a) X) :
    LBEval fl L (.case ip d (pushB a brs)) X := by
  cases h with
  | iota h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    exact .iota h₁ h₂ h₃ (pushB_get h₄) h₅ h₆ (by rw [iotaRed_push h₆]; exact k _ h₇)
  | iotaBlock h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    exact .iotaBlock h₁ h₂ h₃ (pushB_get h₄) h₅ h₆ (by rw [iotaRed_push h₆]; exact k _ h₇)
  | @iotaSing _ _ _ _ nm f _ h₁ h₂ h₃ h₄ h₅ =>
    subst h₄
    refine .iotaSing h₁ h₂ h₃ rfl ?_
    show LBEval fl L (substl (List.replicate nm.length LBTerm.box)
      (.app f (lbLift nm.length 0 a))) X
    rw [substl_app]
    have hs := substl_lift (List.replicate nm.length LBTerm.box) a
    rw [List.length_replicate] at hs
    rw [hs]
    exact k _ h₅
  | atom ha => simp [lbAtom] at ha

/-- **An applied `case` evaluates as the `case` with the argument pushed into its branches.** -/
theorem app_case_eval {fl : WcbvFlags} {L : GlobalDeclarations} {ip : InductiveId × Nat}
    {d a r : LBTerm} {brs : List (List BinderName × LBTerm)}
    (h : LBEval fl L (.app (.case ip d brs) a) r) : LBEval fl L (.case ip d (pushB a brs)) r := by
  cases h with
  | box h₁ h₂ => exact case_push h₁ fun _ hG => .box hG h₂
  | beta h₁ h₂ h₃ => exact case_push h₁ fun _ hG => .beta hG h₂ h₃
  | fix g h₁ h₂ h₃ h₄ => exact case_push h₁ fun _ hG => .fix g hG h₂ h₃ h₄
  | fixValue g h₁ h₂ h₃ h₄ => exact case_push h₁ fun _ hG => .fixValue g hG h₂ h₃ h₄
  | fix' g h₁ h₂ h₃ h₄ => exact case_push h₁ fun _ hG => .fix' g hG h₂ h₃ h₄
  | construct g h₁ h₂ h₃ h₄ => exact case_push h₂ fun _ hG => .construct g h₁ hG h₃ h₄
  | appCong h₁ h₂ h₃ => exact case_push h₁ fun _ hG => .appCong hG h₂ h₃
  | atom ha => simp [lbAtom] at ha

theorem appCase_closed {ip : InductiveId × Nat} {d' a' : LBTerm}
    {brs' : List (List BinderName × LBTerm)} (hne : brs' ≠ [])
    (h : closedn 0 (.case ip d' (pushB a' brs')) = true) :
    closedn 0 (.case ip d' brs') = true ∧ closedn 0 a' = true := by
  simp only [closedn, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · have : ∀ bs : List (List BinderName × LBTerm), closednB 0 (pushB a' bs) = true →
        closednB 0 bs = true := by
      intro bs
      induction bs with
      | nil => intro _; rfl
      | cons x xs ih =>
        obtain ⟨ns, b⟩ := x
        intro hb
        simp only [pushB, closednB, closedn, Bool.and_eq_true] at hb ⊢
        exact ⟨hb.1.1, ih hb.2⟩
    exact this _ h.2
  · cases brs' with
    | nil => exact absurd rfl hne
    | cons x xs =>
      obtain ⟨ns, b⟩ := x
      simp only [pushB, closednB, closedn, Bool.and_eq_true, Nat.zero_add] at h
      exact closedn_of_lbLift ns.length a' 0 0 (by simpa using h.2.1.2) (Nat.le_refl _)

/-! ## Constants whose body is a λ -/

theorem const_lam_eval {fl : WcbvFlags} {L : GlobalDeclarations} {f : Kername} {cb : ConstantBody}
    {na : BinderName} {b X : LBTerm} (hl : lookupConst L f = some cb)
    (hb : cb.cst_body = some (.lambda na b)) (h : LBEval fl L (.const f) X) : X = .lambda na b := by
  cases h with
  | delta hl₀ hb₀ hev =>
    rw [hl] at hl₀; cases hl₀
    rw [hb] at hb₀; cases hb₀
    cases hev with
    | atom => rfl
  | atom ha => simp [lbAtom] at ha

/-! ## The simulation -/

theorem lbLift_ctor0 (n j : Nat) (ind : InductiveId) (c : Nat) :
    lbLift n j (.construct ind c []) = .construct ind c [] := rfl

theorem ps_lambda_inv'' : ∀ {t x : LBTerm}, PS lenv lenv' t x → ∀ {na : BinderName} {b : LBTerm},
    t = .lambda na b →
    (∃ b', x = .lambda na b' ∧ PS lenv lenv' b b') ∨
    (∃ na' ind c cdecl e' d'' brs', x = .lambda na' (.case (ind, 0) d'' brs') ∧
      ctorIsPropParsDecl lenv ind c = some (false, 0, cdecl) ∧ cdecl.nargs = 0 ∧
      brs'[c]? = some ([], e') ∧ PS lenv lenv' b e' ∧ closedn 0 d'' = true ∧
      LBEval defaultFlags lenv' d'' (.construct ind c []))
  | _, _, .lambda hb, _, _, e => by cases e; exact .inl ⟨_, rfl, hb⟩
  | _, _, .lamCase hc hn hb he hd hev, _, _, e => by
    cases e; exact .inr ⟨_, _, _, _, _, _, _, rfl, hc, hn, hb, he, hd, hev⟩
  | _, _, .cseVal _ _ hv hp _ _, _, _, e => ps_lambda_inv'' hp (by subst e; exact eval_lambda hv)
  | _, _, .box, _, _, e | _, _, .bvar _, _, _, e | _, _, .fvar _, _, _, e
  | _, _, .letIn _ _, _, _, e | _, _, .app _ _, _, _, e | _, _, .const _, _, _, e
  | _, _, .construct _, _, _, e | _, _, .case _ _, _, _, e | _, _, .proj _, _, _, e
  | _, _, .fix _, _, _, e | _, _, .prim _, _, _, e | _, _, .lift .., _, _, e
  | _, _, .caseId .., _, _, e | _, _, .appLet .., _, _, e | _, _, .deargC .., _, _, e
  | _, _, .caseFun .., _, _, e | _, _, .appCase .., _, _, e | _, _, .cseArg .., _, _, e => by cases e

/-- Inversion on a λ: a congruence, or the value of `caseFun` (`lamCase`). -/
theorem ps_lambda_inv' {na : BinderName} {b x : LBTerm} (h : PS lenv lenv' (.lambda na b) x) :
    (∃ b', x = .lambda na b' ∧ PS lenv lenv' b b') ∨
    (∃ na' ind c cdecl e' d'' brs', x = .lambda na' (.case (ind, 0) d'' brs') ∧
      ctorIsPropParsDecl lenv ind c = some (false, 0, cdecl) ∧ cdecl.nargs = 0 ∧
      brs'[c]? = some ([], e') ∧ PS lenv lenv' b e' ∧ closedn 0 d'' = true ∧
      LBEval defaultFlags lenv' d'' (.construct ind c [])) := ps_lambda_inv'' h rfl

/-- The case of the rule `cseVal` in the simulation: the target is the value of the source. -/
theorem cse_case {t v v₀ w : LBTerm} (D : LBEval defaultFlags lenv t v)
    (hv : LBEval defaultFlags lenv t v₀) (hp : PS lenv lenv' v₀ w) (hh : HSame v₀ w)
    (hww : LBEval defaultFlags lenv' w w) :
    ∃ v', LBEval defaultFlags lenv' w v' ∧ PS lenv lenv' v v' ∧ HSame v v' := by
  obtain rfl := EraseProof.Test.LBEval.deterministic D hv
  exact ⟨w, hww, hp, hh⟩

/-- **Forward simulation of `PS`.** In environments of closed bodies, a closed term related by `PS`
to a closed `t'` evaluates to `v` only if `t'` evaluates, in a target environment related by
`PEnv`, to a value related to `v` with the same head shape. -/
theorem ps_eval (hcl : BodiesClosed lenv) (hcl' : BodiesClosed lenv') (hE : PEnv lenv lenv')
    {t v : LBTerm} (h : LBEval defaultFlags lenv t v) : closedn 0 t = true →
      ∀ {t' : LBTerm}, PS lenv lenv' t t' → closedn 0 t' = true →
      ∃ v', LBEval defaultFlags lenv' t' v' ∧ PS lenv lenv' v v' ∧ HSame v v' := by
  induction h using LBEval.ind with
  | @box f a a₁ h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PS lenv lenv' f f₀ → PS lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEval defaultFlags lenv' (.app f₀ a₀) v' ∧ PS lenv lenv' .box v' ∧ HSame .box v' := by
      intro f₀ a₀ hf ha hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf hf₀
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha ha₀
      rw [ps_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, HSame.refl _⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_eval ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_eval ev, sv, hv⟩
    | lift hct hl hb => exact lift_case hE hct hl hb (.box h₁ h₂)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := eval_closed hcl' ew hc'.1
      have hsw := PS.cseVal hc.2 hw'c h₂ sw hw (LBEval.idem ew)
      have hf₀ : PS lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_case (.box h₁ h₂) hv hp hh hww
    | deargC hl hb => cases const_lam_eval hl hb h₁
  | @beta f na b a a₁ res h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := eval_closed hcl h₂ hc.2
    have hfc := eval_closed hcl h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    have hC : ∀ {f₀ a₀ : LBTerm}, PS lenv lenv' f f₀ → PS lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEval defaultFlags lenv' (.app f₀ a₀) v' ∧ PS lenv lenv' res v' ∧ HSame res v' := by
      intro f₀ a₀ hf ha hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf hf₀
      have hf''c := eval_closed hcl' ef hf₀
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha ha₀
      have ha''c := eval_closed hcl' ea ha₀
      rcases ps_lambda_inv' sf with ⟨b'', rfl, sb⟩ |
          ⟨na', ind, c, cdecl, e', d'', brs', rfl, hcd, hn, hbr, se, hdc, hdev⟩
      · simp only [closedn] at hf''c
        obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (PS.csubst hac ha''c sa sb 0)
          (closedn_csubst ha''c _ 0 0 hf''c (Nat.le_refl _))
        exact ⟨r, .beta ef ea er, sr, hr⟩
      · simp only [closedn, Bool.and_eq_true] at hf''c
        have he'c : closedn 1 e' = true := by simpa using cl_getB hf''c.2 hbr
        obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (PS.csubst hac ha''c sa se 0)
          (closedn_csubst ha''c _ 0 0 he'c (Nat.le_refl _))
        have hb2 := Middle.csubstB_get (u := a'') (k := 0) hbr
        simp only [List.length_nil, Nat.add_zero] at hb2
        refine ⟨r, .beta ef ea ?_, sr, hr⟩
        simp only [EraseProof.csubst]
        rw [csubst_closedn a'' _ 0 0 hdc (Nat.le_refl _)]
        exact .iota rfl (args := []) hdev (by rw [hE.ctorIsPropParsDecl]; exact hcd) hb2
          (by simp [hn]) rfl (by simpa [iotaRed, substl] using er)
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_eval ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_eval ev, sv, hv⟩
    | lift hct hl hb => exact lift_case hE hct hl hb (.beta h₁ h₂ h₃)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := eval_closed hcl' ew hc'.1
      have hsw := PS.cseVal hc.2 hw'c h₂ sw hw (LBEval.idem ew)
      have hf₀ : PS lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_case (.beta h₁ h₂ h₃) hv hp hh hww
    | deargC hl hb hl' hb' sb hn =>
      cases const_lam_eval hl hb h₁
      have hsb := PS.csubst hac hac (PS.refl a₁) sb 0
      rw [csubst_noOcc a₁ .box _ 0 hn] at hsb
      obtain ⟨r, er, sr, hr⟩ := ih₃ hbc hsb (hcl' _ _ _ hl' hb')
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := eval_closed hcl h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    cases hs with
    | letIn hb hcc =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb hc'.1
      have hb''c := eval_closed hcl' eb hc'.1
      obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (PS.csubst hbc hb''c sb hcc 0)
        (closedn_csubst hb''c _ 0 0 hc'.2 (Nat.le_refl _))
      exact ⟨r, .zeta eb er, sr, hr⟩
    | cseVal _ _ hv hp hh hww => exact cse_case (.zeta h₁ h₂) hv hp hh hww
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := eval_closed hcl h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    cases hs with
    | case hd' hbs =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd' hc'.1
      obtain ⟨as', rfl, sas⟩ := ps_ctorApps_inv (eval_ncs ev) ⟨_, h₂⟩ sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hd'' := cl_mkApps.mp (eval_closed hcl' ev hc'.1)
      have hsi : PS lenv lenv' (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        PS.substl (sas.drop _).reverse
          (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))) sb'
      have hic' : closedn 0 (iotaRed pars as' (br.1, b')) = true := by
        apply closedn_substl
        · intro t ht
          exact hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
        · rw [List.length_reverse, ← PSL.length (sas.drop _), h₆, Nat.zero_add]
          simpa using cl_getB hc'.2 hb'
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic hsi hic'
      refine ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb'
        (by rw [← PSL.length sas]; exact h₅) (by rw [← PSL.length (sas.drop _)]; exact h₆) er,
        sr, hr⟩
    | caseId hi hid hd' =>
      obtain ⟨v'', ev, sv, hsv⟩ := ih₁ hc.1 hd' hc'
      have hb := IdBrs.get hid h₄
      rw [Nat.zero_add] at hb
      have hl : args.length = br.1.length := by simpa using h₆
      rw [iotaRed_idBody hb hl hd.2] at h₇
      have e := RecEval.LBEval.fixed h₂ _ _ h₇
      subst e
      exact ⟨v'', ev, sv, hsv⟩
    | @caseFun _ _ d' na _ brs' hi hd' hbs =>
      obtain ⟨na₁, e, e', rfl, hb', se⟩ := hbs.get h₄
      have hargs : args = [] := by simpa using h₆
      subst hargs
      have hn : cdecl.nargs = 0 := by simpa using h₅.symm
      have hres : res = .lambda na₁ e := by
        simp only [iotaRed, List.drop_zero, List.reverse_nil, substl, List.foldl_nil] at h₇
        exact eval_lambda h₇
      subst hres
      have hd'c : closedn 0 d' = true := by
        simp only [closedn, Bool.and_eq_true] at hc'
        exact closedn_of_lbLift 1 d' 0 0 hc'.1 (Nat.le_refl _)
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd' hd'c
      have ev' : LBEval defaultFlags lenv' d' (.construct ind c []) := by
        rw [← ps_ctor0_inv sv]; exact ev
      rw [lbLift_closedn 1 d' 0 hd'c]
      exact ⟨_, .atom rfl, .lamCase h₃ hn hb' se hd'c ev', HSame.refl _⟩
    | cseVal _ _ hv hp hh hww => exact cse_case (.iota h₁ h₂ h₃ h₄ h₅ h₆ h₇) hv hp hh hww
  | iotaBlock h₁ => cases h₁
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs hc'
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    cases hs with
    | case hd' hbs =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd' hc'.1
      rw [ps_box_inv sv] at ev
      cases hbs with
      | @cons ns₀ b₀ f' bs₀ bs₀' hb hnil =>
        cases hnil
        have hsc' : closedn 0 (substl (List.replicate n.length .box) f') = true := by
          apply closedn_substl _ _ _ (cl_replicate_box _)
          simpa using cl_getB (c := 0) hc'.2 rfl
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (PS.substl (PSL.refl _)
          (cl_replicate_box _) (cl_replicate_box _) hb) hsc'
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, sr, hr⟩
    | caseId hi => rw [hi] at h₃; cases h₃
    | caseFun hi => rw [hi] at h₃; cases h₃
    | cseVal _ _ hv hp hh hww => exact cse_case (.iotaSing h₁ h₂ h₃ rfl h₅) hv hp hh hww
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs' hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := eval_closed hcl h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := eval_closed hcl h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    have hC : ∀ {f₀ a₀ : LBTerm}, PS lenv lenv' f f₀ → PS lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEval defaultFlags lenv' (.app f₀ a₀) v' ∧ PS lenv lenv' res v' ∧ HSame res v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨mfix', as', rfl, sd, sas⟩ := ps_fixApps_inv (eval_ncs ef) ⟨_, h₂⟩ sf
      have hf'' := cl_mkApps.mp (eval_closed hcl' ef hf₀)
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      have hfx := hf.1
      simp only [closedn] at hfx
      have hfx' := hf''.1
      simp only [closedn] at hfx'
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_ps sd hfx hfx' h₄
      have hfn'c := cl_cunfoldFix hf''.1 hfn'
      have h5c' : closedn 0 (.app (mkApps fn' as') a'') = true := by
        simp only [closedn, Bool.and_eq_true]
        exact ⟨cl_mkApps.mpr ⟨hfn'c, hf''.2⟩, eval_closed hcl' ea ha₀⟩
      obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (PS.mkApps sas sfn) sa) h5c'
      rw [PSL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
    cases hs' with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_eval ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_eval ev, sv, hv⟩
    | lift hct hl hb => exact lift_case hE hct hl hb (.fix h₁ h₂ h₃ h₄ h₅)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := eval_closed hcl' ew hc'.1
      have hsw := PS.cseVal hc.2 hw'c h₃ sw hw (LBEval.idem ew)
      have hf₀ : PS lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_case (.fix h₁ h₂ h₃ h₄ h₅) hv hp hh hww
    | deargC hl hb => exact absurd (const_lam_eval hl hb h₂) mkApps_fix_ne_lambda
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := eval_closed hcl h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hC : ∀ {f₀ a₀ : LBTerm}, PS lenv lenv' f f₀ → PS lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEval defaultFlags lenv' (.app f₀ a₀) v' ∧
          PS lenv lenv' (.app (mkApps (.fix mfix idx) argsv) av) v' ∧
          HSame (.app (mkApps (.fix mfix idx) argsv) av) v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨mfix', as', rfl, sd, sas⟩ := ps_fixApps_inv (eval_ncs ef) ⟨_, h₂⟩ sf
      have hf'' := cl_mkApps.mp (eval_closed hcl' ef hf₀)
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      have hfx := hf.1
      simp only [closedn] at hfx
      have hfx' := hf''.1
      simp only [closedn] at hfx'
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_ps sd hfx hfx' h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← PSL.length sas]; exact h₅),
        .app (PS.mkApps sas (.fix sd)) sa, HSame.mkApps_fix⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_eval ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_eval ev, sv, hv⟩
    | lift hct hl hb => exact lift_case hE hct hl hb (.fixValue h₁ h₂ h₃ h₄ h₅)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := eval_closed hcl' ew hc'.1
      have hsw := PS.cseVal hc.2 hw'c h₃ sw hw (LBEval.idem ew)
      have hf₀ : PS lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_case (.fixValue h₁ h₂ h₃ h₄ h₅) hv hp hh hww
    | deargC hl hb => exact absurd (const_lam_eval hl hb h₂) mkApps_fix_ne_lambda
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs hc'
    have hbc := hcl _ _ _ h₁ h₂
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih hbc sb (hcl' _ _ _ hl' hb')
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
    | cseVal _ _ hv hp hh hww => exact cse_case (.delta h₁ h₂ h₃) hv hp hh hww
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn] at hc
    have hdc := eval_closed hcl h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    cases hs with
    | proj hd' =>
      simp only [closedn] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd' hc'
      obtain ⟨as', rfl, sas⟩ := ps_ctorApps_inv (eval_ncs ev) ⟨_, h₂⟩ sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      have ha'c := (cl_mkApps.mp (eval_closed hcl' ev hc')).2 _ (List.mem_of_getElem? ha')
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa ha'c
      exact ⟨r, .proj h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃)
        (by rw [← PSL.length sas]; exact h₄) ha' er, sr, hr⟩
    | cseVal _ _ hv hp hh hww => exact cse_case (.proj h₁ h₂ h₃ h₄ h₅ h₆) hv hp hh hww
  | projBlock h₁ => cases h₁
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc t' hs hc'
    simp only [closedn] at hc
    cases hs with
    | proj hd' =>
      simp only [closedn] at hc'
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd' hc'
      rw [ps_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃), .box, HSame.refl _⟩
    | cseVal _ _ hv hp hh hww => exact cse_case (.projProp h₁ h₂ h₃) hv hp hh hww
  | @construct ind c mdecl idecl cdecl f args a a₁ h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PS lenv lenv' f f₀ → PS lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEval defaultFlags lenv' (.app f₀ a₀) v' ∧
          PS lenv lenv' (.app (mkApps (.construct ind c []) args) a₁) v' ∧
          HSame (.app (mkApps (.construct ind c []) args) a₁) v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨as', rfl, sas⟩ := ps_ctorApps_inv (eval_ncs ef) ⟨_, h₃⟩ sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← PSL.length sas]; exact h₄) ea,
        .app (PS.mkApps sas (.construct .nil)) sa, HSame.mkApps_ctor⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_eval ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_eval ev, sv, hv⟩
    | lift hct hl hb => exact lift_case hE hct hl hb (.construct h₁ h₂ h₃ h₄ h₅)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := eval_closed hcl' ew hc'.1
      have hsw := PS.cseVal hc.2 hw'c h₅ sw hw (LBEval.idem ew)
      have hf₀ : PS lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_case (.construct h₁ h₂ h₃ h₄ h₅) hv hp hh hww
    | deargC hl hb => exact absurd (const_lam_eval hl hb h₃) mkApps_ctor_ne_lambda
  | constructBlock h₁ => cases h₁
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs hc'
    simp only [closedn, Bool.and_eq_true] at hc
    have hC : ∀ {f₀ a₀ : LBTerm}, PS lenv lenv' f f₀ → PS lenv lenv' a a₀ → closedn 0 f₀ = true →
        closedn 0 a₀ = true →
        ∃ v', LBEval defaultFlags lenv' (.app f₀ a₀) v' ∧ PS lenv lenv' (.app f' a') v' ∧
          HSame (.app f' a') v' := by
      intro f₀ a₀ hf' ha' hf₀ ha₀
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf' hf₀
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha' ha₀
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsf
      have h₂' := h₂
      rw [e1, e2, e3, e4, e5, e6] at h₂'
      exact ⟨_, .appCong ef h₂' ea, .app sf sa, HSame.app ⟨e1, e2, e3, e4, e5, e6⟩⟩
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc'
      exact hC hf ha hc'.1 hc'.2
    | appLet hF ha =>
      have ⟨h1, h2⟩ := appLet_closed hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_let_eval ev, sv, hv⟩
    | appCase hF hne ha =>
      have ⟨h1, h2⟩ := appCase_closed hne hc'
      obtain ⟨v', ev, sv, hv⟩ := hC hF ha h1 h2
      exact ⟨v', app_case_eval ev, sv, hv⟩
    | lift hct hl hb => exact lift_case hE hct hl hb (.appCong h₁ h₂ h₃)
    | @cseArg na₀ F₁ F₂ s₀ s₀' hF hs₁ =>
      simp only [closedn, Bool.and_eq_true] at hc'
      obtain ⟨w', ew, sw, hw⟩ := ih₂ hc.2 hs₁ hc'.1
      have hw'c := eval_closed hcl' ew hc'.1
      have hsw := PS.cseVal hc.2 hw'c h₃ sw hw (LBEval.idem ew)
      have hf₀ : PS lenv lenv' (subst a 0 F₁) (csubst w' 0 F₂) := by
        rw [subst_closed hc.2]; exact PS.csubst hc.2 hw'c hsw hF 0
      obtain ⟨v', ev, sv, hv⟩ := hC hf₀ hsw (closedn_csubst hw'c _ 0 0 hc'.2.1 (Nat.le_refl _)) hw'c
      refine ⟨v', .zeta ew ?_, sv, hv⟩
      simpa [EraseProof.csubst] using ev
    | cseVal _ _ hv hp hh hww => exact cse_case (.appCong h₁ h₂ h₃) hv hp hh hww
    | deargC hl hb =>
      cases const_lam_eval hl hb h₁
      simp [isLambdaT] at h₂
  | prim =>
    intro _ t' hs _
    rw [ps_prim_inv hs]
    exact ⟨_, .prim, .prim _, HSame.refl _⟩
  | atom ha =>
    rename_i t
    intro _ t' hs _
    cases t with
    | box => rw [ps_box_inv hs]; exact ⟨_, .atom rfl, .box, HSame.refl _⟩
    | lambda na b =>
      rcases ps_lambda_inv' hs with ⟨b', rfl, -⟩ | ⟨na', ind, c, cdecl, e', d'', brs', rfl, -⟩
      · exact ⟨_, .atom rfl, hs, HSame.refl _⟩
      · exact ⟨_, .atom rfl, hs, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := ps_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | construct ind c args =>
      cases args with
      | nil =>
        rw [ps_ctor0_inv hs]
        exact ⟨_, .atom (by rw [hE.lbAtom]; exact ha), .construct .nil, HSame.refl _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha

/-! ## First-order values -/

theorem PSL.eq_of_forall :
    ∀ {args as' : List LBTerm}, (∀ a ∈ args, ∀ x, (∃ s, LBEval defaultFlags lenv' s x) →
      PS lenv lenv' a x → x = a) → (∀ x ∈ as', ∃ s, LBEval defaultFlags lenv' s x) →
      PSL lenv lenv' args as' → as' = args
  | [], [], _, _, .nil => rfl
  | a :: args, _ :: _, ih, hv, .cons ha has => by
    rw [ih a List.mem_cons_self _ (hv _ List.mem_cons_self) ha,
      PSL.eq_of_forall (fun b hb x hx => ih b (List.mem_cons_of_mem _ hb) x hx)
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) has]

/-- On a first-order value, `PS` relates only the value itself among the evaluation results. -/
theorem PS.eq_of_foSat {lenv₀ : GlobalDeclarations} {w x : LBTerm}
    (hw : EraseProof.Boundary.FoSat lenv₀ w) (hw' : ∃ s, LBEval defaultFlags lenv s w)
    (hx : ∃ s, LBEval defaultFlags lenv' s x) (h : PS lenv lenv' w x) : x = w := by
  induction hw generalizing x with
  | box => exact ps_box_inv h
  | prim => exact ps_prim_inv h
  | construct _ _ ih =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨as', rfl, hl⟩ := ps_ctorApps_inv (eval_ncs hs) hw' h
    have hself := LBEval.idem hs
    obtain ⟨s₀, hs₀⟩ := hw'
    have hself₀ := LBEval.idem hs₀
    rw [PSL.eq_of_forall (fun a ha x hx' hx =>
        ih a ha ⟨a, RecEval.construct_args_self hself₀ rfl a ha⟩ hx' hx)
      (fun x hx => ⟨x, RecEval.construct_args_self hself rfl x hx⟩) hl]

end Middle.PG
