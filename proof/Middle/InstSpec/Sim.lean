import Middle.InstSpec.Subst
import Middle.Peregrine.Params

/-!
# The simulation of `G` (Peregrine's `G_simulation`)

`G_simulation` (`ESpecRel.v:657`): for environments with closed bodies whose inductive declarations
agree and in which every constant body of the source has a `G`-related body in the target
(`GEnv`), a closed term `t` that evaluates to `v` under `LBEval defaultFlags` and is related by `G`
to `u` has a target value `v'` with `Gv v v'`. As in Peregrine the proof is an induction on the
source evaluation for `Gs` (`G_simulation_s`), lifted to `G` (`sim_lift`: the rule `fold` by `delta`
in the target, the rule `val` by determinism of the source evaluation). The cases of `LBEval`
that Peregrine's `block_wcbv_flags` do not have: `iotaSing`, `projProp` (D3), guarded `fix` and
`fixValue` (D2).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace Middle.InstSpec

variable {lenv lenv' : GlobalDeclarations}

/-- The environments of a stage: every constant body of `lenv` has a `G`-related body in `lenv'`,
and the inductive declarations agree. Reference: the hypotheses `Hind`, `Hcst` of `ESpecRel.v`'s
section `Sim`. -/
structure GEnv (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ G lenv lenv' b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i

theorem GEnv.ctor (hE : GEnv lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem GEnv.ctorIsPropParsDecl (hE : GEnv lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem GEnv.indIsPropAndPars (hE : GEnv lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

theorem GEnv.lbAtom (hE : GEnv lenv lenv') (fl : WcbvFlags) (t : LBTerm) :
    EraseProof.lbAtom fl lenv' t = EraseProof.lbAtom fl lenv t := by
  cases t <;> simp only [EraseProof.lbAtom]
  rename_i ind c args
  cases args <;> simp only [hE.ctor]

/-! ## Inversion of `Gv` -/

theorem Gv.box_inv {x : LBTerm} (h : Gv lenv lenv' .box x) : x = .box := by cases h; rfl

theorem Gv.lambda_inv {na : BinderName} {b x : LBTerm} (h : Gv lenv lenv' (.lambda na b) x) :
    ∃ b', x = .lambda na b' ∧ G lenv lenv' b b' := by
  cases h with | lambda h => exact ⟨_, rfl, h⟩

theorem Gv.inv_lambda {na : BinderName} {b' x : LBTerm} (h : Gv lenv lenv' x (.lambda na b')) :
    ∃ b, x = .lambda na b ∧ G lenv lenv' b b' := by
  cases h with | lambda h => exact ⟨_, rfl, h⟩

theorem Gv.inv_fix {ds' : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : Gv lenv lenv' x (.fix ds' i)) : ∃ ds, x = .fix ds i ∧ GD lenv lenv' ds ds' := by
  cases h with | fix h => exact ⟨_, rfl, h⟩

theorem Gv.inv_box {x : LBTerm} (h : Gv lenv lenv' x .box) : x = .box := by cases h; rfl

theorem Gv.ctor0_inv {i : InductiveId} {c : Nat} {x : LBTerm}
    (h : Gv lenv lenv' (.construct i c []) x) : x = .construct i c [] := by
  cases h with | construct h => cases h; rfl

theorem Gv.app_inv {f a x : LBTerm} (h : Gv lenv lenv' (.app f a) x) :
    ∃ f' a', x = .app f' a' ∧ Gv lenv lenv' f f' ∧ Gv lenv lenv' a a' := by
  cases h with | app hf ha => exact ⟨_, _, rfl, hf, ha⟩

theorem Gv.mkApps_inv : ∀ (as : List LBTerm) {h x : LBTerm}, Gv lenv lenv' (EraseProof.mkApps h as) x →
    ∃ h' as', x = EraseProof.mkApps h' as' ∧ Gv lenv lenv' h h' ∧ GvL lenv lenv' as as'
  | [], _, x, g => ⟨x, [], rfl, g, .nil⟩
  | a :: as, h, x, g => by
    obtain ⟨H', as', rfl, gH, gas⟩ := Gv.mkApps_inv as g
    obtain ⟨h', a', rfl, gh, ga⟩ := Gv.app_inv gH
    exact ⟨h', a' :: as', rfl, gh, .cons ga gas⟩

theorem Gv.ctorApps_inv {i : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : Gv lenv lenv' (EraseProof.mkApps (.construct i c []) as) x) :
    ∃ as', x = EraseProof.mkApps (.construct i c []) as' ∧ GvL lenv lenv' as as' := by
  obtain ⟨h', as', rfl, gh, gas⟩ := Gv.mkApps_inv as h
  rw [Gv.ctor0_inv gh]
  exact ⟨as', rfl, gas⟩

theorem Gv.fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (h : Gv lenv lenv' (EraseProof.mkApps (.fix mfix idx) as) x) :
    ∃ mfix' as', x = EraseProof.mkApps (.fix mfix' idx) as' ∧ GD lenv lenv' mfix mfix' ∧ GvL lenv lenv' as as' := by
  obtain ⟨h', as', rfl, gh, gas⟩ := Gv.mkApps_inv as h
  cases gh with | fix hd => exact ⟨_, as', rfl, hd, gas⟩

theorem Gv.headOf : ∀ {v w : LBTerm}, Gv lenv lenv' v w →
    Gv lenv lenv' (EraseProof.headOf v) (EraseProof.headOf w)
  | _, _, .box => .box
  | _, _, .lambda h => .lambda h
  | _, _, .fix h => .fix h
  | _, _, .prim p => .prim p
  | _, _, .construct h => .construct h
  | _, _, @Gv.app _ _ f f' _ _ hf _ =>
    (Gv.headOf hf : Gv lenv lenv' (EraseProof.headOf f) (EraseProof.headOf f'))

/-- `Gv` keeps the head flags of `appCong`. -/
theorem Gv.flags {v w : LBTerm} (h : Gv lenv lenv' v w) :
    isLambdaT v = isLambdaT w ∧ isFixT v = isFixT w ∧ isFixApp v = isFixApp w ∧
      isBoxT v = isBoxT w ∧ isConstructApp v = isConstructApp w ∧ isPrimApp v = isPrimApp w := by
  have hh := Gv.headOf h
  refine ⟨by cases h <;> rfl, by cases h <;> rfl, ?_, by cases h <;> rfl, ?_, ?_⟩
  · simp only [isFixApp]
    generalize EraseProof.headOf v = x at hh ⊢
    generalize EraseProof.headOf w = y at hh ⊢
    cases hh <;> rfl
  · simp only [isConstructApp]
    generalize EraseProof.headOf v = x at hh ⊢
    generalize EraseProof.headOf w = y at hh ⊢
    cases hh <;> rfl
  · simp only [isPrimApp]
    generalize EraseProof.headOf v = x at hh ⊢
    generalize EraseProof.headOf w = y at hh ⊢
    cases hh <;> rfl

theorem GD.get {ds ds' : List (@FixDef LBTerm)} (h : GD lenv lenv' ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ G lenv lenv' d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem GL.fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : GD lenv lenv' mfix mfix') :
    ∀ l : List Nat, GL lenv lenv' (l.map fun i => LBTerm.fix mfix i)
      (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.s (.fix hd)) (GL.fixSubst hd l)

theorem cunfoldFix_G {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : GD lenv lenv' mfix mfix') (hc : closednD (0 + mfix.length) mfix = true)
    (hc' : closednD (0 + mfix'.length) mfix' = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ G lenv lenv' fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine G.substl ?_ ?_ ?_ hs
  · simp only [fixSubst, ← GD.length hd]; exact GL.fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'

theorem GL.reverse : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' →
    GL lenv lenv' as.reverse as'.reverse
  | _, _, .nil => .nil
  | _, _, .cons ha hs => by simpa using GL.append (GL.reverse hs) (.cons ha .nil)

theorem GvL.toGL_reverse_drop {as as' : List LBTerm} (h : GvL lenv lenv' as as') (n : Nat) :
    GL lenv lenv' (as.drop n).reverse (as'.drop n).reverse :=
  GL.reverse (GvL.toGL (GvL.drop h n))

theorem forall₂_snoc {R : LBTerm → LBTerm → Prop} : ∀ {l₁ l₂ : List LBTerm} {a b : LBTerm},
    List.Forall₂ R l₁ l₂ → R a b → List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons hx hs, h => .cons hx (forall₂_snoc hs h)

/-! ## Evaluation of constructor applications -/

theorem eval_ctorApps {L : GlobalDeclarations} {i : InductiveId} {c : Nat} (xs : List LBTerm) :
    ∀ (v : LBTerm), LBEval defaultFlags L (mkApps (.construct i c []) xs) v →
      ∃ ys, v = mkApps (.construct i c []) ys ∧ List.Forall₂ (LBEval defaultFlags L) xs ys := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro v h
    cases h with
    | constructBlock h₁ => cases h₁
    | atom => exact ⟨[], rfl, .nil⟩
  | append_singleton init x ih =>
    intro v h
    rw [Middle.mkApps_snoc'] at h
    cases h with
    | box h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      exact absurd e.symm Middle.mkApps_ctor_ne_box
    | beta h₁ => obtain ⟨ys, e, -⟩ := ih _ h₁; exact absurd e.symm Middle.mkApps_ctor_ne_lambda
    | fix _ h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fixValue _ h₁ =>
      obtain ⟨ys, e, -⟩ := ih _ h₁
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix' h₀ => cases h₀
    | construct _ _ h₃ _ h₅ =>
      obtain ⟨ys, e, hl⟩ := ih _ h₃
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      refine ⟨_ ++ [_], by rw [Middle.mkApps_snoc'], ?_⟩
      exact forall₂_snoc hl h₅
    | appCong h₁ h₂ =>
      obtain ⟨ys, rfl, -⟩ := ih _ h₁
      simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at h₂
    | atom ha => simp [lbAtom] at ha

theorem eval_app_arg {fl : WcbvFlags} {L : GlobalDeclarations} {s V : LBTerm}
    (h : LBEval fl L s V) : ∀ {f a : LBTerm}, V = .app f a → LBEval fl L a a := by
  induction h using LBEval.ind with
  | box => intro f a e; cases e
  | beta _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaBlock _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue _ _ h₃ => intro f a e; cases e; exact LBEval.idem h₃
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projBlock _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro f a e; cases e
  | construct _ _ _ _ h₅ => intro f a e; cases e; exact LBEval.idem h₅
  | constructBlock => intro f a e; cases e
  | appCong _ _ h₃ => intro f a e; cases e; exact LBEval.idem h₃
  | prim => intro f a e; cases e
  | atom ha =>
    intro f a e; subst e; simp [lbAtom] at ha

/-- The arguments of a constructor value are values. -/
theorem eval_ctor_args {L : GlobalDeclarations} {i : InductiveId} {c : Nat} {s : LBTerm} :
    ∀ (as : List LBTerm), LBEval defaultFlags L s (mkApps (.construct i c []) as) →
      ∀ a ∈ as, LBEval defaultFlags L a a := by
  intro as
  induction as using List.reverseRecOn generalizing s with
  | nil => intro _ a ha; simp at ha
  | append_singleton init x ih =>
    intro h a ha
    rw [Middle.mkApps_snoc'] at h
    rcases List.mem_append.mp ha with ha | ha
    · exact ih (Middle.PG.eval_app_head h rfl) a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact eval_app_arg h rfl

/-- Closed values against closed terms that evaluate to related values. -/
theorem GL.of_vals {as cs vs : List LBTerm} (hc : ∀ a ∈ as, EraseProof.closedn 0 a = true)
    (hc' : ∀ a ∈ cs, EraseProof.closedn 0 a = true) (hv : ∀ a ∈ as, LBEval defaultFlags lenv a a)
    (he : List.Forall₂ (LBEval defaultFlags lenv') cs vs) (g : GvL lenv lenv' as vs) :
    GL lenv lenv' as cs := by
  induction he generalizing as with
  | nil => cases g; exact .nil
  | cons exy _ ih =>
    cases g with
    | cons gxy gxs =>
      exact .cons (.val (hc _ (List.mem_cons_self ..)) (hc' _ (List.mem_cons_self ..))
        (hv _ (List.mem_cons_self ..)) exy gxy)
        (ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (fun t ht => hc' t (List.mem_cons_of_mem _ ht))
          (fun t ht => hv t (List.mem_cons_of_mem _ ht)) gxs)

/-! ## `substArgs` on closed arguments -/

theorem substArgs_closed : ∀ (as : List LBTerm) (b : LBTerm), (∀ a ∈ as, closedn 0 a = true) →
    substArgs as b = substl as.reverse b
  | [], _, _ => rfl
  | a :: as, b, h => by
    have ha := h a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, closedn 0 x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [substArgs]
    rw [substArgs_closed as _ has, Middle.subst_closed ha]
    have hr : ∀ g ∈ as.reverse, closedn 0 g = true := fun g hg => has g (List.mem_reverse.mp hg)
    have e := csubst_substl ha as.reverse b hr
    rw [List.length_reverse] at e
    rw [← e]
    simp [substl, List.foldl_append]

/-! ## The rewrites of generalised iota evaluate as the rewritten term (`crw_eval`) -/

theorem eval_case_inv {L : GlobalDeclarations} {ip : InductiveId × Nat} {x r : LBTerm}
    {brs : List (List BinderName × LBTerm)} (e : LBEval defaultFlags L (.case ip x brs) r) :
    ∃ D, LBEval defaultFlags L x D ∧ LBEval defaultFlags L (.case ip D brs) r := by
  cases e with
  | iota h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact ⟨_, h₂, .iota h₁ (LBEval.idem h₂) h₃ h₄ h₅ h₆ h₇⟩
  | iotaBlock h₁ => cases h₁
  | iotaSing h₁ h₂ h₃ h₄ h₅ => exact ⟨_, h₂, .iotaSing h₁ (LBEval.idem h₂) h₃ h₄ h₅⟩
  | atom ha => simp [lbAtom] at ha

theorem eval_case_scrut {L : GlobalDeclarations} {ip : InductiveId × Nat} {x D r : LBTerm}
    {brs : List (List BinderName × LBTerm)} (ex : LBEval defaultFlags L x D)
    (e : LBEval defaultFlags L (.case ip D brs) r) : LBEval defaultFlags L (.case ip x brs) r := by
  cases e with
  | iota h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    obtain rfl := EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem ex)
    exact .iota h₁ ex h₃ h₄ h₅ h₆ h₇
  | iotaBlock h₁ => cases h₁
  | iotaSing h₁ h₂ h₃ h₄ h₅ =>
    obtain rfl := EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem ex)
    exact .iotaSing h₁ ex h₃ h₄ h₅
  | atom ha => simp [lbAtom] at ha

theorem eval_proj_inv {L : GlobalDeclarations} {p : ProjectionInfo} {x r : LBTerm}
    (e : LBEval defaultFlags L (.proj p x) r) :
    ∃ D, LBEval defaultFlags L x D ∧ LBEval defaultFlags L (.proj p D) r := by
  cases e with
  | proj h₁ h₂ h₃ h₄ h₅ h₆ => exact ⟨_, h₂, .proj h₁ (LBEval.idem h₂) h₃ h₄ h₅ h₆⟩
  | projBlock h₁ => cases h₁
  | projProp h₁ h₂ h₃ => exact ⟨_, h₂, .projProp h₁ (LBEval.idem h₂) h₃⟩
  | atom ha => simp [lbAtom] at ha

theorem eval_proj_scrut {L : GlobalDeclarations} {p : ProjectionInfo} {x D r : LBTerm}
    (ex : LBEval defaultFlags L x D) (e : LBEval defaultFlags L (.proj p D) r) :
    LBEval defaultFlags L (.proj p x) r := by
  cases e with
  | proj h₁ h₂ h₃ h₄ h₅ h₆ =>
    obtain rfl := EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem ex)
    exact .proj h₁ ex h₃ h₄ h₅ h₆
  | projBlock h₁ => cases h₁
  | projProp h₁ h₂ h₃ =>
    obtain rfl := EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem ex)
    exact .projProp h₁ ex h₃
  | atom ha => simp [lbAtom] at ha

theorem forall₂_mem_right {R : LBTerm → LBTerm → Prop} : ∀ {l₁ l₂ : List LBTerm},
    List.Forall₂ R l₁ l₂ → ∀ {x : LBTerm}, x ∈ l₂ → ∃ y ∈ l₁, R y x
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, hr⟩ := forall₂_mem_right hs h
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- Reference: `csubst_bind_lets_closed` (`ELboxOptsSim.v`). -/
theorem csubst_bindLets_closed {v : LBTerm} : ∀ (args : List LBTerm) (n : Nat) (nas : List BinderName)
    (b : LBTerm) (k : Nat), (∀ a ∈ args, closedn 0 a = true) →
    csubst v k (bindLets n nas args b) = bindLets n nas args (csubst v (k + args.length) b)
  | [], _, _, _, _, _ => by simp [bindLets]
  | a :: args, n, nas, b, k, hc => by
    have hca := hc a (List.mem_cons_self ..)
    simp only [bindLets, EraseProof.csubst, List.length_cons]
    rw [lbLift_closedn n a 0 hca, csubst_closedn v a 0 k hca (Nat.zero_le _),
      csubst_bindLets_closed args (n + 1) nas.tail b (k + 1)
        (fun x hx => hc x (List.mem_cons_of_mem _ hx)),
      show k + 1 + args.length = k + (args.length + 1) by omega]

/-- Reference: `eval_bind_lets` (`ELboxOptsSim.v`). -/
theorem eval_bindLets {L : GlobalDeclarations} (hcl : BodiesClosed L) :
    ∀ {args vs : List LBTerm}, List.Forall₂ (LBEval defaultFlags L) args vs →
    ∀ (n : Nat) (nas : List BinderName) (b r : LBTerm), (∀ a ∈ args, closedn 0 a = true) →
      LBEval defaultFlags L (substl vs.reverse b) r →
      LBEval defaultFlags L (bindLets n nas args b) r
  | _, _, .nil, _, _, _, _, _, e => by simpa [bindLets, substl] using e
  | a :: args, v :: vs, .cons ea eas, n, nas, b, r, hc, e => by
    have hca := hc a (List.mem_cons_self ..)
    have hv := Middle.eval_closed hcl ea hca
    have hcs : ∀ x ∈ args, closedn 0 x = true := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hvs : ∀ x ∈ vs.reverse, closedn 0 x = true := by
      intro x hx
      obtain ⟨y, hy, ex⟩ := forall₂_mem_right eas (List.mem_reverse.mp hx)
      exact Middle.eval_closed hcl ex (hcs y hy)
    simp only [bindLets]
    rw [lbLift_closedn n a 0 hca]
    refine .zeta ea ?_
    rw [csubst_bindLets_closed args (n + 1) nas.tail b 0 hcs, Nat.zero_add]
    refine eval_bindLets hcl eas (n + 1) nas.tail _ r hcs ?_
    have e2 := csubst_substl hv vs.reverse b hvs
    rw [List.length_reverse, ← List.Forall₂.length_eq eas] at e2
    rw [← e2]
    simpa [substl, List.foldl_append] using e

theorem forall₂_drop {R : LBTerm → LBTerm → Prop} : ∀ {l₁ l₂ : List LBTerm},
    List.Forall₂ R l₁ l₂ → ∀ n : Nat, List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | _, _, .nil, _ => by simp
  | _, _, .cons hab hs, 0 => .cons hab hs
  | _, _, .cons _ hs, n + 1 => by simpa using forall₂_drop hs n

theorem csubstB_liftBrs1 (u : LBTerm) : ∀ brs : List (List BinderName × LBTerm),
    csubstB u 0 (liftBrs 1 brs) = brs
  | [] => rfl
  | (ns, b) :: bs => by
    simp only [liftBrs, List.map_cons, csubstB, Nat.zero_add] at *
    rw [Middle.PG.csubst_lift1' u b ns.length]
    have := csubstB_liftBrs1 u bs
    simp only [liftBrs] at this
    rw [this]

theorem csubstB_liftBrsS (u : LBTerm) (m : Nat) : ∀ brs : List (List BinderName × LBTerm),
    csubstB u 0 (liftBrs (m + 1) brs) = liftBrs m brs
  | [] => rfl
  | (ns, b) :: bs => by
    simp only [liftBrs, List.map_cons, csubstB, Nat.zero_add] at *
    rw [Middle.PG.csubst_liftS u m b ns.length]
    have := csubstB_liftBrsS u m bs
    simp only [liftBrs] at this
    rw [this]

theorem substl_case_liftBrs (ip : InductiveId × Nat) : ∀ (ts : List LBTerm) (x : LBTerm)
    (brs : List (List BinderName × LBTerm)),
    substl ts (.case ip x (liftBrs ts.length brs)) = .case ip (substl ts x) brs
  | [], x, brs => by
    simp only [substl, List.foldl_nil, List.length_nil]
    congr 1
    induction brs with
    | nil => rfl
    | cons br bs ih => simp only [liftBrs, List.map_cons, Middle.PG.lbLift_zero] at *; rw [ih]
  | t :: ts, x, brs => by
    simp only [substl, List.foldl_cons, List.length_cons, EraseProof.csubst] at *
    rw [csubstB_liftBrsS]
    exact substl_case_liftBrs ip ts _ brs

theorem substl_case_liftBrs_rep (ip : InductiveId × Nat) (k : Nat) (x : LBTerm)
    (brs : List (List BinderName × LBTerm)) :
    substl (List.replicate k LBTerm.box) (.case ip x (liftBrs k brs)) =
      .case ip (substl (List.replicate k LBTerm.box) x) brs := by
  have := substl_case_liftBrs ip (List.replicate k LBTerm.box) x brs
  rwa [List.length_replicate] at this

theorem substl_proj (p : ProjectionInfo) : ∀ (ts : List LBTerm) (x : LBTerm),
    substl ts (.proj p x) = .proj p (substl ts x)
  | [], _ => rfl
  | t :: ts, x => by
    simp only [substl, List.foldl_cons, EraseProof.csubst] at *
    exact substl_proj p ts _

theorem pushCase_get (ip : InductiveId × Nat) (brs : List (List BinderName × LBTerm)) :
    ∀ {brs1 : List (List BinderName × LBTerm)} {c : Nat} {br : List BinderName × LBTerm},
    brs1[c]? = some br → (pushCase ip brs brs1)[c]? = some (br.1, .case ip br.2 (liftBrs br.1.length brs))
  | [], _, _, h => by simp at h
  | (ns, e) :: bs, 0, br, h => by simp at h; subst h; rfl
  | _ :: bs, c + 1, br, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [pushCase] using pushCase_get ip brs (brs1 := bs) h

theorem pushProj_get (p : ProjectionInfo) :
    ∀ {brs1 : List (List BinderName × LBTerm)} {c : Nat} {br : List BinderName × LBTerm},
    brs1[c]? = some br → (pushProj p brs1)[c]? = some (br.1, .proj p br.2)
  | [], _, _, h => by simp at h
  | (ns, e) :: bs, 0, br, h => by simp at h; subst h; rfl
  | _ :: bs, c + 1, br, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [pushProj] using pushProj_get p (brs1 := bs) h

theorem substl_bvar_high : ∀ (ts : List LBTerm) (m : Nat), substl ts (.bvar (ts.length + m)) = .bvar m
  | [], m => by simp [substl]
  | t :: ts, m => by
    show substl ts (csubst t 0 (.bvar ((t :: ts).length + m))) = .bvar m
    rw [List.length_cons, show ts.length + 1 + m = (ts.length + m) + 1 by omega,
      csubst_bvar_gt t (by omega), Nat.add_sub_cancel]
    exact substl_bvar_high ts m

theorem substl_closed_id : ∀ (ts : List LBTerm) (x : LBTerm), closedn 0 x = true → substl ts x = x
  | [], _, _ => rfl
  | t :: ts, x, h => by
    simp only [substl, List.foldl_cons] at *
    rw [csubst_closedn t x 0 0 h (Nat.le_refl _)]
    exact substl_closed_id ts x h

/-- The field `j` of the bound values. -/
theorem substl_rev_bvar : ∀ (ws : List LBTerm), (∀ w ∈ ws, closedn 0 w = true) → ∀ {j : Nat}
    {w : LBTerm}, ws[j]? = some w → substl ws.reverse (.bvar (ws.length - 1 - j)) = w
  | [], _, _, _, h => by simp at h
  | a :: ws, hc, j, w, h => by
    simp only [List.reverse_cons, substl, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_cons] at *
    cases j with
    | zero =>
      simp at h; subst h
      have e := substl_bvar_high ws.reverse 0
      rw [List.length_reverse, Nat.add_zero] at e
      rw [show ws.length + 1 - 1 - 0 = ws.length by omega]
      unfold substl at e
      rw [e, csubst_bvar_self]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have hj := (List.getElem?_eq_some_iff.mp h).1
      have e := substl_rev_bvar ws (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h
      rw [show ws.length + 1 - 1 - (j + 1) = ws.length - 1 - j by omega]
      unfold substl at e
      rw [e]
      exact csubst_closedn a w 0 0 (hc w (List.mem_cons_of_mem _ (List.mem_of_getElem? h)))
        (Nat.le_refl _)

/-- **The rewrites evaluate as the rewritten term.** Reference: `crw_eval` (`ELboxOptsSim.v:1230`). -/
theorem crw_eval {L : GlobalDeclarations} (hcl : BodiesClosed L) {t u r : LBTerm}
    (hc : closedn 0 t = true) (h : CRW t u) (e : LBEval defaultFlags L t r) :
    LBEval defaultFlags L u r := by
  cases h with
  | @iotaApp ip ind c args brs br hb hl =>
    simp only [closedn, Bool.and_eq_true] at hc
    have hargs := (cl_mkApps.mp hc.1).2
    obtain ⟨D, eD, ec⟩ := eval_case_inv e
    obtain ⟨ys, rfl, eys⟩ := eval_ctorApps args D eD
    obtain ⟨ind₀, pars⟩ := ip
    cases ec with
    | iota _ h₂ _ h₄ _ _ h₇ =>
      obtain e₁ := EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem eD)
      obtain ⟨-, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e₁
      rw [hb] at h₄; cases h₄
      exact eval_bindLets hcl (forall₂_drop eys pars) 0 _ _ r
        (fun a ha => hargs a (List.mem_of_mem_drop ha)) h₇
    | iotaBlock h₁ => cases h₁
    | iotaSing _ h₂ =>
      exact absurd (EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem eD)).symm
        Middle.mkApps_ctor_ne_box
    | atom ha => simp [lbAtom] at ha
  | caseLet =>
    obtain ⟨D, eD, ec⟩ := eval_case_inv e
    cases eD with
    | zeta e₁ e₂ =>
      refine .zeta e₁ ?_
      simp only [EraseProof.csubst]
      rw [csubstB_liftBrs1]
      exact eval_case_scrut e₂ ec
    | atom ha => simp [lbAtom] at ha
  | caseCase =>
    obtain ⟨D, eD, ec⟩ := eval_case_inv e
    cases eD with
    | iota h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      refine .iota h₁ h₂ h₃ (pushCase_get _ _ h₄) h₅ h₆ ?_
      simp only [iotaRed]
      rw [← h₆, ← List.length_reverse, substl_case_liftBrs]
      exact eval_case_scrut h₇ ec
    | iotaBlock h₁ => cases h₁
    | iotaSing h₁ h₂ h₃ h₄ h₅ =>
      subst h₄
      refine .iotaSing h₁ h₂ h₃ rfl ?_
      rw [substl_case_liftBrs_rep]
      exact eval_case_scrut h₅ ec
    | atom ha => simp [lbAtom] at ha
  | @projApp p ind args hlt =>
    simp only [closedn] at hc
    have hargs := (cl_mkApps.mp hc).2
    obtain ⟨D, eD, ep⟩ := eval_proj_inv e
    obtain ⟨ys, rfl, eys⟩ := eval_ctorApps args D eD
    cases ep with
    | proj _ h₂ _ _ h₅ h₆ =>
      obtain e₁ := EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem eD)
      obtain ⟨-, -, hys⟩ := Middle.PG.mkApps_ctor_inj e₁
      rw [hys] at h₅
      refine eval_bindLets hcl (forall₂_drop eys p.paramCount) 0 _ _ r
        (fun a ha => hargs a (List.mem_of_mem_drop ha)) ?_
      have hlen : (args.drop p.paramCount).length = (ys.drop p.paramCount).length := by
        simp [List.Forall₂.length_eq eys]
      have hys : ∀ w ∈ ys.drop p.paramCount, closedn 0 w = true := by
        intro w hw
        obtain ⟨y, hy, ew⟩ := forall₂_mem_right (forall₂_drop eys p.paramCount) hw
        exact Middle.eval_closed hcl ew (hargs y (List.mem_of_mem_drop hy))
      rw [hlen, substl_rev_bvar _ hys (by rw [List.getElem?_drop]; exact h₅)]
      exact h₆
    | projBlock h₁ => cases h₁
    | projProp _ h₂ =>
      exact absurd (EraseProof.Test.LBEval.deterministic h₂ (LBEval.idem eD)).symm
        Middle.mkApps_ctor_ne_box
    | atom ha => simp [lbAtom] at ha
  | projLet =>
    obtain ⟨D, eD, ep⟩ := eval_proj_inv e
    cases eD with
    | zeta e₁ e₂ =>
      refine .zeta e₁ ?_
      simp only [EraseProof.csubst]
      exact eval_proj_scrut e₂ ep
    | atom ha => simp [lbAtom] at ha
  | projCase =>
    obtain ⟨D, eD, ep⟩ := eval_proj_inv e
    cases eD with
    | iota h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      refine .iota h₁ h₂ h₃ (pushProj_get _ h₄) h₅ h₆ ?_
      simp only [iotaRed]
      rw [substl_proj]
      exact eval_proj_scrut h₇ ep
    | iotaBlock h₁ => cases h₁
    | iotaSing h₁ h₂ h₃ h₄ h₅ =>
      subst h₄
      refine .iotaSing h₁ h₂ h₃ rfl ?_
      rw [substl_proj]
      exact eval_proj_scrut h₅ ep
    | atom ha => simp [lbAtom] at ha

/-! ## The simulation -/

/-- `G` from `Gs` for one source evaluation. Reference: `sim_lift`. -/
theorem sim_lift {t v : LBTerm} (h : LBEval defaultFlags lenv t v)
    (hs : closedn 0 t = true → ∀ {u : LBTerm}, Gs lenv lenv' t u →
      ∃ v', LBEval defaultFlags lenv' u v' ∧ Gv lenv lenv' v v')
    (hc : closedn 0 t = true) : ∀ {u : LBTerm}, G lenv lenv' t u →
      ∃ v', LBEval defaultFlags lenv' u v' ∧ Gv lenv lenv' v v'
  | _, .s g => hs hc g
  | _, .fold hl hb _ g => by
    obtain ⟨v', e, gv⟩ := sim_lift h hs hc g
    exact ⟨v', .delta hl hb e, gv⟩
  | _, .val _ _ e₁ e₂ gv => by
    obtain rfl := EraseProof.Test.LBEval.deterministic h e₁
    exact ⟨_, e₂, gv⟩

/-- **The forward simulation of `Gs`.** Reference: `G_simulation_s` (`ESpecRel.v:465`). -/
theorem G_simulation_s (hcl : BodiesClosed lenv) (hcl' : BodiesClosed lenv') (hE : GEnv lenv lenv')
    {t v : LBTerm} (h : LBEval defaultFlags lenv t v) : closedn 0 t = true →
      ∀ {u : LBTerm}, Gs lenv lenv' t u →
      ∃ v', LBEval defaultFlags lenv' u v' ∧ Gv lenv lenv' v v' := by
  induction h using LBEval.ind with
  | @box f a a₁ h₁ h₂ ih₁ ih₂ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, gf⟩ := sim_lift h₁ ih₁ hc.1 hf
      obtain ⟨a'', ea, -⟩ := sim_lift h₂ ih₂ hc.2 ha
      rw [Gv.box_inv gf] at ef
      exact ⟨.box, .box ef ea, .box⟩
    | beta hf ha =>
      obtain ⟨f'', ef, gf⟩ := sim_lift h₁ ih₁ hc.1 hf
      rw [Middle.eval_lambda ef] at gf; cases gf
    | fixUnfold hf _ _ _ =>
      obtain ⟨f'', ef, gf⟩ := sim_lift h₁ ih₁ hc.1 hf
      rw [Middle.eval_fixT ef] at gf; cases gf
  | @beta f na b a a₁ res h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := Middle.eval_closed hcl h₂ hc.2
    have hfc := Middle.eval_closed hcl h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, gf⟩ := sim_lift h₁ ih₁ hc.1 hf
      obtain ⟨a'', ea, ga⟩ := sim_lift h₂ ih₂ hc.2 ha
      obtain ⟨b'', rfl, gb⟩ := Gv.lambda_inv gf
      have ha'c := G.closedn ha 0 hc.2
      have ha''c := Middle.eval_closed hcl' ea ha'c
      obtain ⟨r, er, gr⟩ := sim_lift h₃ ih₃ hbc (G.csubst hac ha''c (Gv.toG ga) gb 0)
      exact ⟨r, .beta ef ea er, gr⟩
    | @beta _ _ _ b' a' hf ha =>
      obtain ⟨f'', ef, gf⟩ := sim_lift h₁ ih₁ hc.1 hf
      rw [Middle.eval_lambda ef] at gf
      obtain ⟨b'', e, gb⟩ := Gv.lambda_inv gf
      cases e
      obtain ⟨a'', ea, ga⟩ := sim_lift h₂ ih₂ hc.2 ha
      have ha'c := G.closedn ha 0 hc.2
      have gva : G lenv lenv' a₁ a' := .val hac ha'c (LBEval.idem h₂) ea ga
      rw [Middle.subst_closed ha'c]
      exact sim_lift h₃ ih₃ hbc (G.csubst hac ha'c gva gb 0)
    | fixUnfold hf _ _ _ =>
      obtain ⟨f'', ef, gf⟩ := sim_lift h₁ ih₁ hc.1 hf
      rw [Middle.eval_fixT ef] at gf; cases gf
  | @zeta b0 b0' b1 res na h₁ h₂ ih₁ ih₂ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := Middle.eval_closed hcl h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    cases hs with
    | letIn hv hb =>
      obtain ⟨b'', eb, gb⟩ := sim_lift h₁ ih₁ hc.1 hv
      have hv'c := G.closedn hv 0 hc.1
      have hb''c := Middle.eval_closed hcl' eb hv'c
      obtain ⟨r, er, gr⟩ := sim_lift h₂ ih₂ hsc (G.csubst hbc hb''c (Gv.toG gb) hb 0)
      exact ⟨r, .zeta eb er, gr⟩
    | @zeta _ _ _ v' b' hv hb =>
      obtain ⟨b'', eb, gb⟩ := sim_lift h₁ ih₁ hc.1 hv
      have hv'c := G.closedn hv 0 hc.1
      have gvb : G lenv lenv' b0' v' := .val hbc hv'c (LBEval.idem h₁) eb gb
      rw [Middle.subst_closed hv'c]
      exact sim_lift h₂ ih₂ hsc (G.csubst hbc hv'c gvb hb 0)
  | @iota discr ind c args pars cdecl brs br res _ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := Middle.eval_closed hcl h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hargs : ∀ t ∈ (args.drop pars).reverse, closedn 0 t = true := fun t ht =>
      hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl _ _ _ hargs
      rw [List.length_reverse, h₆, Nat.zero_add]
      simpa using cl_getB hc.2 h₄
    have hC : ∀ {d' : LBTerm} {brs' : List (List BinderName × LBTerm)}, G lenv lenv' discr d' →
        GB lenv lenv' brs brs' →
        ∃ v', LBEval defaultFlags lenv' (.case (ind, pars) d' brs') v' ∧ Gv lenv lenv' res v' := by
      intro d' brs' hd' hbs
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc.1 hd'
      obtain ⟨as', rfl, gas⟩ := Gv.ctorApps_inv gD
      obtain ⟨b', hb', gb'⟩ := hbs.get h₄
      have hd'c := G.closedn hd' 0 hc.1
      have hD := cl_mkApps.mp (Middle.eval_closed hcl' eD hd'c)
      have hsi : G lenv lenv' (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        G.substl (GvL.toGL_reverse_drop gas pars) hargs
          (fun t ht => hD.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))) gb'
      obtain ⟨r, er, gr⟩ := sim_lift h₇ ih₂ hic hsi
      refine ⟨r, .iota rfl eD (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb' ?_ ?_ er, gr⟩
      · rw [← GvL.length gas]; exact h₅
      · rw [← GvL.length (GvL.drop gas pars)]; exact h₆
    cases hs with
    | case hd' hbs => exact hC hd' hbs
    | crw hd' hbs hcrw =>
      obtain ⟨r, er, gr⟩ := hC hd' hbs
      refine ⟨r, crw_eval hcl' ?_ hcrw er, gr⟩
      simp only [closedn, Bool.and_eq_true]
      exact ⟨G.closedn hd' 0 hc.1, GB.closedn hbs 0 hc.2⟩
    | @iota _ _ _ _ i c' cargs' brs' br' hd' hbs hb' hl =>
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc.1 hd'
      obtain ⟨vs, rfl, evs⟩ := eval_ctorApps cargs' D eD
      obtain ⟨as', e, gas⟩ := Gv.ctorApps_inv gD
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      obtain ⟨b', hb'', gb'⟩ := hbs.get h₄
      rw [hb'] at hb''
      cases hb''
      have hd'c := G.closedn hd' 0 hc.1
      have hcargs := (cl_mkApps.mp hd'c).2
      have gl := GL.of_vals hd.2 hcargs (eval_ctor_args args h₂) evs gas
      have hcd : ∀ a ∈ cargs'.drop pars, closedn 0 a = true := fun a ha =>
        hcargs a (List.mem_of_mem_drop ha)
      rw [substArgs_closed _ _ hcd]
      exact sim_lift h₇ ih₂ hic (G.substl (GL.reverse (GL.drop gl pars)) hargs
        (fun t ht => hcd t (List.mem_reverse.mp ht)) gb')
  | iotaBlock h₁ => intro _ _ _; cases h₁
  | @iotaSing discr ind pars brs n f res _ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc u hs
    subst h₄
    simp only [closedn, closednB, Bool.and_eq_true] at hc
    have hfc : closedn (0 + n.length) f = true := hc.2.1
    have hbox : ∀ t ∈ List.replicate n.length LBTerm.box, closedn 0 t = true := by
      intro t ht; rw [List.eq_of_mem_replicate ht]; rfl
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true :=
      closedn_substl _ _ _ hbox (by simpa using hfc)
    have hC : ∀ {d' : LBTerm} {brs' : List (List BinderName × LBTerm)}, G lenv lenv' discr d' →
        GB lenv lenv' [(n, f)] brs' →
        ∃ v', LBEval defaultFlags lenv' (.case (ind, pars) d' brs') v' ∧ Gv lenv lenv' res v' := by
      intro d' brs' hd' hbs
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc.1 hd'
      rw [Gv.box_inv gD] at eD
      cases hbs with
      | cons hf hnil =>
        cases hnil
        obtain ⟨r, er, gr⟩ := sim_lift h₅ ih₂ hsc (G.substl (GL.refl _) hbox hbox hf)
        exact ⟨r, .iotaSing rfl eD (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, gr⟩
    cases hs with
    | case hd' hbs => exact hC hd' hbs
    | crw hd' hbs hcrw =>
      obtain ⟨r, er, gr⟩ := hC hd' hbs
      refine ⟨r, crw_eval hcl' ?_ hcrw er, gr⟩
      simp only [closedn, Bool.and_eq_true]
      exact ⟨G.closedn hd' 0 hc.1, GB.closedn hbs 0 (by simpa [closednB] using hfc)⟩
    | iota hd' _ _ _ =>
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc.1 hd'
      obtain ⟨vs, rfl, -⟩ := eval_ctorApps _ D eD
      exact absurd (Gv.box_inv gD) Middle.mkApps_ctor_ne_box
  | @fix f mfix idx argsv a av fn res _ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfv := cl_mkApps.mp (Middle.eval_closed hcl h₂ hc.1)
    have hav := Middle.eval_closed hcl h₃ hc.2
    have hfn := cl_cunfoldFix hfv.1 h₄
    have hrc : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]; exact ⟨cl_mkApps.mpr ⟨hfn, hfv.2⟩, hav⟩
    cases hs with
    | app hf ha =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₂ ih₁ hc.1 hf
      obtain ⟨mfix', as', rfl, gd, gas⟩ := Gv.fixApps_inv gF
      obtain ⟨A, eA, gA⟩ := sim_lift h₃ ih₂ hc.2 ha
      have hF := cl_mkApps.mp (Middle.eval_closed hcl' eF (G.closedn hf 0 hc.1))
      obtain ⟨fn', hu', gfn⟩ := cunfoldFix_G gd (by simpa [closedn] using hfv.1)
        (by simpa [closedn] using hF.1) h₄
      obtain ⟨r, er, gr⟩ := sim_lift h₅ ih₃ hrc
        (.s (.app (G.mkApps (GvL.toGL gas) gfn) (Gv.toG gA)))
      exact ⟨r, .fix rfl eF eA (by rw [← GvL.length gas]; exact hu') er, gr⟩
    | beta hf _ =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₂ ih₁ hc.1 hf
      rw [Middle.eval_lambda eF] at gF
      obtain ⟨_, _, e, _, _⟩ := Gv.fixApps_inv gF
      exact absurd e Middle.mkApps_fix_ne_lambda.symm
    | @fixUnfold _ _ mfix' _ fn' a' hf hcl₀ hu ha =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₂ ih₁ hc.1 hf
      rw [Middle.eval_fixT eF] at gF
      obtain ⟨mfix'', as', e, gd, gas⟩ := Gv.fixApps_inv gF
      cases as' using List.reverseRecOn with
      | nil =>
        cases e
        cases gas
        obtain ⟨fn'', hu'', gfn⟩ := cunfoldFix_G gd (by simpa [closedn] using hfv.1)
          (by simpa [closedn] using hcl₀) h₄
        rw [hu] at hu''
        cases hu''
        obtain ⟨A, eA, gA⟩ := sim_lift h₃ ih₂ hc.2 ha
        have ga : G lenv lenv' av a' := .val hav (G.closedn ha 0 hc.2) (LBEval.idem h₃) eA gA
        exact sim_lift h₅ ih₃ hrc (.s (.app gfn ga))
      | append_singleton _ _ _ => rw [Middle.mkApps_snoc'] at e; cases e
  | @fixValue f mfix idx argsv a av narg fn _ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfv := cl_mkApps.mp (Middle.eval_closed hcl h₂ hc.1)
    cases hs with
    | app hf ha =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₂ ih₁ hc.1 hf
      obtain ⟨mfix', as', rfl, gd, gas⟩ := Gv.fixApps_inv gF
      obtain ⟨A, eA, gA⟩ := sim_lift h₃ ih₂ hc.2 ha
      have hF := cl_mkApps.mp (Middle.eval_closed hcl' eF (G.closedn hf 0 hc.1))
      obtain ⟨fn', hu', -⟩ := cunfoldFix_G gd (by simpa [closedn] using hfv.1)
        (by simpa [closedn] using hF.1) h₄
      exact ⟨_, .fixValue rfl eF eA hu' (by rw [← GvL.length gas]; exact h₅),
        .app (Gv.mkApps gas (.fix gd)) gA⟩
    | beta hf _ =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₂ ih₁ hc.1 hf
      rw [Middle.eval_lambda eF] at gF
      obtain ⟨_, _, e, _, _⟩ := Gv.fixApps_inv gF
      exact absurd e Middle.mkApps_fix_ne_lambda.symm
    | @fixUnfold _ _ mfix' _ fn' a' hf hcl₀ hu ha =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₂ ih₁ hc.1 hf
      rw [Middle.eval_fixT eF] at gF
      obtain ⟨mfix'', as', e, gd, gas⟩ := Gv.fixApps_inv gF
      cases as' using List.reverseRecOn with
      | nil =>
        cases e
        cases gas
        obtain ⟨fn'', hu'', -⟩ := cunfoldFix_G gd (by simpa [closedn] using hfv.1)
          (by simpa [closedn] using hcl₀) h₄
        rw [hu] at hu''
        cases hu''
        simp at h₅
      | append_singleton _ _ _ => rw [Middle.mkApps_snoc'] at e; cases e
  | fix' h₁ => intro _ _ _; cases h₁
  | @delta c decl body res h₁ h₂ h₃ ih =>
    intro _ u hs
    have hbc := hcl _ _ _ h₁ h₂
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', gb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, gr⟩ := sim_lift h₃ ih hbc gb
      exact ⟨r, .delta hl' hb' er, gr⟩
    | unfold hl hb _ g =>
      rw [h₁] at hl; cases hl
      rw [h₂] at hb; cases hb
      exact sim_lift h₃ ih hbc g
  | @proj discr args cdecl a res p _ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc u hs
    simp only [closedn] at hc
    have hd := cl_mkApps.mp (Middle.eval_closed hcl h₂ hc)
    have hac := hd.2 _ (List.mem_of_getElem? h₅)
    have hC : ∀ {d' : LBTerm}, G lenv lenv' discr d' →
        ∃ v', LBEval defaultFlags lenv' (.proj p d') v' ∧ Gv lenv lenv' res v' := by
      intro d' hu
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc hu
      obtain ⟨as', rfl, gas⟩ := Gv.ctorApps_inv gD
      obtain ⟨a', ha', ga⟩ := gas.get h₅
      obtain ⟨r, er, gr⟩ := sim_lift h₆ ih₂ hac (Gv.toG ga)
      exact ⟨r, .proj rfl eD (by rw [hE.ctorIsPropParsDecl]; exact h₃)
        (by rw [← GvL.length gas]; exact h₄) ha' er, gr⟩
    cases hs with
    | proj hu => exact hC hu
    | crwP hd' hcrw =>
      obtain ⟨r, er, gr⟩ := hC hd'
      exact ⟨r, crw_eval hcl' (by simp only [closedn]; exact G.closedn hd' 0 hc) hcrw er, gr⟩
    | @projIota _ _ i cargs' a' hd' ha' =>
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc hd'
      obtain ⟨vs, rfl, evs⟩ := eval_ctorApps cargs' D eD
      obtain ⟨as', e, gas⟩ := Gv.ctorApps_inv gD
      obtain ⟨rfl, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      have hcargs := (cl_mkApps.mp (G.closedn hd' 0 hc)).2
      have gl := GL.of_vals hd.2 hcargs (eval_ctor_args _ h₂) evs gas
      obtain ⟨a₀, ha₀, ga₀⟩ := gl.get h₅
      rw [ha'] at ha₀
      cases ha₀
      exact sim_lift h₆ ih₂ hac ga₀
  | projBlock h₁ => intro _ _ _; cases h₁
  | @projProp discr p _ h₂ h₃ ih₁ =>
    intro hc u hs
    simp only [closedn] at hc
    have hC : ∀ {d' : LBTerm}, G lenv lenv' discr d' →
        ∃ v', LBEval defaultFlags lenv' (.proj p d') v' ∧ Gv lenv lenv' .box v' := by
      intro d' hu
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc hu
      rw [Gv.box_inv gD] at eD
      exact ⟨.box, .projProp rfl eD (by rw [hE.indIsPropAndPars]; exact h₃), .box⟩
    cases hs with
    | proj hu => exact hC hu
    | crwP hd' hcrw =>
      obtain ⟨r, er, gr⟩ := hC hd'
      exact ⟨r, crw_eval hcl' (by simp only [closedn]; exact G.closedn hd' 0 hc) hcrw er, gr⟩
    | projIota hd' _ =>
      obtain ⟨D, eD, gD⟩ := sim_lift h₂ ih₁ hc hd'
      obtain ⟨vs, rfl, -⟩ := eval_ctorApps _ D eD
      exact absurd (Gv.box_inv gD) Middle.mkApps_ctor_ne_box
  | @construct ind c mdecl idecl cdecl f args a a₁ _ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf ha =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₃ ih₁ hc.1 hf
      obtain ⟨as', rfl, gas⟩ := Gv.ctorApps_inv gF
      obtain ⟨A, eA, gA⟩ := sim_lift h₅ ih₂ hc.2 ha
      exact ⟨_, .construct rfl (by rw [hE.ctor]; exact h₂) eF (by rw [← GvL.length gas]; exact h₄) eA,
        .app (Gv.mkApps gas (.construct .nil)) gA⟩
    | beta hf _ =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₃ ih₁ hc.1 hf
      rw [Middle.eval_lambda eF] at gF
      obtain ⟨_, e, _⟩ := Gv.ctorApps_inv gF
      exact absurd e.symm Middle.mkApps_ctor_ne_lambda
    | fixUnfold hf _ _ _ =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₃ ih₁ hc.1 hf
      rw [Middle.eval_fixT eF] at gF
      obtain ⟨_, e, _⟩ := Gv.ctorApps_inv gF
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
  | constructBlock h₁ => intro _ _ _; cases h₁
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc u hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf ha =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₁ ih₁ hc.1 hf
      obtain ⟨A, eA, gA⟩ := sim_lift h₃ ih₂ hc.2 ha
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Gv.flags gF
      have h₂' := h₂
      rw [e1, e2, e3, e4, e5, e6] at h₂'
      exact ⟨_, .appCong eF h₂' eA, .app gF gA⟩
    | beta hf _ =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₁ ih₁ hc.1 hf
      rw [Middle.eval_lambda eF] at gF
      obtain ⟨_, rfl, _⟩ := Gv.inv_lambda gF
      simp [isLambdaT] at h₂
    | fixUnfold hf _ _ _ =>
      obtain ⟨F, eF, gF⟩ := sim_lift h₁ ih₁ hc.1 hf
      rw [Middle.eval_fixT eF] at gF
      obtain ⟨_, rfl, _⟩ := Gv.inv_fix gF
      simp [isFixApp, isFixT, EraseProof.headOf, defaultFlags] at h₂
  | prim =>
    intro _ u hs
    cases hs
    exact ⟨_, .prim, .prim _⟩
  | @atom t h₁ =>
    intro _ u hs
    cases hs with
    | box => exact ⟨_, .atom rfl, .box⟩
    | lambda hb => exact ⟨_, .atom rfl, .lambda hb⟩
    | fix hds => exact ⟨_, .atom rfl, .fix hds⟩
    | construct has =>
      cases has with
      | nil => exact ⟨_, .atom (by rw [hE.lbAtom]; exact h₁), .construct .nil⟩
      | cons => simp [lbAtom] at h₁
    | _ => simp [lbAtom] at h₁

/-- **The simulation of `G`.** Reference: `G_simulation` (`ESpecRel.v:657`). -/
theorem G_simulation (hcl : BodiesClosed lenv) (hcl' : BodiesClosed lenv') (hE : GEnv lenv lenv')
    {t u v : LBTerm} (hc : closedn 0 t = true) (hG : G lenv lenv' t u)
    (h : LBEval defaultFlags lenv t v) :
    ∃ v', LBEval defaultFlags lenv' u v' ∧ Gv lenv lenv' v v' :=
  sim_lift h (G_simulation_s hcl hcl' hE h) hc hG

end Middle.InstSpec
