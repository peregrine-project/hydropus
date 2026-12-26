import Middle.Peregrine.PEval
import Middle.Shrink.Pass

/-!
# Lemmas for the removal of constructor parameters

The removal of parameters (MetaRocq's `ERemoveParams`, and the constructor part of MetaRocq's
`dearg`) turns `C p₁ … pₙ a₁ … aₘ`, where `n` is the number of parameters of the inductive, into
`C a₁ … aₘ`. This file defines `nparsOf lenv i`, the number of parameters of the inductive `i`,
and proves facts about constructor spines `C x₁ … xₖ`: closedness, closed substitution, injectivity
(`mkApps_ctor_inj`), their head, and that they differ from fixpoint applications.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace Middle.PG

open Middle (HSame HSame.refl HSame.app HSame.mkApps_fix HSame.mkApps_ctor BodiesClosed
  eval_closed eval_lambda eval_fixT eval_boxT eval_primT eval_ctor0 mkApps_fix_ne_lambda
  mkApps_ctor_ne_lambda mkApps_snoc')

/-- The number of parameters of an inductive (`0` when it is not declared). -/
def nparsOf (lenv : GlobalDeclarations) (i : InductiveId) : Nat :=
  match lookupInd lenv i with
  | some (mib, _) => mib.npars
  | none => 0

mutual
/-- Parameters removed (see the module docstring). -/
inductive DP (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : DP lenv lenv' .box .box
  | bvar (n : Nat) : DP lenv lenv' (.bvar n) (.bvar n)
  | fvar (x : FVarId) : DP lenv lenv' (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : DP lenv lenv' b b' →
      DP lenv lenv' (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : DP lenv lenv' b b' → DP lenv lenv' c c' →
      DP lenv lenv' (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : DP lenv lenv' f f' → DP lenv lenv' a a' →
      DP lenv lenv' (.app f a) (.app f' a')
  | const (kn : Kername) : DP lenv lenv' (.const kn) (.const kn)
  | ctorApp {i : InductiveId} {c : Nat} {ps as as' : List LBTerm} : nparsOf lenv i = ps.length →
      DPL lenv lenv' as as' →
      DP lenv lenv' (mkApps (.construct i c []) (ps ++ as)) (mkApps (.construct i c []) as')
  | caseP {ind : InductiveId} {pars : Nat} {d d' : LBTerm}
      {bs bs' : List (List BinderName × LBTerm)} : nparsOf lenv ind = pars →
      DP lenv lenv' d d' → DPB lenv lenv' bs bs' →
      DP lenv lenv' (.case (ind, pars) d bs) (.case (ind, 0) d' bs')
  | projP {p : ProjectionInfo} {d d' : LBTerm} : nparsOf lenv p.indType = p.paramCount →
      DP lenv lenv' d d' → DP lenv lenv' (.proj p d) (.proj { p with paramCount := 0 } d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : DPD lenv lenv' ds ds' →
      DP lenv lenv' (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : DP lenv lenv' (.prim p) (.prim p)
/-- `DP` on argument lists. -/
inductive DPL (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : DPL lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : DP lenv lenv' a a' → DPL lenv lenv' as as' →
      DPL lenv lenv' (a :: as) (a' :: as')
/-- `DP` on case branches. -/
inductive DPB (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : DPB lenv lenv' [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      DP lenv lenv' b b' → DPB lenv lenv' bs bs' → DPB lenv lenv' ((ns, b) :: bs) ((ns, b') :: bs')
/-- `DP` on fixpoint bodies. -/
inductive DPD (lenv lenv' : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : DPD lenv lenv' [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      DP lenv lenv' b b' → DPD lenv lenv' ds ds' →
      DPD lenv lenv' (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end


variable {lenv lenv' : GlobalDeclarations}

/-! ## The target environment -/

/-- The inductive declarations without parameters. -/
def noPars (mib : MutualInductiveBody) : MutualInductiveBody := { mib with npars := 0 }

/-- The target environment: related constant bodies, the inductives without parameters. -/
structure DPEnv (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ DP lenv lenv' b b'
  ind : ∀ i, lookupInd lenv' i = (lookupInd lenv i).map fun x => (noPars x.1, x.2)

theorem DPEnv.ctor (hE : DPEnv lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = (lookupCtor lenv i c).map fun x => (noPars x.1, x.2.1, x.2.2) := by
  simp only [lookupCtor, hE.ind i]
  cases lookupInd lenv i with
  | none => rfl
  | some x =>
    obtain ⟨mib, oib⟩ := x
    cases e : oib.ctors[c]? <;> simp [e, noPars]

theorem DPEnv.ctorIsPropParsDecl (hE : DPEnv lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c =
      (EraseProof.ctorIsPropParsDecl lenv i c).map fun x => (x.1, 0, x.2.2) := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]
  cases lookupCtor lenv i c <;> rfl

theorem DPEnv.indIsPropAndPars (hE : DPEnv lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i =
      (EraseProof.indIsPropAndPars lenv i).map fun x => (x.1, 0) := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]
  cases lookupInd lenv i <;> rfl

theorem DPEnv.lbAtom (hE : DPEnv lenv lenv') (fl : WcbvFlags) (t : LBTerm) :
    EraseProof.lbAtom fl lenv' t = EraseProof.lbAtom fl lenv t := by
  cases t <;> simp only [EraseProof.lbAtom]
  rename_i ind c args
  cases args <;> simp only [hE.ctor]
  cases lookupCtor lenv ind c <;> rfl

theorem nparsOf_ctor {i : InductiveId} {c : Nat} {mdecl : MutualInductiveBody}
    {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (h : lookupCtor lenv i c = some (mdecl, idecl, cdecl)) : nparsOf lenv i = mdecl.npars := by
  unfold lookupCtor at h
  unfold nparsOf
  cases e : lookupInd lenv i with
  | none => rw [e] at h; cases h
  | some x =>
    rw [e] at h
    obtain ⟨mib, oib⟩ := x
    cases e2 : oib.ctors[c]? <;> simp_all

theorem nparsOf_ctorDecl {i : InductiveId} {c : Nat} {b : Bool} {pars : Nat}
    {cdecl : ConstructorBody} (h : EraseProof.ctorIsPropParsDecl lenv i c = some (b, pars, cdecl)) :
    nparsOf lenv i = pars := by
  simp only [EraseProof.ctorIsPropParsDecl, Option.map_eq_some_iff] at h
  obtain ⟨⟨mib, oib, cb⟩, hl, he⟩ := h
  simp only [Prod.mk.injEq] at he
  rw [nparsOf_ctor hl, he.2.1]

/-! ## Lists -/

theorem DPL.length {as as' : List LBTerm} (h : DPL lenv lenv' as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ h' => simp [ih h']

theorem DPD.length {ds ds' : List (@FixDef LBTerm)} (h : DPD lenv lenv' ds ds') :
    ds.length = ds'.length := by
  induction ds generalizing ds' with
  | nil => cases h; rfl
  | cons d ds ih => cases h with | cons _ h' => simp [ih h']

theorem DPL.append : ∀ {as as' bs bs' : List LBTerm}, DPL lenv lenv' as as' →
    DPL lenv lenv' bs bs' → DPL lenv lenv' (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (DPL.append h h')

theorem DPL.reverse : ∀ {as as' : List LBTerm}, DPL lenv lenv' as as' →
    DPL lenv lenv' as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (DPL.reverse h).append (.cons ha .nil)

theorem DPL.get {as as' : List LBTerm} (h : DPL lenv lenv' as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ DP lenv lenv' a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem DPB.get {bs bs' : List (List BinderName × LBTerm)} (h : DPB lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ b', bs'[i]? = some (br.1, b') ∧ DP lenv lenv' br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem DPD.get {ds ds' : List (@FixDef LBTerm)} (h : DPD lenv lenv' ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ DP lenv lenv' d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

/-! ## Closedness -/

theorem closednL_append {k : Nat} : ∀ {as bs : List LBTerm},
    closednL k (as ++ bs) = (closednL k as && closednL k bs)
  | [], _ => by simp [closednL]
  | a :: as, bs => by simp only [List.cons_append, closednL, closednL_append, Bool.and_assoc]

theorem closedn_mkApps_ctor {k : Nat} {i : InductiveId} {c : Nat} {as : List LBTerm} :
    closedn k (mkApps (.construct i c []) as) = closednL k as := by
  induction as using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih =>
    rw [mkApps_snoc']
    simp only [EraseProof.closedn, ih, closednL_append, closednL, Bool.and_true]

mutual
theorem DP.closedn {t t' : LBTerm} : DP lenv lenv' t t' → ∀ k, closedn k t = true →
    closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda hb, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact DP.closedn hb _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨DP.closedn hb _ h.1, DP.closedn hc _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨DP.closedn hf _ h.1, DP.closedn ha _ h.2⟩
  | .const _, _, h => h
  | .ctorApp _ has, k, h => by
    rw [closedn_mkApps_ctor, closednL_append, Bool.and_eq_true] at h
    rw [closedn_mkApps_ctor]
    exact DPL.closedn has _ h.2
  | .caseP _ hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨DP.closedn hd _ h.1, DPB.closedn hbs _ h.2⟩
  | .projP _ hd, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact DP.closedn hd _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← DPD.length hds]; exact DPD.closedn hds _ h
  | .prim _, _, h => h
theorem DPL.closedn {as as' : List LBTerm} : DPL lenv lenv' as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨DP.closedn ha _ h.1, DPL.closedn has _ h.2⟩
theorem DPB.closedn {bs bs' : List (List BinderName × LBTerm)} : DPB lenv lenv' bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨DP.closedn hb _ h.1, DPB.closedn hbs _ h.2⟩
theorem DPD.closedn {ds ds' : List (@FixDef LBTerm)} : DPD lenv lenv' ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨DP.closedn hb _ h.1, DPD.closedn hds _ h.2⟩
end

/-! ## Closed substitution -/

theorem csubstL_append (u : LBTerm) (k : Nat) : ∀ (as bs : List LBTerm),
    csubstL u k (as ++ bs) = csubstL u k as ++ csubstL u k bs
  | [], _ => rfl
  | a :: as, bs => by simp only [List.cons_append, csubstL, csubstL_append u k as bs]

theorem csubstL_length (u : LBTerm) (k : Nat) : ∀ (as : List LBTerm), (csubstL u k as).length = as.length
  | [] => rfl
  | a :: as => by simp [csubstL, csubstL_length u k as]

theorem csubst_mkApps_ctor (u : LBTerm) (k : Nat) {i : InductiveId} {c : Nat} :
    ∀ (as : List LBTerm), csubst u k (mkApps (.construct i c []) as) =
      mkApps (.construct i c []) (csubstL u k as) := by
  intro as
  induction as using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih =>
    rw [mkApps_snoc', csubstL_append]
    simp only [csubstL]
    rw [mkApps_snoc']
    simp only [EraseProof.csubst, ih]

mutual
theorem DP.csubst {u u' : LBTerm} (huu : DP lenv lenv' u u') {t t' : LBTerm} :
    DP lenv lenv' t t' → ∀ k, DP lenv lenv' (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb, k => .lambda (DP.csubst huu hb (k + 1))
  | .letIn hb hc, k => .letIn (DP.csubst huu hb k) (DP.csubst huu hc (k + 1))
  | .app hf ha, k => .app (DP.csubst huu hf k) (DP.csubst huu ha k)
  | .const kn, _ => .const kn
  | @DP.ctorApp _ _ i c ps as as' hn has, k => by
    rw [csubst_mkApps_ctor, csubst_mkApps_ctor, csubstL_append]
    exact .ctorApp (by rw [csubstL_length]; exact hn) (DPL.csubst huu has k)
  | .caseP hn hd hbs, k => .caseP hn (DP.csubst huu hd k) (DPB.csubst huu hbs k)
  | .projP hn hd, k => .projP hn (DP.csubst huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← DPD.length hds]
    exact .fix (DPD.csubst huu hds _)
  | .prim p, _ => .prim p
theorem DPL.csubst {u u' : LBTerm} (huu : DP lenv lenv' u u') {as as' : List LBTerm} :
    DPL lenv lenv' as as' → ∀ k, DPL lenv lenv' (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (DP.csubst huu ha k) (DPL.csubst huu has k)
theorem DPB.csubst {u u' : LBTerm} (huu : DP lenv lenv' u u')
    {bs bs' : List (List BinderName × LBTerm)} :
    DPB lenv lenv' bs bs' → ∀ k, DPB lenv lenv' (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (DP.csubst huu hb _) (DPB.csubst huu hbs k)
theorem DPD.csubst {u u' : LBTerm} (huu : DP lenv lenv' u u') {ds ds' : List (@FixDef LBTerm)} :
    DPD lenv lenv' ds ds' → ∀ k, DPD lenv lenv' (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (DP.csubst huu hb k) (DPD.csubst huu hds k)
end

theorem DP.substl : ∀ {us us' : List LBTerm}, DPL lenv lenv' us us' →
    ∀ {t t' : LBTerm}, DP lenv lenv' t t' →
      DP lenv lenv' (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, .cons hu hus, _, _, h => DP.substl hus (DP.csubst hu h 0)

theorem DP.mkApps : ∀ {as as' : List LBTerm}, DPL lenv lenv' as as' → ∀ {f f' : LBTerm},
    DP lenv lenv' f f' → DP lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => DP.mkApps h (.app hf ha)


/-! ## Constructor spines -/

theorem mkApps_ctor_inj {i i' : InductiveId} {c c' : Nat} : ∀ {xs ys : List LBTerm},
    mkApps (.construct i c []) xs = mkApps (.construct i' c' []) ys → i = i' ∧ c = c' ∧ xs = ys := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro ys h
    cases ys using List.reverseRecOn with
    | nil => cases h; exact ⟨rfl, rfl, rfl⟩
    | append_singleton init y _ => rw [mkApps_snoc'] at h; cases h
  | append_singleton init x ih =>
    intro ys h
    cases ys using List.reverseRecOn with
    | nil => rw [mkApps_snoc'] at h; cases h
    | append_singleton init' y _ =>
      rw [mkApps_snoc', mkApps_snoc'] at h
      injection h with h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := ih h1
      subst h2
      exact ⟨rfl, rfl, rfl⟩

/-- A constructor spine evaluates, when it evaluates, to a constructor spine of the same length. -/
theorem eval_ctor_spine {fl : WcbvFlags} {L : GlobalDeclarations} {i : InductiveId} {c : Nat}
    (hfl : fl.with_constructor_as_block = false) (xs : List LBTerm) :
    ∀ (v : LBTerm), LBEval fl L (mkApps (.construct i c []) xs) v →
      ∃ ys, v = mkApps (.construct i c []) ys ∧ ys.length = xs.length := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro v h
    cases h with
    | constructBlock h₁ => rw [hfl] at h₁; cases h₁
    | atom => exact ⟨[], rfl, rfl⟩
  | append_singleton init x ih =>
    intro v h
    rw [mkApps_snoc'] at h
    cases h with
    | box h₁ => obtain ⟨ys, e, -⟩ := ih _ h₁; exact absurd e mkApps_ctor_ne_box'
    | beta h₁ => obtain ⟨ys, e, -⟩ := ih _ h₁; exact absurd e.symm mkApps_ctor_ne_lambda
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
      cases ys using List.reverseRecOn with
      | nil => cases e
      | append_singleton _ _ _ => rw [mkApps_snoc'] at e; cases e
    | construct _ _ h₃ =>
      obtain ⟨ys, e, hl⟩ := ih _ h₃
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj e
      refine ⟨_ ++ [_], by rw [mkApps_snoc'], by simp [hl]⟩
    | appCong h₁ h₂ =>
      obtain ⟨ys, rfl, -⟩ := ih _ h₁
      simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at h₂
    | atom ha => simp [lbAtom] at ha
where
  mkApps_ctor_ne_box' {ys : List LBTerm} : LBTerm.box ≠ mkApps (.construct i c []) ys := by
    intro e
    have := congrArg EraseProof.headOf e
    simp [headOf_mkApps, EraseProof.headOf] at this

theorem headOf_eq_of_ctorSpine {i : InductiveId} {c : Nat} {xs : List LBTerm} {T : LBTerm}
    (e : mkApps (.construct i c []) xs = T) : EraseProof.headOf T = .construct i c [] := by
  rw [← e, headOf_mkApps]; rfl

/-! ## Inversions on values -/

theorem dp_box_inv' : ∀ {t x : LBTerm}, DP lenv lenv' t x → t = .box → x = .box
  | _, _, .box, _ => rfl
  | _, _, .ctorApp (ps := ps) (as := as) _ _, e => by
    exfalso
    have := headOf_eq_of_ctorSpine e
    simp [EraseProof.headOf] at this
  | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e | _, _, .letIn _ _, e
  | _, _, .app _ _, e | _, _, .const _, e | _, _, .caseP .., e | _, _, .projP .., e
  | _, _, .fix _, e | _, _, .prim _, e => by cases e

theorem dp_box_inv {x : LBTerm} (h : DP lenv lenv' .box x) : x = .box := dp_box_inv' h rfl

theorem dp_prim_inv' {p : PrimVal} : ∀ {t x : LBTerm}, DP lenv lenv' t x → t = .prim p →
    x = .prim p
  | _, _, .prim _, e => e
  | _, _, .ctorApp (ps := ps) (as := as) _ _, e => by
    exfalso
    have := headOf_eq_of_ctorSpine e
    simp [EraseProof.headOf] at this
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e | _, _, .letIn _ _, e
  | _, _, .app _ _, e | _, _, .const _, e | _, _, .caseP .., e | _, _, .projP .., e
  | _, _, .fix _, e => by cases e

theorem dp_prim_inv {p : PrimVal} {x : LBTerm} (h : DP lenv lenv' (.prim p) x) : x = .prim p :=
  dp_prim_inv' h rfl

theorem dp_lambda_inv {na : BinderName} {b x : LBTerm} (h : DP lenv lenv' (.lambda na b) x) :
    ∃ b', x = .lambda na b' ∧ DP lenv lenv' b b' := by
  generalize e : LBTerm.lambda na b = t at h
  cases h with
  | lambda hb => cases e; exact ⟨_, rfl, hb⟩
  | @ctorApp i c ps as as' _ _ =>
    exfalso
    have := headOf_eq_of_ctorSpine e.symm
    simp [EraseProof.headOf] at this
  | _ => cases e

theorem dp_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : DP lenv lenv' (.fix ds i) x) : ∃ ds', x = .fix ds' i ∧ DPD lenv lenv' ds ds' := by
  generalize e : LBTerm.fix ds i = t at h
  cases h with
  | fix hd => cases e; exact ⟨_, rfl, hd⟩
  | @ctorApp i c ps as as' _ _ =>
    exfalso
    have := headOf_eq_of_ctorSpine e.symm
    simp [EraseProof.headOf] at this
  | _ => cases e

/-- Inversion on a constructor spine. -/
theorem dp_ctor_inv {i : InductiveId} {c : Nat} : ∀ {T x : LBTerm}, DP lenv lenv' T x →
    ∀ (args : List LBTerm), T = mkApps (.construct i c []) args →
      ∃ as', x = mkApps (.construct i c []) as' ∧ nparsOf lenv i ≤ args.length ∧
        DPL lenv lenv' (args.drop (nparsOf lenv i)) as'
  | _, _, .ctorApp (i := i') (c := c') (ps := ps) (as := as) (as' := as') hn has, args, e => by
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj e
    refine ⟨as', rfl, by simp [hn], ?_⟩
    rw [hn, List.drop_left]
    exact has
  | _, _, .app (f := f) (f' := f') (a := a₀) (a' := a₀') hf ha, args, e => by
    rcases List.eq_nil_or_concat args with rfl | ⟨init, b, rfl⟩
    · cases e
    · rw [List.concat_eq_append, mkApps_snoc'] at e
      injection e with e1 e2
      obtain ⟨as', e3, hle, hl⟩ := dp_ctor_inv hf init e1
      subst e2
      refine ⟨as' ++ [a₀'], by rw [e3, mkApps_snoc'], by simp; omega, ?_⟩
      rw [List.concat_eq_append, List.drop_append_of_le_length hle]
      exact hl.append (.cons ha .nil)
  | _, _, .box, args, e | _, _, .bvar _, args, e | _, _, .fvar _, args, e
  | _, _, .lambda _, args, e | _, _, .letIn _ _, args, e | _, _, .const _, args, e
  | _, _, .caseP .., args, e | _, _, .projP .., args, e | _, _, .fix _, args, e
  | _, _, .prim _, args, e => by
    exfalso
    have := congrArg EraseProof.headOf e
    simp [headOf_mkApps, EraseProof.headOf] at this

/-- Inversion on a fixpoint spine. -/
theorem dp_fixApps_inv {ds : List (@FixDef LBTerm)} {idx : Nat} : ∀ {T x : LBTerm},
    DP lenv lenv' T x → ∀ (args : List LBTerm), T = mkApps (.fix ds idx) args →
      ∃ ds' as', x = mkApps (.fix ds' idx) as' ∧ DPD lenv lenv' ds ds' ∧ DPL lenv lenv' args as'
  | _, _, .fix hd, args, e => by
    rcases List.eq_nil_or_concat args with rfl | ⟨init, b, rfl⟩
    · cases e; exact ⟨_, [], rfl, hd, .nil⟩
    · rw [List.concat_eq_append, mkApps_snoc'] at e; cases e
  | _, _, .app (f := f) (f' := f') (a := a₀) (a' := a₀') hf ha, args, e => by
    rcases List.eq_nil_or_concat args with rfl | ⟨init, b, rfl⟩
    · cases e
    · rw [List.concat_eq_append, mkApps_snoc'] at e
      injection e with e1 e2
      obtain ⟨ds', as', e3, hd, hl⟩ := dp_fixApps_inv hf init e1
      subst e2
      refine ⟨ds', as' ++ [a₀'], by rw [e3, mkApps_snoc'], hd, ?_⟩
      rw [List.concat_eq_append]
      exact hl.append (.cons ha .nil)
  | _, _, .ctorApp (ps := ps) (as := as) _ _, args, e => by
    exfalso
    have := headOf_eq_of_ctorSpine e
    rw [headOf_mkApps] at this
    cases this
  | _, _, .box, args, e | _, _, .bvar _, args, e | _, _, .fvar _, args, e
  | _, _, .lambda _, args, e | _, _, .letIn _ _, args, e | _, _, .const _, args, e
  | _, _, .caseP .., args, e | _, _, .projP .., args, e | _, _, .prim _, args, e => by
    exfalso
    have := congrArg EraseProof.headOf e
    simp [headOf_mkApps, EraseProof.headOf] at this


/-! ## The simulation -/

/-- A constructor spine equal to an application: the function part is the spine without its last
argument. -/
theorem app_eq_ctorSpine {f a : LBTerm} {i : InductiveId} {c : Nat} {xs : List LBTerm}
    (e : LBTerm.app f a = mkApps (.construct i c []) xs) :
    ∃ init, xs = init ++ [a] ∧ f = mkApps (.construct i c []) init := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨init, b, rfl⟩
  · cases e
  · rw [List.concat_eq_append, mkApps_snoc'] at e
    injection e with e1 e2
    subst e1 e2
    exact ⟨init, by simp, rfl⟩

/-- The value of a constructor spine is not a λ, `□`, a fixpoint spine or a non-constructor
application. -/
theorem ctorSpine_eval_head {L : GlobalDeclarations} {i : InductiveId} {c : Nat} {xs : List LBTerm}
    {v : LBTerm} (h : LBEval defaultFlags L (mkApps (.construct i c []) xs) v) :
    ∃ ys, v = mkApps (.construct i c []) ys ∧ ys.length = xs.length :=
  eval_ctor_spine rfl xs _ h

theorem headOf_ctorSpine {i : InductiveId} {c : Nat} (ys : List LBTerm) :
    EraseProof.headOf (mkApps (.construct i c []) ys) = .construct i c [] := by
  rw [headOf_mkApps]; rfl

theorem mkApps_ctor_ne_box {i : InductiveId} {c : Nat} {ys : List LBTerm} :
    mkApps (.construct i c []) ys ≠ .box := by
  intro e; have := congrArg EraseProof.headOf e; rw [headOf_ctorSpine] at this; cases this

theorem mkApps_ctor_ne_fixApps {i : InductiveId} {c : Nat} {ys zs : List LBTerm}
    {mfix : List (@FixDef LBTerm)} {idx : Nat} :
    mkApps (.construct i c []) ys ≠ mkApps (.fix mfix idx) zs := by
  intro e; have := congrArg EraseProof.headOf e
  rw [headOf_ctorSpine, headOf_mkApps] at this; cases this

theorem ncs_ctorSpine {i : InductiveId} {c : Nat} {ys : List LBTerm} :
    isConstructApp (mkApps (.construct i c []) ys) = true := by
  simp [isConstructApp, headOf_ctorSpine]

theorem DPL.split_last : ∀ {as₀ : List LBTerm} {b : LBTerm} {as' : List LBTerm},
    DPL lenv lenv' (as₀ ++ [b]) as' →
      ∃ as₀' b', as' = as₀' ++ [b'] ∧ DPL lenv lenv' as₀ as₀' ∧ DP lenv lenv' b b'
  | [], _, _, .cons hb .nil => ⟨[], _, rfl, .nil, hb⟩
  | _ :: as₀, _, _, .cons ha h => by
    obtain ⟨as₀', b', rfl, h₀, hb⟩ := DPL.split_last (as₀ := as₀) h
    exact ⟨_ :: as₀', b', rfl, .cons ha h₀, hb⟩

theorem dpL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : DPD lenv lenv' mfix mfix') :
    ∀ l : List Nat, DPL lenv lenv' (l.map fun i => LBTerm.fix mfix i)
      (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (dpL_fixSubst hd l)

theorem cunfoldFix_dp {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : DPD lenv lenv' mfix mfix') (_hc : closednD (0 + mfix.length) mfix = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ DP lenv lenv' fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine DP.substl ?_ hs
  simp only [fixSubst, ← DPD.length hd]
  exact dpL_fixSubst hd _

/-- **Forward simulation of `DP`.** -/
theorem dp_eval (hcl : BodiesClosed lenv) (hE : DPEnv lenv lenv') {t v : LBTerm}
    (h : LBEval defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm}, DP lenv lenv' t t' →
      ∃ v', LBEval defaultFlags lenv' t' v' ∧ DP lenv lenv' v v' ∧ HSame v v' := by
  induction h using LBEval.ind with
  | @box f a a₁ h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf ha =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha
      rw [dp_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, HSame.refl _⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_eval_head h₁
      exact absurd e.symm mkApps_ctor_ne_box
    | _ => cases et
  | @beta f na b a a₁ res h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := eval_closed hcl h₂ hc.2
    have hfc := eval_closed hcl h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf ha =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨b'', rfl, sb⟩ := dp_lambda_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (DP.csubst sa sb 0)
      exact ⟨r, .beta ef ea er, sr, hr⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_eval_head h₁
      exact absurd e.symm mkApps_ctor_ne_lambda
    | _ => cases et
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := eval_closed hcl h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    generalize et : LBTerm.letIn _ _ _ = T at hs
    cases hs with
    | letIn hb hc' =>
      cases et
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb
      obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (DP.csubst sb hc' 0)
      exact ⟨r, .zeta eb er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := eval_closed hcl h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    generalize et : LBTerm.case (ind, pars) discr brs = T at hs
    cases hs with
    | caseP hn hd' hbs =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sv args rfl
      rw [hn] at sas hle
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hsi : DP lenv lenv' (iotaRed pars args br) (iotaRed 0 as' (br.1, b')) := by
        simp only [iotaRed, List.drop_zero]
        exact DP.substl sas.reverse sb'
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic hsi
      have hl := DPL.length sas
      rw [List.length_drop] at hl
      have h6' : (args.drop pars).length = br.1.length := h₆
      rw [List.length_drop] at h6'
      refine ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl, h₃]; rfl) hb'
        (by simp only; omega) (by simp only [List.drop_zero]; omega) er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | iotaBlock h₁ => cases h₁
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    generalize et : LBTerm.case (ind, pars) discr [(n, f)] = T at hs
    cases hs with
    | caseP hn hd' hbs =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [dp_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        have hrep : DPL lenv lenv' (List.replicate n.length LBTerm.box)
            (List.replicate n.length LBTerm.box) := by
          induction n.length with
          | zero => exact .nil
          | succ m ih => exact .cons .box ih
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (DP.substl hrep hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars, h₃]; rfl) rfl er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := eval_closed hcl h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := eval_closed hcl h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := dp_fixApps_inv sf argsv rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_dp sd hfx h₄
      obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (DP.mkApps sas sfn) sa)
      rw [DPL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_eval_head h₂
      exact absurd e.symm mkApps_ctor_ne_fixApps
    | _ => cases et
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := eval_closed hcl h₂ hc.1
    have hf := cl_mkApps.mp hfc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := dp_fixApps_inv sf argsv rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_dp sd hfx h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← DPL.length sas]; exact h₅),
        .app (DP.mkApps sas (.fix sd)) sa, HSame.mkApps_fix⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_eval_head h₂
      exact absurd e.symm mkApps_ctor_ne_fixApps
    | _ => cases et
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs
    have hbc := hcl _ _ _ h₁ h₂
    generalize et : LBTerm.const _ = T at hs
    cases hs with
    | const =>
      cases et
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih hbc sb
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @proj discr args cdecl a res p h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn] at hc
    have hdc := eval_closed hcl h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    generalize et : LBTerm.proj p discr = T at hs
    cases hs with
    | projP hn hd' =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sv args rfl
      rw [hn] at sas hle
      have hget : (args.drop p.paramCount)[p.fieldIdx]? = some a := by
        rw [List.getElem?_drop]; exact h₅
      obtain ⟨a', ha', sa⟩ := sas.get hget
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa
      have hl := DPL.length sas
      rw [List.length_drop] at hl
      exact ⟨r, .proj (p := { p with paramCount := 0 }) h₁ ev
        (by rw [hE.ctorIsPropParsDecl, h₃]; rfl) (by simp only; omega)
        (by simpa using ha') er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | projBlock h₁ => cases h₁
  | @projProp discr p h₁ h₂ h₃ ih₁ =>
    intro hc t' hs
    simp only [closedn] at hc
    generalize et : LBTerm.proj p discr = T at hs
    cases hs with
    | projP hn hd' =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [dp_box_inv sv] at ev
      exact ⟨.box, .projProp (p := { p with paramCount := 0 }) h₁ ev
        (by rw [hE.indIsPropAndPars, h₃]; rfl), .box, HSame.refl _⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @construct ind c mdecl idecl cdecl f args a a₁ h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hnp := nparsOf_ctor h₂
    have hl' : lookupCtor lenv' ind c = some (noPars mdecl, idecl, cdecl) := by
      rw [hE.ctor, h₂]; rfl
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sf args rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hl := DPL.length sas
      rw [List.length_drop] at hl
      refine ⟨_, .construct h₁ hl' ef (by simp only [noPars]; omega) ea, ?_, HSame.mkApps_ctor⟩
      have e : args = args.take (nparsOf lenv ind) ++ args.drop (nparsOf lenv ind) :=
        (List.take_append_drop _ _).symm
      rw [← mkApps_snoc', ← mkApps_snoc']
      conv => lhs; rw [e, List.append_assoc]
      exact .ctorApp (by rw [List.length_take]; omega) (sas.append (.cons sa .nil))
    | @ctorApp i' c' ps as as' hn has =>
      obtain ⟨init, hpa, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, hyl⟩ := ctorSpine_eval_head h₃
      obtain ⟨hi, hcc, hy⟩ := mkApps_ctor_inj e
      subst hi hcc
      rw [← hy] at hyl
      rcases List.eq_nil_or_concat as with rfl | ⟨as₀, b, rfl⟩
      · -- only parameters: the target is the constructor
        rw [List.append_nil] at hpa
        cases has
        have hat : lbAtom defaultFlags lenv' (.construct ind c []) = true := by
          rw [hE.lbAtom]; simp [lbAtom, defaultFlags, h₂]
        refine ⟨_, .atom hat, ?_, ?_⟩
        · rw [← mkApps_snoc']
          have := DP.ctorApp (lenv := lenv) (lenv' := lenv') (i := ind) (c := c)
            (ps := args ++ [a₁]) (as := []) (as' := []) (by simp [hn, hpa, hyl]) .nil
          simpa using this
        · refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩ <;>
            simp [isFixApp, isConstructApp, isPrimApp, isFixT, EraseProof.headOf, headOf_mkApps]
      · rw [List.concat_eq_append] at has
        rw [List.concat_eq_append, ← List.append_assoc] at hpa
        have hpa' := List.append_inj_left' hpa rfl
        have hab := List.append_inj_right' hpa rfl
        simp only [List.cons.injEq, and_true] at hab
        subst hab
        obtain ⟨as₀', b', rfl, hs₀, hb⟩ := DPL.split_last has
        have hf₀ : DP lenv lenv' (mkApps (.construct ind c []) init) (mkApps (.construct ind c []) as₀') := by
          rw [← hpa']; exact .ctorApp hn hs₀
        obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf₀
        obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sf args rfl
        obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 hb
        have hl := DPL.length sas
        rw [List.length_drop] at hl
        refine ⟨.app (mkApps (.construct ind c []) as') a'', ?_, ?_, HSame.mkApps_ctor⟩
        · rw [mkApps_snoc']
          exact .construct h₁ hl' ef (by simp only [noPars]; omega) ea
        · rw [← mkApps_snoc', ← mkApps_snoc']
          have e : args = args.take (nparsOf lenv ind) ++ args.drop (nparsOf lenv ind) :=
            (List.take_append_drop _ _).symm
          conv => lhs; rw [e, List.append_assoc]
          exact .ctorApp (by rw [List.length_take]; omega) (sas.append (.cons sa .nil))
    | _ => cases et
  | constructBlock h₁ => cases h₁
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsf
      have h₂' := h₂
      rw [e1, e2, e3, e4, e5, e6] at h₂'
      exact ⟨_, .appCong ef h₂' ea, .app sf sa, HSame.app ⟨e1, e2, e3, e4, e5, e6⟩⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, rfl, -⟩ := ctorSpine_eval_head h₁
      simp [ncs_ctorSpine] at h₂
    | _ => cases et
  | prim =>
    intro _ t' hs
    rw [dp_prim_inv hs]
    exact ⟨_, .prim, .prim _, HSame.refl _⟩
  | atom ha =>
    rename_i t
    intro _ t' hs
    cases t with
    | box => rw [dp_box_inv hs]; exact ⟨_, .atom rfl, .box, HSame.refl _⟩
    | lambda na b =>
      obtain ⟨b', rfl, sb⟩ := dp_lambda_inv hs
      exact ⟨_, .atom rfl, .lambda sb, HSame.refl _⟩
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := dp_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | construct ind c args =>
      cases args with
      | nil =>
        obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv hs [] rfl
        simp only [List.length_nil, Nat.le_zero] at hle
        rw [hle] at sas
        cases sas
        exact ⟨_, .atom (by rw [hE.lbAtom]; exact ha), hs, HSame.refl _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha


/-! ## First-order values -/

/-- First-order values with the parameters removed. -/
inductive DPV (lenv : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : DPV lenv .box .box
  | prim {p : PrimVal} : DPV lenv (.prim p) (.prim p)
  | ctor {i : InductiveId} {c : Nat} {ps as as' : List LBTerm} : nparsOf lenv i = ps.length →
      List.Forall₂ (DPV lenv) as as' →
      DPV lenv (mkApps (.construct i c []) (ps ++ as)) (mkApps (.construct i c []) as')

theorem foArity_target (hE : DPEnv lenv lenv') (i : InductiveId) (c : Nat) :
    Boundary.foArity lenv' i c ≤ Boundary.foArity lenv i c - nparsOf lenv i := by
  simp only [Boundary.foArity, hE.ctor]
  cases e : lookupCtor lenv i c with
  | none => simp
  | some x =>
    obtain ⟨mib, oib, cb⟩ := x
    simp only [Option.map_some, noPars]
    rw [nparsOf_ctor e]; omega

theorem Forall₂_of_DPL {P : LBTerm → LBTerm → Prop} : ∀ {as as' : List LBTerm},
    DPL lenv lenv' as as' → (∀ a ∈ as, ∀ x, DP lenv lenv' a x → P a x) → List.Forall₂ P as as'
  | [], [], .nil, _ => .nil
  | a :: _, _ :: _, .cons ha h, hp =>
    .cons (hp a List.mem_cons_self _ ha) (Forall₂_of_DPL h fun b hb x hx => hp b (List.mem_cons_of_mem _ hb) x hx)

theorem Forall₂_mem {P : LBTerm → LBTerm → Prop} : ∀ {as as' : List LBTerm},
    List.Forall₂ P as as' → ∀ x ∈ as', ∃ a ∈ as, P a x
  | [], [], .nil, _, h => by simp at h
  | a :: _, x :: _, .cons hp h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hp⟩
    · obtain ⟨b, hb, hb'⟩ := Forall₂_mem h y hy
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- **On first-order values, `DP` removes the parameters**, and the result is first-order in the
target environment. -/
theorem DP.foSat (hE : DPEnv lenv lenv') {w x : LBTerm} (hw : Boundary.FoSat lenv w)
    (h : DP lenv lenv' w x) : DPV lenv w x ∧ Boundary.FoSat lenv' x := by
  induction hw generalizing x with
  | box => rw [dp_box_inv h]; exact ⟨.box, .box⟩
  | prim => rw [dp_prim_inv h]; exact ⟨.prim, .prim⟩
  | @construct ind c args hl _ ih =>
    obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv h args rfl
    have e : args = args.take (nparsOf lenv ind) ++ args.drop (nparsOf lenv ind) :=
      (List.take_append_drop _ _).symm
    have hall := Forall₂_of_DPL (P := fun a x => DPV lenv a x ∧ Boundary.FoSat lenv' x) sas
      (fun a ha x hx => ih a (List.mem_of_mem_drop ha) hx)
    refine ⟨?_, ?_⟩
    · rw [e]
      exact .ctor (by rw [List.length_take]; omega) (hall.imp fun _ _ h => h.1)
    · refine .construct ?_ ?_
      · have := foArity_target hE ind c
        have hl' := DPL.length sas
        rw [List.length_drop] at hl'
        omega
      · intro y hy
        obtain ⟨a, -, -, hy'⟩ := Forall₂_mem hall y hy
        exact hy'

/-! ## The pass -/

section
variable (lenv : GlobalDeclarations)

mutual
/-- Remove the parameters: the term and the number of parameters still to drop (the term is then
a constructor applied to some of its parameters, now the bare constructor). -/
def dpT : LBTerm → Option (LBTerm × Nat)
  | .box => some (.box, 0)
  | .bvar n => some (.bvar n, 0)
  | .fvar x => some (.fvar x, 0)
  | .const k => some (.const k, 0)
  | .prim p => some (.prim p, 0)
  | .construct i c [] => some (.construct i c [], nparsOf lenv i)
  | .construct _ _ (_ :: _) => none
  | .lambda na b => match dpT b with
    | some (b', 0) => some (.lambda na b', 0)
    | _ => none
  | .letIn na b c => match dpT b, dpT c with
    | some (b', 0), some (c', 0) => some (.letIn na b' c', 0)
    | _, _ => none
  | .app f a => match dpT f with
    | some (f', m + 1) => some (f', m)
    | some (f', 0) => match dpT a with
      | some (a', 0) => some (.app f' a', 0)
      | _ => none
    | none => none
  | .case (ind, pars) d bs =>
    if pars = nparsOf lenv ind then
      match dpT d, dpB bs with
      | some (d', 0), some bs' => some (.case (ind, 0) d' bs', 0)
      | _, _ => none
    else none
  | .proj p d =>
    if p.paramCount = nparsOf lenv p.indType then
      match dpT d with
      | some (d', 0) => some (.proj { p with paramCount := 0 } d', 0)
      | _ => none
    else none
  | .fix ds i => match dpD ds with
    | some ds' => some (.fix ds' i, 0)
    | none => none
/-- `dpT` on case branches. -/
def dpB : List (List BinderName × LBTerm) → Option (List (List BinderName × LBTerm))
  | [] => some []
  | (ns, b) :: bs => match dpT b, dpB bs with
    | some (b', 0), some bs' => some ((ns, b') :: bs')
    | _, _ => none
/-- `dpT` on fixpoint bodies. -/
def dpD : List (@FixDef LBTerm) → Option (List (@FixDef LBTerm))
  | [] => some []
  | ⟨nm, b, r⟩ :: ds => match dpT b, dpD ds with
    | some (b', 0), some ds' => some (⟨nm, b', r⟩ :: ds')
    | _, _ => none
end
end

/-- A term without parameters, or failure. -/
def dp0 (lenv : GlobalDeclarations) (t : LBTerm) : Option LBTerm :=
  match dpT lenv t with
  | some (t', 0) => some t'
  | _ => none

section
variable {lenv lenv' : GlobalDeclarations}

/-- The invariant of `dpT`. -/
def DPInv (lenv lenv' : GlobalDeclarations) (t t' : LBTerm) : Nat → Prop
  | 0 => DP lenv lenv' t t'
  | m + 1 => ∃ i c ps, t = mkApps (.construct i c []) ps ∧ t' = .construct i c [] ∧
      nparsOf lenv i = ps.length + (m + 1)

mutual
theorem dpT_spec : ∀ {t t' : LBTerm} {m : Nat}, dpT lenv t = some (t', m) → DPInv lenv lenv' t t' m
  | .box, _, _, h => by simp only [dpT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .box
  | .bvar n, _, _, h => by simp only [dpT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .bvar n
  | .fvar x, _, _, h => by simp only [dpT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .fvar x
  | .const k, _, _, h => by simp only [dpT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .const k
  | .prim p, _, _, h => by simp only [dpT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .prim p
  | .construct i c [], _, m, h => by
    simp only [dpT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases e : nparsOf lenv i with
    | zero =>
      show DP lenv lenv' (mkApps (.construct i c []) ([] ++ [])) (mkApps (.construct i c []) [])
      exact .ctorApp (by simpa using e) .nil
    | succ m => exact ⟨i, c, [], rfl, rfl, by simp [e]⟩
  | .construct _ _ (_ :: _), _, _, h => by simp [dpT] at h
  | .lambda na b, t', m, h => by
    unfold dpT at h
    split at h
    · rename_i b' e; cases h; exact .lambda (dpT_spec e)
    · cases h
  | .letIn na b c, t', m, h => by
    unfold dpT at h
    split at h
    · rename_i b' c' e1 e2; cases h; exact .letIn (dpT_spec e1) (dpT_spec e2)
    · cases h
  | .app f a, t', m, h => by
    unfold dpT at h
    split at h
    · rename_i f' m' e
      cases h
      obtain ⟨i, c, ps, rfl, rfl, hn⟩ := dpT_spec e
      cases m with
      | zero =>
        show DP lenv lenv' (.app (mkApps (.construct i c []) ps) a) (mkApps (.construct i c []) [])
        rw [← mkApps_snoc']
        have := DP.ctorApp (lenv := lenv) (lenv' := lenv') (i := i) (c := c) (ps := ps ++ [a])
          (as := []) (as' := []) (by simp [hn]) .nil
        simpa using this
      | succ m => exact ⟨i, c, ps ++ [a], by rw [mkApps_snoc'], rfl, by simp [hn]; omega⟩
    · rename_i f' e
      split at h
      · rename_i a' e2; cases h; exact .app (dpT_spec e) (dpT_spec e2)
      · cases h
    · cases h
  | .case (ind, pars) d bs, t', m, h => by
    unfold dpT at h
    split at h
    · rename_i hp
      split at h
      · rename_i d' bs' e1 e2; cases h; exact .caseP hp.symm (dpT_spec e1) (dpB_spec e2)
      · cases h
    · cases h
  | .proj p d, t', m, h => by
    unfold dpT at h
    split at h
    · rename_i hp
      split at h
      · rename_i d' e; cases h; exact .projP hp.symm (dpT_spec e)
      · cases h
    · cases h
  | .fix ds i, t', m, h => by
    unfold dpT at h
    split at h
    · rename_i ds' e; cases h; exact .fix (dpD_spec e)
    · cases h
theorem dpB_spec : ∀ {bs bs' : List (List BinderName × LBTerm)}, dpB lenv bs = some bs' →
    DPB lenv lenv' bs bs'
  | [], _, h => by simp only [dpB, Option.some.injEq] at h; subst h; exact .nil
  | (ns, b) :: bs, _, h => by
    unfold dpB at h
    split at h
    · rename_i b' bs' e1 e2; cases h; exact .cons (dpT_spec e1) (dpB_spec e2)
    · cases h
theorem dpD_spec : ∀ {ds ds' : List (@FixDef LBTerm)}, dpD lenv ds = some ds' →
    DPD lenv lenv' ds ds'
  | [], _, h => by simp only [dpD, Option.some.injEq] at h; subst h; exact .nil
  | ⟨nm, b, r⟩ :: ds, _, h => by
    unfold dpD at h
    split at h
    · rename_i b' ds' e1 e2; cases h; exact .cons (dpT_spec e1) (dpD_spec e2)
    · cases h
end

theorem dp0_spec {t t' : LBTerm} (h : dp0 lenv t = some t') : DP lenv lenv' t t' := by
  unfold dp0 at h
  split at h
  · rename_i e; cases h; exact dpT_spec e
  · cases h

end

/-- A declaration without parameters. -/
def dpDecl (lenv : GlobalDeclarations) : Kername × GlobalDecl → Option (Kername × GlobalDecl)
  | (kn, .constantDecl ⟨some b⟩) => (dp0 lenv b).map fun b' => (kn, .constantDecl ⟨some b'⟩)
  | (kn, .constantDecl ⟨none⟩) => some (kn, .constantDecl ⟨none⟩)
  | (kn, .inductiveDecl mib) => some (kn, .inductiveDecl (noPars mib))

/-- **Constructor parameters removed**, or failure (a constructor applied to fewer arguments than
its parameters, a block constructor, a parameter count of a `case` or projection other than the
inductive's). -/
def dpProg (p : GlobalDeclarations × LBTerm) : Option (GlobalDeclarations × LBTerm) := do
  let env' ← p.1.mapM (dpDecl p.1)
  let t' ← dp0 p.1 p.2
  pure (env', t')


/-! ## The environment of the pass -/

theorem mapM_forall₂ {L₀ : GlobalDeclarations} : ∀ {L L' : GlobalDeclarations},
    L.mapM (dpDecl L₀) = some L' → List.Forall₂ (fun d d' => dpDecl L₀ d = some d') L L'
  | [], L', h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact .nil
  | d :: L, L', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d', hd, L'', hL, rfl⟩ := h
    exact .cons hd (mapM_forall₂ hL)

theorem dpDecl_fst {L₀ : GlobalDeclarations} {d d' : Kername × GlobalDecl}
    (h : dpDecl L₀ d = some d') : d'.1 = d.1 := by
  obtain ⟨kn, d⟩ := d
  cases d with
  | inductiveDecl mib => simp only [dpDecl, Option.some.injEq] at h; subst h; rfl
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => simp only [dpDecl, Option.some.injEq] at h; subst h; rfl
    | some b =>
      simp only [dpDecl, Option.map_eq_some_iff] at h
      obtain ⟨b', -, rfl⟩ := h; rfl

theorem find?_forall₂ {L₀ : GlobalDeclarations} (k : Kername) : ∀ {L L' : GlobalDeclarations},
    List.Forall₂ (fun d d' => dpDecl L₀ d = some d') L L' →
    L'.find? (·.1 == k) = (L.find? (·.1 == k)).bind (dpDecl L₀)
  | [], [], .nil => rfl
  | d :: L, d' :: L', .cons hd h => by
    have e := dpDecl_fst hd
    simp only [List.find?_cons, e]
    split
    · simp [hd]
    · exact find?_forall₂ k h

theorem forall₂_mem_left {R : Kername × GlobalDecl → Kername × GlobalDecl → Prop} :
    ∀ {L L' : GlobalDeclarations}, List.Forall₂ R L L' → ∀ {d}, d ∈ L → ∃ d' ∈ L', R d d'
  | [], [], .nil, _, h => by simp at h
  | x :: _, y :: _, .cons hr h, d, hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨y, List.mem_cons_self, hr⟩
    · obtain ⟨d', hd', hr'⟩ := forall₂_mem_left h hd
      exact ⟨d', List.mem_cons_of_mem _ hd', hr'⟩

theorem dpProg_env {p q : GlobalDeclarations × LBTerm} (h : dpProg p = some q) :
    DPEnv p.1 q.1 := by
  simp only [dpProg, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨env', he, t', -, rfl⟩ := h
  have hf := mapM_forall₂ he
  refine ⟨?_, ?_⟩
  · intro c cb b hl hb
    unfold lookupConst at hl ⊢
    rw [find?_forall₂ c hf]
    revert hl
    cases e : p.1.find? (·.1 == c) with
    | none => intro h; cases h
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => intro h; cases h
      | constantDecl cb' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        simp only [Option.bind_some, dpDecl]
        cases e2 : dp0 p.1 b with
        | none =>
          -- impossible: the declaration of `p.1` is mapped
          exfalso
          have hm := List.mem_of_find?_eq_some e
          obtain ⟨d', -, hd'⟩ := forall₂_mem_left hf hm
          simp [dpDecl, e2] at hd'
        | some b' => exact ⟨_, _, rfl, rfl, dp0_spec e2⟩
  · intro i
    unfold lookupInd
    rw [find?_forall₂ _ hf]
    cases e : p.1.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl mib =>
        simp only [Option.bind_some, dpDecl]
        show Option.map _ (mib.bodies[i.idx]?) = _
        cases mib.bodies[i.idx]? <;> rfl
      | constantDecl cb =>
        obtain ⟨b⟩ := cb
        cases b with
        | none => rfl
        | some b =>
          simp only [Option.bind_some, dpDecl]
          cases dp0 p.1 b <;> rfl

theorem dpProg_rel {p q : GlobalDeclarations × LBTerm} (h : dpProg p = some q) :
    DP p.1 q.1 p.2 q.2 := by
  simp only [dpProg, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨env', -, t', ht, rfl⟩ := h
  exact dp0_spec ht

/-- **Removal of constructor parameters as a pass** (`ERemoveParams`, the constructor part of
`dearg`): the relation is the removal of the parameters from the first-order value. -/
def paramsPass : Pipeline.Pass Pipeline.LBoxFO Pipeline.LBoxFO where
  Err := Unit
  compile p := match dpProg p with
    | some q => .ok q
    | none => .error ()
  check := shrinkCheck
  Rel p v w := DPV p.1 v w
  correct := by
    rintro p q v hk hq ⟨hv, hs⟩
    have hq' : dpProg p = some q := by
      revert hq
      cases dpProg p with
      | none => intro h; cases h
      | some q' => intro h; cases h; rfl
    simp only [shrinkCheck, Bool.and_eq_true] at hk
    have hE := dpProg_env hq'
    obtain ⟨v', ev, sv, -⟩ := dp_eval (NaturalModel.LBEvalFuel.bodiesClosed_of_B hk.2) hE hv hk.1
      (dpProg_rel hq')
    obtain ⟨hdv, hfo⟩ := DP.foSat hE hs sv
    exact ⟨v', ⟨ev, hfo⟩, hdv⟩

end Middle.PG
