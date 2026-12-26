import EraseProof.TargetFacts


set_option autoImplicit false

/-!
# Parameters as boxes: a λ□ simulation

The shipped erasure declares an inductive with `npars = numParams` and applies its constructors to the
parameters, erased to `□`; the erasure `erS` declares it with `npars = 0` and applies constructors to
the fields only. `ap np t` inserts `np kn` boxes after every constructor of the mutual block `kn`
and adds `np kn` to the parameter count of every `case` and projection on it; `mapLenv np` adds
`np kn` to the parameter count of the block `kn` and maps the bodies of constants.

`ap_eval`: a λ□ evaluation `t ⇓ v` in `lenv` gives `ap np t ⇓ ap np v` in `mapLenv np lenv`, for
the flags without constructor blocks. So a run of a program in a λ□ environment without
parameters is a run of its image in the environment with the parameters as the shipped erasure
declares them.
-/

namespace NaturalModel.Struct3.ParBox

open EraseProof

variable (np : Kername → Nat)

mutual
/-- **Parameters as boxes.** -/
def ap : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (ap b)
  | .letIn na b b' => .letIn na (ap b) (ap b')
  | .app u v => .app (ap u) (ap v)
  | .const kn => .const kn
  | .construct i c args =>
    mkApps (.construct i c (apL args)) (List.replicate (np i.mutualBlockName) .box)
  | .case (i, p) c brs => .case (i, p + np i.mutualBlockName) (ap c) (apB brs)
  | .proj p c => .proj { p with paramCount := p.paramCount + np p.indType.mutualBlockName } (ap c)
  | .fix defs i => .fix (apD defs) i
  | .prim p => .prim p
def apL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => ap a :: apL as
def apB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, ap b) :: apB bs
def apD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, ap b, r⟩ :: apD ds
end

theorem apL_eq : ∀ as : List LBTerm, apL np as = as.map (ap np)
  | [] => rfl
  | a :: as => by simp [apL, apL_eq as]

theorem length_apD : ∀ ds : List (@FixDef LBTerm), (apD np ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [apD, length_apD ds]

theorem length_apB : ∀ bs : List (List BinderName × LBTerm), (apB np bs).length = bs.length
  | [] => rfl
  | (_, _) :: bs => by simp [apB, length_apB bs]

theorem ap_mkApps : ∀ (as : List LBTerm) (h : LBTerm), ap np (mkApps h as) = mkApps (ap np h) (as.map (ap np))
  | [], _ => rfl
  | a :: as, h => by simp only [mkApps, ap_mkApps as, List.map_cons]; rfl

theorem mkApps_append (h : LBTerm) : ∀ (as bs : List LBTerm), mkApps h (as ++ bs) = mkApps (mkApps h as) bs
  | [], _ => rfl
  | a :: as, bs => by simp only [List.cons_append, mkApps]; exact mkApps_append _ as bs

theorem csubst_replicate_box (t : LBTerm) (k : Nat) :
    ∀ m, csubstL t k (List.replicate m .box) = List.replicate m .box
  | 0 => rfl
  | m + 1 => by simp [List.replicate, csubstL, csubst, csubst_replicate_box t k m]

theorem csubst_mkApps (t : LBTerm) (k : Nat) : ∀ (as : List LBTerm) (h : LBTerm),
    csubst t k (mkApps h as) = mkApps (csubst t k h) (csubstL t k as)
  | [], _ => rfl
  | a :: as, h => by simp only [mkApps, csubstL, csubst_mkApps t k as]; rfl

mutual
/-- **`ap` commutes with substitution.** -/
theorem ap_csubst (t : LBTerm) : ∀ (u : LBTerm) (k : Nat),
    ap np (csubst t k u) = csubst (ap np t) k (ap np u)
  | .box, _ => rfl
  | .bvar n, k => by
    by_cases h1 : k = n <;> by_cases h2 : k < n <;> simp [csubst, ap, h1, h2]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [csubst, ap, ap_csubst t b (k + 1)]
  | .letIn na b b', k => by simp only [csubst, ap, ap_csubst t b k, ap_csubst t b' (k + 1)]
  | .app u v, k => by simp only [csubst, ap, ap_csubst t u k, ap_csubst t v k]
  | .const _, _ => rfl
  | .construct i c args, k => by
    simp only [csubst, ap, csubst_mkApps, csubst_replicate_box, apL_csubst t args k]
  | .case (i, p) c brs, k => by
    simp only [csubst, ap, ap_csubst t c k, apB_csubst t brs k]
  | .proj p c, k => by simp only [csubst, ap, ap_csubst t c k]
  | .fix defs i, k => by
    simp only [csubst, ap, length_apD, apD_csubst t defs (k + defs.length)]
  | .prim _, _ => rfl
theorem apL_csubst (t : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    apL np (csubstL t k as) = csubstL (ap np t) k (apL np as)
  | [], _ => rfl
  | a :: as, k => by simp only [csubstL, apL, ap_csubst t a k, apL_csubst t as k]
theorem apB_csubst (t : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    apB np (csubstB t k bs) = csubstB (ap np t) k (apB np bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by simp only [csubstB, apB, ap_csubst t b (k + ns.length), apB_csubst t bs k]
theorem apD_csubst (t : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    apD np (csubstD t k ds) = csubstD (ap np t) k (apD np ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [csubstD, apD, ap_csubst t b k, apD_csubst t ds k]
end

theorem ap_substl : ∀ (ts : List LBTerm) (b : LBTerm),
    ap np (substl ts b) = substl (ts.map (ap np)) (ap np b)
  | [], _ => rfl
  | t :: ts, b => by
    simp only [substl, List.foldl_cons, List.map_cons] at *
    have := ap_substl ts (csubst t 0 b)
    simp only [substl] at this
    rw [this, ap_csubst]

/-! ## The λ□ environment with parameters -/

theorem modPath_eq_of_beq : ∀ a b : ModPath, instBEqModPath.beq a b = true → a = b
  | .MPfile d, .MPfile d', h => by
    simp [instBEqModPath.beq] at h
    rw [h]
  | .MPdot m i, .MPdot m' i', h => by
    simp [instBEqModPath.beq] at h
    rw [modPath_eq_of_beq m m' h.1, h.2]
  | .MPfile _, .MPdot _ _, h => by simp [instBEqModPath.beq] at h
  | .MPdot _ _, .MPfile _, h => by simp [instBEqModPath.beq] at h

theorem kername_eq_of_beq (a b : Kername) (h : (a == b) = true) : a = b := by
  obtain ⟨m, i⟩ := a
  obtain ⟨m', i'⟩ := b
  change instBEqKername.beq _ _ = true at h
  simp [instBEqKername.beq] at h
  rw [modPath_eq_of_beq m m' h.1, h.2]

/-- The declaration with `np kn` more parameters (an inductive) or the mapped body (a constant). -/
def mapDecl : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl cb) => (kn, .constantDecl ⟨cb.cst_body.map (ap np)⟩)
  | (kn, .inductiveDecl mib) => (kn, .inductiveDecl { mib with npars := mib.npars + np kn })

/-- **The λ□ environment with the parameters.** -/
def mapLenv (lenv : GlobalDeclarations) : GlobalDeclarations := lenv.map (mapDecl np)

theorem mapDecl_fst (d : Kername × GlobalDecl) : (mapDecl np d).1 = d.1 := by
  obtain ⟨kn, d⟩ := d
  cases d <;> rfl

theorem find_mapLenv (lenv : GlobalDeclarations) (kn : Kername) :
    (mapLenv np lenv).find? (·.1 == kn) = (lenv.find? (·.1 == kn)).map (mapDecl np) := by
  unfold mapLenv
  rw [List.find?_map]
  congr 2
  funext d
  simp [Function.comp, mapDecl_fst]

theorem lookupInd_map (lenv : GlobalDeclarations) (ind : InductiveId) :
    lookupInd (mapLenv np lenv) ind = (lookupInd lenv ind).map
      (fun x => ({ x.1 with npars := x.1.npars + np ind.mutualBlockName }, x.2)) := by
  unfold lookupInd
  rw [find_mapLenv]
  cases h : lenv.find? (·.1 == ind.mutualBlockName) with
  | none => rfl
  | some d =>
    obtain ⟨kn, d⟩ := d
    have hk : kn = ind.mutualBlockName :=
      kername_eq_of_beq _ _ (by simpa using List.find?_some h)
    subst hk
    cases d with
    | constantDecl cb => rfl
    | inductiveDecl mib =>
      simp only [Option.map_some, mapDecl]
      cases mib.bodies[ind.idx]? <;> rfl

theorem lookupCtor_map (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    lookupCtor (mapLenv np lenv) ind c = (lookupCtor lenv ind c).map
      (fun x => ({ x.1 with npars := x.1.npars + np ind.mutualBlockName }, x.2.1, x.2.2)) := by
  unfold lookupCtor
  rw [lookupInd_map]
  cases lookupInd lenv ind with
  | none => rfl
  | some x =>
    obtain ⟨mib, oib⟩ := x
    cases h : oib.ctors[c]? <;> simp [h, Bind.bind, Option.bind, Pure.pure]

theorem ctorIsPropParsDecl_map (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    ctorIsPropParsDecl (mapLenv np lenv) ind c = (ctorIsPropParsDecl lenv ind c).map
      (fun x => (x.1, x.2.1 + np ind.mutualBlockName, x.2.2)) := by
  unfold ctorIsPropParsDecl
  rw [lookupCtor_map]
  cases lookupCtor lenv ind c <;> rfl

theorem indIsPropAndPars_map (lenv : GlobalDeclarations) (ind : InductiveId) :
    indIsPropAndPars (mapLenv np lenv) ind = (indIsPropAndPars lenv ind).map
      (fun x => (x.1, x.2 + np ind.mutualBlockName)) := by
  unfold indIsPropAndPars
  rw [lookupInd_map]
  cases lookupInd lenv ind <;> rfl

theorem lookupConst_map (lenv : GlobalDeclarations) (kn : Kername) :
    lookupConst (mapLenv np lenv) kn = (lookupConst lenv kn).map (fun cb => ⟨cb.cst_body.map (ap np)⟩) := by
  unfold lookupConst
  rw [find_mapLenv]
  cases lenv.find? (·.1 == kn) with
  | none => rfl
  | some d =>
    obtain ⟨kn', d⟩ := d
    cases d <;> rfl

/-! ## Heads, fixpoints, branches -/

theorem apB_eq : ∀ bs : List (List BinderName × LBTerm), apB np bs = bs.map (fun b => (b.1, ap np b.2))
  | [] => rfl
  | (ns, b) :: bs => by simp [apB, apB_eq bs]

theorem apD_eq : ∀ ds : List (@FixDef LBTerm),
    apD np ds = ds.map (fun d => ⟨d.name, ap np d.body, d.principalArgIdx⟩)
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp [apD, apD_eq ds]

theorem headOf_ap_cases : ∀ t : LBTerm, (∃ i c args, headOf t = .construct i c args ∧
      headOf (ap np t) = .construct i c (apL np args)) ∨
    ((∀ i c args, headOf t ≠ .construct i c args) ∧ headOf (ap np t) = ap np (headOf t))
  | .app f a => by
    have := headOf_ap_cases f
    simpa [headOf, ap] using this
  | .construct i c args => by
    left
    refine ⟨i, c, args, rfl, ?_⟩
    simp only [ap, headOf_mkApps]; rfl
  | .box => by right; simp [headOf, ap]
  | .bvar _ => by right; simp [headOf, ap]
  | .fvar _ => by right; simp [headOf, ap]
  | .lambda _ _ => by right; simp [headOf, ap]
  | .letIn _ _ _ => by right; simp [headOf, ap]
  | .const _ => by right; simp [headOf, ap]
  | .case (i, p) _ _ => by right; simp [headOf, ap]
  | .proj _ _ => by right; simp [headOf, ap]
  | .fix _ _ => by right; simp [headOf, ap]
  | .prim _ => by right; simp [headOf, ap]

theorem isFixApp_ap (t : LBTerm) : isFixApp (ap np t) = isFixApp t := by
  unfold isFixApp
  rcases headOf_ap_cases np t with ⟨i, c, args, h1, h2⟩ | ⟨hn, h2⟩
  · rw [h1, h2]; rfl
  · rw [h2]
    cases h : headOf t with
    | construct i c args => exact absurd h (hn i c args)
    | case ip _ _ => obtain ⟨i, p⟩ := ip; simp [ap, isFixT]
    | _ => simp [ap, isFixT]

theorem isConstructApp_ap (t : LBTerm) : isConstructApp (ap np t) = isConstructApp t := by
  unfold isConstructApp
  rcases headOf_ap_cases np t with ⟨i, c, args, h1, h2⟩ | ⟨hn, h2⟩
  · rw [h1, h2]
  · rw [h2]
    cases h : headOf t with
    | construct i c args => exact absurd h (hn i c args)
    | case ip _ _ => obtain ⟨i, p⟩ := ip; simp [ap]
    | _ => simp [ap]

theorem isPrimApp_ap (t : LBTerm) : isPrimApp (ap np t) = isPrimApp t := by
  unfold isPrimApp
  rcases headOf_ap_cases np t with ⟨i, c, args, h1, h2⟩ | ⟨hn, h2⟩
  · rw [h1, h2]
  · rw [h2]
    cases h : headOf t with
    | case ip _ _ => obtain ⟨i, p⟩ := ip; simp [ap]
    | construct i c args => exact absurd h (hn i c args)
    | _ => simp [ap]

theorem isLambdaT_ap (t : LBTerm) : isLambdaT (ap np t) = isLambdaT t := by
  cases t with
  | construct i c args =>
    simp only [ap]
    cases h : np i.mutualBlockName with
    | zero => rfl
    | succ m =>
      rw [List.replicate_succ', mkApps_append]; rfl
  | case ip _ _ => obtain ⟨i, p⟩ := ip; rfl
  | _ => rfl

theorem isBoxT_ap (t : LBTerm) : isBoxT (ap np t) = isBoxT t := by
  cases t with
  | construct i c args =>
    simp only [ap]
    cases h : np i.mutualBlockName with
    | zero => rfl
    | succ m =>
      rw [List.replicate_succ', mkApps_append]; rfl
  | case ip _ _ => obtain ⟨i, p⟩ := ip; rfl
  | _ => rfl

theorem isFixT_ap (t : LBTerm) : isFixT (ap np t) = isFixT t := by
  cases t with
  | construct i c args =>
    simp only [ap]
    cases h : np i.mutualBlockName with
    | zero => rfl
    | succ m =>
      rw [List.replicate_succ', mkApps_append]; rfl
  | case ip _ _ => obtain ⟨i, p⟩ := ip; rfl
  | _ => rfl

theorem fixSubst_ap (defs : List (@FixDef LBTerm)) :
    fixSubst (apD np defs) = (fixSubst defs).map (ap np) := by
  simp only [fixSubst, length_apD, List.map_map]
  rfl

theorem cunfoldFix_ap (defs : List (@FixDef LBTerm)) (i : Nat) :
    cunfoldFix (apD np defs) i = (cunfoldFix defs i).map (fun x => (x.1, ap np x.2)) := by
  unfold cunfoldFix
  rw [fixSubst_ap]
  rw [apD_eq]
  rw [List.getElem?_map]
  cases defs[i]? with
  | none => rfl
  | some d => simp [ap_substl]

/-! ## The simulation -/

theorem mkApps_snoc (h a : LBTerm) (as : List LBTerm) : mkApps h (as ++ [a]) = .app (mkApps h as) a := by
  rw [mkApps_append]; rfl

/-- A constructor applied to boxes, below its parameter count, is a value. -/
theorem ev_ctor_boxes {fl : WcbvFlags} {lenv : GlobalDeclarations} (hfl : fl.with_constructor_as_block = false)
    {ind : InductiveId} {c : Nat} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
    {cdecl : ConstructorBody} (hl : lookupCtor lenv ind c = some (mdecl, idecl, cdecl)) :
    ∀ m, m ≤ mdecl.npars → LBEval fl lenv (mkApps (.construct ind c []) (List.replicate m .box))
      (mkApps (.construct ind c []) (List.replicate m .box))
  | 0, _ => by
    show LBEval _ _ (.construct ind c []) (.construct ind c [])
    exact .atom (by simp [lbAtom, hfl, hl])
  | m + 1, hm => by
    rw [List.replicate_succ', mkApps_snoc]
    exact .construct hfl hl (ev_ctor_boxes hfl hl m (by omega)) (by simp; omega) (.atom rfl)

theorem drop_boxes (m p : Nat) (l : List LBTerm) :
    (List.replicate m LBTerm.box ++ l).drop (p + m) = l.drop p := by
  rw [show p + m = (List.replicate m LBTerm.box).length + p by simp; omega, List.drop_append]
  simp

variable {np}

/-- **Parameters as boxes preserve evaluation.** -/
theorem ap_eval {fl : WcbvFlags} {lenv : GlobalDeclarations} (hfl : fl.with_constructor_as_block = false)
    {t v : LBTerm} (h : LBEval fl lenv t v) : LBEval fl (mapLenv np lenv) (ap np t) (ap np v) := by
  induction h using LBEval.ind with
  | box _ _ iha iht => exact .box iha iht
  | beta _ _ _ ihf iha ihr =>
    rw [ap_csubst] at ihr
    exact .beta ihf iha ihr
  | zeta _ _ ihb ihr =>
    rw [ap_csubst] at ihr
    exact .zeta ihb ihr
  | @iota discr ind c args pars cdecl brs br res hfl' _ hcp hbr hlen hdrop _ ihd ihr =>
    rw [ap_mkApps] at ihd
    simp only [ap, apL] at ihd
    rw [← mkApps_append] at ihd
    show LBEval _ _ (.case (ind, pars + np ind.mutualBlockName) (ap np discr) (apB np brs)) _
    refine .iota hfl' ihd (by rw [ctorIsPropParsDecl_map, hcp]; rfl)
      (by rw [apB_eq, List.getElem?_map, hbr]; rfl) (by simp [hlen]; omega)
      (by rw [drop_boxes]; simpa using hdrop) ?_
    unfold iotaRed at ihr ⊢
    rw [ap_substl] at ihr
    rw [drop_boxes, ← List.map_drop, ← List.map_reverse]
    exact ihr
  | iotaBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @iotaSing discr ind pars brs n f res hpc _ hip hbrs _ ihd ihr =>
    show LBEval _ _ (.case (ind, pars + np ind.mutualBlockName) (ap np discr) (apB np brs)) _
    subst hbrs
    rw [ap_substl] at ihr
    refine .iotaSing hpc ihd (by rw [indIsPropAndPars_map, hip]; rfl) rfl ?_
    simpa [List.map_replicate, ap] using ihr
  | @fix f mfix idx argsv a av fn res hg _ _ hcu _ ihf iha ihr =>
    rw [ap_mkApps] at ihf
    simp only [ap] at ihf ihr
    rw [ap_mkApps] at ihr
    exact .fix hg ihf iha (by rw [cunfoldFix_ap, hcu]; simp) ihr
  | @fixValue f mfix idx argsv a av narg fn hg _ _ hcu hlt ihf iha =>
    rw [ap_mkApps] at ihf
    simp only [ap] at ihf
    show LBEval _ _ _ (ap np (.app (mkApps (.fix mfix idx) argsv) av))
    simp only [ap, ap_mkApps]
    exact .fixValue hg ihf iha (by rw [cunfoldFix_ap, hcu]; rfl) (by simpa using hlt)
  | @fix' f mfix idx narg fn a av res hg _ hcu _ _ ihf iha ihr =>
    simp only [ap] at ihf ihr
    exact .fix' hg ihf (by rw [cunfoldFix_ap, hcu]; rfl) iha ihr
  | @delta c decl body res hl hb _ ih =>
    exact .delta (by rw [lookupConst_map, hl]; rfl) (by simp [hb]) ih
  | @proj discr args cdecl a res p hfl' _ hcp hlen hget _ ihd iha =>
    rw [ap_mkApps] at ihd
    simp only [ap, apL] at ihd
    rw [← mkApps_append] at ihd
    refine .proj hfl' ihd (by rw [ctorIsPropParsDecl_map, hcp]; rfl) (by simp [hlen]; omega) ?_ iha
    rw [show p.paramCount + np p.indType.mutualBlockName + p.fieldIdx =
      (List.replicate (np p.indType.mutualBlockName) LBTerm.box).length + (p.paramCount + p.fieldIdx)
      by simp; omega, List.getElem?_append_right (by simp), List.length_replicate]
    simp [hget]
  | projBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @projProp discr p hpc _ hip ihd =>
    exact .projProp hpc ihd (by rw [indIsPropAndPars_map, hip]; rfl)
  | @construct ind c mdecl idecl cdecl f args a a' hfl' hl _ hlt _ ihf iha =>
    rw [ap_mkApps] at ihf
    simp only [ap, apL] at ihf
    rw [← mkApps_append] at ihf
    show LBEval _ _ _ (.app (ap np (mkApps (.construct ind c []) args)) (ap np a'))
    rw [ap_mkApps]
    simp only [ap, apL]
    rw [← mkApps_append]
    exact .construct hfl' (by rw [lookupCtor_map, hl]; rfl) ihf (by simp; omega) iha
  | constructBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @appCong f f' a a' _ hc _ ihf iha =>
    refine .appCong ihf ?_ iha
    rw [isLambdaT_ap, isBoxT_ap, isConstructApp_ap, isPrimApp_ap, isFixApp_ap, isFixT_ap]
    exact hc
  | prim => exact .prim
  | @atom t ha =>
    cases t with
    | box => exact .atom rfl
    | lambda na b => exact .atom rfl
    | fix defs i => exact .atom rfl
    | construct ind c args =>
      cases args with
      | nil =>
        simp only [lbAtom, Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at ha
        obtain ⟨_, ⟨⟨mdecl, idecl, cdecl⟩, hl⟩⟩ := ha
        have hl' := lookupCtor_map np lenv ind c
        rw [hl] at hl'
        simp only [ap, apL]
        exact ev_ctor_boxes hfl hl' _ (by simp)
      | cons _ _ => simp [lbAtom] at ha
    | case ip _ _ => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha

end NaturalModel.Struct3.ParBox
