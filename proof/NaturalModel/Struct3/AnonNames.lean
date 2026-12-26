import NaturalModel.Struct3.ParBox


set_option autoImplicit false

/-!
# Binder names do not matter for λ□ evaluation

`an t` replaces every binder name of `t` (λ, `let`, case branches, fixpoint names) by `.anon`;
`mapLenvA` does so in the bodies of constants. `an_eval`: `t ⇓ v` in `lenv` gives `an t ⇓ an v` in
`mapLenvA lenv`. The shipped erasure names binders after the Lean binders; the erasure `erS`
of Metalean terms names them `.anon`.
-/

namespace NaturalModel.Struct3.Anon

open EraseProof

mutual
/-- **Anonymous binders.** -/
def an : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => .lambda .anon (an b)
  | .letIn _ b b' => .letIn .anon (an b) (an b')
  | .app u v => .app (an u) (an v)
  | .const kn => .const kn
  | .construct i c args => .construct i c (anL args)
  | .case ip c brs => .case ip (an c) (anB brs)
  | .proj p c => .proj p (an c)
  | .fix defs i => .fix (anD defs) i
  | .prim p => .prim p
def anL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => an a :: anL as
def anB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (List.replicate ns.length .anon, an b) :: anB bs
def anD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨_, b, r⟩ :: ds => ⟨.anon, an b, r⟩ :: anD ds
end

theorem anL_eq : ∀ as : List LBTerm, anL as = as.map an
  | [] => rfl
  | a :: as => by simp [anL, anL_eq as]

theorem length_anD : ∀ ds : List (@FixDef LBTerm), (anD ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [anD, length_anD ds]

theorem an_mkApps : ∀ (as : List LBTerm) (h : LBTerm), an (mkApps h as) = mkApps (an h) (as.map an)
  | [], _ => rfl
  | a :: as, h => by simp only [mkApps, an_mkApps as, List.map_cons]; rfl

mutual
theorem an_csubst (t : LBTerm) : ∀ (u : LBTerm) (k : Nat),
    an (csubst t k u) = csubst (an t) k (an u)
  | .box, _ => rfl
  | .bvar n, k => by
    by_cases h1 : k = n <;> by_cases h2 : k < n <;> simp [csubst, an, h1, h2]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [csubst, an, an_csubst t b (k + 1)]
  | .letIn na b b', k => by simp only [csubst, an, an_csubst t b k, an_csubst t b' (k + 1)]
  | .app u v, k => by simp only [csubst, an, an_csubst t u k, an_csubst t v k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [csubst, an, anL_csubst t args k]
  | .case ip c brs, k => by simp only [csubst, an, an_csubst t c k, anB_csubst t brs k]
  | .proj p c, k => by simp only [csubst, an, an_csubst t c k]
  | .fix defs i, k => by
    simp only [csubst, an, length_anD, anD_csubst t defs (k + defs.length)]
  | .prim _, _ => rfl
theorem anL_csubst (t : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    anL (csubstL t k as) = csubstL (an t) k (anL as)
  | [], _ => rfl
  | a :: as, k => by simp only [csubstL, anL, an_csubst t a k, anL_csubst t as k]
theorem anB_csubst (t : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    anB (csubstB t k bs) = csubstB (an t) k (anB bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [csubstB, anB, an_csubst t b (k + ns.length), anB_csubst t bs k, List.length_replicate]
theorem anD_csubst (t : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    anD (csubstD t k ds) = csubstD (an t) k (anD ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [csubstD, anD, an_csubst t b k, anD_csubst t ds k]
end

theorem an_substl : ∀ (ts : List LBTerm) (b : LBTerm), an (substl ts b) = substl (ts.map an) (an b)
  | [], _ => rfl
  | t :: ts, b => by
    simp only [substl, List.foldl_cons, List.map_cons] at *
    have := an_substl ts (csubst t 0 b)
    simp only [substl] at this
    rw [this, an_csubst]

/-- The λ□ environment with anonymous binders in the bodies of constants. -/
def mapDeclA : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl cb) => (kn, .constantDecl ⟨cb.cst_body.map an⟩)
  | (kn, .inductiveDecl mib) => (kn, .inductiveDecl mib)

def mapLenvA (lenv : GlobalDeclarations) : GlobalDeclarations := lenv.map mapDeclA

theorem mapDeclA_fst (d : Kername × GlobalDecl) : (mapDeclA d).1 = d.1 := by
  obtain ⟨kn, d⟩ := d
  cases d <;> rfl

theorem find_mapLenvA (lenv : GlobalDeclarations) (kn : Kername) :
    (mapLenvA lenv).find? (·.1 == kn) = (lenv.find? (·.1 == kn)).map mapDeclA := by
  unfold mapLenvA
  rw [List.find?_map]
  congr 2
  funext d
  simp [Function.comp, mapDeclA_fst]

theorem lookupInd_mapA (lenv : GlobalDeclarations) (ind : InductiveId) :
    lookupInd (mapLenvA lenv) ind = lookupInd lenv ind := by
  unfold lookupInd
  rw [find_mapLenvA]
  cases lenv.find? (·.1 == ind.mutualBlockName) with
  | none => rfl
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d <;> rfl

theorem lookupCtor_mapA (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    lookupCtor (mapLenvA lenv) ind c = lookupCtor lenv ind c := by
  unfold lookupCtor; rw [lookupInd_mapA]

theorem ctorIsPropParsDecl_mapA (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    ctorIsPropParsDecl (mapLenvA lenv) ind c = ctorIsPropParsDecl lenv ind c := by
  unfold ctorIsPropParsDecl; rw [lookupCtor_mapA]

theorem indIsPropAndPars_mapA (lenv : GlobalDeclarations) (ind : InductiveId) :
    indIsPropAndPars (mapLenvA lenv) ind = indIsPropAndPars lenv ind := by
  unfold indIsPropAndPars; rw [lookupInd_mapA]

theorem lookupConst_mapA (lenv : GlobalDeclarations) (kn : Kername) :
    lookupConst (mapLenvA lenv) kn = (lookupConst lenv kn).map (fun cb => ⟨cb.cst_body.map an⟩) := by
  unfold lookupConst
  rw [find_mapLenvA]
  cases lenv.find? (·.1 == kn) with
  | none => rfl
  | some d =>
    obtain ⟨kn', d⟩ := d
    cases d <;> rfl

theorem headOf_an : ∀ t : LBTerm, headOf (an t) = an (headOf t)
  | .app f _ => by simp only [an, headOf]; exact headOf_an f
  | .box | .bvar _ | .fvar _ | .lambda _ _ | .letIn _ _ _ | .const _ | .construct _ _ _
  | .case _ _ _ | .proj _ _ | .fix _ _ | .prim _ => by simp [an, headOf]

theorem isLambdaT_an (t : LBTerm) : isLambdaT (an t) = isLambdaT t := by cases t <;> rfl
theorem isBoxT_an (t : LBTerm) : isBoxT (an t) = isBoxT t := by cases t <;> rfl
theorem isFixT_an (t : LBTerm) : isFixT (an t) = isFixT t := by cases t <;> rfl
theorem isFixApp_an (t : LBTerm) : isFixApp (an t) = isFixApp t := by
  unfold isFixApp; rw [headOf_an, isFixT_an]
theorem isConstructApp_an (t : LBTerm) : isConstructApp (an t) = isConstructApp t := by
  unfold isConstructApp; rw [headOf_an]; cases headOf t <;> rfl
theorem isPrimApp_an (t : LBTerm) : isPrimApp (an t) = isPrimApp t := by
  unfold isPrimApp; rw [headOf_an]; cases headOf t <;> rfl

theorem anB_eq : ∀ bs : List (List BinderName × LBTerm),
    anB bs = bs.map (fun b => (List.replicate b.1.length .anon, an b.2))
  | [] => rfl
  | (ns, b) :: bs => by simp [anB, anB_eq bs]

theorem anD_eq : ∀ ds : List (@FixDef LBTerm),
    anD ds = ds.map (fun d => ⟨.anon, an d.body, d.principalArgIdx⟩)
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp [anD, anD_eq ds]

theorem fixSubst_an (defs : List (@FixDef LBTerm)) :
    fixSubst (anD defs) = (fixSubst defs).map an := by
  simp only [fixSubst, length_anD, List.map_map]
  rfl

theorem cunfoldFix_an (defs : List (@FixDef LBTerm)) (i : Nat) :
    cunfoldFix (anD defs) i = (cunfoldFix defs i).map (fun x => (x.1, an x.2)) := by
  unfold cunfoldFix
  rw [fixSubst_an, anD_eq, List.getElem?_map]
  cases defs[i]? with
  | none => rfl
  | some d => simp [an_substl]

/-- **Anonymous binders preserve evaluation.** -/
theorem an_eval {fl : WcbvFlags} {lenv : GlobalDeclarations} (hfl : fl.with_constructor_as_block = false)
    {t v : LBTerm} (h : LBEval fl lenv t v) : LBEval fl (mapLenvA lenv) (an t) (an v) := by
  induction h using LBEval.ind with
  | box _ _ iha iht => exact .box iha iht
  | beta _ _ _ ihf iha ihr => rw [an_csubst] at ihr; exact .beta ihf iha ihr
  | zeta _ _ ihb ihr => rw [an_csubst] at ihr; exact .zeta ihb ihr
  | @iota discr ind c args pars cdecl brs br res hfl' _ hcp hbr hlen hdrop _ ihd ihr =>
    rw [an_mkApps] at ihd
    refine .iota hfl' ihd (by rw [ctorIsPropParsDecl_mapA, hcp])
      (by rw [anB_eq, List.getElem?_map, hbr]; rfl) (by simp [hlen])
      (by simpa using hdrop) ?_
    unfold iotaRed at ihr ⊢
    rw [an_substl] at ihr
    rw [← List.map_drop, ← List.map_reverse]
    exact ihr
  | iotaBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @iotaSing discr ind pars brs n f res hpc _ hip hbrs _ ihd ihr =>
    subst hbrs
    rw [an_substl] at ihr
    refine .iotaSing hpc ihd (by rw [indIsPropAndPars_mapA, hip]) rfl ?_
    simpa [List.map_replicate, an] using ihr
  | @fix f mfix idx argsv a av fn res hg _ _ hcu _ ihf iha ihr =>
    rw [an_mkApps] at ihf
    simp only [an] at ihf ihr
    rw [an_mkApps] at ihr
    exact .fix hg ihf iha (by rw [cunfoldFix_an, hcu]; simp) ihr
  | @fixValue f mfix idx argsv a av narg fn hg _ _ hcu hlt ihf iha =>
    rw [an_mkApps] at ihf
    simp only [an] at ihf
    show LBEval _ _ _ (an (.app (mkApps (.fix mfix idx) argsv) av))
    simp only [an, an_mkApps]
    exact .fixValue hg ihf iha (by rw [cunfoldFix_an, hcu]; rfl) (by simpa using hlt)
  | @fix' f mfix idx narg fn a av res hg _ hcu _ _ ihf iha ihr =>
    simp only [an] at ihf ihr
    exact .fix' hg ihf (by rw [cunfoldFix_an, hcu]; rfl) iha ihr
  | @delta c decl body res hl hb _ ih =>
    exact .delta (by rw [lookupConst_mapA, hl]; rfl) (by simp [hb]) ih
  | @proj discr args cdecl a res p hfl' _ hcp hlen hget _ ihd iha =>
    rw [an_mkApps] at ihd
    exact .proj hfl' ihd (by rw [ctorIsPropParsDecl_mapA, hcp]) (by simp [hlen])
      (by simp [hget]) iha
  | projBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @projProp discr p hpc _ hip ihd =>
    exact .projProp hpc ihd (by rw [indIsPropAndPars_mapA, hip])
  | @construct ind c mdecl idecl cdecl f args a a' hfl' hl _ hlt _ ihf iha =>
    rw [an_mkApps] at ihf
    show LBEval _ _ _ (.app (an (mkApps (.construct ind c []) args)) (an a'))
    rw [an_mkApps]
    exact .construct hfl' (by rw [lookupCtor_mapA, hl]) ihf (by simpa using hlt) iha
  | constructBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @appCong f f' a a' _ hc _ ihf iha =>
    refine .appCong ihf ?_ iha
    rw [isLambdaT_an, isBoxT_an, isConstructApp_an, isPrimApp_an, isFixApp_an, isFixT_an]
    exact hc
  | prim => exact .prim
  | @atom t ha =>
    refine .atom ?_
    cases t with
    | construct ind c args =>
      cases args with
      | nil => simpa [an, anL, lbAtom, lookupCtor_mapA] using ha
      | cons _ _ => simp [lbAtom] at ha
    | _ => revert ha; simp [an, lbAtom]

end NaturalModel.Struct3.Anon
