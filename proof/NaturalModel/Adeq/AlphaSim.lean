import NaturalModel.Struct3.AnonNames

set_option autoImplicit false

/-!
# λ□ evaluation is invariant under α-equivalence

Two λ□ terms are α-equivalent when they agree after every binder name is replaced by `.anon`
(`Anon.an`, file `NaturalModel.Struct3.AnonNames`). `an_eval` there transports a run of `x` to a run of
`an x` in `mapLenvA lenv`. This file proves the simulation in the form a proof of adequacy needs:
a run of `x` in `l₁` gives a run of every α-equivalent `y` in every `l₂` whose bodies are
α-equivalent to those of `l₁` (`alpha_eval`), with α-equivalent results. Since the relation is
symmetric, a run of the reference erasure gives a run of the emitted program (`alpha_eval_an`).

The proof is by induction on the run of `x`; each case inverts `an` at the shape of `x`
(`an_inv_app` and the other inversion lemmas) and uses that `an` commutes with substitution (`an_csubst`, `an_substl`), with the
lookups of the declarations (`lookupConst_mapA`, `ctorIsPropParsDecl_mapA`) and with the unfolding
of fixpoints (`cunfoldFix_an`).
-/

namespace NaturalModel.Adeq

open EraseProof NaturalModel.Struct3.Anon

/-! ## Inversion of `an` -/

theorem an_inv_app {y p q : LBTerm} (h : an y = .app p q) :
    ∃ f a, y = .app f a ∧ an f = p ∧ an a = q := by
  cases y <;> simp [an] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem an_inv_lambda {y b : LBTerm} {na : BinderName} (h : an y = .lambda na b) :
    ∃ na' b', y = .lambda na' b' ∧ an b' = b := by
  cases y <;> simp [an] at h
  exact ⟨_, _, rfl, h.2⟩

theorem an_inv_letIn {y b b' : LBTerm} {na : BinderName} (h : an y = .letIn na b b') :
    ∃ na' c c', y = .letIn na' c c' ∧ an c = b ∧ an c' = b' := by
  cases y <;> simp [an] at h
  exact ⟨_, _, _, rfl, h.2.1, h.2.2⟩

theorem an_inv_case {y c : LBTerm} {ip : InductiveId × Nat}
    {brs : List (List BinderName × LBTerm)} (h : an y = .case ip c brs) :
    ∃ c' brs', y = .case ip c' brs' ∧ an c' = c ∧ anB brs' = brs := by
  cases y <;> simp [an] at h
  obtain ⟨rfl, h1, h2⟩ := h
  exact ⟨_, _, rfl, h1, h2⟩

theorem an_inv_proj {y c : LBTerm} {p : ProjectionInfo} (h : an y = .proj p c) :
    ∃ c', y = .proj p c' ∧ an c' = c := by
  cases y <;> simp [an] at h
  obtain ⟨rfl, h1⟩ := h
  exact ⟨_, rfl, h1⟩

theorem an_inv_const {y : LBTerm} {kn : Kername} (h : an y = .const kn) : y = .const kn := by
  cases y <;> simp [an] at h
  rw [h]

theorem an_inv_box {y : LBTerm} (h : an y = .box) : y = .box := by
  cases y <;> simp [an] at h
  rfl

theorem an_inv_fix {y : LBTerm} {ds : List (@FixDef LBTerm)} {i : Nat} (h : an y = .fix ds i) :
    ∃ ds', y = .fix ds' i ∧ anD ds' = ds := by
  cases y <;> simp [an] at h
  obtain ⟨h1, rfl⟩ := h
  exact ⟨_, rfl, h1⟩

theorem an_inv_construct {y : LBTerm} {i : InductiveId} {c : Nat} {args : List LBTerm}
    (h : an y = .construct i c args) : ∃ args', y = .construct i c args' ∧ anL args' = args := by
  cases y <;> simp [an] at h
  obtain ⟨rfl, rfl, h1⟩ := h
  exact ⟨_, rfl, h1⟩

/-- `an y` is an application spine: so is `y`, with α-equivalent head and arguments. -/
theorem an_inv_mkApps : ∀ (args : List LBTerm) {y hd : LBTerm}, an y = mkApps hd args →
    ∃ hd' args', y = mkApps hd' args' ∧ an hd' = hd ∧ args'.map an = args
  | [], y, hd, h => ⟨y, [], rfl, h, rfl⟩
  | a :: as, y, hd, h => by
    obtain ⟨h1, as', rfl, e1, rfl⟩ := an_inv_mkApps as (y := y) (hd := .app hd a) h
    obtain ⟨f, a', rfl, rfl, rfl⟩ := an_inv_app e1
    exact ⟨f, a' :: as', rfl, rfl, rfl⟩

/-- `an y` is a constructor applied to a spine: so is `y`. -/
theorem an_inv_ctorApps {y : LBTerm} {i : InductiveId} {c : Nat} {args : List LBTerm}
    (h : an y = mkApps (.construct i c []) args) :
    ∃ args', y = mkApps (.construct i c []) args' ∧ args'.map an = args := by
  obtain ⟨hd, args', rfl, e1, rfl⟩ := an_inv_mkApps args h
  obtain ⟨as, rfl, e2⟩ := an_inv_construct e1
  cases as with
  | nil => exact ⟨args', rfl, rfl⟩
  | cons _ _ => simp [anL] at e2

/-- `an y` is a fixpoint applied to a spine: so is `y`. -/
theorem an_inv_fixApps {y : LBTerm} {ds : List (@FixDef LBTerm)} {i : Nat} {args : List LBTerm}
    (h : an y = mkApps (.fix ds i) args) :
    ∃ ds' args', y = mkApps (.fix ds' i) args' ∧ anD ds' = ds ∧ args'.map an = args := by
  obtain ⟨hd, args', rfl, e1, rfl⟩ := an_inv_mkApps args h
  obtain ⟨ds', rfl, e2⟩ := an_inv_fix e1
  exact ⟨ds', args', rfl, e2, rfl⟩

/-! ## Facts used by the simulation -/

theorem map_an_eq_length {as bs : List LBTerm} (h : as.map an = bs.map an) :
    as.length = bs.length := by
  have := congrArg List.length h
  simpa using this

theorem an_mkApps_eq {h₁ h₂ : LBTerm} {as bs : List LBTerm} (e₁ : an h₁ = an h₂)
    (e₂ : as.map an = bs.map an) : an (mkApps h₁ as) = an (mkApps h₂ bs) := by
  rw [an_mkApps, an_mkApps, e₁, e₂]

theorem an_csubst_eq {a a' b b' : LBTerm} (k : Nat) (ea : an a = an a') (eb : an b = an b') :
    an (csubst a k b) = an (csubst a' k b') := by
  rw [an_csubst, an_csubst, ea, eb]

theorem an_substl_eq {ts ts' : List LBTerm} {b b' : LBTerm} (et : ts.map an = ts'.map an)
    (eb : an b = an b') : an (substl ts b) = an (substl ts' b') := by
  rw [an_substl, an_substl, et, eb]

theorem cunfoldFix_anD_eq {ds ds' : List (@FixDef LBTerm)} (e : anD ds = anD ds') {i narg : Nat}
    {fn : LBTerm} (h : cunfoldFix ds i = some (narg, fn)) :
    ∃ fn', cunfoldFix ds' i = some (narg, fn') ∧ an fn' = an fn := by
  have h1 := cunfoldFix_an ds i
  rw [e, cunfoldFix_an ds' i, h] at h1
  cases h2 : cunfoldFix ds' i with
  | none => rw [h2] at h1; cases h1
  | some x =>
    rw [h2] at h1
    obtain ⟨n', fn'⟩ := x
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, e2⟩ := h1
    exact ⟨fn', rfl, e2⟩

theorem getElem?_map_an {as bs : List LBTerm} (e : as.map an = bs.map an) {k : Nat} {a : LBTerm}
    (h : as[k]? = some a) : ∃ b, bs[k]? = some b ∧ an b = an a := by
  have h1 := congrArg (·[k]?) e
  simp only [List.getElem?_map, h, Option.map_some] at h1
  cases h2 : bs[k]? with
  | none => rw [h2] at h1; cases h1
  | some b =>
    rw [h2] at h1
    exact ⟨b, rfl, (Option.some.inj h1).symm⟩

theorem anB_getElem? {brs brs' : List (List BinderName × LBTerm)} (e : anB brs' = anB brs) {c : Nat}
    {br : List BinderName × LBTerm} (h : brs[c]? = some br) :
    ∃ br', brs'[c]? = some br' ∧ br'.1.length = br.1.length ∧ an br'.2 = an br.2 := by
  rw [anB_eq, anB_eq] at e
  have h1 := congrArg (·[c]?) e
  simp only [List.getElem?_map, h, Option.map_some] at h1
  cases h2 : brs'[c]? with
  | none => rw [h2] at h1; cases h1
  | some br' =>
    rw [h2] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨e1, e2⟩ := h1
    have := congrArg List.length e1
    simp only [List.length_replicate] at this
    exact ⟨br', rfl, this, e2⟩

theorem map_an_drop {as bs : List LBTerm} (e : as.map an = bs.map an) (k : Nat) :
    (as.drop k).reverse.map an = (bs.drop k).reverse.map an := by
  rw [List.map_reverse, List.map_reverse, List.map_drop, List.map_drop, e]

theorem map_an_of_anL {as bs : List LBTerm} (e : anL as = bs) : as.map an = bs := by
  rw [← e, anL_eq]

/-- The test of `appCong` is invariant under `an`. -/
theorem appCongTest_an {fl : WcbvFlags} {v w : LBTerm} (e : an w = an v) :
    (isLambdaT w || (if fl.with_guarded_fix then isFixApp w else isFixT w) || isBoxT w ||
        isConstructApp w || isPrimApp w) =
      (isLambdaT v || (if fl.with_guarded_fix then isFixApp v else isFixT v) || isBoxT v ||
        isConstructApp v || isPrimApp v) := by
  rw [← isLambdaT_an w, ← isFixApp_an w, ← isFixT_an w, ← isBoxT_an w, ← isConstructApp_an w,
    ← isPrimApp_an w, e, isLambdaT_an, isFixApp_an, isFixT_an, isBoxT_an, isConstructApp_an,
    isPrimApp_an]

/-! ## The simulation -/

section Sim

variable {fl : WcbvFlags} {l₁ l₂ : GlobalDeclarations}

theorem lookupConst_eq_of_mapA (hl : mapLenvA l₁ = mapLenvA l₂) {c : Kername}
    {decl : ConstantBody} {body : LBTerm} (h₁ : lookupConst l₁ c = some decl)
    (h₂ : decl.cst_body = some body) :
    ∃ decl' body', lookupConst l₂ c = some decl' ∧ decl'.cst_body = some body' ∧
      an body' = an body := by
  have e := lookupConst_mapA l₁ c
  rw [hl, lookupConst_mapA, h₁] at e
  cases h3 : lookupConst l₂ c with
  | none => rw [h3] at e; cases e
  | some decl' =>
    rw [h3] at e
    simp only [Option.map_some, Option.some.injEq, ConstantBody.mk.injEq] at e
    rw [h₂] at e
    cases h4 : decl'.cst_body with
    | none => rw [h4] at e; cases e
    | some body' =>
      rw [h4] at e
      exact ⟨decl', body', rfl, h4, Option.some.inj e⟩

theorem ctorIsPropParsDecl_eq_of_mapA (hl : mapLenvA l₁ = mapLenvA l₂) (ind : InductiveId)
    (c : Nat) : ctorIsPropParsDecl l₂ ind c = ctorIsPropParsDecl l₁ ind c := by
  rw [← ctorIsPropParsDecl_mapA l₂, ← hl, ctorIsPropParsDecl_mapA]

theorem indIsPropAndPars_eq_of_mapA (hl : mapLenvA l₁ = mapLenvA l₂) (ind : InductiveId) :
    indIsPropAndPars l₂ ind = indIsPropAndPars l₁ ind := by
  rw [← indIsPropAndPars_mapA l₂, ← hl, indIsPropAndPars_mapA]

theorem lookupCtor_eq_of_mapA (hl : mapLenvA l₁ = mapLenvA l₂) (ind : InductiveId) (c : Nat) :
    lookupCtor l₂ ind c = lookupCtor l₁ ind c := by
  rw [← lookupCtor_mapA l₂, ← hl, lookupCtor_mapA]

/-- **λ□ evaluation is invariant under α-equivalence**, of the term and of the bodies of the
declarations. -/
theorem alpha_eval (hfl : fl.with_constructor_as_block = false)
    (hl : mapLenvA l₁ = mapLenvA l₂) {x v : LBTerm} (h : LBEval fl l₁ x v) :
    ∀ y, an y = an x → ∃ w, LBEval fl l₂ y w ∧ an w = an v := by
  induction h using LBEval.ind with
  | box _ _ iha iht =>
    intro y hy
    obtain ⟨f, a, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁⟩ := iha f e1
    obtain ⟨w₂, h₂, _⟩ := iht a e2
    have hw : w₁ = .box := an_inv_box (by simpa [an] using e₁)
    subst hw
    exact ⟨.box, .box h₁ h₂, rfl⟩
  | beta _ _ _ ihf iha ihr =>
    intro y hy
    obtain ⟨f, a, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁⟩ := ihf f e1
    obtain ⟨na', b', rfl, eb⟩ := an_inv_lambda (by simpa [an] using e₁)
    obtain ⟨w₂, h₂, e₂⟩ := iha a e2
    obtain ⟨w₃, h₃, e₃⟩ := ihr _ (an_csubst_eq 0 e₂ eb)
    exact ⟨w₃, .beta h₁ h₂ h₃, e₃⟩
  | zeta _ _ ihb ihr =>
    intro y hy
    obtain ⟨na', c, c', rfl, e1, e2⟩ := an_inv_letIn hy
    obtain ⟨w₁, h₁, e₁⟩ := ihb c e1
    obtain ⟨w₂, h₂, e₂⟩ := ihr _ (an_csubst_eq 0 e₁ e2)
    exact ⟨w₂, .zeta h₁ h₂, e₂⟩
  | @iota discr ind c args pars cdecl brs br res hfl' _ hcp hbr hlen hdrop _ ihd ihr =>
    intro y hy
    obtain ⟨c', brs', rfl, e1, e2⟩ := an_inv_case hy
    obtain ⟨w₁, h₁, e₁⟩ := ihd c' e1
    rw [an_mkApps] at e₁
    obtain ⟨args', rfl, ea⟩ := an_inv_ctorApps e₁
    obtain ⟨br', hbr', hl', eb⟩ := anB_getElem? e2 hbr
    have hlen' : args'.length = args.length := by simpa using congrArg List.length ea
    obtain ⟨w₂, h₂, e₂⟩ := ihr _ (an_substl_eq (map_an_drop ea pars) eb)
    refine ⟨w₂, .iota hfl' h₁ (by rw [ctorIsPropParsDecl_eq_of_mapA hl, hcp]) hbr'
      (by rw [hlen', hlen]) (by rw [List.length_drop, hlen', hl', ← hdrop, List.length_drop])
      h₂, e₂⟩
  | iotaBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @iotaSing discr ind pars brs n f res hpc _ hip hbrs _ ihd ihr =>
    intro y hy
    subst hbrs
    obtain ⟨c', brs', rfl, e1, e2⟩ := an_inv_case hy
    obtain ⟨w₁, h₁, e₁⟩ := ihd c' e1
    have hb' := an_inv_box (by simpa [an] using e₁)
    subst hb'
    cases brs' with
    | nil => simp [anB] at e2
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [anB] at e2
      | nil =>
        obtain ⟨n', f'⟩ := b
        simp only [anB, List.cons.injEq, Prod.mk.injEq, and_true] at e2
        obtain ⟨en, ef⟩ := e2
        have hn : n'.length = n.length := by
          simpa using congrArg List.length en
        obtain ⟨w₂, h₂, e₂⟩ := ihr _ (an_substl_eq (ts := List.replicate n'.length LBTerm.box)
          (ts' := List.replicate n.length LBTerm.box) (by rw [hn]) ef)
        refine ⟨w₂, .iotaSing hpc h₁ (by rw [indIsPropAndPars_eq_of_mapA hl, hip]) rfl ?_, e₂⟩
        exact h₂
  | @fix f mfix idx argsv a av fn res hg _ _ hcu _ ihf iha ihr =>
    intro y hy
    obtain ⟨f', a', rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁⟩ := ihf f' e1
    rw [an_mkApps] at e₁
    obtain ⟨ds', args', rfl, ed, ea⟩ := an_inv_fixApps (by simpa [an] using e₁)
    obtain ⟨w₂, h₂, e₂⟩ := iha a' e2
    obtain ⟨fn', hcu', efn⟩ := cunfoldFix_anD_eq (by simpa [an] using ed.symm) hcu
    have hlen : args'.length = argsv.length := map_an_eq_length ea
    obtain ⟨w₃, h₃, e₃⟩ := ihr (.app (mkApps fn' args') w₂)
      (by simp only [an]; rw [an_mkApps_eq efn ea, e₂])
    exact ⟨w₃, .fix hg h₁ h₂ (by rw [hlen]; exact hcu') h₃, e₃⟩
  | @fixValue f mfix idx argsv a av narg fn hg _ _ hcu hlt ihf iha =>
    intro y hy
    obtain ⟨f', a', rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁⟩ := ihf f' e1
    rw [an_mkApps] at e₁
    obtain ⟨ds', args', rfl, ed, ea⟩ := an_inv_fixApps (by simpa [an] using e₁)
    obtain ⟨w₂, h₂, e₂⟩ := iha a' e2
    obtain ⟨fn', hcu', _⟩ := cunfoldFix_anD_eq (by simpa [an] using ed.symm) hcu
    have hlen : args'.length = argsv.length := map_an_eq_length ea
    refine ⟨_, .fixValue hg h₁ h₂ hcu' (by rw [hlen]; exact hlt), ?_⟩
    simp only [an]
    rw [an_mkApps, an_mkApps, e₂, ea]
    simp only [an, ed]
  | @fix' f mfix idx narg fn a av res hg _ hcu _ _ ihf iha ihr =>
    intro y hy
    obtain ⟨f', a', rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁⟩ := ihf f' e1
    obtain ⟨ds', rfl, ed⟩ := an_inv_fix (by simpa [an] using e₁)
    obtain ⟨fn', hcu', efn⟩ := cunfoldFix_anD_eq ed.symm hcu
    obtain ⟨w₂, h₂, e₂⟩ := iha a' e2
    obtain ⟨w₃, h₃, e₃⟩ := ihr (.app fn' w₂) (by simp only [an]; rw [efn, e₂])
    exact ⟨w₃, .fix' hg h₁ hcu' h₂ h₃, e₃⟩
  | @delta c decl body res hlk hb _ ih =>
    intro y hy
    have hyc : y = .const c := an_inv_const (by simpa [an] using hy)
    subst hyc
    obtain ⟨decl', body', hl', hb', eb⟩ := lookupConst_eq_of_mapA hl hlk hb
    obtain ⟨w, hw, ew⟩ := ih body' eb
    exact ⟨w, .delta hl' hb' hw, ew⟩
  | @proj discr args cdecl a res p hfl' _ hcp hlen hget _ ihd iha =>
    intro y hy
    obtain ⟨c', rfl, e1⟩ := an_inv_proj hy
    obtain ⟨w₁, h₁, e₁⟩ := ihd c' e1
    rw [an_mkApps] at e₁
    obtain ⟨args', rfl, ea⟩ := an_inv_ctorApps e₁
    have hlen' : args'.length = args.length := by simpa using congrArg List.length ea
    obtain ⟨a', ha', ea2⟩ := getElem?_map_an ea.symm hget
    obtain ⟨w₂, h₂, e₂⟩ := iha a' ea2
    exact ⟨w₂, .proj hfl' h₁ (by rw [ctorIsPropParsDecl_eq_of_mapA hl, hcp])
      (by rw [hlen', hlen]) ha' h₂, e₂⟩
  | projBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @projProp discr p hpc _ hip ihd =>
    intro y hy
    obtain ⟨c', rfl, e1⟩ := an_inv_proj hy
    obtain ⟨w₁, h₁, e₁⟩ := ihd c' e1
    have hw : w₁ = .box := an_inv_box (by simpa [an] using e₁)
    subst hw
    exact ⟨.box, .projProp hpc h₁ (by rw [indIsPropAndPars_eq_of_mapA hl, hip]), rfl⟩
  | @construct ind c mdecl idecl cdecl f args a a' hfl' hlk _ hlt _ ihf iha =>
    intro y hy
    obtain ⟨f', b, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁⟩ := ihf f' e1
    rw [an_mkApps] at e₁
    obtain ⟨args', rfl, ea⟩ := an_inv_ctorApps e₁
    have hlen' : args'.length = args.length := by simpa using congrArg List.length ea
    obtain ⟨w₂, h₂, e₂⟩ := iha b e2
    refine ⟨_, .construct hfl' (by rw [lookupCtor_eq_of_mapA hl, hlk]) h₁ (by rw [hlen']; exact hlt)
      h₂, ?_⟩
    simp only [an]
    rw [an_mkApps, an_mkApps, ea, e₂]
  | constructBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @appCong f f' a a' _ hc _ ihf iha =>
    intro y hy
    obtain ⟨g, b, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁⟩ := ihf g e1
    obtain ⟨w₂, h₂, e₂⟩ := iha b e2
    refine ⟨.app w₁ w₂, .appCong h₁ (by rw [appCongTest_an e₁]; exact hc) h₂, ?_⟩
    simp only [an]
    rw [e₁, e₂]
  | @prim p =>
    intro y hy
    cases y <;> simp [an] at hy
    subst hy
    exact ⟨_, .prim, rfl⟩
  | @atom t ha =>
    intro y hy
    refine ⟨y, .atom ?_, hy⟩
    cases t with
    | box =>
      have hyb : y = .box := an_inv_box (by simpa [an] using hy)
      subst hyb
      rfl
    | lambda na b =>
      obtain ⟨_, _, rfl, _⟩ := an_inv_lambda (by simpa [an] using hy)
      rfl
    | fix ds i =>
      obtain ⟨_, rfl, _⟩ := an_inv_fix (by simpa [an] using hy)
      rfl
    | construct ind c args =>
      cases args with
      | nil =>
        obtain ⟨as, rfl, e⟩ := an_inv_construct (by simpa [an, anL] using hy)
        cases as with
        | nil =>
          simpa [lbAtom, lookupCtor_eq_of_mapA hl] using ha
        | cons _ _ => simp [anL] at e
      | cons _ _ => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha

end Sim

/-- **A run of `x` gives a run of every term α-equivalent to it**, in declarations α-equivalent to
those of `x`'s run. -/
theorem alpha_eval_an {fl : WcbvFlags} (hfl : fl.with_constructor_as_block = false)
    {l₁ l₂ : GlobalDeclarations} (hl : mapLenvA l₂ = mapLenvA l₁) {x v y : LBTerm}
    (hxy : an y = an x) (h : LBEval fl l₁ x v) : ∃ w, LBEval fl l₂ y w ∧ an w = an v :=
  alpha_eval hfl hl.symm h y hxy

end NaturalModel.Adeq
