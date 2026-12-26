import NaturalModel.Struct3.ParBox

set_option autoImplicit false

/-!
# Evaluation depends on the declarations only through their lookups

`LBEval fl lenv` reads `lenv` through `lookupConst`, `ctorIsPropParsDecl`, `indIsPropAndPars` and,
for constructor applications and atoms, the parameter count and constructor body of
`lookupCtor`. Two declaration lists that agree on these (`LenvEquiv`) have the same runs
(`eval_transfer`). Declaration lists that differ in their order or in the projection bodies of an
inductive agree on them.
-/

namespace NaturalModel.Struct3.LenvTransfer

open EraseProof

/-- Two declaration lists with the same lookups. -/
structure LenvEquiv (l₁ l₂ : GlobalDeclarations) : Prop where
  const : ∀ kn, lookupConst l₁ kn = lookupConst l₂ kn
  ctor : ∀ ind c, ctorIsPropParsDecl l₁ ind c = ctorIsPropParsDecl l₂ ind c
  ind : ∀ ind, indIsPropAndPars l₁ ind = indIsPropAndPars l₂ ind
  ctorN : ∀ ind c, (lookupCtor l₁ ind c).map (fun x => (x.1.npars, x.2.2)) =
    (lookupCtor l₂ ind c).map (fun x => (x.1.npars, x.2.2))

theorem lookupCtor_of {l₁ l₂ : GlobalDeclarations} (h : LenvEquiv l₁ l₂) {ind : InductiveId}
    {c : Nat} {mdecl idecl cdecl} (hl : lookupCtor l₁ ind c = some (mdecl, idecl, cdecl)) :
    ∃ mdecl' idecl', lookupCtor l₂ ind c = some (mdecl', idecl', cdecl) ∧
      mdecl'.npars = mdecl.npars := by
  have e := h.ctorN ind c
  rw [hl] at e
  cases h2 : lookupCtor l₂ ind c with
  | none => rw [h2] at e; cases e
  | some x =>
    obtain ⟨m', i', c'⟩ := x
    rw [h2] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst e2
    exact ⟨m', i', rfl, e1.symm⟩

/-- **Runs transfer between declaration lists with the same lookups.** -/
theorem eval_transfer {fl : WcbvFlags} {l₁ l₂ : GlobalDeclarations} (h : LenvEquiv l₁ l₂)
    {t v : LBTerm} (hev : LBEval fl l₁ t v) : LBEval fl l₂ t v := by
  induction hev using LBEval.ind with
  | box _ _ iha iht => exact .box iha iht
  | beta _ _ _ ihf iha ihr => exact .beta ihf iha ihr
  | zeta _ _ ihb ihr => exact .zeta ihb ihr
  | iota hfl' _ hcp hbr hlen hdrop _ ihd ihr =>
    exact .iota hfl' ihd (by rw [← h.ctor, hcp]) hbr hlen hdrop ihr
  | iotaBlock hfl' _ hcp hbr hlen hdrop _ ihd ihr =>
    exact .iotaBlock hfl' ihd (by rw [← h.ctor, hcp]) hbr hlen hdrop ihr
  | iotaSing hpc _ hip hbrs _ ihd ihr =>
    exact .iotaSing hpc ihd (by rw [← h.ind, hip]) hbrs ihr
  | fix hg _ _ hcu _ ihf iha ihr => exact .fix hg ihf iha hcu ihr
  | fixValue hg _ _ hcu hlt ihf iha => exact .fixValue hg ihf iha hcu hlt
  | fix' hg _ hcu _ _ ihf iha ihr => exact .fix' hg ihf hcu iha ihr
  | delta hl hb _ ih => exact .delta (by rw [← h.const, hl]) hb ih
  | proj hfl' _ hcp hlen hget _ ihd iha =>
    exact .proj hfl' ihd (by rw [← h.ctor, hcp]) hlen hget iha
  | projBlock hfl' _ hcp hlen hget _ ihd iha =>
    exact .projBlock hfl' ihd (by rw [← h.ctor, hcp]) hlen hget iha
  | projProp hpc _ hip ihd => exact .projProp hpc ihd (by rw [← h.ind, hip])
  | construct hfl' hl _ hlt _ ihf iha =>
    obtain ⟨m', i', hl', hn⟩ := lookupCtor_of h hl
    exact .construct hfl' hl' ihf (by rw [hn]; exact hlt) iha
  | constructBlock hfl' hl hlen hf2 ih =>
    obtain ⟨m', i', hl', hn⟩ := lookupCtor_of h hl
    refine .constructBlock hfl' hl' (by rw [hn]; exact hlen) ?_
    clear hl hl' hlen hn hf2
    induction ih with
    | nil => exact .nil
    | cons hh _ ihr =>
      obtain ⟨_, hh⟩ := hh
      exact .cons hh ihr
  | appCong _ hc _ ihf iha => exact .appCong ihf hc iha
  | prim => exact .prim
  | @atom t ha =>
    refine .atom ?_
    cases t with
    | construct ind c args =>
      cases args with
      | nil =>
        simp only [lbAtom, Bool.and_eq_true, Bool.not_eq_true'] at ha ⊢
        refine ⟨ha.1, ?_⟩
        have e := h.ctorN ind c
        have h1 := ha.2
        rw [Option.isSome_iff_exists] at h1 ⊢
        obtain ⟨x, hx⟩ := h1
        rw [hx] at e
        cases h2 : lookupCtor l₂ ind c with
        | none => rw [h2] at e; cases e
        | some y => exact ⟨y, rfl⟩
      | cons _ _ => simp [lbAtom] at ha
    | _ => simp_all [lbAtom]

end NaturalModel.Struct3.LenvTransfer
