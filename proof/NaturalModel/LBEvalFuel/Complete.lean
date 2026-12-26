import NaturalModel.LBEvalFuel.Sound
import NaturalModel.LBEvalFuel.Mono
import EraseProof.TargetFacts

/-!
# Completeness of the λ□ fuel evaluator for `LBEval defaultFlags`

`lbEvalFuel_complete`: if `t` evaluates to `v` under `LBEval defaultFlags`, then the fuel
evaluator returns `v` on `t` at some fuel. By
induction on the derivation (`LBEval.ind`): each rule is the branch of `step` that the shape of
the evaluated premises selects, and the fuel of the premises is lifted to a common bound by
`lbEvalFuel_mono`.
-/

open Lean EraseProof

namespace NaturalModel.LBEvalFuel

theorem decompApps_mkApps : ∀ (t : LBTerm) (args : List LBTerm),
    decompApps (mkApps t args) = ((decompApps t).1, (decompApps t).2 ++ args)
  | t, [] => by simp [mkApps]
  | t, a :: as => by
    rw [mkApps, decompApps_mkApps (.app t a) as]
    simp [decompApps]

theorem mkApps_ne_of_headOf {h t : LBTerm} {args : List LBTerm} (hh : headOf h ≠ headOf t) :
    mkApps h args ≠ t := by
  intro e
  have := congrArg headOf e
  rw [headOf_mkApps] at this
  exact hh this

theorem appStep_fix {ev : LBTerm → Option LBTerm} {lenv : GlobalDeclarations}
    {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {argsv : List LBTerm} {fn a' : LBTerm}
    (hcu : cunfoldFix mfix idx = some (narg, fn)) :
    appStep ev lenv (mkApps (.fix mfix idx) argsv) a' =
      if narg = argsv.length then ev (.app (mkApps fn argsv) a')
      else if argsv.length < narg then some (.app (mkApps (.fix mfix idx) argsv) a') else none := by
  unfold appStep
  split
  · rename_i e; exact absurd e (mkApps_ne_of_headOf (by simp [headOf]))
  · rename_i e; exact absurd e (mkApps_ne_of_headOf (by simp [headOf]))
  · rw [decompApps_mkApps]
    simp only [decompApps, List.nil_append, hcu]

theorem appStep_ctor {ev : LBTerm → Option LBTerm} {lenv : GlobalDeclarations}
    {ind : InductiveId} {c : Nat} {args : List LBTerm} {a' : LBTerm} {mdecl idecl cdecl}
    (hl : lookupCtor lenv ind c = some (mdecl, idecl, cdecl))
    (hlt : args.length < mdecl.npars + cdecl.nargs) :
    appStep ev lenv (mkApps (.construct ind c []) args) a' =
      some (.app (mkApps (.construct ind c []) args) a') := by
  unfold appStep
  split
  · rename_i e; exact absurd e (mkApps_ne_of_headOf (by simp [headOf]))
  · rename_i e; exact absurd e (mkApps_ne_of_headOf (by simp [headOf]))
  · rw [decompApps_mkApps]
    simp only [decompApps, List.nil_append, hl, hlt, ↓reduceIte]

theorem appStep_cong {ev : LBTerm → Option LBTerm} {lenv : GlobalDeclarations} {f' a' : LBTerm}
    (hc : (isLambdaT f' || isFixApp f' || isBoxT f' || isConstructApp f' || isPrimApp f') = false) :
    appStep ev lenv f' a' = some (.app f' a') := by
  simp only [Bool.or_eq_false_iff] at hc
  obtain ⟨⟨⟨⟨hl, hf⟩, hb⟩, hk⟩, hp⟩ := hc
  have hsp := decompApps_spec f'
  unfold appStep
  split
  · simp [isBoxT] at hb
  · simp [isLambdaT] at hl
  · split
    · rename_i mfix idx argsv heq
      rw [heq] at hsp
      simp only at hsp
      rw [← hsp] at hf
      simp [isFixApp, headOf_mkApps, headOf, isFixT] at hf
    · rename_i ind c args heq
      rw [heq] at hsp
      simp only at hsp
      rw [← hsp] at hk
      simp [isConstructApp, headOf_mkApps, headOf] at hk
    · simp [hl, hf, hb, hk, hp]

theorem caseStep_ctor {ev : LBTerm → Option LBTerm} {lenv : GlobalDeclarations}
    {ind : InductiveId} {c pars : Nat} {args : List LBTerm} {brs : List (List BinderName × LBTerm)}
    {cdecl : ConstructorBody} {br : List BinderName × LBTerm}
    (hc : ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl)) (hb : brs[c]? = some br)
    (hl : args.length = pars + cdecl.nargs) (hl' : (args.drop pars).length = br.1.length) :
    caseStep ev lenv ind pars brs (mkApps (.construct ind c []) args) = ev (iotaRed pars args br) := by
  unfold caseStep
  split
  · rename_i e; exact absurd e (mkApps_ne_of_headOf (by simp [headOf]))
  · rw [decompApps_mkApps]
    simp [decompApps, hc, hb, hl, hl']

theorem projStep_ctor {ev : LBTerm → Option LBTerm} {lenv : GlobalDeclarations}
    {p : ProjectionInfo} {args : List LBTerm} {cdecl : ConstructorBody} {a : LBTerm}
    (hc : ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl))
    (hl : args.length = p.paramCount + cdecl.nargs) (ha : args[p.paramCount + p.fieldIdx]? = some a) :
    projStep ev lenv p (mkApps (.construct p.indType 0 []) args) = ev a := by
  unfold projStep
  split
  · rename_i e; exact absurd e (mkApps_ne_of_headOf (by simp [headOf]))
  · rw [decompApps_mkApps]
    simp only [decompApps, List.nil_append, and_self, ↓reduceIte, hc, hl, ha]

theorem lift {n m : Nat} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : lbEvalFuel n lenv t = some v) (hnm : n ≤ m) : lbEvalFuel m lenv t = some v :=
  lbEvalFuel_mono hnm h

/-- Completeness of the fuel evaluator for `LBEval defaultFlags`. -/
theorem lbEvalFuel_complete {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : LBEval defaultFlags lenv t v) : ∃ n, lbEvalFuel n lenv t = some v := by
  induction h using LBEval.ind with
  | box _ _ ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2), lift e2 (by omega : n2 ≤ n1 + n2)]
    rfl
  | beta _ _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2; obtain ⟨n3, e3⟩ := ih3
    refine ⟨n1 + n2 + n3 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2 + n3), lift e2 (by omega : n2 ≤ n1 + n2 + n3)]
    exact lift e3 (by omega)
  | zeta _ _ ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2)]
    exact lift e2 (by omega)
  | iota _ _ hc hb hl hl' _ ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2)]
    rw [caseStep_ctor hc hb hl hl']
    exact lift e2 (by omega)
  | iotaBlock h₁ => simp [defaultFlags] at h₁
  | iotaSing _ _ hi hbrs _ ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    subst hbrs
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2), caseStep, hi, ↓reduceIte]
    exact lift e2 (by omega)
  | fix _ _ _ hcu _ ih1 ih2 ih3 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2; obtain ⟨n3, e3⟩ := ih3
    refine ⟨n1 + n2 + n3 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2 + n3), lift e2 (by omega : n2 ≤ n1 + n2 + n3)]
    rw [appStep_fix hcu]
    simp only [↓reduceIte]
    exact lift e3 (by omega)
  | fixValue _ _ _ hcu hlt ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2), lift e2 (by omega : n2 ≤ n1 + n2)]
    rw [appStep_fix hcu]
    simp [hlt, Nat.ne_of_gt hlt]
  | fix' h₁ => simp [defaultFlags] at h₁
  | delta hl hb _ ih =>
    obtain ⟨n1, e1⟩ := ih
    refine ⟨n1 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, hl, hb]
    exact e1
  | proj _ _ hc hl ha _ ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2)]
    rw [projStep_ctor hc hl ha]
    exact lift e2 (by omega)
  | projBlock h₁ => simp [defaultFlags] at h₁
  | projProp _ _ hi ih =>
    obtain ⟨n1, e1⟩ := ih
    refine ⟨n1 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, e1, projStep, hi, ↓reduceIte]
  | construct _ hl _ hlt _ ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2), lift e2 (by omega : n2 ≤ n1 + n2)]
    exact appStep_ctor hl hlt
  | constructBlock h₁ => simp [defaultFlags] at h₁
  | appCong _ hc _ ih1 ih2 =>
    obtain ⟨n1, e1⟩ := ih1; obtain ⟨n2, e2⟩ := ih2
    refine ⟨n1 + n2 + 1, ?_⟩
    show step _ lenv _ = _
    simp only [step, lift e1 (by omega : n1 ≤ n1 + n2), lift e2 (by omega : n2 ≤ n1 + n2)]
    exact appStep_cong (by simpa [defaultFlags] using hc)
  | prim => exact ⟨1, rfl⟩
  | atom ha =>
    rename_i t
    refine ⟨1, ?_⟩
    cases t with
    | box => rfl
    | lambda => rfl
    | fix => rfl
    | construct ind c args =>
      cases args with
      | nil =>
        show step _ lenv _ = _
        simp only [lbAtom, defaultFlags, Bool.not_false, Bool.true_and] at ha
        simp [step, ha]
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha

end NaturalModel.LBEvalFuel
