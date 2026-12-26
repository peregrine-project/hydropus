import Middle.InstSpec.Sim

/-!
# The local reducer is related by `G` (Peregrine's section `Static`)

`G_specBeta`, `G_specAux`, `G_specialize` (`EInstanceSpecialize.v:948`): the output of the local
reducer is related to its input by `G` in any pair of environments: its β steps are `Gs.beta`, its
ι steps `Gs.iota`, the projection steps `Gs.projIota` (D4), the ζ steps `Gs.zeta` (D5), everything
else a congruence (including a redex that the reducer leaves because its argument is not a
`specVal`).
-/

open Lean EraseProof

namespace Middle.InstSpec

variable {lenv lenv' : GlobalDeclarations}

theorem ctorSpine_sound : ∀ {t : LBTerm} {i : InductiveId} {c : Nat} {as : List LBTerm},
    ctorSpine t = some (i, c, as) → t = mkApps (.construct i c []) as
  | .construct i c [], _, _, _, h => by
    simp only [ctorSpine, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | .construct _ _ (_ :: _), _, _, _, h => by simp [ctorSpine] at h
  | .app f a, i, c, as, h => by
    simp only [ctorSpine, Option.map_eq_some_iff] at h
    obtain ⟨⟨i', c', as'⟩, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [ctorSpine_sound hf, Middle.mkApps_snoc']
  | .box, _, _, _, h | .bvar _, _, _, _, h | .fvar _, _, _, _, h | .lambda .., _, _, _, h
  | .letIn .., _, _, _, h | .const _, _, _, _, h | .case .., _, _, _, h | .proj .., _, _, _, h
  | .fix .., _, _, _, h | .prim _, _, _, _, h => by simp [ctorSpine] at h

/-- Reference: `G_spec_beta`. -/
theorem G_specBeta (L : GlobalDeclarations) : ∀ {args args' : List LBTerm},
    GL lenv lenv' args args' → ∀ {g g' : LBTerm},
    G lenv lenv' g g' → G lenv lenv' (mkApps g args) (specBeta L g' args')
  | _, _, .nil, _, _, h => by simpa [specBeta, mkApps] using h
  | _, _, .cons (a' := a') ha hs, g, g', h => by
    cases g' with
    | lambda na b' =>
      simp only [specBeta]
      split
      · exact G_specBeta L hs (.s (.beta h ha))
      · exact G.mkApps (.cons ha hs) h
    | _ => simp only [specBeta]; exact G.mkApps (.cons ha hs) h

theorem G_specBetaN (L : GlobalDeclarations) : ∀ (n : Nat) {args args' : List LBTerm},
    GL lenv lenv' args args' → ∀ {g g' : LBTerm},
    G lenv lenv' g g' → G lenv lenv' (mkApps g args) (specBetaN L n g' args')
  | _, _, _, .nil, _, _, h => by cases ‹Nat› <;> simpa [specBetaN, mkApps] using h
  | 0, _, _, .cons ha hs, _, _, h => by simp only [specBetaN]; exact G.mkApps (.cons ha hs) h
  | n + 1, _, _, .cons (a' := a') ha hs, g, g', h => by
    cases g' with
    | lambda na b' =>
      simp only [specBetaN]
      split
      · exact G_specBetaN L n hs (.s (.beta h ha))
      · exact G.mkApps (.cons ha hs) h
    | _ => simp only [specBetaN]; exact G.mkApps (.cons ha hs) h

theorem G_iotaStep {ind : InductiveId} {npar : Nat} {d d' : LBTerm}
    {brs brs' : List (List BinderName × LBTerm)} (hd : G lenv lenv' d d') (hb : GB lenv lenv' brs brs')
    (L : GlobalDeclarations) :
    G lenv lenv' (.case (ind, npar) d brs) (iotaStep L ind npar d' brs') := by
  unfold iotaStep
  split
  · rename_i i c cargs hs
    rw [ctorSpine_sound hs] at hd
    split
    · rename_i br hbr
      split
      · rename_i hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hl
        exact .s (.iota hd hb hbr hl.1)
      · rw [← ctorSpine_sound hs] at hd; exact .s (.case hd hb)
    · rw [← ctorSpine_sound hs] at hd; exact .s (.case hd hb)
  · exact .s (.case hd hb)

theorem G_projStep (L : GlobalDeclarations) {p : ProjectionInfo} {d d' : LBTerm}
    (hd : G lenv lenv' d d') : G lenv lenv' (.proj p d) (projStep L p d') := by
  unfold projStep
  split
  · rename_i i cargs hs
    split
    · rename_i a ha
      split
      · rw [ctorSpine_sound hs] at hd
        exact .s (.projIota hd ha)
      · exact .s (.proj hd)
    · exact .s (.proj hd)
  · exact .s (.proj hd)

theorem G_zetaStep (L : GlobalDeclarations) {na : BinderName} {v b v' b' : LBTerm}
    (hv : G lenv lenv' v v') (hb : G lenv lenv' b b') :
    G lenv lenv' (.letIn na v b) (zetaStep L na v' b') := by
  unfold zetaStep
  split
  · exact .s (.zeta hv hb)
  · exact .s (.letIn hv hb)

mutual
/-- Reference: `G_spec_aux`. -/
theorem G_specAux (L : GlobalDeclarations) : ∀ (t : LBTerm) {args args' : List LBTerm},
    GL lenv lenv' args args' → G lenv lenv' (mkApps t args) (specAux L args' t)
  | .app hd arg, _, _, ha => by
    simp only [specAux]
    exact G_specAux L hd (.cons (G_specAux L arg .nil) ha)
  | .lambda na body, _, _, ha => by
    simp only [specAux]
    exact G_specBetaN L _ ha (.s (.lambda (G_specAux L body .nil)))
  | .case (ind, npar) disc brs, _, _, ha => by
    simp only [specAux]
    exact G.mkApps ha (G_iotaStep (G_specAux L disc .nil) (G_specAuxB L brs) L)
  | .proj p disc, _, _, ha => by
    simp only [specAux]
    exact G.mkApps ha (G_projStep L (G_specAux L disc .nil))
  | .letIn na v b, _, _, ha => by
    simp only [specAux]
    exact G.mkApps ha (G_zetaStep L (G_specAux L v .nil) (G_specAux L b .nil))
  | .construct i c as, _, _, ha => by
    simp only [specAux]
    exact G.mkApps ha (.s (.construct (G_specAuxL L as)))
  | .fix ds i, _, _, ha => by
    simp only [specAux]
    exact G.mkApps ha (.s (.fix (G_specAuxD L ds)))
  | .box, _, _, ha => by simp only [specAux]; exact G.mkApps ha (G.refl _)
  | .bvar _, _, _, ha => by simp only [specAux]; exact G.mkApps ha (G.refl _)
  | .fvar _, _, _, ha => by simp only [specAux]; exact G.mkApps ha (G.refl _)
  | .const _, _, _, ha => by simp only [specAux]; exact G.mkApps ha (G.refl _)
  | .prim _, _, _, ha => by simp only [specAux]; exact G.mkApps ha (G.refl _)
theorem G_specAuxL (L : GlobalDeclarations) : ∀ as : List LBTerm, GL lenv lenv' as (specAuxL L as)
  | [] => .nil
  | a :: as => .cons (G_specAux L a .nil) (G_specAuxL L as)
theorem G_specAuxB (L : GlobalDeclarations) :
    ∀ bs : List (List BinderName × LBTerm), GB lenv lenv' bs (specAuxB L bs)
  | [] => .nil
  | (_, b) :: bs => .cons (G_specAux L b .nil) (G_specAuxB L bs)
theorem G_specAuxD (L : GlobalDeclarations) :
    ∀ ds : List (@FixDef LBTerm), GD lenv lenv' ds (specAuxD L ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (G_specAux L b .nil) (G_specAuxD L ds)
end

/-- Reference: `G_specialize`. -/
theorem G_specialize (L : GlobalDeclarations) (t : LBTerm) :
    G lenv lenv' t (specializeInstances L t) :=
  G_specAux L t .nil

end Middle.InstSpec
