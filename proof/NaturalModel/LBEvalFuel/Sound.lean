import NaturalModel.LBEvalFuel.Basic

/-!
# Application spines

`mkApps h as` applies `h` to the arguments `as`; `decompApps t` splits a term into its head and its
arguments. `mkApps_append_single`: one more argument is one more application. `decompApps_spec`:
`mkApps` puts together what `decompApps` splits. The soundness proof of the fuel evaluator of λ□
(`LcnfProof/PassBN/FuelS.lean`) uses the second.
-/

open Lean EraseProof

namespace NaturalModel.LBEvalFuel

theorem mkApps_append_single (h a : LBTerm) (as : List LBTerm) :
    mkApps h (as ++ [a]) = .app (mkApps h as) a := by
  induction as generalizing h with
  | nil => rfl
  | cons b bs ih => exact ih (.app h b)

theorem decompApps_spec : (t : LBTerm) → mkApps (decompApps t).1 (decompApps t).2 = t
  | .app f a => by
    simp only [decompApps]
    rw [mkApps_append_single, decompApps_spec f]
  | .box | .bvar _ | .fvar _ | .lambda .. | .letIn .. | .const _ | .construct .. | .case ..
  | .proj .. | .fix .. | .prim _ => rfl

/-- The hypothesis on the evaluator of the premises. -/
def EvSound (lenv : GlobalDeclarations) (ev : LBTerm → Option LBTerm) : Prop :=
  ∀ t v, ev t = some v → LBEval defaultFlags lenv t v

theorem appStep_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSound lenv ev) {f a f' a' v : LBTerm}
    (hf : LBEval defaultFlags lenv f f') (ha : LBEval defaultFlags lenv a a')
    (h : appStep ev lenv f' a' = some v) : LBEval defaultFlags lenv (.app f a) v := by
  unfold appStep at h
  split at h
  · cases h; exact LBEval.box hf ha
  · exact LBEval.beta hf ha (H _ _ h)
  · rename_i hnb hnl
    have hsp := decompApps_spec f'
    split at h
    · rename_i mfix idx argsv heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i narg fn hcu
        split at h
        · rename_i hn
          subst hn
          exact LBEval.fix rfl (hsp ▸ hf) ha hcu (H _ _ h)
        · split at h
          · rename_i hlt
            cases h
            rw [← hsp]
            exact LBEval.fixValue rfl (hsp ▸ hf) ha hcu hlt
          · cases h
      · cases h
    · rename_i ind c args heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i mdecl idecl cdecl hl
        split at h
        · rename_i hlt
          cases h
          rw [← hsp]
          exact LBEval.construct rfl hl (hsp ▸ hf) hlt ha
        · cases h
      · cases h
    · split at h
      · rename_i hc
        cases h
        exact LBEval.appCong hf (by simpa [defaultFlags] using hc) ha
      · cases h

theorem caseStep_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSound lenv ev) {ind : InductiveId} {pars : Nat} {brs : List (List BinderName × LBTerm)}
    {discr dv v : LBTerm} (hd : LBEval defaultFlags lenv discr dv)
    (h : caseStep ev lenv ind pars brs dv = some v) :
    LBEval defaultFlags lenv (.case (ind, pars) discr brs) v := by
  unfold caseStep at h
  split at h
  · split at h
    · rename_i pars' n f hi
      split at h
      · rename_i hp
        subst hp
        exact LBEval.iotaSing rfl hd hi rfl (H _ _ h)
      · cases h
    · cases h
  · have hsp := decompApps_spec dv
    split at h
    · rename_i ind' c args heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i hi
        subst hi
        split at h
        · rename_i pars' cdecl br hc hb
          split at h
          · rename_i hcond
            obtain ⟨hp, hl, hl'⟩ := hcond
            subst hp
            exact LBEval.iota rfl (hsp ▸ hd) hc hb hl hl' (H _ _ h)
          · cases h
        · cases h
      · cases h
    · cases h

theorem projStep_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSound lenv ev) {p : ProjectionInfo} {discr dv v : LBTerm}
    (hd : LBEval defaultFlags lenv discr dv)
    (h : projStep ev lenv p dv = some v) : LBEval defaultFlags lenv (.proj p discr) v := by
  unfold projStep at h
  split at h
  · split at h
    · rename_i pars' hi
      split at h
      · rename_i hp
        subst hp
        cases h
        exact LBEval.projProp rfl hd hi
      · cases h
    · cases h
  · have hsp := decompApps_spec dv
    split at h
    · rename_i ind' c args heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i hic
        obtain ⟨hi, hc⟩ := hic
        subst hi hc
        split at h
        · rename_i pars' cdecl hcd
          split at h
          · rename_i hcond
            obtain ⟨hp, hl⟩ := hcond
            subst hp
            split at h
            · rename_i a ha
              exact LBEval.proj rfl (hsp ▸ hd) hcd hl ha (H _ _ h)
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

theorem step_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSound lenv ev) : EvSound lenv (step ev lenv) := by
  intro t v h
  cases t with
  | box => cases h; exact LBEval.atom rfl
  | lambda na b => cases h; exact LBEval.atom rfl
  | fix d i => cases h; exact LBEval.atom rfl
  | prim p => cases h; exact LBEval.prim
  | bvar _ => cases h
  | fvar _ => cases h
  | construct ind c args =>
    simp only [step] at h
    split at h
    · split at h
      · rename_i hs
        cases h
        exact LBEval.atom (by simp [lbAtom, defaultFlags, hs])
      · cases h
    · cases h
  | const kn =>
    simp only [step] at h
    split at h
    · rename_i decl hl
      split at h
      · rename_i body hb
        exact LBEval.delta hl hb (H _ _ h)
      · cases h
    · cases h
  | letIn na b0 b1 =>
    simp only [step] at h
    split at h
    · rename_i v0 h0
      exact LBEval.zeta (H _ _ h0) (H _ _ h)
    · cases h
  | app f a =>
    simp only [step] at h
    split at h
    · rename_i f' a' hf ha
      exact appStep_sound H (H _ _ hf) (H _ _ ha) h
    · cases h
  | case ip discr brs =>
    obtain ⟨ind, pars⟩ := ip
    simp only [step] at h
    split at h
    · rename_i dv hd
      exact caseStep_sound H (H _ _ hd) h
    · cases h
  | proj p discr =>
    simp only [step] at h
    split at h
    · rename_i dv hd
      exact projStep_sound H (H _ _ hd) h
    · cases h

/-- Soundness of the fuel evaluator for the big-step relation `LBEval defaultFlags`. -/
theorem lbEvalFuel_sound {n : Nat} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : lbEvalFuel n lenv t = some v) : LBEval defaultFlags lenv t v := by
  induction n generalizing t v with
  | zero => cases h
  | succ n ih => exact step_sound (fun _ _ => ih) t v h

end NaturalModel.LBEvalFuel
