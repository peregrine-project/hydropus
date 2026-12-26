import LcnfProof.PassBN.EvalS
import Asm.Nat.Fuel

/-!
# A fuel evaluator for `LBEvalS R defaultFlags`

`LBEvalS R` is the evaluation of λ□ programs whose axioms are realised by `R`; its β-step does not
apply a `λ` that encodes a number. `evalS R n lenv t` computes it with fuel `n`. The driver runs it
to compare a program's value with the expected one. `evalS_sound`: every result is a result of
`LBEvalS R defaultFlags`.
-/

open Lean EraseProof LcnfProof.Sim
open NaturalModel.LBEvalFuel (decompApps decompApps_spec)

open AsmNat

namespace LcnfProof.PassB.N

variable (R : Realizer)

/-- The congruence rule `appCong` for a stuck function value. -/
def congStepS (lenv : GlobalDeclarations) (f' a' : LBTerm) : Option LBTerm :=
  if (isLambdaT f' || isFixApp f' || isBoxT f' || isConstructApp f' || isPrimApp f' ||
      isRAxApp R lenv f') = false
  then some (.app f' a') else none

/-- The application `f' a'` of two values, with realised axioms. -/
def appStepS (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) (f' a' : LBTerm) :
    Option LBTerm :=
  match f' with
  | .box => some .box
  | .lambda na b =>
    match encLit? (.lambda na b) with
    | none => ev (csubst a' 0 b)
    | some _ => none
  | _ =>
    match decompApps f' with
    | (.fix mfix idx, argsv) =>
      match cunfoldFix mfix idx with
      | some (narg, fn) =>
        if narg = argsv.length then ev (.app (mkApps fn argsv) a')
        else if argsv.length < narg then some (.app f' a')
        else none
      | none => none
    | (.construct ind c [], args) =>
      match lookupCtor lenv ind c with
      | some (mdecl, _, cdecl) =>
        if args.length < mdecl.npars + cdecl.nargs then some (.app f' a') else none
      | none => none
    | (.const c, vs) =>
      match lookupConst lenv c, R c with
      | some { cst_body := none }, some (ar, g) =>
        if vs.length + 1 < ar then some (mkApps (.const c) (vs ++ [a']))
        else if vs.length + 1 = ar then g (vs ++ [a'])
        else none
      | _, _ => congStepS R lenv f' a'
    | _ => congStepS R lenv f' a'

/-- One step of evaluation with realised axioms. -/
def stepS (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) : LBTerm → Option LBTerm
  | .box => some .box
  | .lambda na b => some (.lambda na b)
  | .fix d i => some (.fix d i)
  | .prim p => some (.prim p)
  | .construct ind c args =>
    match args with
    | [] => if (lookupCtor lenv ind c).isSome then some (.construct ind c []) else none
    | _ :: _ => none
  | .bvar _ => none
  | .fvar _ => none
  | .const kn =>
    match lookupConst lenv kn with
    | some decl =>
      match decl.cst_body with
      | some body => ev body
      | none =>
        match R kn with
        | some (ar, _) => if 0 < ar then some (.const kn) else none
        | none => none
    | none => none
  | .letIn _ b0 b1 =>
    match ev b0 with
    | some v => ev (csubst v 0 b1)
    | none => none
  | .app f a =>
    match ev f, ev a with
    | some f', some a' => appStepS R ev lenv f' a'
    | _, _ => none
  | .case (ind, pars) discr brs =>
    match ev discr with
    | some v => NaturalModel.LBEvalFuel.caseStep ev lenv ind pars brs v
    | none => none
  | .proj p discr =>
    match ev discr with
    | some v => NaturalModel.LBEvalFuel.projStep ev lenv p v
    | none => none

/-- The fuel-indexed evaluator of `LBEvalS R defaultFlags`. -/
def evalS : Nat → GlobalDeclarations → LBTerm → Option LBTerm
  | 0, _, _ => none
  | n + 1, lenv, t => stepS R (evalS n lenv) lenv t

/-! ## Soundness -/

variable {R}

/-- The hypothesis on the evaluator of the premises. -/
def EvSoundS (lenv : GlobalDeclarations) (ev : LBTerm → Option LBTerm) : Prop :=
  ∀ t v, ev t = some v → LBEvalS R defaultFlags lenv t v

theorem congStepS_sound {lenv : GlobalDeclarations} {f a f' a' v : LBTerm}
    (hf : LBEvalS R defaultFlags lenv f f') (ha : LBEvalS R defaultFlags lenv a a')
    (h : congStepS R lenv f' a' = some v) : LBEvalS R defaultFlags lenv (.app f a) v := by
  unfold congStepS at h
  split at h
  · rename_i hc
    cases h
    exact LBEvalS.appCong hf (by simpa [defaultFlags] using hc) ha
  · cases h

theorem appStepS_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundS (R := R) lenv ev) {f a f' a' v : LBTerm}
    (hf : LBEvalS R defaultFlags lenv f f') (ha : LBEvalS R defaultFlags lenv a a')
    (h : appStepS R ev lenv f' a' = some v) : LBEvalS R defaultFlags lenv (.app f a) v := by
  unfold appStepS at h
  split at h
  · cases h; exact LBEvalS.box hf ha
  · split at h
    · rename_i hne
      exact LBEvalS.beta hf hne ha (H _ _ h)
    · cases h
  · have hsp := decompApps_spec f'
    split at h
    · rename_i mfix idx argsv heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i narg fn hcu
        split at h
        · rename_i hn
          subst hn
          exact LBEvalS.fix rfl (hsp ▸ hf) ha hcu (H _ _ h)
        · split at h
          · rename_i hlt
            cases h
            rw [← hsp]
            exact LBEvalS.fixValue rfl (hsp ▸ hf) ha hcu hlt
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
          exact LBEvalS.construct rfl hl (hsp ▸ hf) hlt ha
        · cases h
      · cases h
    · rename_i c vs heq
      rw [heq] at hsp
      simp only at hsp
      split at h
      · rename_i ar g hl hR
        split at h
        · rename_i hlt
          cases h
          exact LBEvalS.axPartial (hsp ▸ hf) hl hR hlt ha
        · split at h
          · rename_i heq'
            exact LBEvalS.axFull (hsp ▸ hf) hl hR heq' ha h
          · cases h
      · exact congStepS_sound hf ha h
    · exact congStepS_sound hf ha h

theorem caseStep_soundS {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundS (R := R) lenv ev) {ind : InductiveId} {pars : Nat}
    {brs : List (List BinderName × LBTerm)} {discr dv v : LBTerm}
    (hd : LBEvalS R defaultFlags lenv discr dv)
    (h : NaturalModel.LBEvalFuel.caseStep ev lenv ind pars brs dv = some v) :
    LBEvalS R defaultFlags lenv (.case (ind, pars) discr brs) v := by
  unfold NaturalModel.LBEvalFuel.caseStep at h
  split at h
  · split at h
    · rename_i pars' n f hi
      split at h
      · rename_i hp
        subst hp
        exact LBEvalS.iotaSing rfl hd hi rfl (H _ _ h)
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
            exact LBEvalS.iota rfl (hsp ▸ hd) hc hb hl hl' (H _ _ h)
          · cases h
        · cases h
      · cases h
    · cases h

theorem projStep_soundS {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundS (R := R) lenv ev) {p : ProjectionInfo} {discr dv v : LBTerm}
    (hd : LBEvalS R defaultFlags lenv discr dv)
    (h : NaturalModel.LBEvalFuel.projStep ev lenv p dv = some v) :
    LBEvalS R defaultFlags lenv (.proj p discr) v := by
  unfold NaturalModel.LBEvalFuel.projStep at h
  split at h
  · split at h
    · rename_i pars' hi
      split at h
      · rename_i hp
        subst hp
        cases h
        exact LBEvalS.projProp rfl hd hi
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
              exact LBEvalS.proj rfl (hsp ▸ hd) hcd hl ha (H _ _ h)
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

theorem stepS_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundS (R := R) lenv ev) : EvSoundS (R := R) lenv (stepS R ev lenv) := by
  intro t v h
  cases t with
  | box => cases h; exact LBEvalS.atom rfl
  | lambda na b => cases h; exact LBEvalS.atom rfl
  | fix d i => cases h; exact LBEvalS.atom rfl
  | prim p => cases h; exact LBEvalS.prim
  | bvar _ => cases h
  | fvar _ => cases h
  | construct ind c args =>
    simp only [stepS] at h
    split at h
    · split at h
      · rename_i hs
        cases h
        exact LBEvalS.atom (by simp [lbAtom, defaultFlags, hs])
      · cases h
    · cases h
  | const kn =>
    simp only [stepS] at h
    split at h
    · rename_i decl hl
      split at h
      · rename_i body hb
        exact LBEvalS.delta hl hb (H _ _ h)
      · rename_i hb
        split at h
        · rename_i ar g hR
          split at h
          · rename_i hpos
            cases h
            obtain ⟨b⟩ := decl
            cases hb
            exact LBEvalS.axConst hl hR hpos
          · cases h
        · cases h
    · cases h
  | letIn na b0 b1 =>
    simp only [stepS] at h
    split at h
    · rename_i v0 h0
      exact LBEvalS.zeta (H _ _ h0) (H _ _ h)
    · cases h
  | app f a =>
    simp only [stepS] at h
    split at h
    · rename_i f' a' hf ha
      exact appStepS_sound H (H _ _ hf) (H _ _ ha) h
    · cases h
  | case ip discr brs =>
    obtain ⟨ind, pars⟩ := ip
    simp only [stepS] at h
    split at h
    · rename_i dv hd
      exact caseStep_soundS H (H _ _ hd) h
    · cases h
  | proj p discr =>
    simp only [stepS] at h
    split at h
    · rename_i dv hd
      exact projStep_soundS H (H _ _ hd) h
    · cases h

/-- **Soundness** of the fuel evaluator for `LBEvalS R defaultFlags`. -/
theorem evalS_sound {n : Nat} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : evalS R n lenv t = some v) : LBEvalS R defaultFlags lenv t v := by
  induction n generalizing t v with
  | zero => cases h
  | succ n ih => exact stepS_sound (fun _ _ => ih) t v h

end LcnfProof.PassB.N
