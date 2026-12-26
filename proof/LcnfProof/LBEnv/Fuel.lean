import LcnfProof.LBEnv.Semantics
import NaturalModel.LBEvalFuel.Sound

/-!
# λ□env and unguarded λ□: fuel evaluators and their soundness

Two computable evaluators, for kernel runs (`Example.lean`):
* `lbEvalFuelU n lenv t`: substitution evaluation with unguarded fixpoints. It is the fuel evaluator
  of `NaturalModel/LBEvalFuel/` with the application step `appStepU`, which unfolds a fixpoint on
  every application (rule `fix'`) instead of on its principal argument; `caseStep` and `projStep`
  are those of `NaturalModel/LBEvalFuel/Basic.lean`. Soundness: `lbEvalFuelU_sound`.
* `evalF n lenv ρ t` and `applyF n lenv vf va`: the rules of `EvalEnv` and `ApplyV` as a
  function. Soundness: `evalF_sound`, `applyF_sound`.
-/

open Lean EraseProof NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv

/-! ## Substitution evaluation, unguarded fixpoints -/

/-- The application `f' a'` of two values: the rules `box`, `beta`, `fix'`, `construct` and
`appCong` of `LBEval` with unguarded fixpoints. -/
def appStepU (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) (f' a' : LBTerm) :
    Option LBTerm :=
  match f' with
  | .box => some .box
  | .lambda _ b => ev (csubst a' 0 b)
  | .fix mfix idx =>
    match cunfoldFix mfix idx with
    | some (_, fn) => ev (.app fn a')
    | none => none
  | _ =>
    match decompApps f' with
    | (.construct ind c [], args) =>
      match lookupCtor lenv ind c with
      | some (mdecl, _, cdecl) =>
        if args.length < mdecl.npars + cdecl.nargs then some (.app f' a') else none
      | none => none
    | _ =>
      if (isLambdaT f' || isFixT f' || isBoxT f' || isConstructApp f' || isPrimApp f') = false
      then some (.app f' a') else none

/-- One step of unguarded evaluation, `ev` evaluating the premises. -/
def stepU (ev : LBTerm → Option LBTerm) (lenv : GlobalDeclarations) : LBTerm → Option LBTerm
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
      | none => none
    | none => none
  | .letIn _ b0 b1 =>
    match ev b0 with
    | some v => ev (csubst v 0 b1)
    | none => none
  | .app f a =>
    match ev f, ev a with
    | some f', some a' => appStepU ev lenv f' a'
    | _, _ => none
  | .case (ind, pars) discr brs =>
    match ev discr with
    | some v => caseStep ev lenv ind pars brs v
    | none => none
  | .proj p discr =>
    match ev discr with
    | some v => projStep ev lenv p v
    | none => none

/-- The fuel-indexed substitution evaluator of λ□ with unguarded fixpoints. -/
def lbEvalFuelU : Nat → GlobalDeclarations → LBTerm → Option LBTerm
  | 0, _, _ => none
  | n + 1, lenv, t => stepU (lbEvalFuelU n lenv) lenv t

/-- The hypothesis on the evaluator of the premises. -/
def EvSoundU (lenv : GlobalDeclarations) (ev : LBTerm → Option LBTerm) : Prop :=
  ∀ t v, ev t = some v → LBEval unguardedFlags lenv t v

theorem appStepU_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundU lenv ev) {f a f' a' v : LBTerm}
    (hf : LBEval unguardedFlags lenv f f') (ha : LBEval unguardedFlags lenv a a')
    (h : appStepU ev lenv f' a' = some v) : LBEval unguardedFlags lenv (.app f a) v := by
  unfold appStepU at h
  split at h
  · cases h; exact LBEval.box hf ha
  · exact LBEval.beta hf ha (H _ _ h)
  · split at h
    · rename_i narg fn hcu
      exact LBEval.fix' rfl hf hcu ha (H _ _ h)
    · cases h
  · have hsp := decompApps_spec f'
    split at h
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
        exact LBEval.appCong hf (by simpa [unguardedFlags] using hc) ha
      · cases h

theorem caseStepU_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundU lenv ev) {ind : InductiveId} {pars : Nat}
    {brs : List (List BinderName × LBTerm)} {discr dv v : LBTerm}
    (hd : LBEval unguardedFlags lenv discr dv)
    (h : caseStep ev lenv ind pars brs dv = some v) :
    LBEval unguardedFlags lenv (.case (ind, pars) discr brs) v := by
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

theorem projStepU_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundU lenv ev) {p : ProjectionInfo} {discr dv v : LBTerm}
    (hd : LBEval unguardedFlags lenv discr dv)
    (h : projStep ev lenv p dv = some v) : LBEval unguardedFlags lenv (.proj p discr) v := by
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

theorem stepU_sound {lenv : GlobalDeclarations} {ev : LBTerm → Option LBTerm}
    (H : EvSoundU lenv ev) : EvSoundU lenv (stepU ev lenv) := by
  intro t v h
  cases t with
  | box => cases h; exact LBEval.atom rfl
  | lambda na b => cases h; exact LBEval.atom rfl
  | fix d i => cases h; exact LBEval.atom rfl
  | prim p => cases h; exact LBEval.prim
  | bvar _ => cases h
  | fvar _ => cases h
  | construct ind c args =>
    simp only [stepU] at h
    split at h
    · split at h
      · rename_i hs
        cases h
        exact LBEval.atom (by simp [lbAtom, unguardedFlags, hs])
      · cases h
    · cases h
  | const kn =>
    simp only [stepU] at h
    split at h
    · rename_i decl hl
      split at h
      · rename_i body hb
        exact LBEval.delta hl hb (H _ _ h)
      · cases h
    · cases h
  | letIn na b0 b1 =>
    simp only [stepU] at h
    split at h
    · rename_i v0 h0
      exact LBEval.zeta (H _ _ h0) (H _ _ h)
    · cases h
  | app f a =>
    simp only [stepU] at h
    split at h
    · rename_i f' a' hf ha
      exact appStepU_sound H (H _ _ hf) (H _ _ ha) h
    · cases h
  | case ip discr brs =>
    obtain ⟨ind, pars⟩ := ip
    simp only [stepU] at h
    split at h
    · rename_i dv hd
      exact caseStepU_sound H (H _ _ hd) h
    · cases h
  | proj p discr =>
    simp only [stepU] at h
    split at h
    · rename_i dv hd
      exact projStepU_sound H (H _ _ hd) h
    · cases h

/-- Soundness of the unguarded fuel evaluator for `LBEval` with unguarded fixpoints. -/
theorem lbEvalFuelU_sound {n : Nat} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : lbEvalFuelU n lenv t = some v) : LBEval unguardedFlags lenv t v := by
  induction n generalizing t v with
  | zero => cases h
  | succ n ih => exact stepU_sound (fun _ _ => ih) t v h

/-! ## Environment evaluation -/

mutual
/-- The rules of `EvalEnv` as a function, with fuel. -/
def evalF : Nat → GlobalDeclarations → List EVal → LBTerm → Option EVal
  | 0, _, _, _ => none
  | n + 1, lenv, ρ, t =>
    match t with
    | .bvar i => ρ[i]?
    | .box => some .box
    | .prim p => some (.prim p)
    | .lambda na b => some (.clos ρ na b)
    | .fix mfix idx => some (.cfix ρ mfix idx)
    | .fvar _ => none
    | .construct ind c args =>
      match args with
      | [] => if (lookupCtor lenv ind c).isSome then some (.con ind c []) else none
      | _ :: _ => none
    | .const kn =>
      match lookupConst lenv kn with
      | some decl =>
        match decl.cst_body with
        | some body => evalF n lenv [] body
        | none => none
      | none => none
    | .letIn _ b0 b1 =>
      match evalF n lenv ρ b0 with
      | some v0 => evalF n lenv (v0 :: ρ) b1
      | none => none
    | .app f a =>
      match evalF n lenv ρ f, evalF n lenv ρ a with
      | some vf, some va => applyF n lenv vf va
      | _, _ => none
    | .case (ind, pars) discr brs =>
      match evalF n lenv ρ discr with
      | some .box =>
        match indIsPropAndPars lenv ind, brs with
        | some (true, pars'), [(ns, f)] =>
          if pars' = pars then evalF n lenv (List.replicate ns.length .box ++ ρ) f else none
        | _, _ => none
      | some (.con ind' c vs) =>
        if ind' = ind then
          match ctorIsPropParsDecl lenv ind c, brs[c]? with
          | some (false, pars', cdecl), some br =>
            if pars' = pars ∧ vs.length = pars + cdecl.nargs ∧
                (vs.drop pars).length = br.1.length
            then evalF n lenv ((vs.drop pars).reverse ++ ρ) br.2 else none
          | _, _ => none
        else none
      | _ => none
    | .proj p discr =>
      match evalF n lenv ρ discr with
      | some .box =>
        match indIsPropAndPars lenv p.indType with
        | some (true, pars') => if pars' = p.paramCount then some .box else none
        | _ => none
      | some (.con ind' c vs) =>
        if ind' = p.indType ∧ c = 0 then
          match ctorIsPropParsDecl lenv p.indType 0 with
          | some (false, pars', cdecl) =>
            if pars' = p.paramCount ∧ vs.length = p.paramCount + cdecl.nargs then
              vs[p.paramCount + p.fieldIdx]?
            else none
          | _ => none
        else none
      | _ => none
/-- The rules of `ApplyV` as a function, with fuel. -/
def applyF : Nat → GlobalDeclarations → EVal → EVal → Option EVal
  | 0, _, _, _ => none
  | n + 1, lenv, vf, va =>
    match vf with
    | .box => some .box
    | .clos ρ _ b => evalF n lenv (va :: ρ) b
    | .cfix ρ mfix idx =>
      match mfix[idx]? with
      | some d =>
        match evalF n lenv (fixEnv mfix ρ) d.body with
        | some vfn => applyF n lenv vfn va
        | none => none
      | none => none
    | .con ind c vs =>
      match lookupCtor lenv ind c with
      | some (mdecl, _, cdecl) =>
        if vs.length < mdecl.npars + cdecl.nargs then some (.con ind c (vs ++ [va])) else none
      | none => none
    | .prim _ => none
end

theorem evalF_applyF_sound : ∀ n : Nat,
    (∀ lenv ρ t v, evalF n lenv ρ t = some v → EvalEnv lenv ρ t v) ∧
    (∀ lenv vf va v, applyF n lenv vf va = some v → ApplyV lenv vf va v)
  | 0 => ⟨fun _ _ _ _ h => by simp [evalF] at h, fun _ _ _ _ h => by simp [applyF] at h⟩
  | n + 1 => by
    obtain ⟨ihE, ihA⟩ := evalF_applyF_sound n
    refine ⟨fun lenv ρ t v h => ?_, fun lenv vf va v h => ?_⟩
    · cases t with
      | bvar i => exact .bvar h
      | box => simp only [evalF, Option.some.injEq] at h; subst h; exact .box
      | prim p => simp only [evalF, Option.some.injEq] at h; subst h; exact .prim
      | lambda na b => simp only [evalF, Option.some.injEq] at h; subst h; exact .lambda
      | fix mfix idx => simp only [evalF, Option.some.injEq] at h; subst h; exact .fix
      | fvar x => simp [evalF] at h
      | construct ind c args =>
        simp only [evalF] at h
        split at h
        · split at h
          · rename_i hs
            cases h
            exact .construct hs
          · cases h
        · cases h
      | const kn =>
        simp only [evalF] at h
        split at h
        · rename_i decl hl
          split at h
          · rename_i body hb
            exact .const hl hb (ihE _ _ _ _ h)
          · cases h
        · cases h
      | letIn na b0 b1 =>
        simp only [evalF] at h
        split at h
        · rename_i v0 h0
          exact .letIn (ihE _ _ _ _ h0) (ihE _ _ _ _ h)
        · cases h
      | app f a =>
        simp only [evalF] at h
        split at h
        · rename_i vf va hf ha
          exact .app (ihE _ _ _ _ hf) (ihE _ _ _ _ ha) (ihA _ _ _ _ h)
        · cases h
      | case ip discr brs =>
        obtain ⟨ind, pars⟩ := ip
        simp only [evalF] at h
        split at h
        · rename_i hd
          split at h
          · rename_i pars' ns f hi
            split at h
            · rename_i hp
              subst hp
              exact .caseBox (ihE _ _ _ _ hd) hi rfl (ihE _ _ _ _ h)
            · cases h
          · cases h
        · rename_i ind' c vs hd
          split at h
          · rename_i hi
            subst hi
            split at h
            · rename_i pars' cdecl br hc hb
              split at h
              · rename_i hcond
                obtain ⟨hp, hl, hl'⟩ := hcond
                subst hp
                exact .caseCon (ihE _ _ _ _ hd) hc hb hl hl' (ihE _ _ _ _ h)
              · cases h
            · cases h
          · cases h
        · cases h
      | proj p discr =>
        simp only [evalF] at h
        split at h
        · rename_i hd
          split at h
          · rename_i pars' hi
            split at h
            · rename_i hp
              subst hp
              cases h
              exact .projBox (ihE _ _ _ _ hd) hi
            · cases h
          · cases h
        · rename_i ind' c vs hd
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
                exact .projCon (ihE _ _ _ _ hd) hcd hl h
              · cases h
            · cases h
          · cases h
        · cases h
    · cases vf with
      | box => simp only [applyF, Option.some.injEq] at h; subst h; exact .box
      | prim p => simp [applyF] at h
      | clos ρ na b => exact .clos (ihE _ _ _ _ h)
      | cfix ρ mfix idx =>
        simp only [applyF] at h
        split at h
        · rename_i d hd
          split at h
          · rename_i vfn hfn
            exact .cfix hd (ihE _ _ _ _ hfn) (ihA _ _ _ _ h)
          · cases h
        · cases h
      | con ind c vs =>
        simp only [applyF] at h
        split at h
        · rename_i mdecl idecl cdecl hl
          split at h
          · rename_i hlt
            cases h
            exact .con hl hlt
          · cases h
        · cases h

/-- Soundness of the environment evaluator for `EvalEnv`. -/
theorem evalF_sound {n : Nat} {lenv : GlobalDeclarations} {ρ : List EVal} {t : LBTerm} {v : EVal}
    (h : evalF n lenv ρ t = some v) : EvalEnv lenv ρ t v :=
  (evalF_applyF_sound n).1 lenv ρ t v h

/-- Soundness of the application of values for `ApplyV`. -/
theorem applyF_sound {n : Nat} {lenv : GlobalDeclarations} {vf va v : EVal}
    (h : applyF n lenv vf va = some v) : ApplyV lenv vf va v :=
  (evalF_applyF_sound n).2 lenv vf va v h

end LcnfProof.LBEnv
