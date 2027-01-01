import LcnfProof.PassBN.SimNat
import LcnfProof.LBEnv.Fuel

/-!
# The condition on the result of a `Nat` operation, decided

An operation on numbers returns a number, a `Bool` or a `Decidable` value. For the last two the λ□
environment must declare the constructors of `Bool` and `Decidable` with the expected arities
(`ResOK`). `resOKB` computes this condition, and is sound (`resOKB_sound`).
-/

open Lean EraseProof LcnfProof.LBEnv AsmNat

namespace LcnfProof.PassB.N

/-- The numbers of the arguments of an application spine, evaluated by `ev`. -/
def natArgsF (ev : LBTerm → Option EVal) : LBTerm → Option (List Nat)
  | .app f a =>
    match natArgsF ev f, ev a with
    | some xs, some va =>
      match decV va with
      | some x => some (xs ++ [x])
      | none => none
    | _, _ => none
  | .box | .bvar _ | .fvar _ | .prim _ | .const _ | .lambda _ _ | .letIn _ _ _
  | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _ => some []

/-- On the spine of an operation of the table, `natArgsF` gives the judgement `NatArgs`; the arity
is the number of arguments with those that follow the spine. -/
theorem natArgsF_sound {lenv : GlobalDeclarations} {ρ : List EVal} {ev : LBTerm → Option EVal}
    (hev : ∀ t v, ev t = some v → EvalEnv lenv ρ t v) :
    ∀ {f : LBTerm} {op : NatOp} {xs : List Nat} {n : Nat}, spineOp lenv f n = some op →
      natArgsF ev f = some xs → NatArgs lenv ρ f op xs ∧ op.ar = xs.length + n
  | .const c, op, xs, n, h, hx => by
    simp only [natArgsF, Option.some.injEq] at hx
    subst hx
    simp only [spineOp, natDirect?] at h
    split at h
    · rename_i hl
      split at h
      · rename_i op' hop
        split at h
        · rename_i har
          cases h
          exact ⟨.head hl hop, by simpa using har⟩
        · cases h
      · cases h
    · cases h
  | .app f a, op, xs, n, h, hx => by
    simp only [natArgsF] at hx
    split at hx
    · rename_i ys va hf ha
      split at hx
      · rename_i x hd
        cases hx
        obtain ⟨hs, har⟩ := natArgsF_sound hev (f := f) (n := n + 1) (by simpa [spineOp] using h) hf
        exact ⟨.arg hs (hev _ _ ha) hd, by simp [har]; omega⟩
      · cases hx
    · cases hx
  | .box, _, _, _, h, _ | .bvar _, _, _, _, h, _ | .fvar _, _, _, _, h, _
  | .prim _, _, _, _, h, _ | .lambda _ _, _, _, _, h, _ | .letIn _ _ _, _, _, _, h, _
  | .construct _ _ _, _, _, _, h, _ | .case _ _ _, _, _, _, h, _ | .proj _ _, _, _, _, h, _
  | .fix _ _, _, _, _, h, _ => by simp [spineOp] at h

/-- `ResOK` as a Boolean. -/
def resOKB (lenv : GlobalDeclarations) : NatRes → Bool
  | .nat _ => true
  | .bool b =>
    match lookupCtor lenv boolInd (if b then 1 else 0) with
    | some (mib, _, cb) => mib.npars + cb.nargs == 0
    | none => false
  | .dec b =>
    (match lookupCtor lenv decInd 0 with
    | some (mib, _, cb) => mib.npars + cb.nargs == 3
    | none => false) &&
    match lookupCtor lenv boolInd (if b then 1 else 0) with
    | some (mib, _, cb) => mib.npars + cb.nargs == 0
    | none => false

theorem resOKB_sound {lenv : GlobalDeclarations} {r : NatRes} (h : resOKB lenv r = true) :
    ResOK lenv r := by
  cases r with
  | nat n => trivial
  | bool b =>
    simp only [resOKB] at h
    split at h
    · rename_i mib oib cb hl
      exact ⟨mib, oib, cb, hl, by simpa using h⟩
    · cases h
  | dec b =>
    simp only [resOKB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · split at h1
      · rename_i mib oib cb hl
        exact ⟨mib, oib, cb, hl, by simpa using h1⟩
      · cases h1
    · split at h2
      · rename_i mib oib cb hl
        exact ⟨mib, oib, cb, hl, by simpa using h2⟩
      · cases h2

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
      match natHead lenv f with
      | some op =>
        match natArgsF (evalF n lenv ρ) f, evalF n lenv ρ a with
        | some xs, some va =>
          match decV va with
          | some x => if resOKB lenv (op.f (xs ++ [x])) then some (resV (op.f (xs ++ [x]))) else none
          | none => none
        | _, _ => none
      | none =>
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
    | .clos ρ na b =>
      match decV (.clos ρ na b) with
      | none => evalF n lenv (va :: ρ) b
      | some _ => none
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
        · rename_i op h1
          split at h
          · rename_i xs va hxs ha
            split at h
            · rename_i x hx
              split at h
              · rename_i hok
                cases h
                obtain ⟨hs, har⟩ := natArgsF_sound (ihE lenv ρ) h1 hxs
                exact .natOp hs (ihE _ _ _ _ ha) hx har (resOKB_sound hok)
              · cases h
            · cases h
          · cases h
        · split at h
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
      | clos ρ na b =>
        simp only [applyF] at h
        split at h
        · rename_i hd
          exact .clos hd (ihE _ _ _ _ h)
        · cases h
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

/-- Soundness of the evaluator for `PassB.N.EvalEnv`. -/
theorem evalF_sound {n : Nat} {lenv : GlobalDeclarations} {ρ : List EVal} {t : LBTerm} {v : EVal}
    (h : evalF n lenv ρ t = some v) : EvalEnv lenv ρ t v :=
  (evalF_applyF_sound n).1 lenv ρ t v h

end LcnfProof.PassB.N
