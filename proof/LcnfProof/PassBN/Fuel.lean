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

/-- The head of a `natOp1` redex. -/
def natOp1? (lenv : GlobalDeclarations) : LBTerm → Option NatOp
  | .const c =>
    match lookupConst lenv c with
    | some { cst_body := none } =>
      match natOpOf c with
      | some op => if op.ar = 1 then some op else none
      | none => none
    | _ => none
  | _ => none

/-- The head of a `natOp2` redex and its first argument. -/
def natOp2? (lenv : GlobalDeclarations) : LBTerm → Option (NatOp × LBTerm)
  | .app (.const c) a =>
    match lookupConst lenv c with
    | some { cst_body := none } =>
      match natOpOf c with
      | some op => if op.ar = 2 then some (op, a) else none
      | none => none
    | _ => none
  | _ => none

theorem natOp1?_spec {lenv : GlobalDeclarations} {f : LBTerm} {op : NatOp}
    (h : natOp1? lenv f = some op) :
    ∃ c, f = .const c ∧ lookupConst lenv c = some ⟨none⟩ ∧ natOpOf c = some op ∧ op.ar = 1 := by
  unfold natOp1? at h
  split at h
  · rename_i c
    split at h
    · rename_i hl
      split at h
      · rename_i op' hop
        split at h
        · rename_i har
          cases h
          exact ⟨c, rfl, hl, hop, har⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem natOp2?_spec {lenv : GlobalDeclarations} {f a : LBTerm} {op : NatOp}
    (h : natOp2? lenv f = some (op, a)) :
    ∃ c, f = .app (.const c) a ∧ lookupConst lenv c = some ⟨none⟩ ∧ natOpOf c = some op ∧
      op.ar = 2 := by
  unfold natOp2? at h
  split at h
  · rename_i c a'
    split at h
    · rename_i hl
      split at h
      · rename_i op' hop
        split at h
        · rename_i har
          cases h
          exact ⟨c, rfl, hl, hop, har⟩
        · cases h
      · cases h
    · cases h
  · cases h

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
      match natOp1? lenv f, natOp2? lenv f with
      | some op, _ =>
        match evalF n lenv ρ a with
        | some va =>
          match decV va with
          | some x => if resOKB lenv (op.f [x]) then some (resV (op.f [x])) else none
          | none => none
        | none => none
      | none, some (op, a1) =>
        match evalF n lenv ρ a1, evalF n lenv ρ a with
        | some va, some vb =>
          match decV va, decV vb with
          | some x, some y =>
            if resOKB lenv (op.f [x, y]) then some (resV (op.f [x, y])) else none
          | _, _ => none
        | _, _ => none
      | none, none =>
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
        · rename_i op _ h1
          obtain ⟨c, rfl, hl, hop, har⟩ := natOp1?_spec h1
          split at h
          · rename_i va ha
            split at h
            · rename_i x hx
              split at h
              · rename_i hok
                cases h
                exact .natOp1 hl hop har (ihE _ _ _ _ ha) hx (resOKB_sound hok)
              · cases h
            · cases h
          · cases h
        · rename_i op a1 h1 h2
          obtain ⟨c, rfl, hl, hop, har⟩ := natOp2?_spec h2
          split at h
          · rename_i va vb ha hb
            split at h
            · rename_i x y hx hy
              split at h
              · rename_i hok
                cases h
                exact .natOp2 hl hop har (ihE _ _ _ _ ha) hx (ihE _ _ _ _ hb) hy (resOKB_sound hok)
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
