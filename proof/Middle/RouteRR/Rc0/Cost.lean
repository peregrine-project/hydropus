import PureVeir.Proof.RcFront.Prog

/-!
# The budget and the value in one evaluation

`costCode` evaluates each call for its value and again for its cost, at every depth, so `runCostB` takes a time
that is exponential in the depth of the calls. `ecCode` returns the value and the cost together; `ec_eq`: they are
those of `evalCode` and `costCode`. `runCostE` is `runCostB` by one evaluation (`runCostE_eq`).
-/

namespace Middle.RouteRR.Rc0

open Lean Lean.Compiler.LCNF PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcFront

mutual
/-- The value and the budget of a code. -/
def ecCode (P : IProg) : Nat → IEnv → Code .impure → Res IVal × Nat
  | 0, _, _ => (.timeout, 0)
  | n + 1, ρ, .let d k =>
    match ecLet P n ρ d with
    | (.ok v, a) => match ecCode P n ((d.fvarId, v) :: ρ) k with
      | (r, b) => (r, a + b)
    | (r, a) => (r, a)
  | n + 1, ρ, .jp d k => ecCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
  | n + 1, ρ, .jmp j args =>
    match argVals ρ args, ρ.find? j with
    | .ok vs, some (.jp ρ' ps body) =>
      if ps.length == vs.length then
        match ecCode P n (bindParams ρ' ps vs) body with
        | (r, b) => (r, args.size + b)
      else (.stuck, 0)
    | _, _ => (evalCode P (n + 1) ρ (.jmp j args), 0)
  | n + 1, ρ, .cases c =>
    match (ρ.find? c.discr).bind tagOf with
    | some t =>
      match altForTag c.alts.toList t with
      | some code => ecCode P n ρ code
      | none => (.stuck, 0)
    | none => (.stuck, 0)
  | n + 1, ρ, c => (evalCode P (n + 1) ρ c, costCode P (n + 1) ρ c)

/-- The value and the budget of a `let`. -/
def ecLet (P : IProg) : Nat → IEnv → LetDecl .impure → Res IVal × Nat
  | 0, _, _ => (.timeout, 0)
  | n + 1, ρ, d =>
    match d.value with
    | .fap f args _ =>
      match argVals ρ args with
      | .ok vs => match ecCall P n f vs with
        | (r, b) => (r, args.size + b)
      | _ => (evalLet P (n + 1) ρ (.fap f args), 0)
    | .fvar h args =>
      match argVals ρ args, ρ.find? h with
      | .ok [x], some v => match ecApp P n v x with
        | (r, b) => (r, 2 + b)
      | _, _ => (evalLet P (n + 1) ρ (.fvar h args), 0)
    | v => (evalLet P (n + 1) ρ v, costLet P (n + 1) ρ d)

/-- The value and the budget of a call. -/
def ecCall (P : IProg) : Nat → Name → List IVal → Res IVal × Nat
  | 0, _, _ => (.timeout, 0)
  | n + 1, f, vs =>
    match P.decl? f with
    | some d =>
      match d.value with
      | .code body =>
        if d.params.size == vs.length then ecCode P n (bindParams [] (declParams d) vs) body
        else (.stuck, 0)
      | .extern _ => (.stuck, 0)
    | none => (callDecl P (n + 1) f vs, 0)

/-- The value and the budget of the application of a closure to one argument. -/
def ecApp (P : IProg) : Nat → IVal → IVal → Res IVal × Nat
  | 0, _, _ => (.timeout, 0)
  | n + 1, .pap f us, x =>
    match P.arity? f with
    | some ar =>
      if us.length + 1 < ar then (.ok (.pap f (us ++ [x])), us.length)
      else match ecCall P n f ((us ++ [x]).take ar) with
        | (.ok r, b) => (applyVal P n r ((us ++ [x]).drop ar), us.length + b)
        | (r, b) => (r, us.length + b)
    | none => (.stuck, 0)
  | n + 1, v, x => (applyVal P (n + 1) v [x], 0)
end

/-- **The two components are the value and the budget.** -/
theorem ec_eq (P : IProg) : ∀ n,
    (∀ ρ c, ecCode P n ρ c = (evalCode P n ρ c, costCode P n ρ c)) ∧
    (∀ ρ d, ecLet P n ρ d = (evalLet P n ρ d.value, costLet P n ρ d)) ∧
    (∀ f vs, ecCall P n f vs = (callDecl P n f vs, costCall P n f vs)) ∧
    (∀ v x, ecApp P n v x = (applyVal P n v [x], costApply1 P n v x)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ <;>
      simp [ecCode, ecLet, ecCall, ecApp, evalCode, evalLet, callDecl, applyVal, costCode, costLet, costCall,
        costApply1]
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c
      cases c with
      | «let» d k =>
        rw [evalCode_let, costCode_let]
        simp only [ecCode, ihL]
        cases evalLet P n ρ d.value with
        | ok v => simp only [ihC, Res.bind_ok]
        | _ => rfl
      | jp d k => simp only [ecCode, ihC, evalCode_jp, costCode]
      | jmp j args =>
        simp only [ecCode, costCode]
        split
        · rename_i vs ρ' ps body hvs hj
          rw [evalCode_jmp, hvs, Res.bind_ok, hj]
          simp only
          split
          · simp only [ihC]
          · rfl
        · grind
      | cases cs =>
        rw [evalCode_cases]
        simp only [ecCode, costCode]
        cases (IEnv.find? ρ cs.discr).bind tagOf with
        | none => rfl
        | some t =>
          simp only
          cases altForTag cs.alts.toList t with
          | none => rfl
          | some code => simp only [ihC]
      | _ => simp only [ecCode]
    · intro ρ d
      simp only [ecLet]
      cases hv : d.value with
      | fap f args =>
        simp only [costLet, hv]
        cases hvs : argVals ρ args with
        | ok vs => simp only [Impure.evalLet_fap, hvs, Res.bind_ok, ihD]
        | _ => rfl
      | fvar f args =>
        simp only [costLet, hv]
        split
        · rename_i x v hvs hf
          simp only [Impure.evalLet_fvar, hvs, hf, Res.bind_ok, ihA]
        · grind
      | _ => rfl
    · intro f vs
      rw [callDecl_succ]
      simp only [ecCall, costCall]
      cases hd : P.decl? f with
      | none => rw [callDecl_succ, hd]
      | some d =>
        simp only
        cases d.value with
        | extern _ => rfl
        | code body =>
          simp only
          split
          · simp only [ihC]
          · rfl
    · intro v x
      cases v with
      | pap f us =>
        rw [applyVal_cons]
        simp only [ecApp, costApply1]
        cases P.arity? f with
        | none => rfl
        | some ar =>
          have hl : (us ++ [x]).length = us.length + 1 := by simp
          simp only [hl, ihD]
          split
          · rfl
          · cases callDecl P n f ((us ++ [x]).take ar) <;> rfl
      | _ => simp only [ecApp, costApply1]

/-- **The budget at the fuel `n`, by one evaluation**: the run ends within `n` and costs less than `2^32`. -/
def runCostE (n : Nat) (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  match ecCall (progC (dsOf e (reachD root ds) ds)) n root [] with
  | (.timeout, _) => false
  | (_, b) => decide (b < 2 ^ 32)

theorem runCostE_eq (n : Nat) (e : FVarId) (root : Name) (ds : List (Decl .impure)) :
    runCostE n e root ds = runCostB n e root ds := by
  simp only [runCostE, runCostB, (ec_eq _ n).2.2.1]
  cases callDecl (progC (dsOf e (reachD root ds) ds)) n root [] <;> simp

end Middle.RouteRR.Rc0
