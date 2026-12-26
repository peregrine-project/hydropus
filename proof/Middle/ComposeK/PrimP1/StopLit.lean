import Middle.Prim.Eq.Stop

/-!
# The opaque constants of a run as a literal (memory limit)

`stopOf B ns` is a computation on the environment. In a kernel run it is an argument that the kernel evaluates again at every
constant it meets, and keeps. `stops% B ns` is the same list, evaluated once by the kernel when the statement is read: a
literal list of positions. The checker is correct for every list, so nothing depends on this elaborator.

Counterpart: none.
-/

namespace Middle.Prim

/-- One list per judgement, from a list for each. -/
theorem exists_stops {n : Nat} {P : Nat → List Nat → Prop} (h : ∀ i < n, ∃ st, P i st) :
    ∃ st : Nat → List Nat, ∀ i < n, P i (st i) :=
  ⟨fun i => if hi : i < n then (h i hi).choose else .nil, fun i hi => by
    simp only [hi, dite_true]
    exact (h i hi).choose_spec⟩

/-- The positions of the constants `ns` in `B`, as a literal list. -/
syntax (name := stopsLit) "stops% " term:max term:max : term

@[term_elab stopsLit] def elabStopsLit : Lean.Elab.Term.TermElab := fun stx _ => do
  let b ← Lean.Elab.Term.elabTerm stx[1] none
  let ns ← Lean.Elab.Term.elabTermEnsuringType stx[2] (some (Lean.toTypeExpr (List Lean.Name)))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let l ← Lean.Meta.mkAppM ``Middle.Prim.Eq.stopOf #[b, ns]
  let env ← Lean.getEnv
  let nf (e : Lean.Expr) : Lean.Elab.TermElabM Lean.Expr :=
    Lean.ofExceptKernelException (Lean.Kernel.whnf env {} e)
  let rec go (fuel : Nat) (e : Lean.Expr) : Lean.Elab.TermElabM (List Nat) := do
    match fuel with
    | 0 => throwError "stops%: the list is too long"
    | fuel + 1 =>
      let e ← nf e
      if e.isAppOfArity ``List.cons 3 then
        let .lit (.natVal n) ← nf (Lean.mkApp2 (Lean.mkConst ``Nat.add) (e.getArg! 1) (Lean.mkRawNatLit 0))
          | throwError "stops%: a position is not a literal"
        return n :: (← go fuel (e.getArg! 2))
      else if e.isAppOf ``List.nil then return []
      else throwError "stops%: the list does not evaluate"
  return Lean.toExpr (← go 100 (← Lean.instantiateMVars l))

end Middle.Prim
