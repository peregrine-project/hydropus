import EraseProof.MachineEnv.EvalFront

/-!
# A check that the constants of an expression satisfy a predicate

`constsInB p e` is `true` when the predicate `p` holds of every constant that occurs in the
expression `e`, and of the structure name of every projection in `e`. It is the computable form of
`ConstsIn`. `Iface8/DepCheck.lean` proves that the check implies `ConstsIn` (`constsIn_of_B`).

Counterpart: none.
-/

open Lean Erasure EraseProof
open EraseProof.MachineEnv

namespace EraseProof.Machine.Iface7

/-- `ConstsIn` as a check. -/
def constsInB (p : Name → Bool) : Lean.Expr → Bool
  | .const c _ => p c
  | .app f a => constsInB p f && constsInB p a
  | .lam _ t b _ => constsInB p t && constsInB p b
  | .forallE _ t b _ => constsInB p t && constsInB p b
  | .letE _ t v b _ => constsInB p t && constsInB p v && constsInB p b
  | .mdata _ e => constsInB p e
  | .proj S _ e => p S && constsInB p e
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .lit _ => true

/-- `ConstsIn` gives its check. -/
theorem constsInB_of {p : Name → Bool} :
    ∀ {x : Lean.Expr}, ConstsIn (fun c => p c = true) x → constsInB p x = true
  | .const _ _, h => h
  | .app _ _, h => by simp only [constsInB, Bool.and_eq_true]; exact ⟨constsInB_of h.1, constsInB_of h.2⟩
  | .lam .., h => by simp only [constsInB, Bool.and_eq_true]; exact ⟨constsInB_of h.1, constsInB_of h.2⟩
  | .forallE .., h => by
    simp only [constsInB, Bool.and_eq_true]; exact ⟨constsInB_of h.1, constsInB_of h.2⟩
  | .letE .., h => by
    simp only [constsInB, Bool.and_eq_true]
    exact ⟨⟨constsInB_of h.1, constsInB_of h.2.1⟩, constsInB_of h.2.2⟩
  | .mdata _ e, h => constsInB_of (x := e) h
  | .proj _ _ _, h => by simp only [constsInB, Bool.and_eq_true]; exact ⟨h.1, constsInB_of h.2⟩
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .mvar _, _ => rfl
  | .sort _, _ => rfl
  | .lit _, _ => rfl

/-- The expressions the traversal reads of a declaration (`ReadExpr`), as a list. -/
def readsB (decls : List ConstantInfo) (ci : ConstantInfo) : List Lean.Expr :=
  ci.type :: match ci with
    | .defnInfo d =>
      if (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ d.name).isNone then [d.value]
      else []
    | .opaqueInfo o => [o.value]
    | _ => []

theorem readExpr_of_readsB {decls : List ConstantInfo} {ci : ConstantInfo} {x : Lean.Expr}
    (h : x ∈ readsB decls ci) : ReadExpr decls ci x := by
  unfold readsB at h
  rcases List.mem_cons.1 h with rfl | h
  · exact .inl rfl
  · cases ci with
    | defnInfo d =>
      simp only at h
      split at h
      · rename_i hc
        rw [List.mem_singleton] at h
        exact .inr (.inl ⟨d, rfl, h, hc⟩)
      · simp at h
    | opaqueInfo o =>
      simp only [List.mem_singleton] at h
      exact .inr (.inr ⟨o, rfl, h⟩)
    | _ => simp at h

/-- **The check of the first conjunct of `DepClosed`.** Counterpart: none. -/
def depReadB (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => (readsB decls ci).all (constsInB fun c => (findDecl decls c).isSome)

/-- **`DepClosed` implies the check.** Counterpart: none. -/
theorem depReadB_of {decls : List ConstantInfo} (h : DepClosed decls) : depReadB decls = true := by
  simp only [depReadB, List.all_eq_true]
  intro ci hci x hx
  exact constsInB_of ((h ci hci).1 x (readExpr_of_readsB hx))

/-- **`DepClosed` is false on the closure of `Nat.ble 1 2`**: the value of `Nat.sub` (an
`@[extern]` definition of `natMachineDeps`, axiomatized under `.preferAxiom`) mentions
`Nat.brecOn`, which the closure does not hold. Counterpart: none. -/
theorem not_depClosed_ble : ¬ DepClosed ble_decls := by
  intro h
  have h1 : depReadB ble_decls = false := by decide +kernel
  rw [depReadB_of h] at h1
  cases h1

/-- **`DepClosed` is false on the program of `k1ops 2`** (as `not_depClosed_ble`). Counterpart:
none. -/
theorem not_depClosed_ops : ¬ DepClosed opsP_decls := by
  intro h
  have h1 : depReadB opsP_decls = false := by decide +kernel
  rw [depReadB_of h] at h1
  cases h1

end EraseProof.Machine.Iface7
