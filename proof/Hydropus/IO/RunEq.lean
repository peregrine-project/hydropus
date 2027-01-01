import Hydropus.IO.Prog

/-!
# The run of a kit as one equation

`run F t rs = o` says in Lean what the driver finds at the tree `t` of the kit `F` with the responses `rs`: the operations and the result `o`. The lemmas take this one equation
apart into the equations of the single questions `F 1 t 0 = k` and `F 1 t 1 = a`, and into the equation after a response. `OneEq.lean` uses them inside a typed environment, where
they are constants. So the statements are over names only: the types `KitFn`, `Resp` and `Out` and the functions that make their values are definitions, the numerals are raw, and
the proofs are short terms.

An operation is stored with the number that the kit gives for it, `code + 1`.
-/

set_option autoImplicit false

namespace Hydropus.IO

/-- The type of a kit. -/
def KitFn : Type := (i : Nat) → Kit i

/-- The responses. -/
def Resp : Type := List Nat

/-- The operations, each with its number `code + 1`, and the result. -/
def Out : Type := List (Nat × Nat) × Option Nat

def noResp : Resp := List.nil
def resp (r : Nat) (rs : Resp) : Resp := List.cons r rs
def outEnd (n : Nat) : Out := (List.nil, some n)
def outWait (k a : Nat) : Out := (List.cons (k, a) List.nil, none)
def outStep (k a : Nat) (o : Out) : Out := (List.cons (k, a) o.1, o.2)

/-- The result `a` for the kind 0, else `w`. -/
def pick (k a : Nat) (w : Out) : Out := Nat.casesOn (motive := fun _ => Out) k (outEnd a) fun _ => w

/-- `run`, by recursion on the responses. -/
def runL (F : KitFn) : List Nat → Tree → Out
  | .nil, t => pick (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1)) (outWait (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1)))
  | .cons r rs, t => pick (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1))
      (outStep (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1)) (runL F rs (F (nat_lit 2) t r (nat_lit 0))))

/-- **What a driver finds at the tree `t` of the kit `F` with the responses `rs`.** -/
def run (F : KitFn) (t : Tree) (rs : Resp) : Out := runL F rs t

/-! ## The equation taken apart -/

theorem pick_end (k a : Nat) (x : Nat × Nat) (l : List (Nat × Nat)) (r : Option Nat) (n : Nat) (h : pick k a (List.cons x l, r) = outEnd n) : k = nat_lit 0 ∧ a = n :=
  match k, h with
  | .zero, h => ⟨rfl, Option.some.inj (congrArg Prod.snd h)⟩
  | .succ _, h => nomatch congrArg Prod.fst h

theorem pick_cons (k a : Nat) (l : List (Nat × Nat)) (r : Option Nat) (k' a' : Nat) (l' : List (Nat × Nat)) (r' : Option Nat)
    (h : pick k a (List.cons (k, a) l, r) = (List.cons (k', a') l', r')) : k = k' ∧ a = a' ∧ (l, r) = (l', r') :=
  match k, h with
  | .zero, h => nomatch congrArg Prod.fst h
  | .succ _, h =>
    have h1 := List.cons.inj (congrArg Prod.fst h)
    have h2 := Prod.mk.inj h1.1
    ⟨h2.1, h2.2, (congrArg (fun x => (x, r)) h1.2).trans (congrArg (Prod.mk l') (congrArg Prod.snd h))⟩

theorem run_end (F : KitFn) (t : Tree) (rs : Resp) (n : Nat) (h : run F t rs = outEnd n) :
    F (nat_lit 1) t (nat_lit 0) = nat_lit 0 ∧ F (nat_lit 1) t (nat_lit 1) = n :=
  match rs, h with
  | .nil, h => pick_end _ _ _ _ _ _ h
  | .cons _ _, h => pick_end _ _ _ _ _ _ h

theorem run_end_kind (F : KitFn) (t : Tree) (rs : Resp) (n : Nat) (h : run F t rs = outEnd n) : F (nat_lit 1) t (nat_lit 0) = nat_lit 0 := (run_end F t rs n h).1
theorem run_end_arg (F : KitFn) (t : Tree) (rs : Resp) (n : Nat) (h : run F t rs = outEnd n) : F (nat_lit 1) t (nat_lit 1) = n := (run_end F t rs n h).2

theorem run_wait_kind (F : KitFn) (t : Tree) (k a : Nat) (h : run F t noResp = outWait k a) : F (nat_lit 1) t (nat_lit 0) = k :=
  (pick_cons _ _ _ _ _ _ _ _ h).1
theorem run_wait_arg (F : KitFn) (t : Tree) (k a : Nat) (h : run F t noResp = outWait k a) : F (nat_lit 1) t (nat_lit 1) = a :=
  (pick_cons _ _ _ _ _ _ _ _ h).2.1

theorem run_step_kind (F : KitFn) (t : Tree) (r : Nat) (rs : Resp) (k a : Nat) (o : Out) (h : run F t (resp r rs) = outStep k a o) :
    F (nat_lit 1) t (nat_lit 0) = k := (pick_cons _ _ _ _ _ _ _ _ h).1
theorem run_step_arg (F : KitFn) (t : Tree) (r : Nat) (rs : Resp) (k a : Nat) (o : Out) (h : run F t (resp r rs) = outStep k a o) :
    F (nat_lit 1) t (nat_lit 1) = a := (pick_cons _ _ _ _ _ _ _ _ h).2.1
theorem run_step_next (F : KitFn) (t : Tree) (r : Nat) (rs : Resp) (k a : Nat) (o : Out) (h : run F t (resp r rs) = outStep k a o) :
    run F (F (nat_lit 2) t r (nat_lit 0)) rs = o := (pick_cons _ _ _ _ _ _ _ _ h).2.2

/-! ## The equation from the trace of a tree -/

/-- The value of `Out` for operations with their codes. -/
def outOf : List (Nat × Nat) → Option Nat → Out
  | ops, res => (ops.map fun o => (o.1 + 1, o.2), res)

/-- **For the kit of a tree the equation is that of `Tree.trace`.** A law of a program, such as `law_trace`, gives it for all arguments. -/
theorem run_kit (t : Tree) (rs : List Nat) : run (kit t) (kit t 0) rs = outOf (t.trace rs).1 (t.trace rs).2 := by
  have key : ∀ (rs : List Nat) (t' : Tree), runL (kit t) rs t' = outOf (t'.trace rs).1 (t'.trace rs).2 := by
    intro rs
    induction rs with
    | nil => intro t'; cases t' <;> rfl
    | cons r rs ih =>
      intro t'
      cases t' with
      | ret n => rfl
      | op c a k => exact congrArg (outStep (c + 1) a) (ih (k r))
  exact key rs t

end Hydropus.IO
