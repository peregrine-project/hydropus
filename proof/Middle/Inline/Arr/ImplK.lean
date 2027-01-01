import Middle.Inline.Arr.Impl

/-!
# The array functions for the front `.kernel`

The front `.kernel` starts from the terms that Lean's kernel checks. There Lean's compiler has not shared the empty list that a function has read, and a
literal is `OfNat.ofNat`. The functions of this file are those of `Impl.lean`, written so that their kernel terms have the code of the table: `[]` is the
list itself, and a number is a literal of the kernel. Each has a theorem that it is equal to Lean's function.
-/

namespace Middle.Inline.Arr.ImplK

open Impl (ldrop ldrop_eq)

universe u
variable {α : Type u}

/-! ## The functions on lists -/

def lsnoc (l : List α) (x : α) : List α := match l with
  | [] => x :: l
  | y :: t => y :: lsnoc t x

def llen (l : List α) : Nat := match l with
  | [] => nat_lit 0
  | _ :: t => Nat.succ (llen t)

def lset (x : α) (n : Nat) (l : List α) : List α := match n with
  | 0 => match l with | [] => l | _ :: t => x :: t
  | k + 1 => match l with | [] => l | y :: t => y :: lset x k t

def lpop (l : List α) : List α := match l with
  | [] => l
  | x :: t => match t with | [] => t | _ :: _ => x :: lpop t

/-- A case that does not happen. The code does not return. (`False.elim` would give code without a result, which the renaming of variables,
`Rc0.renP`, refuses.) -/
def lstop (n : Nat) (h : False) : α := lstop (Nat.succ n) h.elim
termination_by nat_lit 0
decreasing_by exact h.elim

/-- The first element. -/
def lhead (l : List α) (h : l ≠ []) : α := match l, h with
  | x :: _, _ => x
  | [], h => lstop (nat_lit 0) (h rfl)

theorem ldrop_ne {n : Nat} {l : List α} (h : n < l.length) : ldrop n l ≠ [] := by
  rw [ldrop_eq]; simpa using h

theorem lhead_drop (n : Nat) (l : List α) (h : n < l.length) : lhead (ldrop n l) (ldrop_ne h) = l[n] := by
  have : ∀ (l' : List α) (h' : l' ≠ []), lhead l' h' = l'.head h' := by
    intro l' h'; cases l' with
    | nil => exact absurd rfl h'
    | cons x t => rfl
  rw [this]; simp [ldrop_eq]

theorem lsnoc_eq (l : List α) (x : α) : lsnoc l x = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [lsnoc, ih]

theorem llen_eq (l : List α) : llen l = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [llen, ih]

theorem lset_eq (x : α) (n : Nat) (l : List α) : lset x n l = l.set n x := by
  induction n generalizing l with
  | zero => cases l <;> simp [lset]
  | succ n ih => cases l <;> simp [lset, ih]

theorem lpop_eq (l : List α) : lpop l = l.dropLast := by
  induction l with
  | nil => rfl
  | cons x l ih => cases l with
    | nil => rfl
    | cons y l => rw [lpop, ih]; rfl

/-! ## The array functions -/

def push (a : Array α) (x : α) : Array α := match a with | ⟨l⟩ => ⟨lsnoc l x⟩
def size (a : Array α) : Nat := match a with | ⟨l⟩ => llen l
/-- A match would take the proof as an argument, since its type mentions `a`. -/
def set (a : Array α) (n : Nat) (x : α) (_h : n < a.size) : Array α := ⟨lset x n a.toList⟩
def setB (a : Array α) (n : Nat) (x : α) : Array α := match a with | ⟨l⟩ => ⟨lset x n l⟩
def pop (a : Array α) : Array α := match a with | ⟨l⟩ => ⟨lpop l⟩

def getI (a : Array α) (n : Nat) (h : n < a.size) : α := lhead (ldrop n a.toList) (ldrop_ne h)

theorem getI_eq : @Array.getInternal = @getI := by
  funext α a n h; exact (lhead_drop n a.toList h).symm

/-- The elements of `l` after those of `a`. -/
def pushAll (a : Array α) (l : List α) : Array α := match l with
  | [] => a
  | x :: t => pushAll (a.push x) t
/-- `#[x, y]` is `[x, y].toArray`. -/
def ofList (l : List α) : Array α := pushAll (Array.mkEmpty (nat_lit 0)) l

theorem pushAll_eq (l : List α) (a : Array α) : (pushAll a l).toList = a.toList ++ l := by
  induction l generalizing a with
  | nil => simp [pushAll]
  | cons x l ih => simp [pushAll, ih]
theorem ofList_eq : @List.toArray = @ofList := by
  funext α l
  apply Array.ext'
  rw [ofList, pushAll_eq]
  simp

theorem push_eq : @Array.push = @push := by
  funext α a x; cases a; simp [push, lsnoc_eq]
theorem size_eq : @Array.size = @size := by
  funext α a; cases a; simp [size, llen_eq]
theorem set_eq : @Array.set = @set := by
  funext α a n x h; cases a; simp [set, lset_eq]
theorem setB_eq : @Array.set! = @setB := by
  funext α a n x; cases a; simp [setB, lset_eq]
theorem pop_eq : @Array.pop = @pop := by
  funext α a; cases a; simp [pop, lpop_eq]

end Middle.Inline.Arr.ImplK
