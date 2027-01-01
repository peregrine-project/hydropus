import EraseProof.MachineEnv.HeadEq

/-!
# A term with its parts in memory

The arguments of an inductive type, a constructor and a recursor are functions on `Fin`, and a map over a term composes such a function with the map: the map is done again at each
reading. `E.get η` lifts a declaration over all that come after it, so each reading of an argument in it renewed the paths of all heads below, in as many steps as there are
later declarations, and no two of these heads had the same address (`headEqOf`). `UInt32.toNat_or` took 1.8 s after 240 declarations and 36 s after 2094.

* `readA`, `readD`: a function on `Fin` that reads an array;
* `Canon ζ`: a choice of one head in memory for each head;
* `storeE C e`: `e` with each such function computed once, and with the heads of `C`; it is equal to `e` (`storeE_eq`).

Counterpart: none; a term of Lean's kernel is in memory as it is.
-/

open Metalean

namespace EraseProof.ProgModel

/-- The function that reads an array. -/
def readA {α : Type} {n : Nat} (a : Array α) (h : a.size = n) (i : Fin n) : α := a[i.val]'(Nat.lt_of_lt_of_eq i.isLt h.symm)

theorem readA_ofFn {α : Type} {n : Nat} (f : Fin n → α) : readA (Array.ofFn f) Array.size_ofFn = f := by
  funext i; simp [readA]

theorem readA_eq {α : Type} {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) : readA (Array.ofFn f) Array.size_ofFn = g :=
  (readA_ofFn f).trans (funext h)

/-- The same for a function whose type depends on the argument. -/
def readD {n : Nat} {β : Fin n → Type} (a : Array ((i : Fin n) × β i)) (h : a.size = n) 
    (hi : ∀ i : Fin n, (a[i.val]'(Nat.lt_of_lt_of_eq i.isLt h.symm)).1 = i) (i : Fin n) : β i :=
  hi i ▸ (a[i.val]'(Nat.lt_of_lt_of_eq i.isLt h.symm)).2

theorem readD_ofFn {n : Nat} {β : Fin n → Type} (f : (i : Fin n) → β i) :
    readD (Array.ofFn fun i => (⟨i, f i⟩ : (i : Fin n) × β i)) Array.size_ofFn (fun i => by simp) = f := by
  funext i
  have key : ∀ (p : (i : Fin n) × β i) (hp : p.1 = i), p = ⟨i, f i⟩ → hp ▸ p.2 = f i := by
    rintro _ hp rfl; rfl
  exact key _ _ (by simp)

variable {ζ : Sigs} {ℓ : Nat}

/-- One head in memory for each head. -/
structure Canon (ζ : Sigs) where
  ind : {ι : IndSig} → (η : Head ζ (.inductive ι)) → {η' // η' = η}
  const : {k : ConstKind} → {n : Nat} → (η : Head ζ (.const k n)) → {η' // η' = η}

/-- **The term with its parts in memory**, and with the heads of `C`. Below `d` recursive fields of constructors the term stays as it is: a value has its literals as unary
numerals, and a walk down the numeral of `65536` overflows the stack of Lean's interpreter. -/
def storeE (C : Canon ζ) : (d : Nat) → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n
  | _, _, .var i => .var i
  | _, _, .sort l => .sort l
  | _, _, .const η ls => .const (C.const η).1 (readA (Array.ofFn ls) Array.size_ofFn)
  | d, _, .ind η s ls ps is =>
    .ind (C.ind η).1 s (readA (Array.ofFn ls) Array.size_ofFn) (readA (Array.ofFn fun i => storeE C d (ps i)) Array.size_ofFn)
      (readA (Array.ofFn fun i => storeE C d (is i)) Array.size_ofFn)
  | d, _, .ctor η s c ls ps fds recFds =>
    .ctor (C.ind η).1 s c (readA (Array.ofFn ls) Array.size_ofFn) (readA (Array.ofFn fun i => storeE C d (ps i)) Array.size_ofFn)
      (readA (Array.ofFn fun i => storeE C d (fds i)) Array.size_ofFn)
      (if d = 0 then recFds else readA (Array.ofFn fun i => storeE C (d - 1) (recFds i)) Array.size_ofFn)
  | d, _, .recr η s ls l ps ms mins is maj =>
    .recr (C.ind η).1 s (readA (Array.ofFn ls) Array.size_ofFn) l (readA (Array.ofFn fun i => storeE C d (ps i)) Array.size_ofFn)
      (readA (Array.ofFn fun i => storeE C d (ms i)) Array.size_ofFn)
      (readD (Array.ofFn fun t => ⟨t, readA (Array.ofFn fun c => storeE C d (mins t c)) Array.size_ofFn⟩) Array.size_ofFn (fun i => by simp))
      (readA (Array.ofFn fun i => storeE C d (is i)) Array.size_ofFn) (storeE C d maj)
  | d, _, .quot η l α r => .quot η l (storeE C d α) (storeE C d r)
  | d, _, .quotMk η l α r a => .quotMk η l (storeE C d α) (storeE C d r) (storeE C d a)
  | d, _, .quotLift η l m α r β f h a =>
    .quotLift η l m (storeE C d α) (storeE C d r) (storeE C d β) (storeE C d f) (storeE C d h) (storeE C d a)
  | d, _, .quotInd η l α r β f a => .quotInd η l (storeE C d α) (storeE C d r) (storeE C d β) (storeE C d f) (storeE C d a)
  | d, _, .app f a => .app (storeE C d f) (storeE C d a)
  | d, _, .lam t b => .lam (storeE C d t) (storeE C d b)
  | d, _, .forallE t b => .forallE (storeE C d t) (storeE C d b)
  | d, _, .letE t v b => .letE (storeE C d t) (storeE C d v) (storeE C d b)

theorem storeE_eq (C : Canon ζ) {n : Nat} (e : Expr ζ ℓ n) : ∀ d, storeE C d e = e := by
  induction e with
  | const η ls => intro d; unfold storeE; rw [readA_ofFn, (C.const η).2]
  | ind η s ls ps is h₁ h₂ => intro d; unfold storeE; rw [readA_ofFn, readA_eq (h₁ · d), readA_eq (h₂ · d), (C.ind η).2]
  | ctor η s c ls ps fds recFds h₁ h₂ h₃ =>
    intro d
    unfold storeE
    rw [readA_ofFn, readA_eq (h₁ · d), readA_eq (h₂ · d), readA_eq (h₃ · (d - 1)), ite_self, (C.ind η).2]
  | recr η s ls l ps ms mins is maj h₁ h₂ h₃ h₄ h₅ =>
    intro d
    unfold storeE
    rw [readA_ofFn, readA_eq (h₁ · d), readA_eq (h₂ · d), readA_eq (h₄ · d), h₅ d, (C.ind η).2]
    exact congrArg (fun m => Expr.recr η s ls l ps ms m is maj) ((readD_ofFn _).trans (funext fun t => readA_eq (h₃ t · d)))
  | _ => intro d; unfold storeE; simp only [*]

/-- The depth of `storeE`: the small literals of a declaration are stored whole, a large one is a loop as before. -/
def storeDepth : Nat := 256

/-- `storeE` with its equation. -/
def stored (C : Canon ζ) {n : Nat} (e : Expr ζ ℓ n) : {e' // e' = e} := ⟨storeE C storeDepth e, storeE_eq C e _⟩

end EraseProof.ProgModel
