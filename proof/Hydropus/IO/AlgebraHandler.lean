import Hydropus.IO.Algebra

/-!
# Programs written against a class of operations

`MonadNatIO m` says that the monad `m` has the operations `putNat` and `getNat`: a handler of this small signature in `m`. A program written against the class is a family
`p : ∀ m, [Monad m] → [MonadNatIO m] → m α`. It gives a value in `Free` (its syntax), in `Prog` (what is compiled) and in Lean's `IO` (what Lean runs).

* `NatIOMap`: a monad morphism that respects the two operations. `Free.embedMap` and the interpretation `Free.interpMap handlerOf` are such morphisms.
* `Natural p`: the family `p` commutes with all these morphisms. This is the free theorem of the type of `p`, naturality in the monad. **Lean does not prove it for all `p`**:
  that needs parametricity, a statement about terms and not a theorem inside Lean. For a given term it is a computation with the two laws of a morphism.
* `Natural.three`: for a natural `p` the values in `Free`, in `Prog` and in a lawful `m` agree by the morphisms: the syntax determines the others.
* `Free.run`: a free program as a program written against the class. All these are natural (`Free.run_natural`), so for `Free` terms the agreement is a
  theorem without a further premise (`Free.run_agree`).

**On `IO`.** The primitives of `IO` are opaque in Lean, so nothing here says what `putNat` prints or that `getNat` reads. The statements hold for every lawful
monad with the two operations, and at `IO` they say that the program is the sequence of its calls.
-/

namespace Hydropus.IO

/-- The operations of the class as generic effects, with the codes of the instance for `Prog`: `putNat` has the code 0 and ignores its response, `getNat`
has the code 1. -/
instance : MonadNatIO Free where
  putNat n := .op 0 n fun _ => .ret ()
  getNat := .op 1 0 .ret

/-- **The handler of a monad with the two operations**, on all codes: 0 prints and answers 0, 1 reads. The class has no operation for the other codes; they
do nothing and answer 0. Programs written against the class do not ask for them. -/
def handlerOf (m : Type → Type) [Monad m] [MonadNatIO m] : Nat → Nat → m Nat
  | 0, n => do MonadNatIO.putNat n; return 0
  | 1, _ => MonadNatIO.getNat
  | _ + 2, _ => return 0

/-- A monad morphism that respects the operations of the class. -/
structure NatIOMap (m n : Type → Type) [Monad m] [Monad n] [MonadNatIO m] [MonadNatIO n] extends MonadMap m n where
  app_put : ∀ a : Nat, app (MonadNatIO.putNat a : m Unit) = MonadNatIO.putNat a
  app_get : app (MonadNatIO.getNat : m Nat) = MonadNatIO.getNat

/-- The embedding respects the operations. -/
def Free.embedNat : NatIOMap Free Prog where
  toMonadMap := Free.embedMap
  app_put _ := rfl
  app_get := rfl

/-- **The interpretation in a lawful monad with the two operations**, at `IO` the one that prints and reads. -/
def Free.interpNat (m : Type → Type) [Monad m] [LawfulMonad m] [MonadNatIO m] : NatIOMap Free m where
  toMonadMap := Free.interpMap (handlerOf m)
  app_put a := by simp [Free.interpMap, MonadNatIO.putNat, Free.interp, handlerOf]
  app_get := by simp [Free.interpMap, MonadNatIO.getNat, Free.interp, handlerOf]

/-- A morphism that respects the operations sends the handler to the handler. -/
theorem NatIOMap.app_handler {m n : Type → Type} [Monad m] [Monad n] [MonadNatIO m] [MonadNatIO n] (φ : NatIOMap m n) (c a : Nat) :
    φ.app (handlerOf m c a) = handlerOf n c a := by
  match c with
  | 0 => simp [handlerOf, φ.app_bind, φ.app_put, φ.app_pure]
  | 1 => exact φ.app_get
  | _ + 2 => exact φ.app_pure 0

/-! ## Families of programs -/

/-- A program written against the class. -/
abbrev ClassProg (α : Type) : Type 1 := ∀ (m : Type → Type) [Monad m] [MonadNatIO m], m α

/-- **The family commutes with the morphisms that respect the operations**, between lawful monads. -/
def Natural {α : Type} (p : ClassProg α) : Prop :=
  ∀ (m n : Type → Type) [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] [MonadNatIO m] [MonadNatIO n] (φ : NatIOMap m n), φ.app (p m) = p n

/-- **The three readings of a natural family agree**: its value in `Prog` is the embedding of its value in `Free`, and its value in a lawful `m` is the interpretation
of that value. -/
theorem Natural.three {α : Type} {p : ClassProg α} (hp : Natural p) :
    p Prog = (p Free).embed ∧ ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadNatIO m], p m = (p Free).interp (handlerOf m) :=
  ⟨(hp Free Prog Free.embedNat).symm, fun m => (hp Free m (Free.interpNat m)).symm⟩

/-- **The tree that is compiled is the syntax of the program**: at numbers, `Prog.tree` of the family is its value in `Free`. -/
theorem Natural.tree {p : ClassProg Nat} (hp : Natural p) : (p Prog).tree = (p Free).toTree := by
  rw [hp.three.1, Free.tree_embed]

/-- **What Lean runs is an interpretation of what is compiled**: in a lawful `m` the program is the interpretation of its tree. -/
theorem Natural.of_tree {p : ClassProg Nat} (hp : Natural p) (m : Type → Type) [Monad m] [LawfulMonad m] [MonadNatIO m] :
    p m = (Free.ofTree (p Prog).tree).interp (handlerOf m) := by
  rw [hp.tree, Free.ofTree_toTree]
  exact hp.three.2 m

/-- A tree without a possible result does not exist: at every response the program goes on, and it ends. -/
theorem Free.elim_empty (t : Free Empty) : False := by
  induction t with
  | ret a => exact a.elim
  | op c a k ih => exact ih 0

open Classical in
/-- **Not every family is natural**: with the axiom of choice a program can ask in which monad it runs. So naturality is a premise of the theorems above and not
a theorem of Lean. A family that is written with the operations of the class and of the monad does not do this. -/
theorem exists_not_natural : ∃ p : ClassProg Nat, ¬ Natural p := by
  refine ⟨fun m _ _ => if m = Free then pure 1 else pure 0, fun h => ?_⟩
  have hne : Prog ≠ Free := fun e => Free.elim_empty (cast (congrFun e Empty) (fun _ => .ret 0 : Prog Empty))
  have h1 : Free.embedNat.app (if Free = Free then pure 1 else pure 0 : Free Nat) = (if Prog = Free then pure 1 else pure 0 : Prog Nat) :=
    h Free Prog Free.embedNat
  simp only [↓reduceIte, hne] at h1
  exact Nat.one_ne_zero (Tree.ret.inj (congrFun h1 .ret))

/-! ## Free programs as families -/

/-- **A free program as a program written against the class**: each node is a call of the handler. -/
def Free.run {α : Type} (t : Free α) : ClassProg α := fun m => t.interp (handlerOf m)

/-- **All families from free programs are natural**: parametricity, for the terms that `Free` describes. -/
theorem Free.run_natural {α : Type} (t : Free α) : Natural t.run := by
  intro m n _ _ _ _ _ _ φ
  show φ.app (t.interp (handlerOf m)) = t.interp (handlerOf n)
  rw [Free.app_interp φ.toMonadMap]
  exact congrArg (Free.interp · t) (funext fun c => funext fun a => φ.app_handler c a)

/-- **For a free program the three readings agree**, without a premise on it. -/
theorem Free.run_agree {α : Type} (t : Free α) :
    t.run Prog = (t.run Free).embed ∧ ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadNatIO m], t.run m = (t.run Free).interp (handlerOf m) :=
  t.run_natural.three

/-- The programs that ask only for the operations of the class, with the arguments that the class gives them: `getNat` has the argument 0, and the response to `putNat` is
not used. -/
inductive Free.Std {α : Type} : Free α → Prop
  | ret (a : α) : Std (.ret a)
  | put (n : Nat) (t : Free α) : Std t → Std (.op 0 n fun _ => t)
  | get (k : Nat → Free α) : (∀ r, Std (k r)) → Std (.op 1 0 k)

/-- On these programs `run` at `Free` changes nothing, so `t` is the syntax of the family `t.run`. -/
theorem Free.run_std {α : Type} {t : Free α} (h : t.Std) : t.run Free = t := by
  induction h with
  | ret a => rfl
  | put n t _ ih => exact congrArg (Free.op 0 n) (funext fun _ => ih)
  | get k _ ih => exact congrArg (Free.op 1 0) (funext ih)

/-- **For a program that asks only for operations of the class**: its embedding is the family at `Prog`, and its interpretation is the family at `m`. -/
theorem Free.std_agree {α : Type} {t : Free α} (h : t.Std) :
    t.run Prog = t.embed ∧ ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadNatIO m], t.run m = t.interp (handlerOf m) :=
  ⟨by rw [t.run_agree.1, Free.run_std h], fun _ => rfl⟩

/-! ## Programs written against any handler

The class has two operations. A program with other codes is written against a handler `h : ℕ → ℕ → m ℕ`, and is a family over pairs of a monad and a
handler. -/

/-- A program written against a handler of the whole signature. -/
abbrev HandlerProg (α : Type) : Type 1 := ∀ (m : Type → Type) [Monad m], (Nat → Nat → m Nat) → m α

/-- The family commutes with all monad morphisms: a morphism acts on the handler by composition. -/
def HandlerNatural {α : Type} (p : HandlerProg α) : Prop :=
  ∀ (m n : Type → Type) [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (φ : MonadMap m n) (h : Nat → Nat → m Nat),
    φ.app (p m h) = p n fun c a => φ.app (h c a)

/-- **The readings of such a family agree**: in `Prog` it is the embedding of its value in `Free`, and in `m` the interpretation. -/
theorem HandlerNatural.agree {α : Type} {p : HandlerProg α} (hp : HandlerNatural p) :
    p Prog Prog.call = (p Free Free.call).embed ∧
      ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (h : Nat → Nat → m Nat), p m h = (p Free Free.call).interp h := by
  refine ⟨(hp Free Prog Free.embedMap Free.call).symm, fun m _ _ h => ?_⟩
  have h1 := hp Free m (Free.interpMap h) Free.call
  rw [show (fun c a => (Free.interpMap h).app (Free.call c a)) = h from funext fun c => funext fun a => Free.interp_call h c a] at h1
  exact h1.symm

/-- **The natural families are the free programs**: `t ↦ (h ↦ interp h t)` is a bijection from `Free α` to the natural families over lawful monads,
with the value at `Free.call` as its inverse. This is the Yoneda lemma for the free monad. This theorem is one half, and `HandlerNatural.agree` the other. -/
theorem HandlerNatural.interp {α : Type} (t : Free α) :
    HandlerNatural (fun _ _ h => t.interp h) ∧ t.interp Free.call = t := by
  refine ⟨fun _ _ _ _ _ _ φ h => Free.app_interp φ h t, ?_⟩
  induction t with
  | ret a => rfl
  | op c a k ih => exact congrArg (Free.op c a) (funext ih)

end Hydropus.IO
