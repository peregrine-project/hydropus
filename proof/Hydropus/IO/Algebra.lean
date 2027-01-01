import Hydropus.IO.Prog

/-!
# The algebra of programs with input and output

For a reader who knows category theory and not this code. Types and functions are the category; a functor is a `Type → Type` with its action on functions.

**The signature.** An operation is a pair of numbers (its code and its argument), and its response is a number. So the signature is the polynomial functor
`X ↦ ℕ × ℕ × (ℕ → X)`. It has one arity, `ℕ`, for all operations.

**The free monad** (`Free`). `Free α` is the initial algebra of `X ↦ α + ℕ × ℕ × (ℕ → X)`: the well-founded trees with leaves in `α` and operations at the
nodes. `Free ℕ` is `Tree`, the type of the programs that are compiled (`Free.toTree`, `Free.ofTree`). Its monad laws are `LawfulMonad Free`.

**The universal property** (`Free.universal`). A handler in a monad `m` is a function `h : ℕ → ℕ → m ℕ`, one Kleisli arrow for each operation. For a lawful `m`
there is exactly one monad morphism `Free → m` that sends each operation to its value under `h`. So `Free` is the free monad on the signature: monad
morphisms `Free → m` and handlers in `m` are in bijection (`Free.interp_call`, `Free.eq_interp`).

**The embedding** (`Free.embed`). Programs are written in `Prog α = (α → Tree) → Tree`, the continuation monad with answers in `Tree`, since its bind is not
recursive. `t ↦ (t >>= ·)` is an injective monad morphism `Free → Prog`: the Cayley representation of `Free`, a monoid in endofunctors, by its codensity
monad, restricted to one type of answers. It is not surjective: `Prog` has control operators (`Prog.abort`). The endomorphisms of the free algebra `Tree`
on `ℕ` are the substitutions `(·.bind f)`. They act on `Tree` and on its power `Tree^α`, and a program in the image is equivariant
(`Free.embed_natural`). For a countable and nonempty `α` this characterises the image (`Prog.mem_image_iff`). For an uncountable `α` the file does not decide whether
it does.

**Coinductive trees** (nothing here is proved about them). `Tree` is inductive, so every program ends, at every sequence of responses. A server that never
ends is an element of the final coalgebra of the functor `X ↦ α + ℕ × ℕ × (ℕ → X)`, with a silent step added if a program may also compute for ever (interaction trees).
What changes: (1) equality of trees is replaced by bisimilarity, or, with silent steps, by weak bisimilarity, and the monad laws hold up to that relation
unless the type is a quotient or a final coalgebra in the strict sense. (2) The universal property needs more of `m`: a morphism out of the final coalgebra
is an iteration, so `m` has to be a monad with iteration (completely iterative, or Elgot, or enriched over ω-cpos), and a morphism has to preserve it;
for a plain lawful monad existence fails: at `α = ∅` there is a tree that asks for ever, and the identity monad has no value for it. (3) A run against an environment need not give a result: it gives a finite or infinite sequence of
operations, and the final state exists only for a run that ends. (4) `Tree.trace` at a finite list stays as it is, by recursion on the list, so a statement
for all lists of responses then speaks about all finite prefixes of a run: this is safety, and says nothing about liveness. (5) Induction over the
tree, used in nearly every proof of these files, becomes coinduction or induction over the list. The compiled form (`kit`) asks for one node at a time and
would not change.

The other files: `AlgebraHandler.lean` (programs written against a class of operations), `AlgebraEnv.lean` (environments as coalgebras), `AlgebraCorrect.lean`
(`tree_correct` for an environment), `AlgebraTest.lean` (the test programs).
-/

universe u v w

namespace Hydropus.IO

/-! ## The free monad -/

/-- **Trees with results in `α`**: the initial algebra of `X ↦ α + ℕ × ℕ × (ℕ → X)`. -/
inductive Free (α : Type u) : Type u where
  /-- The program ends with `a`. -/
  | ret (a : α)
  /-- The program asks for the operation `code` at `arg` and goes on with the response. -/
  | op (code arg : Nat) (k : Nat → Free α)

namespace Free

variable {α β : Type u}

/-- Substitution at the leaves: the Kleisli extension of `f`. -/
def bind : Free α → (α → Free β) → Free β
  | .ret a, f => f a
  | .op c a k, f => .op c a fun r => (k r).bind f

instance : Monad Free where
  pure := .ret
  bind := bind

/-- The operation `code` at `arg` as a program: the generic effect, the unit of the free construction. -/
def call (code arg : Nat) : Free Nat := .op code arg .ret

@[simp] theorem ret_bind (a : α) (f : α → Free β) : (Free.ret a >>= f) = f a := rfl

@[simp] theorem op_bind (c a : Nat) (k : Nat → Free α) (f : α → Free β) : (Free.op c a k >>= f) = .op c a fun r => k r >>= f := rfl

/-- Every node is a generic effect followed by a bind. -/
theorem op_eq {α : Type} (c a : Nat) (k : Nat → Free α) : Free.op c a k = call c a >>= k := rfl

/-- **The monad laws.** -/
instance : LawfulMonad Free := LawfulMonad.mk'
  (id_map := fun x => by
    show x.bind Free.ret = x
    induction x with
    | ret a => rfl
    | op c a k ih => exact congrArg (Free.op c a) (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    show (x.bind f).bind g = x.bind fun a => (f a).bind g
    induction x with
    | ret a => rfl
    | op c a k ih => exact congrArg (Free.op c a) (funext ih))

end Free

/-! ### `Free ℕ` is `Tree` -/

/-- A free program with a number as result, as a tree. -/
def Free.toTree : Free Nat → Tree
  | .ret n => .ret n
  | .op c a k => .op c a fun r => (k r).toTree

/-- A tree as a free program. -/
def Free.ofTree : Tree → Free Nat
  | .ret n => .ret n
  | .op c a k => .op c a fun r => ofTree (k r)

@[simp] theorem Free.toTree_ofTree (t : Tree) : (Free.ofTree t).toTree = t := by
  induction t with
  | ret n => rfl
  | op c a k ih => exact congrArg (Tree.op c a) (funext ih)

/-- **`Free ℕ` is `Tree`**: with `toTree_ofTree`, the two functions are inverse to each other. -/
@[simp] theorem Free.ofTree_toTree (t : Free Nat) : Free.ofTree t.toTree = t := by
  induction t with
  | ret n => rfl
  | op c a k ih => exact congrArg (Free.op c a) (funext ih)

/-! ## The universal property -/

/-- **A monad morphism** `m → n`: a family of functions that respects the unit and the bind. For lawful monads it is natural (`MonadMap.app_map`), so it is a
morphism of monoids in the category of endofunctors. -/
@[ext] structure MonadMap (m : Type u → Type v) (n : Type u → Type w) [Monad m] [Monad n] where
  /-- The function at a type. -/
  app : {α : Type u} → m α → n α
  app_pure : ∀ {α : Type u} (a : α), app (pure a : m α) = pure a
  app_bind : ∀ {α β : Type u} (x : m α) (f : α → m β), app (x >>= f) = app x >>= fun a => app (f a)

/-- Naturality is a consequence of the two laws. -/
theorem MonadMap.app_map {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (φ : MonadMap m n)
    {α β : Type u} (f : α → β) (x : m α) : φ.app (f <$> x) = f <$> φ.app x := by
  rw [← bind_pure_comp, ← bind_pure_comp, φ.app_bind]
  exact congrArg (φ.app x >>= ·) (funext fun a => φ.app_pure (f a))

/-- The composite of two monad morphisms. -/
def MonadMap.comp {l : Type u → Type u} {m : Type u → Type v} {n : Type u → Type w} [Monad l] [Monad m] [Monad n] (ψ : MonadMap m n) (φ : MonadMap l m) :
    MonadMap l n where
  app x := ψ.app (φ.app x)
  app_pure a := by rw [φ.app_pure, ψ.app_pure]
  app_bind x f := by rw [φ.app_bind, ψ.app_bind]

namespace Free

variable {m : Type → Type v} [Monad m] {α β : Type}

/-- **The interpretation of a tree by the handler `h`**: the fold that performs each operation in `m`. -/
def interp (h : Nat → Nat → m Nat) : Free α → m α
  | .ret a => pure a
  | .op c a k => h c a >>= fun r => interp h (k r)

theorem interp_bind [LawfulMonad m] (h : Nat → Nat → m Nat) (t : Free α) (f : α → Free β) :
    interp h (t >>= f) = interp h t >>= fun a => interp h (f a) := by
  induction t with
  | ret a => simp [interp]
  | op c a k ih => simp [interp, ih]

/-- The interpretation as a monad morphism. -/
def interpMap [LawfulMonad m] (h : Nat → Nat → m Nat) : MonadMap Free m where
  app := interp h
  app_pure _ := rfl
  app_bind := interp_bind h

/-- The interpretation extends the handler. -/
theorem interp_call [LawfulMonad m] (h : Nat → Nat → m Nat) (c a : Nat) : interp h (call c a) = h c a := by
  simp [interp, call]

/-- **A monad morphism is the interpretation by its values at the operations.** The laws of `m` are not needed. -/
theorem eq_interp (φ : MonadMap Free m) (t : Free α) : φ.app t = interp (fun c a => φ.app (call c a)) t := by
  induction t with
  | ret a => exact φ.app_pure a
  | op c a k ih => exact (φ.app_bind (call c a) k).trans (congrArg (_ >>= ·) (funext ih))

/-- **The universal property of the free monad.** For a lawful monad `m` and a handler `h` there is exactly one monad morphism `Free → m` that sends each
operation to its value under `h`. -/
theorem universal [LawfulMonad m] (h : Nat → Nat → m Nat) :
    ∃ φ : MonadMap Free m, (∀ c a, φ.app (call c a) = h c a) ∧ ∀ ψ : MonadMap Free m, (∀ c a, ψ.app (call c a) = h c a) → ψ = φ := by
  refine ⟨interpMap h, interp_call h, fun ψ hψ => ?_⟩
  ext α t
  rw [eq_interp ψ t, show (fun c a => ψ.app (call c a)) = h from funext fun c => funext (hψ c)]
  rfl

/-- Fusion: a monad morphism after an interpretation is the interpretation by the composed handler. -/
theorem app_interp {n : Type → Type w} [Monad n] (φ : MonadMap m n) (h : Nat → Nat → m Nat) (t : Free α) :
    φ.app (interp h t) = interp (fun c a => φ.app (h c a)) t := by
  induction t with
  | ret a => exact φ.app_pure a
  | op c a k ih => exact (φ.app_bind _ _).trans (congrArg (_ >>= ·) (funext ih))

end Free

/-! ## The embedding into programs -/

/-- `Prog` is a lawful monad. All laws hold by computation. -/
instance : LawfulMonad Prog := LawfulMonad.mk' (id_map := fun _ => rfl) (pure_bind := fun _ _ => rfl) (bind_assoc := fun _ _ _ => rfl)

/-- Substitution at the leaves of a tree. -/
def Tree.bind (t : Tree) (f : Nat → Tree) : Tree :=
  match t with
  | .ret n => f n
  | .op c a k => .op c a fun r => (k r).bind f

namespace Free

variable {α β : Type}

/-- **The embedding** `t ↦ (t >>= ·)`: the program that puts its continuation at the leaves of `t`. -/
def embed : Free α → Prog α
  | .ret a => fun k => k a
  | .op c a t => fun k => .op c a fun r => (t r).embed k

/-- The embedding is `t ↦ (t >>= ·)`, with `Free ℕ` for `Tree`. -/
theorem embed_eq (t : Free α) (k : α → Tree) : t.embed k = (t >>= fun a => ofTree (k a)).toTree := by
  induction t with
  | ret a => exact (toTree_ofTree _).symm
  | op c a t ih => exact congrArg (Tree.op c a) (funext ih)

theorem embed_pure (a : α) : embed (pure a : Free α) = pure a := rfl

theorem embed_bind (t : Free α) (f : α → Free β) : embed (t >>= f) = embed t >>= fun a => embed (f a) := by
  funext k
  induction t with
  | ret a => rfl
  | op c a t ih => exact congrArg (Tree.op c a) (funext ih)

theorem embed_call (c a : Nat) : embed (call c a) = Prog.call c a := rfl

/-- The embedding as a monad morphism. -/
def embedMap : MonadMap Free Prog where
  app := embed
  app_pure := embed_pure
  app_bind := embed_bind

/-- **The embedding is the morphism of the universal property** at the handler `Prog.call`. -/
theorem embed_eq_interp (t : Free α) : embed t = interp Prog.call t := eq_interp embedMap t

/-- **At numbers the tree of the embedded program is the program.** -/
theorem tree_embed (t : Free Nat) : (embed t).tree = t.toTree := by
  induction t with
  | ret n => rfl
  | op c a t ih => exact congrArg (Tree.op c a) (funext ih)

/-- The same from the side of trees: every tree is the tree of an embedded program. -/
theorem tree_embed_ofTree (t : Tree) : (embed (ofTree t)).tree = t := by rw [tree_embed, toTree_ofTree]

/-- **The embedding is injective**, at every type of results. -/
theorem embed_injective : ∀ {t s : Free α}, embed t = embed s → t = s := by
  intro t
  induction t with
  | ret a =>
    intro s h
    cases s with
    | ret b =>
      classical
      have h1 := congrFun h fun x => if x = a then .ret 0 else .ret 1
      by_cases hb : b = a
      · rw [hb]
      · simp [embed, hb] at h1
    | op d b s => exact Tree.noConfusion (congrFun h fun _ => .ret 0)
  | op c a t ih =>
    intro s h
    cases s with
    | ret b => exact Tree.noConfusion (congrFun h fun _ => .ret 0)
    | op d b s =>
      obtain ⟨rfl, rfl, -⟩ := Tree.op.inj (congrFun h fun _ => .ret 0)
      refine congrArg (Free.op c a) (funext fun r => ih r (funext fun k => ?_))
      exact congrFun (Tree.op.inj (congrFun h k)).2.2 r

/-! ### The image -/

/-- **An embedded program commutes with substitution at the leaves**: `embed t : Tree^α → Tree` is equivariant for the endomorphisms of the free algebra
`Tree`. -/
theorem embed_natural (t : Free α) (k : α → Tree) (f : Nat → Tree) : embed t (fun a => (k a).bind f) = (embed t k).bind f := by
  induction t with
  | ret a => rfl
  | op c a t ih => exact congrArg (Tree.op c a) (funext ih)

/-- Relabel the leaves of a tree. -/
def ofTreeMap (d : Nat → α) : Tree → Free α
  | .ret n => .ret (d n)
  | .op c a k => .op c a fun r => ofTreeMap d (k r)

theorem embed_ofTreeMap (d : Nat → α) (k : α → Tree) (t : Tree) : embed (ofTreeMap d t) k = t.bind fun n => k (d n) := by
  induction t with
  | ret n => rfl
  | op c a t ih => exact congrArg (Tree.op c a) (funext ih)

end Free

namespace Prog

/-- **The image of the embedding, for a countable nonempty type of results.** `e` and `d` present `α` as a retract of `ℕ`; at `α = ℕ` take the identity. A program
is an embedded tree exactly if it commutes with substitution at the leaves. The tree is what the program gives at the continuation `ret`. -/
theorem mem_image_iff {α : Type} (e : α → Nat) (d : Nat → α) (hd : ∀ a, d (e a) = a) (p : Prog α) :
    (∃ t : Free α, t.embed = p) ↔ ∀ (k : α → Tree) (f : Nat → Tree), p (fun a => (k a).bind f) = (p k).bind f := by
  constructor
  · rintro ⟨t, rfl⟩
    exact t.embed_natural
  · intro h
    refine ⟨Free.ofTreeMap d (p fun a => .ret (e a)), funext fun k => ?_⟩
    rw [Free.embed_ofTreeMap, ← h]
    simp only [Tree.bind, hd]

/-- The image at numbers: `p` is in the image exactly if it is the embedding of its own tree. -/
theorem mem_image_nat (p : Prog Nat) : (∃ t : Free Nat, t.embed = p) ↔ (Free.ofTree p.tree).embed = p :=
  ⟨by rintro ⟨t, rfl⟩; rw [Free.tree_embed, Free.ofTree_toTree], fun h => ⟨_, h⟩⟩

/-- **A program outside the image**: it drops its continuation and ends with `n`. This is the control operator `abort`, an exit. -/
def abort {α : Type} (n : Nat) : Prog α := fun _ => .ret n

theorem abort_not_mem {α : Type} (n : Nat) (t : Free α) : t.embed ≠ abort n := by
  intro h
  have h1 := t.embed_natural (fun _ => .ret n) (fun _ => .ret (n + 1))
  rw [h] at h1
  simp [abort, Tree.bind] at h1

/-- **`Prog.tree` forgets this difference**: `abort n` and `pure n` have the same tree, and a program that goes on after them separates them. So the tree of
a program determines the program only on the image. -/
theorem abort_tree (n : Nat) : (abort n : Prog Nat).tree = (pure n : Prog Nat).tree ∧ (abort n : Prog Nat) ≠ pure n :=
  ⟨rfl, fun h => abort_not_mem n (.ret n) h.symm⟩

/-- A second kind of program outside the image: it inspects the tree of its continuation at `n`, and goes on with `n` if that is a result and with `n + 1` if
that is an operation. It does not drop its continuation, and is still not equivariant. -/
def peek (n : Nat) : Prog Nat := fun k =>
  match k n with
  | .ret _ => k n
  | .op _ _ _ => k (n + 1)

theorem peek_not_mem (n : Nat) (t : Free Nat) : t.embed ≠ peek n := by
  intro h
  have h1 := t.embed_natural .ret (fun m => .op m 0 .ret)
  rw [h] at h1
  simp [peek, Tree.bind] at h1

end Prog

end Hydropus.IO
