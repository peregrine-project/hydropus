import EraseProof.MachineEnv.SubstCv
import EraseProof.MachineEnv.LookEnv

/-!
# The checker that compares typed terms without computing their types

`SlowW.isDefEqCore` compares two applications argument by argument, and computes for each argument the type at which it is
compared (`inferTyped`, `ensureForall`, `checkTyped`). In a body that occurs many times, such as the one of `Nat.bitwise`, this
types the same subterms again at each level of the comparison, so the work grows with the square of the depth or worse.

The types are not needed: where both terms are typed, the inversion lemmas give the types of the parts as a proof, and a derivation
at one type gives one at each other type of the left side (`Defeq.retype`). `conv` therefore compares `e₁` and `e₂` from two
proofs `∃ t, E[Γ] ⊢ eᵢ : t`, by the rules of Lean's kernel:

1. syntactic equality, and unary literals by their numbers; different constructors of one type are rejected at once, and two
   functions, function types or sorts are decided by `congr`;
2. the same head: argument by argument (`congr`);
3. β, ζ and ι steps at the head, without unfolding a definition (`whnfC`);
4. proof irrelevance (`irrel`), once for a pair, when one side has no definition to unfold: here a type is computed;
5. for two closed terms of data, one unfolding and then the arguments (`nearC`), and if that does not decide, their values (`byValueC`);
   one definition unfolded (`deltaC?`), in the order of `blockHead?`: one at the head before one in the major premise of a recursor there, then the
   greater definitional height, and both sides at the same height;
6. where neither side has a definition to unfold, the remaining rules (`lastC`: K, η, structures, unit types).

A pair that failed after some work is recorded (`onceC`), and fails at once when it comes again: the same arguments are compared
before and after an unfolding, and without the record the work doubles at each level. A pair that was found equal is recorded with its proof (`knownC`).

`recC` is `SlowD.recD` with `conv` for `isDefEq`, `isDefEqTyped` and `checkTypeEq`. The functions return derivations, so there is
no soundness proof.

Counterpart: Lean's kernel, `type_checker::is_def_eq_core`, which does not type the arguments either.
-/

open Metalean Metalean.Checker.Slow

namespace EraseProof.ProgModel.SlowC

open EraseProof.ProgModel.SlowF (deqR? lsEq? seqM)
open EraseProof.ProgModel.SlowW
open EraseProof.ProgModel.SlowD (litEqH? litTyped? litLong litClashH)

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- β, ζ and ι steps at the head, without unfolding a definition; the Boolean says whether there was a step. The major premise
of a recursor that is stuck stays reduced. -/
def whnfC : Nat → {n : Nat} → (e₁ : Expr ζ ℓ n) → Bool × {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂}
  | 0, _, e => (false, ⟨e, .refl⟩)
  | k + 1, _, .app f a =>
    match whnfC k f with
    | (_, ⟨.lam _ b, h⟩) =>
      let ⟨e₂, h₂⟩ := (whnfC k (b.inst a)).2
      (true, ⟨e₂, (WHRedS.frame (.app a) h).trans ((Relation.ReflTransGen.single .beta).trans h₂)⟩)
    | (p, ⟨f₂, h⟩) => (p, ⟨.app f₂ a, WHRedS.frame (.app a) h⟩)
  | k + 1, _, .letE _ v b =>
    let ⟨e₂, h₂⟩ := (whnfC k (b.inst v)).2
    (true, ⟨e₂, (Relation.ReflTransGen.single .zeta).trans h₂⟩)
  | k + 1, _, .recr η s ls l ps ms mins is maj =>
    let (p, ⟨maj₂, h⟩) := whnfC k maj
    match iotaStep E η s ls l ps ms mins is maj₂ with
    | .ok ⟨e₂, hi⟩ =>
      let ⟨e₃, h₃⟩ := (whnfC k e₂).2
      (true, ⟨e₃, (WHRedS.frame (.recr η s ls l ps ms mins is) h).trans ((Relation.ReflTransGen.single hi).trans h₃)⟩)
    | .error _ => (p, ⟨.recr η s ls l ps ms mins is maj₂, WHRedS.frame (.recr η s ls l ps ms mins is) h⟩)
  | k + 1, _, .quotLift η l₁ l₂ α r β f c a =>
    let (p, ⟨a₂, h⟩) := whnfC k a
    match quotIotaStep E η l₁ l₂ α r β f c a₂ with
    | .ok ⟨e₂, hi⟩ =>
      let ⟨e₃, h₃⟩ := (whnfC k e₂).2
      (true, ⟨e₃, (WHRedS.frame (.quotLift η l₁ l₂ α r β f c) h).trans ((Relation.ReflTransGen.single hi).trans h₃)⟩)
    | .error _ => (p, ⟨.quotLift η l₁ l₂ α r β f c a₂, WHRedS.frame (.quotLift η l₁ l₂ α r β f c) h⟩)
  | k + 1, _, .quotInd η l α r β f a =>
    let (p, ⟨a₂, h⟩) := whnfC k a
    match quotIndIotaStep E η l α r β f a₂ with
    | .ok ⟨e₂, hi⟩ =>
      let ⟨e₃, h₃⟩ := (whnfC k e₂).2
      (true, ⟨e₃, (WHRedS.frame (.quotInd η l α r β f) h).trans ((Relation.ReflTransGen.single hi).trans h₃)⟩)
    | .error _ => (p, ⟨.quotInd η l α r β f a₂, WHRedS.frame (.quotInd η l α r β f) h⟩)
  | _ + 1, _, e => (false, ⟨e, .refl⟩)

/-- A function that gives a variable: the minor premise of a projection. -/
def isProj {n : Nat} : Expr ζ ℓ n → Bool
  | .lam _ b => isProj b
  | .var _ => true
  | _ => false

/-- A definition at the head, or at the head of the major premise of a recursor there: `blockHead?` finds one. -/
def isBlocked {n : Nat} : Expr ζ ℓ n → Bool
  | .app f _ => isBlocked f
  | .const (kind := .def) _ _ => true
  | .recr _ _ _ _ _ _ _ _ maj => isBlocked maj
  | .quotLift _ _ _ _ _ _ _ _ a => isBlocked a
  | .quotInd _ _ _ _ _ _ a => isBlocked a
  | _ => false

/-- What `blockHead?` adds for a definition that a `match` waits for: more than any `Look.rank` of `progTab`. -/
def waitRank : Nat := 2 ^ 33

/-- The rank `r` of a definition in the major premise of a `match`. The depth of the `match` does not count. -/
def waiting (r : Nat) : Nat := if r < waitRank then r + waitRank else r

/-- The place in the order of unfolding of the definition that blocks the head: at the head, or at the head of the major premise of a recursor there. The smaller number is
unfolded first: `0` for a function of `isProjFn` (`Prod.fst p` against the projection of `p`: nothing in `p` need be unfolded), else `Look.rank`. A definition that a `match`
waits for comes after one at the head: `Bool.and x y` against `match x with …` has to unfold `Bool.and` before `x`. Lean's kernel: a `match` that waits has no head to unfold in
`lazy_delta_reduction`. -/
def blockHead? [L : Look E] {n : Nat} : Expr ζ ℓ n → Option Nat
  | .app f _ => blockHead? f
  | .const (kind := .def) η _ => some (if L.proj η then 0 else L.rank η)
  | .recr (ι := ι) _ s _ _ _ _ mins _ maj =>
    (blockHead? maj).map fun r => if ι.nctors s == 1 && (List.ofFn (mins s)).all isProj then r else waiting r
  | .quotLift _ _ _ _ _ _ _ _ a => (blockHead? a).map waiting
  | .quotInd _ _ _ _ _ _ a => (blockHead? a).map waiting
  | _ => none

/-- One δ step at the definition of `blockHead?`. -/
def deltaC? [L : Look E] {n : Nat} : (e₁ : Expr ζ ℓ n) → Option {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂}
  | .app f a =>
    match deltaC? f with
    | some ⟨f₂, h⟩ => some ⟨.app f₂ a, WHRedS.frame (.app a) h⟩
    | none => none
  | .const (kind := .def) η ls =>
    let ⟨v, h⟩ := L.value η
    some ⟨v{ls}.wkClosed, h ▸ .single .delta⟩
  | .recr η s ls l ps ms mins is maj =>
    match deltaC? maj with
    | some ⟨maj₂, h⟩ => some ⟨.recr η s ls l ps ms mins is maj₂, WHRedS.frame (.recr η s ls l ps ms mins is) h⟩
    | none => none
  | .quotLift η l₁ l₂ α r β f c a =>
    match deltaC? a with
    | some ⟨a₂, h⟩ => some ⟨.quotLift η l₁ l₂ α r β f c a₂, WHRedS.frame (.quotLift η l₁ l₂ α r β f c) h⟩
    | none => none
  | .quotInd η l α r β f a =>
    match deltaC? a with
    | some ⟨a₂, h⟩ => some ⟨.quotInd η l α r β f a₂, WHRedS.frame (.quotInd η l α r β f) h⟩
    | none => none
  | _ => none

/-- The depth of the β, ζ and ι steps after one unfolding. -/
def stepDepth : Nat := 256

/-- The definition of `blockHead?` unfolded, with the β, ζ and ι steps after it. -/
def unfoldC {n : Nat} (e₁ : Expr ζ ℓ n) : {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳* e₂} :=
  match deltaC? (E := E) e₁ with
  | some ⟨e₂, h⟩ =>
    let ⟨e₃, h₃⟩ := (whnfC (E := E) stepDepth e₂).2
    ⟨e₃, h.trans h₃⟩
  | none => ⟨e₁, .refl⟩

/-- The terms have the same head, so that `congr` may compare them. -/
def sameTop {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | .app f _, .app g _ => sameTop f g
  | .var i, .var j => i.val == j.val
  | .sort _, .sort _ => true
  | .lam _ _, .lam _ _ => true
  | .forallE _ _, .forallE _ _ => true
  | .const η ls, .const η' ls' => headEqC η η' && decide (List.ofFn ls = List.ofFn ls')
  | .ind η _ _ _ _, .ind η' _ _ _ _ => headEqI η η'
  | .ctor η _ c _ _ _ _, .ctor η' _ c' _ _ _ _ => headEqI η η' && c.val == c'.val
  | .recr η _ _ _ _ _ _ _ _, .recr η' _ _ _ _ _ _ _ _ => headEqI η η'
  | .quot .., .quot .. => true
  | .quotMk .., .quotMk .. => true
  | .quotLift .., .quotLift .. => true
  | .quotInd .., .quotInd .. => true
  | _, _ => false

/-- Two functions, two function types or two sorts: `congr` decides, as in Lean's kernel. -/
def sameBinder {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | .lam .., .lam .. | .forallE .., .forallE .. | .sort _, .sort _ => true
  | _, _ => false

/-- A type is not a proof. -/
def isTypeFormer {n : Nat} : Expr ζ ℓ n → Bool
  | .sort _ | .forallE _ _ | .ind .. => true
  | _ => false

/-- A type, or a constructor of an inductive type that is not a proposition. -/
def noProof {n : Nat} : Expr ζ ℓ n → Bool
  | .ctor η _ _ ls _ _ _ => !decide ((E.get η).block.level{ls} = .zero)
  | e => isTypeFormer e

/-! ## The monad of a comparison

The state holds, besides the calls that are left, the pairs of terms whose comparison failed. A failure under a head that can be
unfolded comes back after each unfolding, and at each level of the arguments again, so without this the work doubles with
the depth. Lean's kernel keeps the same record (`m_failure`). A pair in it is only refused, so it needs no proof. -/

/-- The pairs that failed, newest first. -/
abbrev Fails (ζ : Sigs) (ℓ : Nat) : Type := List ((n : Nat) × Expr ζ ℓ n × Expr ζ ℓ n)

/-- Two terms that were found equal in a context, with the proof, and a number that is read off them. -/
structure Same (E : Env ζ) (ℓ : Nat) where
  key : Nat
  n : Nat
  Γ : Ctx ζ ℓ 0 n
  e₁ : Expr ζ ℓ n
  e₂ : Expr ζ ℓ n
  eq : Cv E Γ e₁ e₂

/-- The pairs that a comparison has decided: those that failed, and those that are equal (`knownC`), newest first. -/
structure Seen (E : Env ζ) (ℓ : Nat) where
  fails : Fails ζ ℓ := List.nil
  same : List (Same E ℓ) := List.nil

/-- The checker's monad with the pairs that are decided. -/
abbrev MC (E : Env ζ) (ℓ : Nat) := EStateM Metalean.Frontend.Failure (Nat × Seen E ℓ × Nat)

/-- The calls that a comparison may spend on values that are not found, all together (`capC`): the third part of the state. -/
def valueCap : Nat := 4096

/-- A call of the checker. -/
def liftC {α : Type} (x : M α) : MC E ℓ α := fun s =>
  match x s.1 with
  | .ok a n => .ok a (n, s.2)
  | .error e n => .error e (n, s.2)

def pureC {α : Type} (x : Except Metalean.Frontend.Failure α) : MC E ℓ α := liftC (liftE x)

/-- The result of a call, or `none` if it fails; its state is kept. -/
def attemptC {α : Type} (x : MC E ℓ α) : MC E ℓ (Option α) := fun s =>
  match x s with
  | .ok a s => .ok (some a) s
  | .error _ s => .ok none s

/-- A comparison by itself. Values that are not found get at most half of its calls: at the fuel of the proofs (`Statement.proofFuel`) a comparison has 3000 calls, fewer than
`valueCap`, and one term without a value left none for the rules that decide without values. -/
def runC {α : Type} (x : MC E ℓ α) : M α := fun s =>
  match x (s, {}, min valueCap (s / 2)) with
  | .ok a s => .ok a s.1
  | .error e s => .error e s.1

/-! ### The walks over a term

An unfolding substitutes an argument for each occurrence of a variable, so a term shares its parts, and as a tree it may be larger than in memory by
any factor: `2 ^ 32`, unfolded to a sum of sums, has as many leaves as its value. A walk over the term is no call of the checker (`tick`), so it has a
bound of its own, `walkMax` nodes. A walk that ends there gives no answer, and the comparison goes on by its rules. -/

/-- The nodes of a term that one walk visits. -/
def walkMax : Nat := 4096

/-- The two terms agree at the nodes that are visited, `k` levels deep: the budget that is left, or `none` if they differ or the budget is used up. The
test of `exprEqRB` with a bound; it proves nothing. -/
def walkEq : Nat → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Nat → Option Nat
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, 0 => none
  | k + 1, _, e₁, e₂, b + 1 =>
    let all {j j' n : Nat} (f : Fin j → Expr ζ ℓ n) (g : Fin j' → Expr ζ ℓ n) (b : Nat) : Option Nat :=
      if j == j' then ((List.ofFn f).zip (List.ofFn g)).foldlM (fun b p => walkEq k p.1 p.2 b) b else none
    match e₁, e₂ with
    | .var i, .var j => if i.val == j.val then some b else none
    | .sort _, .sort _ => some b
    | .const η _, .const η' _ => if headEqC η η' then some b else none
    | .app f a, .app g c => (walkEq k f g b).bind (walkEq k a c)
    | .lam t c, .lam t' c' | .forallE t c, .forallE t' c' => (walkEq k t t' b).bind (walkEq k c c')
    | .letE t v c, .letE t' v' c' => ((walkEq k t t' b).bind (walkEq k v v')).bind (walkEq k c c')
    | .ind η _ _ ps is, .ind η' _ _ ps' is' => if headEqI η η' then (all ps ps' b).bind (all is is') else none
    | .ctor η _ c _ ps fds recFds, .ctor η' _ c' _ ps' fds' recFds' =>
      if headEqI η η' && c.val == c'.val then ((all ps ps' b).bind (all fds fds')).bind (all recFds recFds') else none
    | .recr η _ _ _ ps ms mins is maj, .recr η' _ _ _ ps' ms' mins' is' maj' =>
      if headEqI η η' then
        ((((walkEq k maj maj' b).bind (all is is')).bind (all ps ps')).bind (all ms ms')).bind fun b =>
          ((List.ofFn fun t => List.ofFn (mins t)).flatten.zip (List.ofFn fun t => List.ofFn (mins' t)).flatten).foldlM
            (fun b p => walkEq k p.1 p.2 b) b
      else none
    | .quot _ _ α r, .quot _ _ α' r' => (walkEq k α α' b).bind (walkEq k r r')
    | .quotMk _ _ α r a, .quotMk _ _ α' r' a' => ((walkEq k α α' b).bind (walkEq k r r')).bind (walkEq k a a')
    | .quotLift _ _ _ α r β f h a, .quotLift _ _ _ α' r' β' f' h' a' =>
      (((((walkEq k α α' b).bind (walkEq k r r')).bind (walkEq k β β')).bind (walkEq k f f')).bind (walkEq k h h')).bind (walkEq k a a')
    | .quotInd _ _ α r β f a, .quotInd _ _ α' r' β' f' a' =>
      ((((walkEq k α α' b).bind (walkEq k r r')).bind (walkEq k β β')).bind (walkEq k f f')).bind (walkEq k a a')
    | _, _ => none

/-- The terms are the same, by a walk of at most `walkMax` nodes. -/
def sameC {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Bool := (walkEq 1000 e₁ e₂ walkMax).isSome && exprEqH 1000 e₁ e₂

/-- `deqR?` for terms of at most `walkMax` nodes. -/
def deqC? {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Except Metalean.Frontend.Failure (PLift (e₁ = e₂)) :=
  if (walkEq 1000 e₁ e₂ walkMax).isSome then deqH? e₁ e₂ else .error (.reject .notDefEq)

/-- The number of pairs that are kept, and the number of calls from which a failure is worth keeping. -/
def failMax : Nat := 64
def failWork : Nat := 4

/-- `x`, the comparison of `e₁` and `e₂`, unless it failed before. -/
def onceC {α : Type} {n : Nat} (e₁ e₂ : Expr ζ ℓ n) (x : MC E ℓ α) : MC E ℓ α := do
  let (w, fs, _) ← get
  if fs.fails.any fun ⟨m, a₁, a₂⟩ =>
      if h : m = n then sameC (h ▸ a₁) e₁ && sameC (h ▸ a₂) e₂ else false then
    throw (.reject .notDefEq)
  match ← attemptC x with
  | some a => pure a
  | none =>
    let (w', fs, q) ← get
    if w' + failWork ≤ w then set (w', { fs with fails := (⟨n, e₁, e₂⟩ :: fs.fails : Fails ζ ℓ).take failMax }, q)
    throw (.reject .notDefEq)

/-- The recursive call of `congr`. -/
abbrev ConvFn (E : Env ζ) (ℓ : Nat) : Type _ :=
  {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (E[Γ] ⊢ ok) → (e₁ e₂ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) → (∃ t, E[Γ] ⊢ e₂ : t) →
    MC E ℓ (PLift (Cv E Γ e₁ e₂))

/-- **Two typed terms with the same head, argument by argument**, without computing a type. -/
def congr (C : ConvFn E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e e₁ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → (∃ t, E[Γ] ⊢ e₁ : t) → MC E ℓ (PLift (Cv E Γ e e₁))
  | .var i, .var j => fun he _ => do
    let ⟨rfl⟩ ← guardProofOr (i = j) (.reject .notDefEq)
    pure ⟨he⟩
  | .sort l₁, .sort l₂ => fun he _ => do
    let ⟨hl⟩ ← guardProofOr (l₁ = l₂) (.reject .notDefEq)
    pure ⟨by subst hl; exact he⟩
  | .forallE t₂ t₂', .forallE t₃ t₃' => fun he he₁ => do
    have i₂ : E[Γ] ⊢ t₂ typ ∧ E[Γ.snoc t₂] ⊢ t₂' typ := have ⟨_, h⟩ := he; h.forallE_inv
    have i₃ : E[Γ] ⊢ t₃ typ ∧ E[Γ.snoc t₃] ⊢ t₃' typ := have ⟨_, h⟩ := he₁; h.forallE_inv
    let ⟨hd⟩ ← C hΓ t₂ t₃ (have ⟨_, h⟩ := i₂.1; ⟨_, h⟩) (have ⟨_, h⟩ := i₃.1; ⟨_, h⟩)
    have hdom : E[Γ] ⊢ t₂ ≡ t₃ typ := have ⟨_, h⟩ := i₂.1; .ofDefEq (hd.at hE hΓ h)
    let ⟨hc⟩ ← C (hΓ.snoc i₂.1) t₂' t₃' (have ⟨_, h⟩ := i₂.2; ⟨_, h⟩)
      (have ⟨_, h⟩ := i₃.2; ⟨_, Defeq.snocConvTy hdom.symm h⟩)
    pure ⟨by
      have ⟨_, h⟩ := i₂.2
      have ⟨_, hpi⟩ := (TypeEq.forallE_congr hdom (.ofDefEq (hc.at hE (hΓ.snoc i₂.1) h))).sort_uniq hE hΓ
      exact ⟨_, hpi⟩⟩
  | .lam t₂ b, .lam t₃ b₁ => fun he he₁ => do
    have ht₂ : E[Γ] ⊢ t₂ typ :=
      have ⟨_, he⟩ := he
      have ⟨_, _, _, hchain⟩ := Defeq.lam_inv he
      have ⟨_, hpi⟩ := hchain.right
      hpi.forallE_inv.1
    have ht₃ : E[Γ] ⊢ t₃ typ :=
      have ⟨_, he₁⟩ := he₁
      have ⟨_, _, _, hchain⟩ := Defeq.lam_inv he₁
      have ⟨_, hpi⟩ := hchain.right
      hpi.forallE_inv.1
    let ⟨hd⟩ ← C hΓ t₂ t₃ (have ⟨_, h⟩ := ht₂; ⟨_, h⟩) (have ⟨_, h⟩ := ht₃; ⟨_, h⟩)
    have hdom : E[Γ] ⊢ t₂ ≡ t₃ typ := have ⟨_, h⟩ := ht₂; .ofDefEq (hd.at hE hΓ h)
    let ⟨hb⟩ ← C (hΓ.snoc ht₂) b b₁
      (have ⟨_, he⟩ := he; have ⟨_, _, hb, _⟩ := Defeq.lam_inv he; ⟨_, hb⟩)
      (have ⟨_, he₁⟩ := he₁; have ⟨_, _, hb₁, _⟩ := Defeq.lam_inv he₁; ⟨_, Defeq.snocConvTy hdom.symm hb₁⟩)
    pure ⟨by
      have ⟨_, hdom_sort⟩ := hdom.sort_uniq hE hΓ
      have ⟨_, hbEq⟩ := hb
      have ⟨_, htb⟩ := hbEq.regular
      exact ⟨_, .lamDF hdom_sort htb (hdom_sort.snocConv htb) hbEq (hdom_sort.snocConv hbEq)⟩⟩
  | .const (kind := kind) (nlevels := nlevels) η ls, .const (kind := kind₁) (nlevels := nlevels₁) η₁ ls₁ => fun he _ => do
    let ⟨rfl⟩ ← guardProofOr (kind = kind₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (nlevels = nlevels₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    let ⟨hls⟩ ← pureC <| lsEq? ls ls₁
    pure ⟨by subst hls; exact he⟩
  | .ind η s ls ps is, .ind η₁ s₁ ls₁ ps₁ is₁ => fun he he₁ => do
    let ⟨rfl, rfl⟩ ← pureC (η.indDecEq? η₁)
    let ⟨rfl⟩ ← guardProofOr (s = s₁) (.reject .notDefEq)
    let ⟨hls⟩ ← pureC <| lsEq? ls ls₁
    have he₁' : ∃ t, E[Γ] ⊢ .ind η s ls ps₁ is₁ : t := by subst hls; exact he₁
    have hl := have ⟨_, h⟩ := he; Defeq.ind_typed hE h
    have hr := have ⟨_, h⟩ := he₁'; Defeq.ind_typed hE h
    let ⟨hps⟩ ← seqM fun p => C hΓ (ps p) (ps₁ p) ⟨_, hl.1 p⟩ ⟨_, hr.1 p⟩
    let ⟨his⟩ ← seqM fun i => C hΓ (is i) (is₁ i) ⟨_, hl.2 i⟩ ⟨_, hr.2 i⟩
    pure ⟨by
      subst hls
      exact ⟨_, .indDF (fun p => (hps p).at hE hΓ (hl.1 p)) (fun i => (his i).at hE hΓ (hl.2 i))⟩⟩
  | .ctor η s c ls ps fds recFds, .ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ recFds₁ => fun he he₁ => do
    let ⟨rfl, rfl⟩ ← pureC (η.indDecEq? η₁)
    let ⟨rfl⟩ ← guardProofOr (s = s₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (c = c₁) (.reject .notDefEq)
    let ⟨hls⟩ ← pureC <| lsEq? ls ls₁
    have he₁' : ∃ t, E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ : t := by subst hls; exact he₁
    have hl := have ⟨_, h⟩ := he; Defeq.ctor_typed hE h
    have hr := have ⟨_, h⟩ := he₁'; Defeq.ctor_typed hE h
    let ⟨hfds'⟩ ← seqM fun f => C hΓ (fds f) (fds₁ f) ⟨_, hl.2.1 f⟩ ⟨_, hr.2.1 f⟩
    let ⟨hrecFds'⟩ ← seqM fun f => C hΓ (recFds f) (recFds₁ f) ⟨_, hl.2.2 f⟩ ⟨_, hr.2.2 f⟩
    let ⟨hps'⟩ ← seqM fun p => C hΓ (ps p) (ps₁ p) ⟨_, hl.1 p⟩ ⟨_, hr.1 p⟩
    pure ⟨by
      subst hls
      have hi := (hE.entryWF η).block
      have hps := fun p => (hps' p).at hE hΓ (hl.1 p)
      have hfds := fun f => (hfds' f).at hE hΓ (hl.2.1 f)
      have hrecFds := fun f => (hrecFds' f).at hE hΓ (hl.2.2 f)
      exact ⟨_, .ctorDF hps hfds hrecFds
        (fun f => (hi.ctors s c).ordinaryFieldExpr_congr hi.params f hps (fun g _ => hfds g))
        (fun f => ((hi.ctors s c).recursiveFieldExpr_congr hi.params rfl f hps hfds).choose_spec)
        ((hE.entryWF η).ctorType s c hps hfds)⟩⟩
  | .recr η s ls l ps ms mins is maj, .recr η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁ => fun he he₁ => do
    let ⟨rfl, rfl⟩ ← pureC (η.indDecEq? η₁)
    let ⟨rfl⟩ ← guardProofOr (s = s₁) (.reject .notDefEq)
    let ⟨hl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
    let ⟨hls⟩ ← pureC <| lsEq? ls ls₁
    have he₁' : ∃ t, E[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ : t := by subst hl hls; exact he₁
    have il := have ⟨_, h⟩ := he; Defeq.recr_typed hE h
    have ir := have ⟨_, h⟩ := he₁'; Defeq.recr_typed hE h
    -- the major premise first: where it differs, the rest is not looked at
    let ⟨hmaj'⟩ ← C hΓ maj maj₁ ⟨_, il.2.2.2.2.2⟩ ⟨_, ir.2.2.2.2.2⟩
    let ⟨hmins'⟩ ← seqM fun t => seqM fun c =>
      C hΓ (mins t c) (mins₁ t c) ⟨_, il.2.2.2.1 t c⟩ ⟨_, ir.2.2.2.1 t c⟩
    let ⟨hps'⟩ ← seqM fun p => C hΓ (ps p) (ps₁ p) ⟨_, il.2.1 p⟩ ⟨_, ir.2.1 p⟩
    let ⟨hms'⟩ ← seqM fun t => C hΓ (ms t) (ms₁ t) ⟨_, il.2.2.1 t⟩ ⟨_, ir.2.2.1 t⟩
    let ⟨his'⟩ ← seqM fun i => C hΓ (is i) (is₁ i) ⟨_, il.2.2.2.2.1 i⟩ ⟨_, ir.2.2.2.2.1 i⟩
    pure ⟨by
      subst hl hls
      have hps := fun p => (hps' p).at hE hΓ (il.2.1 p)
      have hms := fun t => (hms' t).at hE hΓ (il.2.2.1 t)
      have hmins := fun t c => (hmins' t c).at hE hΓ (il.2.2.2.1 t c)
      have his := fun i => (his' i).at hE hΓ (il.2.2.2.2.1 i)
      have hmaj := hmaj'.at hE hΓ il.2.2.2.2.2
      exact ⟨_, .recrDF il.1 hps hms hmins his hmaj
        ((hE.entryWF η).block.motiveResult_congr hΓ hps hms his hmaj)⟩⟩
  | .quot η l α r, .quot η₁ l₁ α₁ r₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have il := have ⟨_, h⟩ := he; Defeq.quot_formation_inv h
    have ir := have ⟨_, h⟩ := he₁; Defeq.quot_formation_inv h
    let ⟨hα⟩ ← C hΓ α α₁ ⟨_, il.1⟩ ⟨_, ir.1⟩
    let ⟨hr⟩ ← C hΓ r r₁ ⟨_, il.2⟩ ⟨_, ir.2⟩
    pure ⟨⟨_, .quotDF (hα.at hE hΓ il.1) (hr.at hE hΓ il.2)⟩⟩
  | .quotMk η l α r a, .quotMk η₁ l₁ α₁ r₁ a₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have il := have ⟨_, h⟩ := he; Defeq.quotMk_typed h
    have ir := have ⟨_, h⟩ := he₁; Defeq.quotMk_typed h
    let ⟨ha⟩ ← C hΓ a a₁ ⟨_, il.2.2⟩ ⟨_, ir.2.2⟩
    let ⟨hα⟩ ← C hΓ α α₁ ⟨_, il.1⟩ ⟨_, ir.1⟩
    let ⟨hr⟩ ← C hΓ r r₁ ⟨_, il.2.1⟩ ⟨_, ir.2.1⟩
    pure ⟨⟨_, .quotMkDF (hα.at hE hΓ il.1) (hr.at hE hΓ il.2.1) (ha.at hE hΓ il.2.2)⟩⟩
  | .quotLift η l m α r β f p a, .quotLift η₁ l₁ m₁ α₁ r₁ β₁ f₁ p₁ a₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (m = m₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have il := have ⟨_, h⟩ := he; Defeq.quotLift_typed (EnvWF.eqBlock η hE) h
    have ir := have ⟨_, h⟩ := he₁; Defeq.quotLift_typed (EnvWF.eqBlock η hE) h
    let ⟨ha⟩ ← C hΓ a a₁ ⟨_, il.2.2.2.2.2⟩ ⟨_, ir.2.2.2.2.2⟩
    let ⟨hf⟩ ← C hΓ f f₁ ⟨_, il.2.2.2.1⟩ ⟨_, ir.2.2.2.1⟩
    let ⟨hα⟩ ← C hΓ α α₁ ⟨_, il.1⟩ ⟨_, ir.1⟩
    let ⟨hr⟩ ← C hΓ r r₁ ⟨_, il.2.1⟩ ⟨_, ir.2.1⟩
    let ⟨hβ⟩ ← C hΓ β β₁ ⟨_, il.2.2.1⟩ ⟨_, ir.2.2.1⟩
    let ⟨hp⟩ ← C hΓ p p₁ ⟨_, il.2.2.2.2.1⟩ ⟨_, ir.2.2.2.2.1⟩
    pure ⟨⟨_, .quotLiftDF (hα.at hE hΓ il.1) (hr.at hE hΓ il.2.1) (hβ.at hE hΓ il.2.2.1) (hf.at hE hΓ il.2.2.2.1)
      (hp.at hE hΓ il.2.2.2.2.1) (ha.at hE hΓ il.2.2.2.2.2)⟩⟩
  | .quotInd η l α r β f a, .quotInd η₁ l₁ α₁ r₁ β₁ f₁ a₁ => fun he he₁ => do
    let ⟨rfl⟩ ← guardProofOr (l = l₁) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (η = η₁) (.reject .notDefEq)
    have il := have ⟨_, h⟩ := he; Defeq.quotInd_typed h
    have ir := have ⟨_, h⟩ := he₁; Defeq.quotInd_typed h
    let ⟨ha⟩ ← C hΓ a a₁ ⟨_, il.2.2.2.2⟩ ⟨_, ir.2.2.2.2⟩
    let ⟨hα⟩ ← C hΓ α α₁ ⟨_, il.1⟩ ⟨_, ir.1⟩
    let ⟨hr⟩ ← C hΓ r r₁ ⟨_, il.2.1⟩ ⟨_, ir.2.1⟩
    let ⟨hβ⟩ ← C hΓ β β₁ ⟨_, il.2.2.1⟩ ⟨_, ir.2.2.1⟩
    let ⟨hf⟩ ← C hΓ f f₁ ⟨_, il.2.2.2.1⟩ ⟨_, ir.2.2.2.1⟩
    pure ⟨by
      have hα' := hα.at hE hΓ il.1
      have hr' := hr.at hE hΓ il.2.1
      have hβ' := hβ.at hE hΓ il.2.2.1
      have ha' := ha.at hE hΓ il.2.2.2.2
      exact ⟨_, .quotIndDF hα' hr' hβ' (hf.at hE hΓ il.2.2.2.1) ha'
        (.appDF (.quotDF hα'.left hr'.left) .sortDF hβ' ha' .sortDF)⟩⟩
  | .app f a, .app f₁ a₁ => fun he he₁ => do
    have if₁ : ∃ t, E[Γ] ⊢ f : t := have ⟨_, h⟩ := he; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩
    have if₂ : ∃ t, E[Γ] ⊢ f₁ : t := have ⟨_, h⟩ := he₁; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩
    -- the function part by its arguments only: a part `c a` of `c a b` is not unfolded by itself
    let ⟨hf⟩ ← congr C hE hΓ f f₁ if₁ if₂
    let ⟨ha⟩ ← C hΓ a a₁ (have ⟨_, h⟩ := he; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩)
      (have ⟨_, h⟩ := he₁; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩)
    pure ⟨by
      have ⟨_, h⟩ := he
      have ⟨_, _, hfn, harg, _⟩ := h.app_inv
      have ⟨_, hty⟩ := hfn.regular
      have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
      have haeq := ha.at hE hΓ harg
      exact ⟨_, .appDF ht ht' (hf.at hE hΓ hfn) haeq (ht'.inst_congr haeq)⟩⟩
  | _, _ => fun _ _ => throw (.reject .notDefEq)

/-! ## Values of closed data

An unfolding substitutes the arguments as they are, so `Nat.gcd 6 4` becomes a term with several copies of `6 % 4`, and each copy is computed
again, inside the next unfolding. `omega` leaves such computations in its proofs (`Nat.gcd` of the coefficients), and Lean's kernel does them in one
step with its built-in arithmetic. Here a general rule takes that place: before a definition is unfolded, each of its arguments that is a closed term
of a type of first-order data (an inductive type without parameters and indices that is no proposition, such as `Nat`, `Int` and `Bool`) is
brought to its constructors. If that fails, the argument stays as it is. -/

/-- The term is a unary numeral, or starts with `k` constructors of one: it is taken as a value, and not read to its end. (Reading `1000000` from an
unfolded definition takes a minute, for each layer renews its substitution.) -/
def isLit : Nat → {n : Nat} → Expr ζ ℓ n → Bool
  | 0, _, _ => true
  | k + 1, _, .ctor (ι := ι) _ s c _ _ _ recFds =>
    (ι.ctors s c).nfields == 0 && (if h : 0 < (ι.ctors s c).nrecFields then (ι.ctors s c).nrecFields == 1 && isLit k (recFds ⟨0, h⟩) else true)
  | _ + 1, _, _ => false

/-- The constructors of a numeral that are looked at. -/
def litLook : Nat := 1024

/-- A term that starts with `k` constructors with one recursive field. -/
def isLong : Nat → {n : Nat} → Expr ζ ℓ n → Bool
  | 0, _, _ => true
  | k + 1, _, .ctor (ι := ι) _ s c _ _ _ recFds => if h : 0 < (ι.ctors s c).nrecFields then isLong k (recFds ⟨0, h⟩) else false
  | _ + 1, _, _ => false

/-- No variable below `m` occurs, `k` levels deep: the budget that is left, or `none` if one occurs or the budget is used up. -/
def walkClosed (m : Nat) : Nat → {n : Nat} → Expr ζ ℓ n → Nat → Option Nat
  | 0, _, _, _ => none
  | _ + 1, _, _, 0 => none
  | k + 1, _, e, b + 1 =>
    let all {j n : Nat} (f : Fin j → Expr ζ ℓ n) (b : Nat) : Option Nat := (List.ofFn f).foldlM (fun b e => walkClosed m k e b) b
    match e with
    | .var i => if m ≤ i.val then some b else none
    | .sort _ | .const _ _ => some b
    | .app f a => (walkClosed m k f b).bind (walkClosed m k a)
    | .lam t c | .forallE t c => (walkClosed m k t b).bind (walkClosed m k c)
    | .letE t v c => ((walkClosed m k t b).bind (walkClosed m k v)).bind (walkClosed m k c)
    | .ind _ _ _ ps is => (all ps b).bind (all is)
    | .ctor η s c ls ps fds recFds =>
      if isLit litLook (.ctor η s c ls ps fds recFds) then some b else ((all ps b).bind (all fds)).bind (all recFds)
    | .recr _ _ _ _ ps ms mins is maj =>
      ((((all ps b).bind (all ms)).bind fun b => (List.ofFn fun t => List.ofFn (mins t)).flatten.foldlM (fun b e => walkClosed m k e b) b).bind
        (all is)).bind (walkClosed m k maj)
    | .quot .. | .quotMk .. | .quotLift .. | .quotInd .. => none

/-- No variable below `m` occurs: the term is closed, if it stands in a context of `m` variables. To the depth `k`, and within `walkMax` nodes. -/
def noVar (m k : Nat) {n : Nat} (e : Expr ζ ℓ n) : Bool := (walkClosed m k e walkMax).isSome

/-- No recursive field of the inductive type takes arguments. Otherwise, as in `inductive Tree | ret (n : Nat) | op (c a : Nat) (k : Nat → Tree)`, a value holds functions
whose bodies are not computed: each use of such a "value" computes them again, and the walk to see that it is closed goes through the program in them. -/
def firstOrder (ι : IndSig) (s : Fin ι.nsorts) : Bool := (List.ofFn fun c => (List.ofFn (ι.ctors s c).recursiveArity).all (· == 0)).all id

/-- A type of data: an inductive type that is no proposition, at any parameters and indices (`List (Nat × Var)`), or a definition that unfolds to one (`Var`,
`Poly`). An argument of another type is substituted as it is, and computed again in each copy: with inductive types without parameters only, the polynomials of
`simp +arith` and of `omega` were such arguments, and the work doubled at each function.

A type with a recursive field that is a function is none (`firstOrder`). With it, two trees of `Hydropus/IO/Tree.lean` were compared by their values, and the run of SHA-256 for
the empty message took 390 s instead of 18 s. -/
def isDataType [L : Look E] : Nat → {ℓ n : Nat} → Expr ζ ℓ n → Bool
  | 0, _, _, _ => false
  | _ + 1, _, _, .ind (ι := ι) η s ls _ _ => firstOrder ι s && !decide ((L.level η).1{ls} = .zero)
  | k + 1, _, _, e => match whnfC (E := E) 64 e with
    | (true, ⟨e₁, _⟩) => isDataType k e₁
    | (false, _) => match deltaC? (E := E) e with
      | some ⟨e₁, _⟩ => isDataType k e₁
      | none => false

/-- The definitions that are unfolded at the head of a type. -/
def typeDepth : Nat := 16

/-- What is left of a type, or of a motive, after `k` arguments. -/
def codom : Nat → {n : Nat} → Expr ζ ℓ n → Option ((m : Nat) × Expr ζ ℓ m)
  | 0, n, e => some ⟨n, e⟩
  | k + 1, _, .forallE _ b | k + 1, _, .lam _ b => codom k b
  | _ + 1, _, _ => none

/-- A term whose type can be read off its head, and is a type of first-order data: a constant with that result type, or with an argument as result type
(`HAdd.hAdd`), or with a motive as result type (a `match`), or a recursor. -/
def isData [L : Look E] {n : Nat} (e : Expr ζ ℓ n) : List (Expr ζ ℓ n) → Bool :=
  match e with
  | .app f a => fun as => isData f (a :: as)
  | .const η _ => fun as =>
    match codom as.length (L.type η).1 with
    | some ⟨_, t⟩ =>
      let rec read {ℓ' m : Nat} : Expr ζ ℓ' m → Nat → Bool
        | .app f _, j => read f (j + 1)
        | .var i, j => match as[i.val]? with
          | some a => match codom j a with
            | some ⟨_, t⟩ => isDataType (E := E) typeDepth t
            | none => false
          | none => false
        | _, _ => isDataType (E := E) typeDepth t
      read t 0
    | none => false
  | .recr (ι := ι) _ s _ _ _ ms _ _ _ => fun as =>
    match codom (ι.nindices s + 1 + as.length) (ms s) with
    | some ⟨_, t⟩ => isDataType (E := E) typeDepth t
    | none => false
  | _ => fun _ => false

/-- A step is possible at the head: β or ζ, or a projection of a constructor (what the compiled recursion gives as the result of a recursive call). -/
def redexTop {n : Nat} : Expr ζ ℓ n → Bool
  | .app (.lam ..) _ | .letE .. => true
  | .app f _ => redexTop f
  | .recr (ι := ι) _ s _ _ _ _ mins _ maj => (maj matches .ctor ..) && ι.nctors s == 1 && (List.ofFn (mins s)).all isProj
  | _ => false

/-- A structure of functions, such as an instance of a class: no first-order value. A `Decidable` value, or a structure with a datum among its fields, is one,
although a proof in it may be a function: without its value, `∀ x : Fin n, …` by `decide` was computed three times at each level. -/
def hasFun {n : Nat} : Expr ζ ℓ n → Bool
  | .ctor (ι := ι) _ s _ _ _ fds _ => ι.nctors s == 1 && ((List.ofFn fds).any fun | .lam .. => true | _ => false) &&
    !(List.ofFn fds).any fun | .ctor .. => true | _ => false
  | _ => false

/-- The results of the calls `f i`, in order. -/
def seqF {m : Type → Type} [Monad m] : {k : Nat} → {β : Fin k → Type} → ((i : Fin k) → m (β i)) → m ((i : Fin k) → β i)
  | 0, _, _ => pure fun i => i.elim0
  | _ + 1, _, f => do
    let a ← f 0
    let g ← seqF fun i => f i.succ
    pure (Fin.cases a g)

/-- `x`, the computation of a value, within what is left of `valueCap`. If it fails, its calls are taken from `valueCap`: a number such as `2 ^ 32` has no
value here, and stands in many arguments. -/
def capC {α : Type} (x : MC E ℓ α) : MC E ℓ α := fun s =>
  let N := min s.2.2 s.1
  match x (N, s.2) with
  | .ok a s' => .ok a (s.1 - (N - s'.1), s'.2)
  | .error e s' => .error e (s.1 - (N - s'.1), s'.2.1, s'.2.2 - (N - s'.1))

/-- The depth to which the constructors of an argument are searched for arguments that have values. -/
def valueDepth : Nat := 8

/-! ### Values are kept

Lean's kernel keeps the normal form of each term. The steps of `omega` take the gcd of the same coefficients many times (`tidyConstraint c xs`, then
`tidyCoeffs c xs`), and a recursive call that a compiled recursion passes on is evaluated where it is used. So an evaluation keeps the values of the closed
terms of data that it has found, each with its proof. -/

/-- A term, a number that is read off its top, and its value. -/
abbrev Cache (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Type := List (Nat × (e : Expr ζ ℓ n) × {v : Expr ζ ℓ n // Cv E Γ e v})

/-- The values that are kept. -/
def cacheMax : Nat := 256

/-- The monad of an evaluation in one context. -/
abbrev VC (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Type → Type := StateT (Cache E Γ) (MC E ℓ)

/-- The top of a term, as a number; `K` reads the parts below. The head of an application is read to its end: it is short, and most of the difference. -/
def keyTop (K : {n : Nat} → Expr ζ ℓ n → Nat) {n : Nat} (e : Expr ζ ℓ n) : Nat :=
  let mix (a b : Nat) : Nat := (a * 1000003 + b) % 4398046511093
  let all {j n : Nat} (f : Fin j → Expr ζ ℓ n) (a : Nat) : Nat := (List.ofFn f).foldl (fun a e => mix a (K e)) a
  match e with
  | .var i => mix 2 i.val
  | .const η _ => mix 3 (hidx η)
  | .app f a => mix (mix 5 (keyTop K f)) (K a)
  | .ctor η _ c _ _ fds recFds => all recFds (all fds (mix (mix 7 (hidx η)) c.val))
  | .recr η _ _ _ _ _ _ is maj => mix (all is (mix 11 (hidx η))) (K maj)
  | _ => 13

/-- A number of a term that is equal for equal terms, from its top `k` levels. By structural recursion, on `k` here and on the term in `keyTop`: Lean's kernel evaluates
the checker in the theorems of `Hydropus/IO/InstanceEnv.lean`, and at a recursion on the pair of both it is stuck. -/
def keyOf: Nat → {n : Nat} → Expr ζ ℓ n → Nat
  | 0, _, _ => 1
  | k + 1, _, e => keyTop (fun e => keyOf k e) e

/-- The levels that `keyOf` reads. -/
def keyDepth : Nat := 4

/-- The value of `e`: one that was kept, or the one that `x` finds, which is then kept. -/
def keepV {n : Nat} {Γ : Ctx ζ ℓ 0 n} (e : Expr ζ ℓ n) (x : VC E Γ {v : Expr ζ ℓ n // Cv E Γ e v}) : VC E Γ {v : Expr ζ ℓ n // Cv E Γ e v} := do
  let key := keyOf keyDepth e
  for ⟨key', e', v, c⟩ in ← get do
    if key' == key then
      if let .ok ⟨he⟩ := deqC? e' e then return ⟨v, he ▸ c⟩
  let r ← x
  modify fun s => (⟨key, e, r⟩ :: s : Cache E Γ).take cacheMax
  return r

/-- A call of the checker in an evaluation. -/
def tickV {n : Nat} {Γ : Ctx ζ ℓ 0 n} : VC E Γ Unit := fun s => do liftC tick; return ((), s)

/-- `attemptC`, `onceC` and `capC` in an evaluation. The values that a failed evaluation found are lost. -/
def tryV {α : Type} {n : Nat} {Γ : Ctx ζ ℓ 0 n} (e : Expr ζ ℓ n) (x : VC E Γ α) : VC E Γ (Option α) := fun s => do
  match ← attemptC (onceC e e (capC (x s))) with
  | some (a, s') => return (some a, s')
  | none => return (none, s)

/-- A term equal to a typed term. -/
abbrev ValFn (E : Env ζ) (ℓ : Nat) : Type _ :=
  {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (E[Γ] ⊢ ok) → (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → VC E Γ {e₁ : Expr ζ ℓ n // Cv E Γ e e₁}

/-- A test for compact numerals (`Fast.isNum`). -/
abbrev NumTest (ζ : Sigs) : Type := {ℓ n : Nat} → Expr ζ ℓ n → Bool

/-- A term of constructors and compact numerals only, to the depth `k`: it is its own value. Without the numerals each step of `omega` with a coefficient `2 ^ 64`
walked over its 400 nodes, evaluated and built it again, wherever it occurred. -/
def isVal (N : NumTest ζ) : Nat → {n : Nat} → Expr ζ ℓ n → Bool
  | 0, _, _ => false
  | k + 1, _, .ctor η s c ls ps fds recFds =>
    isLit litLook (.ctor η s c ls ps fds recFds) || ((List.ofFn fds).all (fun e => isVal N k e) && (List.ofFn recFds).all (fun e => isVal N k e))
  | _ + 1, _, e => N e

/-- An argument, with its parts that are closed data brought to their values by `V`. -/
def valueC [Look E] (N : NumTest ζ) (V : ValFn E ℓ) (hE : EnvWF E) : Nat → ValFn E ℓ
  | 0, _, _, _, e, h => pure ⟨e, h⟩
  -- not deeper than `k` constructors: a literal is not read to its end
  | k + 1, _, _, hΓ, .ctor η s c ls ps fds recFds, h => do
    if isVal N (k + 1) (.ctor η s c ls ps fds recFds) then return ⟨_, h⟩
    have hl := have ⟨_, h⟩ := h; Defeq.ctor_typed hE h
    let fds₁ ← seqF fun f => valueC N V hE k hΓ (fds f) ⟨_, hl.2.1 f⟩
    let recFds₁ ← seqF fun f => valueC N V hE k hΓ (recFds f) ⟨_, hl.2.2 f⟩
    return ⟨.ctor η s c ls ps (fun f => (fds₁ f).1) (fun f => (recFds₁ f).1), cv_ctor hE hΓ h (fun f => (fds₁ f).2) (fun f => (recFds₁ f).2)⟩
  | k + 1, n, _, hΓ, e, h => do
    if N e then return ⟨e, h⟩
    if redexTop e then
      let ⟨u, r⟩ := (whnfC (E := E) stepDepth e).2
      have c := cv_of_red hE hΓ h r
      let ⟨v, c₁⟩ ← valueC N V hE k hΓ u c.right
      return ⟨v, c.trans hE hΓ c₁⟩
    -- a compact numeral has 4 levels for each digit in base 16 (`Arith.litB`); the walk ends after `walkMax` nodes
    unless isData (E := E) e [] && noVar n walkMax e do return ⟨e, h⟩
    match ← tryV e (keepV e (V hΓ e h)) with
    -- a constant such as `hugeFuel` stays: two constants are compared at once, two long numerals are not
    | some r => return if isLong litLook r.1 || hasFun r.1 then ⟨e, h⟩ else r
    | none => return ⟨e, h⟩

/-- The head is a constant. -/
def constTop {n : Nat} : Expr ζ ℓ n → Bool
  | .app f _ => constTop f
  | .const .. => true
  | _ => false

/-- The arguments of the definition of `blockHead?`, brought to their values. -/
def argsC [Look E] (N : NumTest ζ) (V : ValFn E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → VC E Γ {e₁ : Expr ζ ℓ n // Cv E Γ e e₁}
  | .app f a, h => do
    let ⟨f₁, hf⟩ ← argsC N V hE hΓ f (have ⟨_, h⟩ := h; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
    have ha : ∃ t, E[Γ] ⊢ a : t := have ⟨_, h⟩ := h; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩
    if constTop f then
      let ⟨a₁, ha₁⟩ ← valueC N V hE valueDepth hΓ a ha
      return ⟨.app f₁ a₁, cv_app hE hΓ h hf ha₁⟩
    return ⟨.app f₁ a, cv_app hE hΓ h hf ha⟩
  | .recr η s ls l ps ms mins is maj, h => do
    let ⟨maj₁, hm⟩ ← argsC N V hE hΓ maj (have ⟨_, h⟩ := h; ⟨_, (Defeq.recr_typed hE h).2.2.2.2.2⟩)
    return ⟨.recr η s ls l ps ms mins is maj₁, cv_recr hE hΓ h hm⟩
  | e, h => pure ⟨e, h⟩

/-! ### Steps with values

`whnfC` substitutes the value of a `let` as it is, and each copy is computed again: `let g := gcd xs; if g = 0 then … else if g = 1 then …` (a step of
`omega`) takes the gcd five times. Lean's kernel shares the copies in memory, and keeps the normal form of each term. Here the value of a `let` is evaluated
before the step, if it is closed data. The arguments of a β step are not: those of a `match` or of a `Decidable` instance are often not used, and
`∀ x : Fin 8, …` by `decide` then took 20 times as long. -/

/-- A recursor at the head: the recursive call that an ι step passes to a minor premise. It may be unused, so it is not evaluated before. -/
def isRecTop {n : Nat} : Expr ζ ℓ n → Bool
  | .app f _ => isRecTop f
  | .recr η s ls l ps ms mins is maj => !redexTop (.recr η s ls l ps ms mins is maj)
  | _ => false

/-- The β, ζ and ι steps of `whnfC`, with the value of a `let` that is closed data evaluated by `V` before it is substituted. -/
def whnfV [Look E] (N : NumTest ζ) (V : ValFn E ℓ) (hE : EnvWF E) : Nat → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (E[Γ] ⊢ ok) → (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) →
    VC E Γ (Bool × {e₁ : Expr ζ ℓ n // Cv E Γ e e₁})
  | 0, _, _, _, e, h => pure (false, ⟨e, h⟩)
  | k + 1, _, _, hΓ, .app f a, h => do
    have ha : ∃ t, E[_] ⊢ a : t := have ⟨_, h⟩ := h; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩
    let (p, ⟨f₁, c⟩) ← whnfV N V hE k hΓ f (have ⟨_, h⟩ := h; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩)
    match f₁, c with
    | .lam t b, c =>
      have c₁ := cv_app hE hΓ h c ha
      have c₂ := c₁.trans hE hΓ (cv_of_red hE hΓ c₁.right (Relation.ReflTransGen.single .beta))
      let (_, ⟨u, c₃⟩) ← whnfV N V hE k hΓ (b.inst a) c₂.right
      return (true, ⟨u, c₂.trans hE hΓ c₃⟩)
    | f₁, c => return (p, ⟨.app f₁ a, cv_app hE hΓ h c ha⟩)
  | k + 1, _, _, hΓ, .letE t v b, h => do
    have hv : E[_] ⊢ v : t := have ⟨_, h⟩ := h; have ⟨_, _, hv, _, _⟩ := h.letE_inv; hv
    let ⟨v₁, cv⟩ ← if isRecTop v then pure ⟨v, ⟨_, hv⟩⟩ else valueC N V hE valueDepth hΓ v ⟨_, hv⟩
    have c₁ := (cv_of_red hE hΓ h (Relation.ReflTransGen.single .zeta)).trans hE hΓ
      (have ⟨_, h⟩ := h; have ⟨_, _, _, hb, _⟩ := h.letE_inv; ⟨_, cv_inst hE hΓ b cv hb⟩)
    let (_, ⟨u, c₂⟩) ← whnfV N V hE k hΓ (b.inst v₁) c₁.right
    return (true, ⟨u, c₁.trans hE hΓ c₂⟩)
  | k + 1, _, _, hΓ, .recr η s ls l ps ms mins is maj, h => do
    let (p, ⟨maj₁, hm⟩) ← whnfV N V hE k hΓ maj (have ⟨_, h⟩ := h; ⟨_, (Defeq.recr_typed hE h).2.2.2.2.2⟩)
    have c := cv_recr hE hΓ h hm
    match iotaStep E η s ls l ps ms mins is maj₁ with
    | .ok ⟨e₁, hi⟩ =>
      have c₁ := c.trans hE hΓ (cv_of_red hE hΓ c.right (Relation.ReflTransGen.single hi))
      let (_, ⟨u, c₂⟩) ← whnfV N V hE k hΓ e₁ c₁.right
      return (true, ⟨u, c₁.trans hE hΓ c₂⟩)
    | .error _ => return (p, ⟨_, c⟩)
  | k + 1, _, _, hΓ, e, h =>
    let (p, ⟨u, r⟩) := whnfC (E := E) (k + 1) e
    pure (p, ⟨u, cv_of_red hE hΓ h r⟩)

/-! ### Built-in functions

Lean's kernel computes `Nat.add`, `Nat.ble` and other functions on numerals in one step. Here the caller may give such steps, each with its proof
(`Fast`); `Arith.lean` has those for the operations on `Nat`. A function that has a step is not unfolded at values. -/

/-- A term equal to `e` in every context. -/
abbrev Eqv (E : Env ζ) {ℓ n : Nat} (e : Expr ζ ℓ n) : Type := {e₁ : Expr ζ ℓ n // ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → Cv E Γ e e₁}

/-- A type of `e` in every context. -/
abbrev Typ (E : Env ζ) {ℓ n : Nat} (e : Expr ζ ℓ n) : Type := {t : Expr ζ ℓ n // ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ e : t}

/-- **The steps of built-in functions.** The equalities are proved; that a value is canonical is used only to reject. -/
structure Fast (E : Env ζ) where
  /-- A built-in function stands at the head: the cheap test before the others. -/
  isOp : {ℓ n : Nat} → Expr ζ ℓ n → Bool
  /-- The canonical value of a closed term of built-in functions and values. -/
  value : {ℓ n : Nat} → (e : Expr ζ ℓ n) → Option (Eqv E e)
  /-- The value with a constructor at its head. -/
  head : {ℓ n : Nat} → (e : Expr ζ ℓ n) → Option (Eqv E e)
  /-- The value of a definition in another form, taken in place of the stored one: with compact numerals. -/
  delta : {ℓ n : Nat} → (e : Expr ζ ℓ n) → Option (Eqv E e)
  /-- The type of a constant in another form, taken in place of the stored one: with compact numerals. -/
  ctype : {ℓ n : Nat} → (e : Expr ζ ℓ n) → Option (Typ E e)
  /-- The term is a numeral as `value` gives it. This is used only to leave the term as it is. -/
  isNum : {ℓ n : Nat} → Expr ζ ℓ n → Bool
  /-- The table of the declarations. -/
  look : Look E := .plain

/-- No built-in function, with the table of `E`. -/
def Fast.none : Fast E := ⟨fun _ => false, fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, fun _ => false, .ofEnv E⟩

/-- The step of a built-in function at the position of `blockHead?`. -/
def fastC (A : Fast E) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → Option {e₁ : Expr ζ ℓ n // Cv E Γ e e₁}
  | .app f a, h =>
    match if A.isOp (.app f a) then A.head (.app f a) else none with
    | some ⟨e₁, c⟩ => some ⟨e₁, c hΓ⟩
    | none =>
      match fastC A hE hΓ f (have ⟨_, h⟩ := h; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩) with
      | some ⟨f₁, hf⟩ => some ⟨.app f₁ a, cv_app hE hΓ h hf (have ⟨_, h⟩ := h; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩)⟩
      | none => none
  | .recr η s ls l ps ms mins is maj, h =>
    match fastC A hE hΓ maj (have ⟨_, h⟩ := h; ⟨_, (Defeq.recr_typed hE h).2.2.2.2.2⟩) with
    | some ⟨maj₁, hm⟩ => some ⟨.recr η s ls l ps ms mins is maj₁, cv_recr hE hΓ h hm⟩
    | none => none
  | .const η ls, _ =>
    match A.delta (.const η ls) with
    | some ⟨e₁, c⟩ => some ⟨e₁, c hΓ⟩
    | none => none
  | _, _ => none

/-- `unfoldC` after `argsC`, or the step of a built-in function. -/
def unfoldV (A : Fast E) (V : ValFn E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) (h : ∃ t, E[Γ] ⊢ e : t) :
    VC E Γ {e₁ : Expr ζ ℓ n // Cv E Γ e e₁} := do
  let _ : Look E := A.look
  let ⟨e₁, c⟩ ← argsC A.isNum V hE hΓ e h
  if let some ⟨e₂, c₂⟩ := fastC A hE hΓ e₁ c.right then
    let (_, ⟨e₃, c₃⟩) ← whnfV A.isNum V hE stepDepth hΓ e₂ c₂.right
    return ⟨e₃, c.trans hE hΓ (c₂.trans hE hΓ c₃)⟩
  let some ⟨e₂, r⟩ := deltaC? (E := E) e₁ | return ⟨e₁, c⟩
  have c₂ := c.trans hE hΓ (cv_of_red hE hΓ c.right r)
  let (_, ⟨e₃, c₃⟩) ← whnfV A.isNum V hE stepDepth hΓ e₂ c₂.right
  return ⟨e₃, c₂.trans hE hΓ c₃⟩

/-- **The value of a term of a type of first-order data**: its constructors, by β, ζ, ι and δ steps, with the arguments of each definition
evaluated before it is unfolded. It fails where the head is stuck. -/
def evalC (A : Fast E) (hE : EnvWF E) : Nat → ValFn E ℓ
  | 0, _, _, _, _, _ => throw .internal
  -- a constructor: its fields
  | k + 1, _, _, hΓ, .ctor η s c ls ps fds recFds, h => do
    tickV
    if isVal A.isNum valueDepth (.ctor η s c ls ps fds recFds) then return ⟨_, h⟩
    have hl := have ⟨_, h⟩ := h; Defeq.ctor_typed hE h
    let fds₁ ← seqF fun f => let _ : Look E := A.look; valueC A.isNum (evalC A hE k) hE valueDepth hΓ (fds f) ⟨_, hl.2.1 f⟩
    let recFds₁ ← seqF fun f => evalC A hE k hΓ (recFds f) ⟨_, hl.2.2 f⟩
    return ⟨.ctor η s c ls ps (fun f => (fds₁ f).1) (fun f => (recFds₁ f).1), cv_ctor hE hΓ h (fun f => (fds₁ f).2) (fun f => (recFds₁ f).2)⟩
  | k + 1, _, _, hΓ, e, h => do
    tickV
    -- the value of built-in functions stays compact: its constructors are not written out
    if A.isNum e then return ⟨e, h⟩
    if A.isOp e then
      if let some ⟨v, c⟩ := A.value e then return ⟨v, c hΓ⟩
    let _ : Look E := A.look
    let (p, u) ← whnfV A.isNum (evalC A hE k) hE stepDepth hΓ e h
    let ⟨u, c⟩ ← if p then pure u
      else if isBlocked e then unfoldV A (evalC A hE k) hE hΓ e h
      else throw (.reject .notDefEq)
    let ⟨v, c₁⟩ ← evalC A hE k hΓ u c.right
    return ⟨v, c.trans hE hΓ c₁⟩

/-- **Decided by evaluation, as a theorem**: two typed terms to which the evaluator gives the same value are equal in Metalean. The runs may start from any kept values and
any state, and use any built-in functions. -/
theorem cv_of_values {A A' : Fast E} {hE : EnvWF E} {k k' n : Nat} {Γ : Ctx ζ ℓ 0 n} {hΓ : E[Γ] ⊢ ok} {e₁ e₂ : Expr ζ ℓ n}
    {h₁ : ∃ t, E[Γ] ⊢ e₁ : t} {h₂ : ∃ t, E[Γ] ⊢ e₂ : t} {c₁ c₂ : Cache E Γ} {s₁ s₂ : Nat × Seen E ℓ × Nat}
    {v₁ : {v // Cv E Γ e₁ v}} {v₂ : {v // Cv E Γ e₂ v}} {c₁' c₂' : Cache E Γ} {s₁' s₂' : Nat × Seen E ℓ × Nat}
    (_ : evalC A hE k hΓ e₁ h₁ c₁ s₁ = .ok (v₁, c₁') s₁') (_ : evalC A' hE k' hΓ e₂ h₂ c₂ s₂ = .ok (v₂, c₂') s₂')
    (hv : v₁.1 = v₂.1) : Cv E Γ e₁ e₂ :=
  v₁.2.trans hE hΓ (hv ▸ v₂.2.symm)

/-- The depth of `evalC`: the steps of one evaluation, and the constructors of its value. -/
def evalDepth : Nat := 1024

/-! ## A `match` on a structure

The recursor of a structure whose major premise is a definition: Lean's kernel brings the major premise to weak head normal form, and where that is
no constructor it takes η, `p` as the structure of its projections. Without η there, a comparison unfolds the major premise on both sides
(`Nat.Internal.Linear.Poly.cancel l r`, a recursion on the literal `1000000`), although the two sides are the same after η. A projection itself (a
recursor whose minor premise gives a field) stays as it is. -/

/-- The weak head normal form by β, ζ, ι and δ steps, with the arguments of each definition evaluated. -/
def headC (A : Fast E) (hE : EnvWF E) : Nat → ValFn E ℓ
  | 0, _, _, _, _, _ => throw .internal
  | k + 1, _, _, hΓ, e, h => do
    tickV
    let (p, ⟨u, r⟩) := whnfC (E := E) stepDepth e
    let ⟨u, c⟩ ← if p then pure ⟨u, cv_of_red hE hΓ h r⟩
      else if isBlocked e then unfoldV A (evalC A hE evalDepth) hE hΓ e h
      else return ⟨e, h⟩
    let ⟨v, c₁⟩ ← headC A hE k hΓ u c.right
    return ⟨v, c.trans hE hΓ c₁⟩

/-- What became of the `match` at the head of a term. -/
inductive Major (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) where
  /-- There is none, or the evaluation of its major premise did not end. -/
  | none
  /-- The major premise is stuck: no unfolding in it lets the `match` go on. -/
  | stuck
  /-- The term with a constructor as the major premise. -/
  | step (e₁ : Expr ζ ℓ n) (h : Cv E Γ e e₁)

/-- **The rule for the innermost recursor of a structure at the head whose major premise is a definition**: the major premise is brought to weak head normal form before any other
definition is unfolded. Where that is no constructor and η does not apply, the `match` is stuck and the term stays as it is, so that the other side may still unfold to the same
`match` on the same term. A projection waits with the head of its structure, as a definition does. Lean's kernel: `whnf_core`, which calls `whnf` for the major premise, except in
projections (`cheap_proj`). It does so for a type with several constructors too, and keeps the result in a cache. There is no such cache here: with that rule
`utf8DecodeList.eq_def` took 201 s, and without it, in the order of the heights, 6 s. -/
def structC (A : Fast E) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    (e : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e : t) → VC E Γ (Major E Γ e)
  | .app f a, h => do
    match ← structC A hE hΓ f (have ⟨_, h⟩ := h; have ⟨_, _, hf, _⟩ := h.app_inv; ⟨_, hf⟩) with
    | .step f₁ hf => return .step (.app f₁ a) (cv_app hE hΓ h hf (have ⟨_, h⟩ := h; have ⟨_, _, _, ha, _⟩ := h.app_inv; ⟨_, ha⟩))
    | .stuck => return .stuck
    | .none => return .none
  | .recr (ι := ι) η s ls l ps ms mins is maj, h => do
    have hmaj : E[Γ] ⊢ maj : .ind η s ls ps is := have ⟨_, h⟩ := h; (Defeq.recr_typed hE h).2.2.2.2.2
    let one := ι.nctors s == 1
    let proj := one && (List.ofFn (mins s)).all isProj
    let r ← structC A hE hΓ maj ⟨_, hmaj⟩
    if let .step maj₁ hm := r then return .step (.recr η s ls l ps ms mins is maj₁) (cv_recr hE hΓ h hm)
    let inner := r matches .stuck
    if proj then return if inner then .stuck else .none
    -- the cheap test first: `isBlocked` walks down the major premises, and this function stands at each of them. A recursor on a proof has the K rule
    unless one && !decide ((A.look.level η).1{ls} = .zero) && isBlocked maj do return .none
    unless inner do
      let some ⟨v, hv⟩ ← tryV maj (headC A hE evalDepth hΓ maj ⟨_, hmaj⟩) | return .none
      if v matches .ctor .. then return .step (.recr η s ls l ps ms mins is v) (cv_recr hE hΓ h hv)
    unless one do return .stuck
    match EraseProof.ProgModel.SlowF.etaStruct hE hΓ η s ls ps is maj hmaj with
    | .ok ⟨maj₁, hm⟩ => return .step (.recr η s ls l ps ms mins is maj₁) (cv_recr hE hΓ h ⟨_, hm⟩)
    | .error _ => return .stuck
  | _, _ => pure .none

/-- Proof irrelevance: the type of `e₁` is computed, and is a proposition. -/
def irrel (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e₁ e₂ : Expr ζ ℓ n)
    (h₁ : ∃ t, E[Γ] ⊢ e₁ : t) (h₂ : ∃ t, E[Γ] ⊢ e₂ : t) : M (PLift (Cv E Γ e₁ e₂)) := do
  if noProof (E := E) e₁ || noProof (E := E) e₂ then throw (.reject .notDefEq)
  let ⟨t, ht⟩ ← R.inferTyped hE hΓ e₁ h₁
  let ⟨l, hl⟩ ← R.sortOf hE hΓ t ht.regular
  let ⟨hz⟩ ← guardProofOr (l = .zero) (.reject .notDefEq)
  let ⟨ht₂⟩ ← R.checkTyped hE hΓ e₂ t h₂ ht.regular
  pure ⟨by subst hz; exact ⟨_, .proofIrrel hl ht ht₂⟩⟩

/-- A constant of the quotient at the head. -/
def isQuotTop {n : Nat} : Expr ζ ℓ n → Bool
  | .app f _ => isQuotTop f
  | .quot .. | .quotMk .. | .quotLift .. | .quotInd .. => true
  | _ => false

def isLam {n : Nat} : Expr ζ ℓ n → Bool
  | .lam .. => true
  | _ => false

def isCtor {n : Nat} : Expr ζ ℓ n → Bool
  | .ctor .. => true
  | _ => false

/-- A constructor of a type with other constructors: the rule for structures does not apply. -/
def noEtaCtor {n : Nat} : Expr ζ ℓ n → Bool
  | .ctor (ι := ι) _ s .. => ι.nctors s != 1
  | _ => false

/-- A projection, by a projection function or by the recursor. -/
def isProjection [L : Look E] {n : Nat} : Expr ζ ℓ n → Bool
  | .app f _ => isProjection f
  | .const (kind := .def) η _ => L.proj η
  | .recr (ι := ι) _ s _ _ _ _ mins _ _ => ι.nctors s == 1 && (List.ofFn (mins s)).all isProj
  | _ => false

/-- A structure whose fields are projections, as the η-expansion of a term is. -/
def isExpanded [Look E] {n : Nat} : Expr ζ ℓ n → Bool
  | .ctor (ι := ι) _ s c _ _ fds _ =>
    ι.nctors s == 1 && (ι.ctors s c).nfields != 0 && (ι.ctors s c).nrecFields == 0 && (List.ofFn fds).all (isProjection (E := E))
  | _ => false

/-- η, the rule for structures and the one for unit types, at the computed type, for two terms in weak head normal form. -/
def etaC (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e₁ e₂ : Expr ζ ℓ n)
    (h₁ : ∃ t, E[Γ] ⊢ e₁ : t) (h₂ : ∃ t, E[Γ] ⊢ e₂ : t) : M (PLift (Cv E Γ e₁ e₂)) := do
  if isTypeFormer e₁ || isTypeFormer e₂ || noEtaCtor e₁ || noEtaCtor e₂ then throw (.reject .notDefEq)
  let ⟨t, ht⟩ ← R.inferTyped hE hΓ e₁ h₁
  let ⟨ht₂⟩ ← R.checkTyped hE hΓ e₂ t h₂ ht.regular
  let ⟨h⟩ : PLift (E[Γ] ⊢ e₁ ≡ e₂ : t) ←
    if isLam e₁ then R.isDefEqEta hE hΓ t e₂ ht₂ e₁ ht
    else if isLam e₂ then do let ⟨h⟩ ← R.isDefEqEta hE hΓ t e₁ ht e₂ ht₂; pure ⟨h.symm⟩
    else if isCtor e₁ then R.isDefEqStruct hE hΓ t e₂ ht₂ e₁ ht
    else if isCtor e₂ then do let ⟨h⟩ ← R.isDefEqStruct hE hΓ t e₁ ht e₂ ht₂; pure ⟨h.symm⟩
    else if isQuotTop e₁ then R.isDefEqCore hE hΓ t e₁ e₂ ht ht₂
    else R.isDefEqUnitLike hE hΓ t e₁ e₂ ht ht₂
  return ⟨⟨_, h⟩⟩

/-- A term and what weak head steps make of it have the same head and the same major premises below it, as far as their heads go. The steps change
nothing else, so the term is as it was, but for a K step whose result has the shape of the term. The other parts are not walked: they are as large as
a tree as the unfoldings make them. -/
def sameSpine : Nat → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | 0, _, _, _ => false
  | k + 1, _, e₁, e₂ =>
    match e₁, e₂ with
    | .app f _, .app g _ => sameSpine k f g
    | .recr η _ _ _ _ _ _ _ maj, .recr η' _ _ _ _ _ _ _ maj' => headEqI η η' && sameSpine k maj maj'
    | .quotLift _ _ _ _ _ _ _ _ a, .quotLift _ _ _ _ _ _ _ _ a' => sameSpine k a a'
    | .quotInd _ _ _ _ _ _ a, .quotInd _ _ _ _ _ _ a' => sameSpine k a a'
    | .lam .., .lam .. | .forallE .., .forallE .. | .sort _, .sort _ | .ind .., .ind .. | .quot .., .quot .. | .quotMk .., .quotMk .. => true
    | e₁, e₂ => sameTop e₁ e₂

/-- What is known of a pair from the comparison before: proof irrelevance was not tried yet, and a side is a `match` whose major premise is stuck. -/
structure Known where
  first : Bool := true
  stuck₁ : Bool := false
  stuck₂ : Bool := false

/-- The remaining rules, where neither side has a definition to unfold and `congr` failed: `SlowW.whnf` (K, structures in the
major premise), and `etaC` if it changes nothing. The arguments are not compared again, as `SlowW.isDefEq` would do: that
doubles the work of a failure at each level. A `match` that is stuck is its own normal form: `SlowW.whnf` would unfold its major premise again. -/
def lastC (C : ConvFn E ℓ) (R : RecS E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (K : Known) (e₁ e₂ : Expr ζ ℓ n)
    (h₁ : ∃ t, E[Γ] ⊢ e₁ : t) (h₂ : ∃ t, E[Γ] ⊢ e₂ : t) : MC E ℓ (PLift (Cv E Γ e₁ e₂)) := do
  if isTypeFormer e₁ && isTypeFormer e₂ then throw (.reject .notDefEq)
  let norm (stuck : Bool) (e : Expr ζ ℓ n) (h : ∃ t, E[Γ] ⊢ e : t) : MC E ℓ {u : Expr ζ ℓ n // Cv E Γ e u} := do
    if stuck then return ⟨e, h⟩
    let ⟨u, s⟩ ← liftC (R.whnf hE hΓ e h)
    return ⟨u, have ⟨_, h⟩ := h; ⟨_, s h⟩⟩
  let ⟨u₁, c₁⟩ ← norm K.stuck₁ e₁ h₁
  let ⟨u₂, c₂⟩ ← norm K.stuck₂ e₂ h₂
  if sameSpine 1000 e₁ u₁ && sameSpine 1000 e₂ u₂ then return ← liftC (etaC R hE hΓ e₁ e₂ h₁ h₂)
  let ⟨h⟩ ← C hΓ u₁ u₂ c₁.right c₂.right
  return ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩

/-- Two different constructors of an inductive type that is not a proposition: never equal, so the other rules are not tried. -/
def distinctCtors [L : Look E] {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | .ctor η _ c ls _ _ _, .ctor η' _ c' _ _ _ _ =>
    c.val != c'.val && headEqI η η' && !decide ((L.level η).1{ls} = .zero)
  | _, _ => false

/-- A closed term of data: a constructor of a first-order type that is no proposition, or a term whose type is read off its head. -/
def isClosedData [L : Look E] {n : Nat} (e : Expr ζ ℓ n) : Bool :=
  (match e with
    | .ctor (ι := ι) η s _ ls _ _ _ => firstOrder ι s && !decide ((L.level η).1{ls} = .zero)
    | e => isData (E := E) e .nil) && noVar n walkMax e

/-- **Decided by evaluation**: two closed terms of data with the same value are equal, whatever their types and definitions are (`true` against
`isValid_k c` in a proof by `simp +arith`, the steps of `omega`, `decide p`). Two values with different constructors are not equal. `none`: no answer.
A numeral has two forms, constructors as in the term, or compact as a built-in function gives it. So two values that are not the same term are compared by `C`, part by part;
without this the comparison unfolded both sides, and computed all again. -/
def byValueC [Look E] (C : ConvFn E ℓ) (V : ValFn E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e₁ e₂ : Expr ζ ℓ n)
    (h₁ : ∃ t, E[Γ] ⊢ e₁ : t) (h₂ : ∃ t, E[Γ] ⊢ e₂ : t) : VC E Γ (Option (PLift (Cv E Γ e₁ e₂))) := do
  unless isClosedData (E := E) e₁ && isClosedData (E := E) e₂ do return none
  let some ⟨v₁, c₁⟩ ← tryV e₁ (keepV e₁ (V hΓ e₁ h₁)) | return none
  let some ⟨v₂, c₂⟩ ← tryV e₂ (keepV e₂ (V hΓ e₂ h₂)) | return none
  if let .ok ⟨hv⟩ := deqC? v₁ v₂ then return some ⟨c₁.trans hE hΓ (hv ▸ c₂.symm)⟩
  if let some ⟨hv⟩ := litEqH? v₁ v₂ then return some ⟨c₁.trans hE hΓ (hv ▸ c₂.symm)⟩
  if distinctCtors (E := E) v₁ v₂ then throw (.reject .notDefEq)
  if isCtor v₁ && isCtor v₂ then
    if let some ⟨h⟩ ← attemptC (C hΓ v₁ v₂ c₁.right c₂.right) then return some ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩
  return none

/-! ### Equal pairs are kept

The same arguments are compared before and after an unfolding, and in each copy of an argument that a function body has: the check of a program with strings compared about
150 pairs 5000 times. Lean's kernel joins equal terms in classes (`m_eqv_manager`). Here a pair is kept with its context and its proof, so a hit needs no other justification. -/

/-- The two contexts are the same. -/
def deqCtx? : {n : Nat} → (Γ Γ' : Ctx ζ ℓ 0 n) → Option (PLift (Γ = Γ'))
  | _, .nil, .nil => some ⟨rfl⟩
  | _, .snoc Γ t, .snoc Γ' t' =>
    match deqC? t t' with
    | .ok ⟨h⟩ => match deqCtx? Γ Γ' with
      | some ⟨h'⟩ => some ⟨h ▸ h' ▸ rfl⟩
      | none => none
    | .error _ => none

/-- A pair that is kept, for the pair `e₁`, `e₂`. -/
def sameAt {n : Nat} {Γ Γ' : Ctx ζ ℓ 0 n} {a₁ a₂ : Expr ζ ℓ n} (c : Cv E Γ' a₁ a₂) (e₁ e₂ : Expr ζ ℓ n) : Option (PLift (Cv E Γ e₁ e₂)) :=
  match deqC? a₁ e₁ with
  | .ok ⟨h₁⟩ => match deqC? a₂ e₂ with
    | .ok ⟨h₂⟩ => match deqCtx? Γ' Γ with
      | some ⟨h⟩ => some ⟨h ▸ h₁ ▸ h₂ ▸ c⟩
      | none => none
    | .error _ => none
  | .error _ => none

/-- The proof for the pair `e₁`, `e₂` with the number `key`, if it is kept. -/
def findSame (key : Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (e₁ e₂ : Expr ζ ℓ n) : List (Same E ℓ) → Option (PLift (Cv E Γ e₁ e₂))
  | .nil => none
  | .cons ⟨key', m, _, _, _, c⟩ l =>
    if key' == key then
      if h : m = n then
        match (by subst h; exact sameAt c e₁ e₂ : Option (PLift (Cv E Γ e₁ e₂))) with
        | some r => some r
        | none => findSame key e₁ e₂ l
      else findSame key e₁ e₂ l
    else findSame key e₁ e₂ l

/-- The number of equal pairs that are kept. -/
def sameMax : Nat := 256

/-- The number of a pair. -/
def pairKey {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Nat := keyOf keyDepth e₁ * 1000003 + keyOf keyDepth e₂

/-- `x`, the comparison of `e₁` and `e₂`, unless they were found equal before. As a failure, a pair is worth keeping from `failWork` calls on. -/
def knownC {n : Nat} {Γ : Ctx ζ ℓ 0 n} (e₁ e₂ : Expr ζ ℓ n) (x : MC E ℓ (PLift (Cv E Γ e₁ e₂))) : MC E ℓ (PLift (Cv E Γ e₁ e₂)) := do
  let (w, s, _) ← get
  if !s.same.isEmpty then
    if let some h := findSame (pairKey e₁ e₂) e₁ e₂ s.same then return h
  let ⟨h⟩ ← x
  let (w', s, q) ← get
  if w' + failWork ≤ w then set (w', { s with same := (⟨pairKey e₁ e₂, n, Γ, e₁, e₂, h⟩ :: s.same : List (Same E ℓ)).take sameMax }, q)
  return ⟨h⟩

/-- `x` with at most `N` calls. The pairs that failed in it are not kept: they may have failed for want of calls. Those that are equal are. -/
def atMostC {α : Type} (N : Nat) (x : MC E ℓ α) : MC E ℓ α := fun s =>
  let m := min N s.1
  match x (m, s.2) with
  | .ok a s' => .ok a (s.1 - (m - s'.1), { s'.2.1 with fails := s.2.1.fails }, s'.2.2)
  | .error e s' => .error e (s.1 - (m - s'.1), { s'.2.1 with fails := s.2.1.fails }, s'.2.2)

/-- The calls of `nearC`. -/
def nearCap : Nat := 256

/-- `unfoldC`, with the value of a definition in the form of `A.delta` where it has one. A unary numeral in the stored value costs a walk of its length at each comparison. -/
def unfoldD (A : Fast E) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) (h : ∃ t, E[Γ] ⊢ e : t) : {e₁ : Expr ζ ℓ n // Cv E Γ e e₁} :=
  let _ : Look E := A.look
  match fastC { A with isOp := fun _ => false } hE hΓ e h with
  | some ⟨e₂, c⟩ =>
    let ⟨e₃, r⟩ := (whnfC (E := E) stepDepth e₂).2
    ⟨e₃, c.trans hE hΓ (cv_of_red hE hΓ c.right r)⟩
  | none =>
    let ⟨e₂, r⟩ := unfoldC (E := E) e
    ⟨e₂, cv_of_red hE hΓ h r⟩

/-- **One unfolding before any evaluation**: `left` and `right` say which side is unfolded, without values. Where the heads are then the same, the arguments are
compared. `none`: no answer. A definition against its value (`main` against `f 1000`) is decided here; `byValueC` would run the program to compare the two, and may not
end. The equations between a program and its copy with replaced functions (`Middle/Inline/Hyd/Repl.lean`) have this form. -/
def nearC (A : Fast E) (C : ConvFn E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (left right : Bool) (e₁ e₂ : Expr ζ ℓ n)
    (h₁ : ∃ t, E[Γ] ⊢ e₁ : t) (h₂ : ∃ t, E[Γ] ⊢ e₂ : t) : MC E ℓ (Option (PLift (Cv E Γ e₁ e₂))) := do
  let ⟨u₁, c₁⟩ : {u // Cv E Γ e₁ u} := if left then unfoldD A hE hΓ e₁ h₁ else ⟨e₁, h₁⟩
  let ⟨u₂, c₂⟩ : {u // Cv E Γ e₂ u} := if right then unfoldD A hE hΓ e₂ h₂ else ⟨e₂, h₂⟩
  unless sameTop u₁ u₂ do return none
  match ← attemptC (atMostC nearCap (congr C hE hΓ u₁ u₂ c₁.right c₂.right)) with
  | some ⟨h⟩ => return some ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩
  | none => return none

/-- **The comparison of two typed terms.** -/
def conv (A : Fast E) (R : RecS E ℓ) (hE : EnvWF E) : Nat → Known → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (E[Γ] ⊢ ok) →
    (e₁ e₂ : Expr ζ ℓ n) → (∃ t, E[Γ] ⊢ e₁ : t) → (∃ t, E[Γ] ⊢ e₂ : t) → MC E ℓ (PLift (Cv E Γ e₁ e₂))
  | 0, _, _, _, _, _, _, _, _ => throw .internal
  | k + 1, K, _, _, hΓ, e₁, e₂, h₁, h₂ => do
    let _ : Look E := A.look
    liftC tick
    if let .ok ⟨heq⟩ := deqC? e₁ e₂ then return ⟨heq ▸ h₁⟩
    if let some ⟨heq⟩ := litEqH? e₁ e₂ then return ⟨heq ▸ h₁⟩
    if litClashH e₁ e₂ then throw (.reject .notDefEq)
    if distinctCtors (E := E) e₁ e₂ then throw (.reject .notDefEq)
    -- two values of built-in functions: canonical, so they are equal or the terms are not
    if A.isOp e₁ || A.isOp e₂ then
      if let some ⟨v₁, c₁⟩ := A.value e₁ then
        if let some ⟨v₂, c₂⟩ := A.value e₂ then
          let ⟨hv⟩ ← pureC (deqC? v₁ v₂)
          return ⟨(c₁ hΓ).trans hE hΓ (hv ▸ (c₂ hΓ).symm)⟩
    if sameBinder e₁ e₂ then return ← congr (conv A R hE k {}) hE hΓ e₁ e₂ h₁ h₂
    knownC e₁ e₂ <| onceC e₁ e₂ do
    if sameTop e₁ e₂ then
      if let some h ← attemptC (congr (conv A R hE k {}) hE hΓ e₁ e₂ h₁ h₂) then return h
    let (p₁, ⟨u₁, r₁⟩) := whnfC (E := E) stepDepth e₁
    let (p₂, ⟨u₂, r₂⟩) := whnfC (E := E) stepDepth e₂
    if p₁ || p₂ then
      have c₁ := cv_of_red hE hΓ h₁ r₁
      have c₂ := cv_of_red hE hΓ h₂ r₂
      let ⟨h⟩ ← conv A R hE k { K with stuck₁ := K.stuck₁ && !p₁, stuck₂ := K.stuck₂ && !p₂ } hΓ u₁ u₂ c₁.right c₂.right
      return ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩
    let i := if K.stuck₁ then none else blockHead? (E := E) e₁
    let j := if K.stuck₂ then none else blockHead? (E := E) e₂
    if i.isSome || j.isSome then
      if isClosedData (E := E) e₁ && isClosedData (E := E) e₂ then
        if let some h ← nearC A (conv A R hE k {}) hE hΓ (i.any fun a => j.all (a ≤ ·)) (j.any fun b => i.all (b ≤ ·)) e₁ e₂ h₁ h₂ then return h
      if let some h ← (byValueC (conv A R hE k {}) (evalC A hE evalDepth) hE hΓ e₁ e₂ h₁ h₂).run' .nil then return h
    -- not where both sides can be unfolded: a proof whose head is a definition is rare, and computing the type is dear
    let now := K.first && (i.isNone || j.isNone)
    let first := K.first && !now
    if now then
      if let some h ← attemptC (liftC (irrel R hE hΓ e₁ e₂ h₁ h₂)) then return h
      -- `p` against `(p.1, p.2)`, before `p` is unfolded
      if isExpanded (E := E) e₁ || isExpanded (E := E) e₂ then
        if let some h ← attemptC (liftC (etaC R hE hΓ e₁ e₂ h₁ h₂)) then return h
    if i.isNone && j.isNone then return ← lastC (conv A R hE k {}) R hE hΓ K e₁ e₂ h₁ h₂
    -- a `match` that waits for its major premise
    let s₁ ← if i.isNone then pure .none else (structC A hE hΓ e₁ h₁).run' .nil
    let s₂ ← if j.isNone then pure .none else (structC A hE hΓ e₂ h₂).run' .nil
    let k₁ := K.stuck₁ || s₁ matches .stuck
    let k₂ := K.stuck₂ || s₂ matches .stuck
    if s₁ matches .step .. || s₂ matches .step .. then
      let ⟨u₁, c₁⟩ : {u // Cv E _ e₁ u} := match s₁ with | .step u c => ⟨u, c⟩ | _ => ⟨e₁, h₁⟩
      let ⟨u₂, c₂⟩ : {u // Cv E _ e₂ u} := match s₂ with | .step u c => ⟨u, c⟩ | _ => ⟨e₂, h₂⟩
      let ⟨h⟩ ← conv A R hE k ⟨first, k₁, k₂⟩ hΓ u₁ u₂ c₁.right c₂.right
      return ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩
    let i := if k₁ then none else i
    let j := if k₂ then none else j
    if i.isNone && j.isNone then
      if first then
        if let some h ← attemptC (liftC (irrel R hE hΓ e₁ e₂ h₁ h₂)) then return h
      return ← lastC (conv A R hE k {}) R hE hΓ ⟨false, k₁, k₂⟩ e₁ e₂ h₁ h₂
    -- the side that is unfolded: the smaller number of `blockHead?`, or both at the same number
    let ⟨u₁, c₁⟩ ← if i.any fun a => j.all (a ≤ ·) then (unfoldV A (evalC A hE evalDepth) hE hΓ e₁ h₁).run' .nil else pure ⟨e₁, h₁⟩
    let ⟨u₂, c₂⟩ ← if j.any fun b => i.all (b ≤ ·) then (unfoldV A (evalC A hE evalDepth) hE hΓ e₂ h₂).run' .nil else pure ⟨e₂, h₂⟩
    let ⟨h⟩ ← conv A R hE k ⟨first, k₁, k₂⟩ hΓ u₁ u₂ c₁.right c₂.right
    return ⟨c₁.trans hE hΓ (h.trans hE hΓ c₂.symm)⟩

/-- The depth of `conv`: nested arguments and unfolding steps. -/
def convDepth : Nat := 1024

/-! ## Types that are read, and the budget of a comparison

A proof of the library is large, and its comparisons are easy: in `Lean.Omega.Constraint.combine_sat`, 221000 calls type 51000 subterms, and most of
the others bring to weak head normal form a type that has it. Two rules, for all terms:

* a term whose head is no redex is its own normal form (`isHeadNormal`), and a function type or a sort that is there is read, not computed;
* the typing of a term (`infer`, `checkIsType`, `checkAgainst`) calls itself on subterms (for a `let`, on the body with the value), so its own calls
  are as many as the term has parts. Each part, each comparison and each normal form has the budget `W` for itself (`ownBudget`), so the size of
  a proof does not use up the work that one comparison may need. The functions that a comparison calls do not type a term from the start
  (`inferTyped` in place of `infer`), so no budget is given out within a comparison: a comparison ends after `W` calls, as before. -/

/-- A term that no rule of `SlowW.whnf` changes. -/
def isHeadNormal {n : Nat} : Expr ζ ℓ n → Bool
  | .var _ | .sort _ | .forallE .. | .lam .. | .ind .. | .ctor .. | .quot .. | .quotMk .. => true
  | _ => false

/-- `x` with the budget `W`; the budget of the caller is as before. -/
def ownBudget {α : Type} (W : Nat) (x : M α) : M α := fun s =>
  match x W with
  | .ok a _ => .ok a s
  | .error e _ => .error e s

/-- The record for the typing of a term: each part, each comparison and each normal form of a type has the budget `W`. -/
def perCall (W : Nat) (R : RecS E ℓ) : RecS E ℓ :=
  { R with
    infer := fun hE {_n _Γ} hΓ e => ownBudget W (R.infer hE hΓ e)
    checkIsType := fun hE {_n _Γ} hΓ t => ownBudget W (R.checkIsType hE hΓ t)
    checkAgainst := fun hE {_n _Γ} hΓ e t₁ ht => ownBudget W (R.checkAgainst hE hΓ e t₁ ht)
    checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => ownBudget W (R.checkTypeEq hE hΓ t t₁ ht ht₁)
    ensureSort := fun {_n _Γ} hE hΓ {_e _t} hty => ownBudget W (R.ensureSort hE hΓ hty)
    ensureForall := fun {_n _Γ} hE hΓ {_e _t} hty => ownBudget W (R.ensureForall hE hΓ hty) }

/-- `SlowW.ensureForall`, with a function type read. -/
def ensureForallC (R : RecS E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ ℓ n} :
    {t : Expr ζ ℓ n} → (E[Γ] ⊢ e : t) → M ((t₁ : Expr ζ ℓ n) × {t' : Expr ζ ℓ (n + 1) // E[Γ] ⊢ e : .forallE t₁ t'})
  | .forallE t₁ t', hty => pure ⟨t₁, t', hty⟩
  | _, hty => tickThen (EraseProof.ProgModel.SlowW.ensureForall R hE hΓ hty)

/-- `SlowW.ensureSort`, with a sort read. -/
def ensureSortC (R : RecS E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ ℓ n} :
    {t : Expr ζ ℓ n} → (E[Γ] ⊢ e : t) → M {l : Level ℓ // E[Γ] ⊢ e : .sort l}
  | .sort l, hty => pure ⟨l, hty⟩
  | _, hty => tickThen (EraseProof.ProgModel.SlowW.ensureSort R hE hΓ hty)

/-- `RecS.step` with `conv` for the three comparisons, the rule for literals and the types `A.ctype` in front of `infer`, and the two rules above at the budget `W`. -/
def stepC (A : Fast E) (W : Nat) (R : Unit → RecS E ℓ) : RecS E ℓ :=
  { RecS.step R with
    infer := fun hE {_n _Γ} hΓ e =>
      match litTyped? e with
      | some r => tickThen (pure r)
      | none => match A.ctype e with
        | some ⟨t, h⟩ => tickThen (pure ⟨t, h hΓ⟩)
        | none => if litLong e then throw .internal else match e with
          | .const η ls =>
            let ⟨t, h⟩ := A.look.type η
            tickThen (pure ⟨t{ls}.wkClosed, by
              subst h
              obtain ⟨_, ht⟩ := (hE.entryWF η).constType (Γ := _Γ) ls
              exact .constDF ht⟩)
          | e => tickThen (EraseProof.ProgModel.SlowW.infer (perCall W (R ())) hE hΓ e)
    inferTyped := fun hE {_n _Γ} hΓ e he =>
      match A.ctype e with
      | some ⟨t, h⟩ => tickThen (pure ⟨t, h hΓ⟩)
      | none => match e, he with
        | .const η ls, _ =>
          let ⟨t, h⟩ := A.look.type η
          tickThen (pure ⟨t{ls}.wkClosed, by
            subst h
            obtain ⟨_, ht⟩ := (hE.entryWF η).constType (Γ := _Γ) ls
            exact .constDF ht⟩)
        | e, he => (RecS.step R).inferTyped hE hΓ e he
    checkIsType := fun hE {_n _Γ} hΓ t => tickThen (EraseProof.ProgModel.SlowW.checkIsType (perCall W (R ())) hE hΓ t)
    checkAgainst := fun hE {_n _Γ} hΓ e t₁ ht => tickThen (EraseProof.ProgModel.SlowW.checkAgainst (perCall W (R ())) hE hΓ e t₁ ht)
    ensureSort := fun {_n _Γ} hE hΓ {_e _t} hty => ensureSortC (R ()) hE hΓ hty
    ensureForall := fun {_n _Γ} hE hΓ {_e _t} hty => ensureForallC (R ()) hE hΓ hty
    whnf := fun hE {_n _Γ} hΓ e₁ he =>
      if isHeadNormal e₁ then pure ⟨e₁, fun h => h⟩ else tickThen (EraseProof.ProgModel.SlowW.whnf (R ()) hE hΓ e₁ he)
    checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => do
      let ⟨h⟩ ← runC <| conv A (R ()) hE convDepth {} hΓ t t₁ (have ⟨_, h⟩ := ht; ⟨_, h⟩) (have ⟨_, h⟩ := ht₁; ⟨_, h⟩)
      pure ⟨have ⟨_, ht⟩ := ht; .ofDefEq (h.at hE hΓ ht)⟩
    isDefEqTyped := fun hE {_n _Γ} hΓ _ e₁ e₂ he₁ he₂ => do
      let ⟨h⟩ ← runC (conv A (R ()) hE convDepth {} hΓ e₁ e₂ ⟨_, he₁⟩ he₂)
      pure ⟨h.at hE hΓ he₁⟩
    isDefEq := fun hE {_n _Γ} hΓ _ e₁ e₂ he₁ he₂ => do
      let ⟨h⟩ ← runC (conv A (R ()) hE convDepth {} hΓ e₁ e₂ ⟨_, he₁⟩ ⟨_, he₂⟩)
      pure ⟨h.at hE hΓ he₁⟩ }

/-- The checker with `k` levels of recursive calls and the budget `W` for a comparison. -/
def recSC (A : Fast E) (W : Nat) : Nat → RecS E ℓ
  | 0 => RecS.bot
  | k + 1 => stepC A W fun _ => recSC A W k

/-- A record of the checker as a record of `SlowF`, each top-level call with the budget `W`. -/
def recOf (W : Nat) (R : RecS E ℓ) : EraseProof.ProgModel.SlowF.Rec E ℓ where
  whnfCore := fun {_n} e₁ => run W (R.whnfCore e₁)
  whnfType := fun {_n _Γ} hE hΓ t₁ ht => run W (R.whnfType hE hΓ t₁ ht)
  ensureSort := fun {_n _Γ} hE hΓ {_e _t} hty => run W (R.ensureSort hE hΓ hty)
  ensureForall := fun {_n _Γ} hE hΓ {_e _t} hty => run W (R.ensureForall hE hΓ hty)
  infer := fun hE {_n _Γ} hΓ e => run W (R.infer hE hΓ e)
  checkIsType := fun hE {_n _Γ} hΓ t => run W (R.checkIsType hE hΓ t)
  checkAgainst := fun hE {_n _Γ} hΓ e t₁ ht => run W (R.checkAgainst hE hΓ e t₁ ht)
  inferTyped := fun hE {_n _Γ} hΓ e he => run W (R.inferTyped hE hΓ e he)
  sortOf := fun hE {_n _Γ} hΓ t ht => run W (R.sortOf hE hΓ t ht)
  checkTyped := fun hE {_n _Γ} hΓ e t₁ he ht => run W (R.checkTyped hE hΓ e t₁ he ht)
  isDefEqTyped := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W (R.isDefEqTyped hE hΓ t e₁ e₂ he₁ he₂)
  checkTypeEq := fun hE {_n _Γ} hΓ t t₁ ht ht₁ => run W (R.checkTypeEq hE hΓ t t₁ ht ht₁)
  isForallEq := fun hE {_n _Γ} hΓ t₁ t₂ t₁' t₂' ht₁ ht₂ => run W (R.isForallEq hE hΓ t₁ t₂ t₁' t₂' ht₁ ht₂)
  isDefEq := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W (R.isDefEq hE hΓ t e₁ e₂ he₁ he₂)
  whnf := fun hE {_n _Γ} hΓ e₁ he => run W (R.whnf hE hΓ e₁ he)
  whnfStep := fun hE {_n _Γ} hΓ e₁ h => run W (R.whnfStep hE hΓ e₁ h)
  isDefEqStruct := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W (R.isDefEqStruct hE hΓ t e₂ he₂ e₁ h)
  isDefEqEta := fun hE {_n _Γ} hΓ t e₂ he₂ e₁ h => run W (R.isDefEqEta hE hΓ t e₂ he₂ e₁ h)
  isDefEqUnitLike := fun hE {_n _Γ} hΓ t e₁ e₂ he₁ he₂ => run W (R.isDefEqUnitLike hE hΓ t e₁ e₂ he₁ he₂)
  kLikeStep := fun hE {_n _Γ} hΓ e₁ h => run W (R.kLikeStep hE hΓ e₁ h)
  isDefEqCore := fun hE {_n _Γ} hΓ t e e₁ h h₁ => run W (R.isDefEqCore hE hΓ t e e₁ h h₁)

/-- **The checker without computed types in comparisons**, `k` levels of calls and the budget `W` per top-level call, as a
record of `SlowF`. The built-in functions are `A`. -/
def recC (W k : Nat) (A : Fast E := .none) : EraseProof.ProgModel.SlowF.Rec E ℓ := recOf W (recSC A W k)

/-- The offset of the parameter that selects `recC`, above those of `SlowW.recSel`. -/
def cOff : Nat := 2 ^ 22

/-- **The checker of the kernel operations at the parameter `k`**: `SlowW.recSel k` for `k < cOff`, and above it `recC` with
`k - cOff` levels of calls and the budget `workOf (k - cOff)`. Checks that Lean's kernel evaluates use the first, and below `wOff` in the form
`SlowG.recG k`, which lifts a declaration in one pass (`recSelC_eq`). -/
def recSelC (k : Nat) : EraseProof.ProgModel.SlowF.Rec E ℓ :=
  if k < EraseProof.ProgModel.SlowW.wOff then SlowG.recG k else if k < cOff then recSel k else recC (workOf (k - cOff)) (k - cOff)

/-- `recG` changes only the time. -/
theorem recSelC_eq (k : Nat) : (recSelC k : EraseProof.ProgModel.SlowF.Rec E ℓ) = if k < cOff then recSel k else recC (workOf (k - cOff)) (k - cOff) := by
  unfold recSelC
  split
  · rename_i h
    rw [SlowG.recG_eq_recSel h, ite_eq_left (Nat.lt_trans h (by decide))]
  · rfl

end EraseProof.ProgModel.SlowC
