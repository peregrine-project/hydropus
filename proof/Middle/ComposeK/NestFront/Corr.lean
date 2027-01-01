import Pipeline.Spec.MachineA
import EraseProof.Machine.DeepMA

/-!
# The relation between a program with nested types and its translation

The translation (`Gen.lean`) gives a program `p'` with the same λs and the same applications. It differs from the source in the names of
constants, in the arguments in front of the fields of a constructor, and in those in front of the major premise of `casesOn`. `NCorr T V a b` says
this for a term `a` of the source and a term `b` of `p'`: a fixed inductive relation, and no parameter of the theorems.

* The rule `head`: a constant with the arguments that differ. The table `T` has the number of these arguments on each side.
* The rule `ty`: types. The source has `List Rose` where `p'` has `Rose._n._c0`, so nothing is asked but that both are applications of atoms, and
  that the arguments on the side of `p'` can be evaluated (`OkT`).
* Levels, the types of binders and the names of binders are not compared.

`V` is a property of closed terms of `p'`, "a value": evaluation puts values for variables, also into the parameters of constructors.

**Lean → Lean.** It is a relation and no function in either direction: `List` may correspond to `List` or to a type of the new block, by the types.
So `casesOn` needs that `p'` is typed (`Sim.lean`).
-/

open Lean Erasure EraseProof EraseProof.Machine
open Pipeline.Spec

namespace Middle.NestFront

/-- What a pair of constants is. -/
inductive Kind
  /-- An atom, a definition, a recursive function with its compiled body, or a constant that is not evaluated. -/
  | con
  /-- An operation of the kernel on literals: the same on both sides. -/
  | op
  | ctor
  | cases
  /-- The recursor of an inductive type without recursive fields, as `Bool.rec` in the value of `Bool.not`. -/
  | recr
  deriving DecidableEq, Repr, BEq, Inhabited

/-- A pair of constants, with the number of arguments that belong to the head on each side: the parameters of a constructor, and what stands before
the major premise of `casesOn`, and the parameters and the motive of a recursor. -/
structure Head where
  c : Name
  c' : Name
  n : Nat
  n' : Nat
  k : Kind
  deriving DecidableEq, Inhabited

/-- What corresponds to what. -/
structure Tab where
  heads : List Head
  /-- The structures of projections. -/
  projs : List (Name × Name)
  /-- The atoms of the source and of `p'`, without the operations of the kernel. -/
  at₀ : Name → Bool
  at₁ : Name → Bool
  /-- The constructors of `p'` that may stand in a parameter which is a value, each with the number of its arguments. -/
  dat : Name → Option Nat
  /-- A condition on the levels of a pair of constants. -/
  lv : Head → List Level → List Level → Bool

/-- The head of `e` is a constant with the property `p`. -/
def HeadIn (p : Name → Bool) (e : Lean.Expr) : Prop := ∃ c us, e.getAppFn = .const c us ∧ p c = true

/-- **A term of `p'` in the place of a type**: it evaluates without any hypothesis on its types. -/
inductive OkT (T : Tab) (V : Lean.Expr → Prop) : Lean.Expr → Prop
  | bvar (i : Nat) : OkT T V (.bvar i)
  | sort (u : Level) : OkT T V (.sort u)
  | lit (n : Nat) : OkT T V (.lit (.natVal n))
  | lam (x : Name) (t b : Lean.Expr) (bi : BinderInfo) : OkT T V (.lam x t b bi)
  | forallE (x : Name) (t b : Lean.Expr) (bi : BinderInfo) : OkT T V (.forallE x t b bi)
  | const {c : Name} (us : List Level) : T.at₁ c = true → OkT T V (.const c us)
  | app {f a : Lean.Expr} : HeadIn T.at₁ f → OkT T V f → OkT T V a → OkT T V (.app f a)
  /-- A parameter of a type that is a value: a constructor at all its arguments. -/
  | data {c : Name} (us : List Level) {qs : List Lean.Expr} : T.dat c = some qs.length → (∀ q ∈ qs, OkT T V q) →
      OkT T V (mkAppN (.const c us) qs.toArray)
  | val {w : Lean.Expr} : V w → OkT T V w

/-- **The relation.** The parameters of a constructor correspond (`fl i = true`) or are types (`fl i = false`). -/
inductive NCorr (T : Tab) (V : Lean.Expr → Prop) : Lean.Expr → Lean.Expr → Prop
  | bvar (i : Nat) : NCorr T V (.bvar i) (.bvar i)
  | sort (u u' : Level) : NCorr T V (.sort u) (.sort u')
  | lit (n : Nat) : NCorr T V (.lit (.natVal n)) (.lit (.natVal n))
  | forallE (x x' : Name) (t t' b b' : Lean.Expr) (bi bi' : BinderInfo) : NCorr T V (.forallE x t b bi) (.forallE x' t' b' bi')
  | lam {b b' : Lean.Expr} (x x' : Name) (t t' : Lean.Expr) (bi bi' : BinderInfo) : NCorr T V b b' → NCorr T V (.lam x t b bi) (.lam x' t' b' bi')
  | letE {v v' b b' : Lean.Expr} (x x' : Name) (t t' : Lean.Expr) (nd nd' : Bool) : NCorr T V v v' → NCorr T V b b' →
      NCorr T V (.letE x t v b nd) (.letE x' t' v' b' nd')
  | mdata {e e' : Lean.Expr} (d d' : MData) : NCorr T V e e' → NCorr T V (.mdata d e) (.mdata d' e')
  | proj {S S' : Name} {e e' : Lean.Expr} (i : Nat) : (S, S') ∈ T.projs → NCorr T V e e' → NCorr T V (.proj S i e) (.proj S' i e')
  | app {f f' a a' : Lean.Expr} : NCorr T V f f' → NCorr T V a a' → NCorr T V (.app f a) (.app f' a')
  | head {h : Head} {us us' : List Level} {ps qs : List Lean.Expr} (fl : Nat → Bool) : h ∈ T.heads → T.lv h us us' = true →
      ps.length = h.n → qs.length = h.n' →
      (h.k = .ctor → ∀ (i : Nat) q, qs[i]? = some q → fl i = false → OkT T V q) →
      (h.k = .ctor → ∀ i, fl i = true → i < h.n) →
      (h.k = .ctor → ∀ (i : Nat) p q, ps[i]? = some p → qs[i]? = some q → fl i = true → NCorr T V p q) →
      NCorr T V (mkAppN (.const h.c us) ps.toArray) (mkAppN (.const h.c' us') qs.toArray)
  | ty {a b : Lean.Expr} : HeadIn T.at₀ a → HeadIn T.at₁ b → OkT T V b → NCorr T V a b

/-! ## The check -/

/-- The head is a constant with the property `p`. -/
def headInB (p : Name → Bool) (e : Lean.Expr) : Bool := match e.getAppFn with
  | .const c _ => p c
  | _ => false

/-- The check of `OkT` without values; at `some n`, that the term is a constructor with some arguments, which takes `n` more. -/
def okAtB (T : Tab) : Lean.Expr → Option Nat → Bool
  | .bvar _, none | .sort _, none | .lit (.natVal _), none | .lam .., none | .forallE .., none => true
  | .const c _, none => T.at₁ c || T.dat c == some 0
  | .const c _, some n => T.dat c == some n
  | .app f a, none => ((headInB T.at₁ f && okAtB T f none) || okAtB T f (some 1)) && okAtB T a none
  | .app f a, some n => okAtB T f (some (n + 1)) && okAtB T a none
  | _, _ => false

/-- The check of `OkT` without values. -/
def okB (T : Tab) (e : Lean.Expr) : Bool := okAtB T e none

/-- The check of the rule `head`, with `r` for the parameters. -/
def headB (T : Tab) (r : Lean.Expr → Lean.Expr → Bool) (a b : Lean.Expr) : Bool := match a.getAppFn, b.getAppFn with
  | .const c us, .const c' us' =>
    let ps := Steps.spineArgs a
    let qs := Steps.spineArgs b
    T.heads.any fun h => h.c == c && h.c' == c' && h.n == ps.length && h.n' == qs.length && T.lv h us us' &&
      (h.k != .ctor || (qs.zipIdx.all fun (q, i) => okB T q || match ps[i]? with
        | some p => r p q
        | none => false))
  | _, _ => false

/-- **The check of the relation**, without values. -/
def corrB (T : Tab) : Nat → Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => false
  | k + 1, a, b =>
    (match a, b with
      | .bvar i, .bvar j => i == j
      | .sort _, .sort _ => true
      | .lit (.natVal n), .lit (.natVal m) => n == m
      | .forallE .., .forallE .. => true
      | .lam _ _ b _, .lam _ _ b' _ => corrB T k b b'
      | .letE _ _ v b _, .letE _ _ v' b' _ => corrB T k v v' && corrB T k b b'
      | .mdata _ e, .mdata _ e' => corrB T k e e'
      | .proj S i e, .proj S' i' e' => i == i' && T.projs.contains (S, S') && corrB T k e e'
      | .app f a, .app f' a' => corrB T k f f' && corrB T k a a'
      | _, _ => false) ||
    headB T (corrB T k) a b || (headInB T.at₀ a && headInB T.at₁ b && okB T b)

end Middle.NestFront
