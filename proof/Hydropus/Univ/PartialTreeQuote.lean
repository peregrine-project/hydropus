import Hydropus.Univ.PartialPiecesCmd
import NaturalModel.LBEvalFuel.Reflect

/-!
# The tree of an erasure as a term

`trE` writes a tree (`Tr`) as a term of Lean, for the kernel. The terms in it are written as in the literal of an environment (`Gen.exprE`). Nothing is proved
about it: `TreeC.ok` checks the tree. A function on the natural numbers is written with its first 32 values, and its other values are `Prop`.
-/

set_option autoImplicit false

open Lean Meta Middle.FrontProg.EnvLit NaturalModel.LBEvalFuel
open Metalean (Sigs Ctx)

namespace Pm.NaturalModel.E4.Gen.Raw

variable {ζ : Sigs} (Z : Lean.Expr)

/-- A term over the signature `ζ`, which is the term `Z`. -/
def tmE {n : ℕ} (e : Metalean.Expr ζ 0 n) : Gen.M Lean.Expr :=
  Gen.exprE (Gen.sigsLength ζ) e (mkApp3 (mkConst ``Metalean.Expr) Z (mkRawNatLit 0) (mkRawNatLit n))

/-- A function on `Fin n` from its values. -/
def finE (α : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  (xs.foldr (fun x r => (mkApp4 (mkConst ``Matrix.vecCons (.cons .zero .nil)) α (mkRawNatLit r.2) x r.1, r.2 + 1))
    (mkApp (mkConst ``Matrix.vecEmpty (.cons .zero .nil)) α, 0)).1

/-- A function on the natural numbers. -/
def natFunE {n : ℕ} (f : ℕ → Metalean.Expr ζ 0 n) : Gen.M Lean.Expr := do
  let T := mkApp3 (mkConst ``Metalean.Expr) Z (mkRawNatLit 0) (mkRawNatLit n)
  let d ← tmE Z (.prop : Metalean.Expr ζ 0 n)
  let xs ← (List.range 32).mapM fun i => tmE Z (f i)
  let xs := (xs.reverse.dropWhile (· == d)).reverse
  return .lam `i (mkConst ``Nat) (mkApp4 (mkConst ``List.getD (.cons .zero .nil)) T (← mkListLit T xs) (.bvar 0) d) .default

/-- A conversion. -/
partial def cvtE (c : Cvt ζ) : Gen.M Lean.Expr := do
  let mk (c : Name) (xs : Array Lean.Expr) := mkAppN (mkConst c) (#[Z] ++ xs)
  let n (i : ℕ) := mkRawNatLit i
  match c with
  | .eq (m := m) flip b i => return mk ``Cvt.eq #[toExpr flip, n m, ← tmE Z b, n i]
  | .guard flip g => return mk ``Cvt.guard #[toExpr flip, n g]
  | .trans s t => return mk ``Cvt.trans #[←cvtE s, ← cvtE t]
  | .app s t => return mk ``Cvt.app #[←cvtE s, ← cvtE t]
  | .lam i j k l gs t => return mk ``Cvt.lam #[n i, n j, n k, n l, toExpr gs, ← cvtE t]
  | .proofs (m := m) b i i' j j' => return mk ``Cvt.proofs #[n m, ← tmE Z b, n i, n i', n j, n j']
  | .eqn (m := m) η pr α b p q i j k t => 
    return mk ``Cvt.eqn #[n m, ← Gen.headE η.position (Gen.sigsLength ζ), ← tmE Z pr, ← tmE Z α, ← tmE Z b, n p, n q, n i, n j, n k, ← cvtE t]
  | .cong k ts => return mk ``Cvt.cong #[n k, finE (mkApp (mkConst ``Cvt) Z) (← (List.finRange k).mapM fun i => cvtE (ts i))]

/-- A step to a smaller argument. The writer gives no values of a field, so `ixs` is constant. -/
def subStepE (d : SubStep ζ) : Gen.M Lean.Expr :=
  return mkAppN (mkConst ``SubStep.mk) #[Z, mkRawNatLit d.m, mkRawNatLit d.c, mkRawNatLit d.f, ← natFunE Z d.fds, ← natFunE Z d.rs, ← natFunE Z d.ts, ← cvtE Z d.cv,
    .lam `i (mkConst ``Nat) (← cvtE Z (d.ixs 0)) .default, mkRawNatLit d.i, mkRawNatLit d.j, toExpr d.is, toExpr d.is']

/-- **A tree as a term.** -/
partial def trE (t : Tr ζ) : Gen.M Lean.Expr := do
  let mk (c : Name) (xs : Array Lean.Expr) := mkAppN (mkConst c) (#[Z] ++ xs)
  let n (i : ℕ) := mkRawNatLit i
  let trs {k : ℕ} (ts : Fin k → Tr ζ) : Gen.M Lean.Expr := return finE (mkApp (mkConst ``Tr) Z) (← (List.finRange k).mapM fun i => trE (ts i))
  let nats {k : ℕ} (is : Fin k → ℕ) := finE (mkConst ``Nat) ((List.ofFn is).map n)
  match t with
  | .proof i j => return mk ``Tr.proof #[n i, n j]
  | .arity i is => return mk ``Tr.arity #[n i, toExpr is]
  | .conv (m := m) e i t => return mk ``Tr.conv #[n m, ← tmE Z e, n i, ← trE t]
  | .run f tb t => return mk ``Tr.run #[n f, toExpr tb, ← trE t]
  | .var => return mk ``Tr.var #[]
  | .app i j k l a b => return mk ``Tr.app #[n i, n j, n k, n l, ← trE a, ← trE b]
  | .lam i j k l b => return mk ``Tr.lam #[n i, n j, n k, n l, ← trE b]
  | .lamP i j tb => return mk ``Tr.lamP #[n i, n j, toExpr tb]
  | .letE i j v b => return mk ``Tr.letE #[n i, n j, ← trE v, ← trE b]
  | .const c i j => return mk ``Tr.const #[toExpr c, n i, n j]
  | .ctor c k is ts => return mk ``Tr.ctor #[toExpr c, n k, nats is, ← trs ts]
  | .convG (m := m) e i c t => return mk ``Tr.convG #[n m, ← tmE Z e, n i, ← cvtE Z c, ← trE t]
  | .cas (m := m) x i j i' j' s tm k cs is ts =>
    return mk ``Tr.cas #[n m, ← tmE Z x, n i, n j, n i', n j', n s, ← trE tm, n k, finE (mkConst ``Name) ((List.ofFn cs).map toExpr), nats is, ← trs ts]
  | .head f ks tb t => return mk ``Tr.head #[n f, toExpr ks, toExpr tb, ← trE t]
  | .fix (n := a) (k := k) Δ B ra p i is iv iB t =>
    let Δ ← Gen.teleE (Gen.sigsLength ζ) Δ (mkApp3 (mkConst ``Tele Gen.l0) (mkApp2 (mkConst ``Metalean.Expr) Z (n 0)) (n a) (n (a + k)))
    return mk ``Tr.fix #[n a, n k, Δ, ← tmE Z B, n ra, n p, n i, toExpr is, n iv, n iB, ← trE t]
  | .rcall (m := m) v i j is ps sp d ds k as ts =>
    let T := mkApp3 (mkConst ``Metalean.Expr) Z (n 0) (n m)
    return mk ``Tr.rcall #[n m, n v, n i, n j, toExpr is, toExpr ps, toExpr sp, ← subStepE Z d,
      ← mkListLit (mkApp (mkConst ``SubStep) Z) (← ds.mapM (subStepE Z)), n k, finE T (← (List.finRange k).mapM fun a => tmE Z (as a)), ← trs ts]

end Pm.NaturalModel.E4.Gen.Raw
