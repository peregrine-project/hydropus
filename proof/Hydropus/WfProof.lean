import EraseProof.Spec
import Lean.Elab.Command

/-!
# A direct proof for the equations of functions by well-founded recursion

Lean proves the equation `f x = F x (fun y _ => f y)` of a function `f` by well-founded recursion with rewriting steps, and each step has copies of the body of `f`. The typed
environment compares these copies, and it can unfold `f` in them without end: it did not finish the equation of `Nat.bitwise` in 20 minutes, which the library of `omega`
needs, and so each program whose proofs use it.

`directProof t` is another proof of the same statement: the theorem on the fixpoint (`WellFounded.Nat.fix_eq`, `WellFounded.fix_eq`), then the cases of the packed argument, then
`Eq.refl`. `addDirect n` adds it to the environment as the theorem `nDirect n`, so Lean's kernel checks it. In `proofView v` the theorem `n` has this proof. The rule looks at the
proof of a theorem and not at its name.

Only proofs change, and the statements stay. So nothing has to be believed: a theorem about declarations with this proof is about the same constants with the same types.
-/

set_option autoImplicit false

namespace Hydropus

open Lean Meta Erasure

/-- The name of the direct proof of the theorem `n`. -/
def nDirect (n : Name) : Name := .str n "_hydropus_direct"

/-- `a = b` by the cases of the packed argument `x`, a variable, and then by definition. -/
partial def eqByCases (x a b : Lean.Expr) : MetaM Lean.Expr := do
  let T ← whnfR (← inferType x)
  match T.getAppFn, T.getAppArgs with
  | .const ``PSigma us, #[A, B] =>
    let motive ← mkLambdaFVars #[x] (← mkEq a b)
    let minor ← withLocalDeclD `n A fun n => do withLocalDeclD `m (B.beta #[n]) fun m => do
      let p := mkApp4 (.const ``PSigma.mk us) A B n m
      mkLambdaFVars #[n, m] (← eqByCases m (a.replaceFVar x p) (b.replaceFVar x p))
    return mkAppN (.const ``PSigma.casesOn (.zero :: us)) #[A, B, motive, x, minor]
  | _, _ => mkEqRefl b

/-- An application of the theorem on the fixpoint. -/
def isFixEq (e : Lean.Expr) : Bool := e.isAppOfArity ``WellFounded.Nat.fix_eq 5 || e.isAppOfArity ``WellFounded.fix_eq 6

/-- The direct proof for a theorem whose proof uses the theorem on the fixpoint at its last variable. -/
def directProof (t : TheoremVal) : MetaM (Option Lean.Expr) :=
  lambdaTelescope t.value fun xs v => do
    let some h := v.find? isFixEq | return none
    let some x := xs.back? | return none
    if h.hasLooseBVars || h.appArg! != x then return none
    let some (T, l, r) := (← instantiateForall t.type xs).eq? | return none
    let some (_, _, mid) := (← whnfR (← inferType h)).eq? | return none
    let p ← eqByCases x mid r
    return some (← mkLambdaFVars xs (mkAppN (.const ``Eq.trans ((← getLevel T) :: .nil)) #[T, l, mid, r, h, p]))

/-- Adds the direct proof of the theorem `n`, if there is one and Lean's kernel accepts it. -/
def addDirect (n : Name) : MetaM Unit := do
  let env ← getEnv
  if env.contains (nDirect n) then return
  let some (.thmInfo t) := env.find? n | return
  unless t.value.getUsedConstants.any fun c => c == ``WellFounded.Nat.fix_eq || c == ``WellFounded.fix_eq do return
  try
    let some value ← directProof t | return
    addDecl (.thmDecl { t with name := nDirect n, all := nDirect n :: .nil, value })
  catch _ => return

/-- The declaration `n` with its direct proof in `v`. The statement is compared, so the result is a theorem that the kernel has checked. -/
def proofDecl (v : EnvView) (n : Name) : ConstantInfo → ConstantInfo
  | .thmInfo t => match v.find? (nDirect n) with
    | some (.thmInfo d) => if d.type == t.type && d.levelParams == t.levelParams then .thmInfo { t with value := d.value } else .thmInfo t
    | _ => .thmInfo t
  | ci => ci

/-- **The view with the direct proofs.** A view without them stays as it is. -/
def proofView (v : EnvView) : EnvView := { v with find? := fun n => (v.find? n).map (proofDecl v n) }

/-! ## Test -/

/-- Recursion on a measure with two arguments. -/
def wfTest (n m : Nat) : Nat := if n = 0 then m else if m = 0 then wfTest (n / 2) n + wfTest (n / 2) n else wfTest (n / 2) (m / 2)
termination_by n

run_cmd do
  Elab.Command.liftTermElabM do
    for n in [mkPrivateNameCore `Init.Data.Nat.Bitwise.Basic `Nat.bitwise._unary.eq_def, mkPrivateNameCore `Init.Data.Nat.Gcd `Nat.gcd._unary.eq_def] do
      let env ← getEnv
      unless env.contains n do throwError "{n}: not in the environment"
      addDirect n
      let env ← getEnv
      unless env.contains (nDirect n) do throwError "{n}: no direct proof"
      let v := EnvView.ofEnvironment env
      let some (.thmInfo t) := v.find? n | throwError "{n}: no theorem"
      let some (.thmInfo t') := (proofView v).find? n | throwError "{n}: no theorem in the view"
      unless t.type == t'.type && t.value != t'.value do throwError "{n}: the view does not have the direct proof"
    -- a theorem without the fixpoint keeps its proof
    addDirect ``Nat.add_comm
    if (← getEnv).contains (nDirect ``Nat.add_comm) then throwError "a direct proof for Nat.add_comm"
    -- a function with two arguments, after its equation is made
    let some _ ← getUnfoldEqnFor? ``wfTest (nonRec := true) | throwError "no equation"
    let n := ``wfTest ++ `_unary.eq_def
    addDirect n
    unless (← getEnv).contains (nDirect n) do throwError "{n}: no direct proof"

end Hydropus
