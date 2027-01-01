import Middle.E2E.FoldExe
import Middle.E2E.NbeSel

/-!
# The tactic of the compiled checker

`compiled_nbe h` proves `x = y`, where `y` is in normal form, by one run of the compiled checker. `h : FoldRuns o checker` says that the module `o` computes
the checker; its executable is `exePath`. The terms are translated with a proof of `Dn` for each side, which the kernel checks. The run adds **one axiom**,
`Ran foldCfg o (foldObs ws) 1`, with the words `ws` written out.

`checker_runs` (`NbeChecks.lean`) gives `h` for the module of the checker, from two premises that belong to the checker and not to one use. `out`:
`outFoldB nfU.src = true`, a statement on compiled code, that the compiler gives a module for the source; the kernel does not evaluate it. `tower`: a strictly
increasing sequence of inaccessible cardinals, for the model of Lean.

Covered: variables, `fun`, application, `Nat` with `+ * - %`, `Nat.ble`, `Nat.beq`, `Bool`, `cond`, `List`, and the recursors `Nat.rec` and `List.rec` at a
type that does not depend on the argument. A definition is unfolded; one by structural recursion or `match` is refused. The value of a recursion is computed
only in the branches of `cond` or of a case split (a recursor whose step does not use its value) that use it, and there once (`late`).
-/

set_option autoImplicit false
set_option linter.dupNamespace false
namespace KleeneReal.Nbe
open Lean Meta KleeneReal.RelTest Hydropus.IO.Fold

theorem Dn.modN {ρ a b} {m n : Nat} (h : Dn ρ a .nat m) (h' : Dn ρ b .nat n) : Dn ρ (.op .mod a b) .nat (m % n) :=
  show Dn ρ _ .nat (Nat.mod m n) from modN_eq m n ▸ .op .mod h h'

theorem Dn.of_eq {ρ t A} {a b : A.den} (h : a = b) (d : Dn ρ t A a) : Dn ρ t A b := h ▸ d

/-- A recursion whose step asks for the value of the recursion, at 0. The evaluator runs a step after the value of the recursion; here this value is a function. -/
theorem natRec_late {β : Type} (z : β) (s : Nat → β → β) (s' : Nat → (Nat → β) → β) (h : ∀ k f, s' k f = s k (f 0)) (n : Nat) :
    Nat.rec (motive := fun _ => Nat → β) (fun _ => z) (fun k f _ => s' k f) n 0 = Nat.rec (motive := fun _ => β) z s n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _ _).trans (congrArg (s n) ih)
theorem listRec_late {α β : Type} (z : β) (s : α → List α → β → β) (s' : α → List α → (Nat → β) → β) (h : ∀ a l f, s' a l f = s a l (f 0)) (l : List α) :
    List.rec (motive := fun _ => Nat → β) (fun _ => z) (fun a l f _ => s' a l f) l 0 = List.rec (motive := fun _ => β) z s l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (h _ _ _).trans (congrArg (s a l) ih)

/-- The step `e` with `v` for the value `r` of the recursion, computed in the branches that use it and there once. `none`: each branch may use it, or `e` is a
function. With `nf`, `v` is written at each use, as in a normal form. -/
partial def late (nf : Bool) (r β v e : Lean.Expr) : Option Lean.Expr :=
  let e := e.consumeMData -- no `headBeta`: it would undo the sharing that `arm` made in an outer recursion
  let has := fun (e : Lean.Expr) => e.containsFVar r.fvarId!
  let arm := fun (a : Lean.Expr) => (late nf r β v a).getD <|
    if nf then a.replaceFVar r v else .app (.lam `r β ((a.liftLooseBVars 0 1).abstract #[r]) .default) v
  if e.isLambda then none else if !has e then some e else match e with
    | .app (.app (.app (.app c@(.const ``cond _) α) b) x) y => if has b then none else some (mkApp4 c α b (arm x) (arm y))
    | .app (.app (.app (.app c@(.const ``Nat.rec _) M) z) (.lam x α (.lam y γ b i) j)) n =>
      if has n || b.hasLooseBVar 0 then none else some (mkApp4 c M (arm z) (.lam x α (.lam y γ (arm b) i) j) n)
    | .app (.app (.app (.app (.app c@(.const ``List.rec _) B) M) z) (.lam w α (.lam x α' (.lam y γ b i) j) k)) n =>
      if has n || b.hasLooseBVar 0 then none else some (mkApp5 c B M (arm z) (.lam w α (.lam x α' (.lam y γ (arm b) i) j) k) n)
    | _ => none

/-- A translated term: as data, as an expression, its type, its meaning, and the proof of `Dn`. -/
structure Tr where
  (t : UTm) (e : Lean.Expr) (ty x pf : Lean.Expr)

def tyE (c : Name) (as : Array Lean.Expr := #[]) : Lean.Expr := mkAppN (mkConst (``Ty ++ c)) as
/-- The type as a term of `Ty`. -/
partial def tyOf (α : Lean.Expr) : MetaM Lean.Expr := do
  match (← whnfR α) with
  | .const ``Nat _ => return tyE `nat
  | .const ``Bool _ => return tyE `bool
  | .app (.const ``List _) a => return tyE `list #[← tyOf a]
  | .forallE _ a b _ => if b.hasLooseBVars then throwError "compiled_nbe: a dependent type{indentExpr α}" else return tyE `arr #[← tyOf a, ← tyOf b]
  | _ => throwError "compiled_nbe: no type of the checker{indentExpr α}"
instance : Inhabited Ty := ⟨.nat⟩
partial def tyVal (A : Lean.Expr) : Ty := match A.getAppFn.constName!, A.getAppArgs with
  | ``Ty.nat, _ => .nat
  | ``Ty.bool, _ => .bool
  | ``Ty.list, as => .list (tyVal as[0]!)
  | _, as => .arr (tyVal as[0]!) (tyVal as[1]!)

/-- The variables with their types, the last one first. -/
abbrev Cx := List (Lean.Expr × Lean.Expr)
/-- A constant at the level 0 of types, and `Eq.refl` at a type. -/
def c0 (c : Name) : Lean.Expr := mkConst c (.cons .zero .nil)
def reflE (α a : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Eq.refl (.cons (.succ .zero) .nil)) α a
def dE (A x : Lean.Expr) : Lean.Expr := mkApp4 (mkConst ``Sigma.mk (.cons .zero (.cons .zero .nil))) (mkConst ``Ty) (mkConst ``Ty.den) A x
def cxE (Γ : Cx) : Lean.Expr := Γ.foldr (fun (x, A) l => mkApp3 (c0 ``List.cons) (mkConst ``D) (dE A x) l) (mkApp (c0 ``List.nil) (mkConst ``D))

/-- The body of a function with `n` arguments, under new variables. -/
def under (n : Nat) (f : Lean.Expr) (k : Array Lean.Expr → Lean.Expr → MetaM Tr) : MetaM Tr := do
  forallBoundedTelescope (← inferType f) (some n) fun xs _ => do
    let r ← k xs (f.beta xs)
    return { r with x := f, pf := ← mkLambdaFVars xs r.pf }

/-- The node `c` with the parts `ks`. `pre` are the other arguments of `UTm.c`, and `mid` those of `Dn.d`. -/
def nd (Γ : Cx) (x : Lean.Expr) (c : Name) (t : UTm) (ty : Lean.Expr) (pre mid : Array Lean.Expr) (ks : Array Tr) (d : Name := c) : Tr :=
  ⟨t, mkAppN (mkConst (``UTm ++ c)) (pre ++ ks.map (·.e)), ty, x,
    mkAppN (mkConst (``Dn ++ d)) (#[cxE Γ] ++ ks.map (·.e) ++ mid ++ ks.map (·.x) ++ ks.map (·.pf))⟩

/-- The recursion `e` in the form of `natRec_late` or `listRec_late`, with the equation; `none` if the step uses the value at once. -/
def lateRec (nf : Bool) (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let as := e.getAppArgs; let k := as.size
  let z := as[k - 3]!; let s := as[k - 2]!; let n := as[k - 1]!
  let β ← inferType z; let nat := mkConst ``Nat; let γ ← mkArrow nat β
  forallBoundedTelescope (← inferType s) (some (k - 2)) fun xs _ => withLocalDeclD `f γ fun f => do
    let some b := late nf xs.back! β (.app f (mkNatLit 0)) (s.beta xs) | return none
    let ys := xs.pop.push f
    let M := Lean.Expr.lam `x (← inferType n) γ .default
    let s' ← mkLambdaFVars ys (.lam `u nat b .default)
    let x := .app (mkAppN e.getAppFn (as[:k - 4].toArray ++ #[M, .lam `u nat z .default, s', n])) (mkNatLit 0)
    return some (x, mkAppN (mkConst (if k == 4 then ``natRec_late else ``listRec_late)) (as[:k - 4].toArray ++
      #[β, z, s, ← mkLambdaFVars ys b, ← mkLambdaFVars ys (reflE β b), n]))

/-- The translation. `o`: `none` keeps each recursion as it is written; `some nf` makes the value of a recursion late, see `late`. -/
partial def tr (o : Option Bool) (Γ : Cx) (x : Lean.Expr) : MetaM Tr := do
  let tr := tr o
  let x := x.consumeMData
  if let some nf := o then if x.isAppOfArity ``Nat.rec 4 || x.isAppOfArity ``List.rec 5 then
    if let some (y, h) ← lateRec nf x then
      let r ← tr Γ y
      return { r with x, pf := mkAppN (mkConst ``Dn.of_eq) #[cxE Γ, r.e, r.ty, y, x, h, r.pf] }
  let nd := nd Γ x
  let nat := tyE `nat
  let natL := fun (n : Nat) => let q := mkRawNatLit n; nd `lit (.lit n) nat #[q] #[q] #[]
  let boolL := fun (b : Bool) => nd `bool (.bool b) (tyE `bool) #[toExpr b] #[toExpr b] #[]
  let bin := fun (o : Op) (oE : Name) (a b : Lean.Expr) => do
    let a ← tr Γ a; let b ← tr Γ b
    return if oE == ``Op.mod then Nbe.nd Γ x `op (.op o a.t b.t) nat #[mkConst oE] #[] #[a, b] `modN else nd `op (.op o a.t b.t) nat #[mkConst oE] #[mkConst oE] #[a, b]
  let cmp := fun (o : BOp) (oE : Name) (a b : Lean.Expr) => do
    let a ← tr Γ a; let b ← tr Γ b
    return nd `cmp (.cmp o a.t b.t) (tyE `bool) #[mkConst oE] #[mkConst oE] #[a, b]
  match x with
  | .fvar _ =>
    let some i := Γ.findIdx? (·.1 == x) | throwError "compiled_nbe: the variable {x}"
    let A := Γ[i]!.2; let q := mkRawNatLit i; let D := mkConst ``D
    return nd `var (.var i) A #[q] #[q, A, x, reflE (mkApp (c0 ``Option) D) (mkApp2 (c0 ``some) D (dE A x))] #[]
  | .lit (.natVal n) => return natL n
  | .letE _ _ v b _ => tr Γ (b.instantiate1 v)
  | f@(.lam _ α ..) =>
    let A ← tyOf α
    let b ← under 1 f fun xs b => tr ((xs[0]!, A) :: Γ) b
    return nd `lam (.lam b.t) (tyE `arr #[A, b.ty]) #[] #[A, b.ty] #[b]
  | e => match e.getAppFn.constName?, e.getAppArgs with
    | some ``OfNat.ofNat, #[.const ``Nat _, .lit (.natVal n), _] | some ``OfNat.ofNat, #[.mdata _ (.const ``Nat _), .lit (.natVal n), _] => return natL n
    | some ``Nat.zero, _ => return natL 0
    | some ``Nat.succ, #[n] => let n ← tr Γ n; return nd `succ (.succ n.t) nat #[] #[] #[n]
    | some ``HAdd.hAdd, #[.const ``Nat _, _, _, _, a, b] | some ``Nat.add, #[a, b] => bin .add ``Op.add a b
    | some ``HMul.hMul, #[.const ``Nat _, _, _, _, a, b] | some ``Nat.mul, #[a, b] => bin .mul ``Op.mul a b
    | some ``HSub.hSub, #[.const ``Nat _, _, _, _, a, b] | some ``Nat.sub, #[a, b] => bin .sub ``Op.sub a b
    | some ``HMod.hMod, #[.const ``Nat _, _, _, _, a, b] | some ``Nat.mod, #[a, b] => bin .mod ``Op.mod a b
    | some ``Nat.ble, #[a, b] => cmp .ble ``BOp.ble a b
    | some ``Nat.beq, #[a, b] => cmp .beq ``BOp.beq a b
    | some ``Bool.true, _ => return boolL true
    | some ``Bool.false, _ => return boolL false
    | some ``cond, #[_, c, a, b] =>
      let c ← tr Γ c; let a ← tr Γ a; let b ← tr Γ b
      return nd `cond (.cond c.t a.t b.t) a.ty #[] #[a.ty] #[c, a, b]
    | some ``List.nil, #[α] => let A ← tyOf α; return nd `nil .nil (tyE `list #[A]) #[] #[A] #[]
    | some ``List.cons, #[_, h, t] => let h ← tr Γ h; let t ← tr Γ t; return nd `cons (.cons h.t t.t) t.ty #[] #[h.ty] #[h, t]
    | some ``Nat.rec, #[_, z, s, n] =>
      let z ← tr Γ z; let n ← tr Γ n
      let s ← under 2 s fun xs b => tr ((xs[1]!, z.ty) :: (xs[0]!, nat) :: Γ) b
      return nd `natRec (.natRec z.t s.t n.t) z.ty #[] #[z.ty] #[z, s, n]
    | some ``List.rec, #[α, _, z, s, l] =>
      let B ← tyOf α; let z ← tr Γ z; let l ← tr Γ l
      let s ← under 3 s fun xs b => tr ((xs[2]!, z.ty) :: (xs[1]!, tyE `list #[B]) :: (xs[0]!, B) :: Γ) b
      return nd `listRec (.listRec (tyVal B) z.t s.t l.t) z.ty #[B] #[z.ty, B] #[z, s, l]
    | some c, #[] =>
      let some b ← delta? e | throwError "compiled_nbe: the constant `{c}` is not covered"
      return { ← tr Γ b with x := e } -- with the body as `x`, the kernel would evaluate the program to compare `c a` with `b a`
    | _, _ =>
      let .app f a := e | throwError "compiled_nbe: not covered{indentExpr e}"
      let f ← tr Γ f; let a ← tr Γ a
      let #[_, B] := f.ty.getAppArgs | throwError "compiled_nbe: no function{indentExpr f.x}"
      return nd `app (.app (tyVal a.ty) f.t a.t) B #[a.ty] #[a.ty, B] #[f, a]

/-- The executable of the checker, and the depth of the evaluation. -/
def exePath : System.FilePath := ".lake/build/nbe-checker"
def depth : Nat := 10000

/-- Does the term have a recursion? -/
def _root_.KleeneReal.RelTest.UTm.hasRec : UTm → Bool
  | .natRec .. | .listRec .. => true
  | .lam a | .succ a => a.hasRec
  | .app _ a b | .op _ a b | .cmp _ a b | .cons a b => a.hasRec || b.hasRec
  | .cond a b c => a.hasRec || b.hasRec || c.hasRec
  | .var _ | .lit _ | .bool _ | .nil => false

/-- **The only place that makes an axiom**: the run at the words `ws` printed 1. -/
def ask (o : Lean.Expr) (ws : List Nat) (wsE : Lean.Expr) : MetaM (Option Lean.Expr) := do
  unless (← runFold exePath ws) == some 1 do return none
  let type := mkApp4 (mkConst ``Ran) (mkConst ``foldCfg) o (mkApp (mkConst ``foldObs) wsE) (mkRawNatLit 1)
  let name ← mkAuxDeclName `_run.compiled_nbe.ax
  addDecl <| .axiomDecl { name, levelParams := .nil, type, isUnsafe := false }
  return mkConst name

/-- `compiled_nbe h` proves an equation by one run of the compiled checker, and adds one axiom for the run. `h : FoldRuns o checker` comes from `checker_runs`,
whose premises `out` (the compiler gives a module) and `tower` (inaccessible cardinals) are not proved. See the head of the file. -/
elab "compiled_nbe " h:term : tactic => Elab.Tactic.liftMetaFinishingTactic fun g => do
  let (_, g) ← g.intros
  g.withContext do
    let xs := (collectFVars {} (← instantiateMVars (← g.getType))).fvarIds
    let h ← (Elab.Term.elabTerm h none).run'
    let o := (← instantiateMVars (← inferType h)).getAppArgs[0]!
    let some (_, x, y) := (← instantiateMVars (← g.getType)).eq? | throwError "compiled_nbe: the goal is no equation"
    let Γ ← xs.toList.reverse.mapM fun v => return (.fvar v, ← tyOf (← v.getType))
    let go := fun (a b : Tr) => do
      let ws := codeOf depth Γ.length a.t b.t
      let wsE := toExpr ws
      let some r ← ask o ws wsE | return false
      g.assign <| mkAppN (mkConst ``eq_of_run) #[o, h, mkRawNatLit depth, a.e, b.e, a.ty, x, y, cxE Γ, a.pf, b.pf, wsE,
        reflE (mkApp (c0 ``List) (mkConst ``Nat)) wsE, reflE (mkConst ``Bool) (mkConst ``true), r]
      return true
    let b ← tr (some true) Γ y
    if ← go (← tr (some false) Γ x) b then return
    -- a recursion that is stuck on a variable may have another normal form when its value is late
    if b.t.hasRec then if ← go (← tr none Γ x) (← tr none Γ y) then return
    throwError "compiled_nbe: the checker does not accept: the right side is not the normal form of the left side"

end KleeneReal.Nbe
