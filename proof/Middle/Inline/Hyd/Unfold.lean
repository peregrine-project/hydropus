import Middle.FrontProg.EqDef
import Middle.Inline.Hyd.PropAx

/-!
# Functions that Lean's kernel does not compute, by `N` unfoldings

A function `f` by recursion on a relation that is not a measure in `Nat`, or a `partial_fixpoint`, has a value that does not reduce
(`RCBDriver.noReduction`), and only the theorem `f.eq_def` says what a call is. The source semantics of the end theorem continues a call only if it is
equal by definition to the body, so a program that calls `f` has no value in the theorem. `addPairs` makes another function `g`, which has one, and the
theorem `@g = @f`. `Repl.lean` puts `g` in the place of `f`, as it does for a theorem `@f = @g` of the user.

For the body `F f` of `f`, without panics and with the replacements of the functions that it calls:

* `old := f._hydropus_old` is `fun xs => f xs`;
* the pairs `f._hydropus_pair := Nat.rec ⟨old, rfl⟩ (fun _ ih => ⟨F ih.1, step ih.1 ih.2⟩) N : {h // h = old}`, where `step : ∀ h, h = old → F h = old`
  uses the theorem `f = F f`;
* `g := f._hydropus_new` is the first component, and `f._hydropus_eq : g = f` the second;
* the theorem `g.eq_def : ∀ xs, g xs = F g xs`. It gives the compiled body of `g` (`FrontProg/EqDef.lean`), which is that of `f` with `g` for `f`.

A proof inside the body may have the function in its statement. It becomes a theorem about every `h` with `h = f` (`abstractConst`).

A call that is deeper than `N` reaches `f`, which does not reduce. Then the program has no value, and the theorem says nothing; it never speaks about
another number than that of the user's term, since `@g = @f`.

Nothing here is trusted: the check of the source (`Prep.replCheckD`) types all of these declarations, and the equation of the two main terms. The theorem
`f = F f` is an axiom there, since Lean proves it with `Acc` or an order on functions; Lean's kernel has checked it.

Nothing in this file is a theorem.
-/

open Lean Meta Erasure

namespace RCBDriver.Unfold

local notation "[]" => List.nil

/-- There is another `Expr` in the root. -/
abbrev Expr := Lean.Expr

/-- What stands for a constant: its new version, and the constant that proves `@new = @old`, both with the levels of the old constant. -/
structure New where
  new : Name
  eq : Name

/-- The level parameters of a list of names, as levels. -/
def params (lps : List Name) : List Level := lps.map Level.param

/-- Adds a declaration that the kernel accepts. -/
def add (n : Name) (lps : List Name) (type value : Expr) (thm : Bool) : MetaM Unit := do
  let (type, value) := (← instantiateMVars type, ← instantiateMVars value)
  let all := List.cons n []
  let d : Declaration := if thm then .thmDecl { name := n, levelParams := lps, type, value, all }
    else .defnDecl { name := n, levelParams := lps, type, value, hints := .abbrev, safety := .safe, all }
  let env ← getEnv
  if (env.find? n).isSome then throwError "the name {n} is taken"
  match env.addDeclCore 0 100000 d none with
  | .ok env => setEnv env
  | .error ex => throwError "Lean's kernel refuses {n}: {ex.toMessageData (← getOptions)}"

/-! ## Terms -/

/-- `@Eq.{u} A a b`. -/
def eqT (u : Level) (A a b : Expr) : Expr := mkApp3 (.const ``Eq (List.cons u [])) A a b

/-- `p.symm` for `p : a = b`. -/
def symmT (u : Level) (A a b p : Expr) : Expr := mkApp4 (.const ``Eq.symm (List.cons u [])) A a b p

def reflT (u : Level) (A a : Expr) : Expr := mkApp2 (.const ``Eq.refl (List.cons u [])) A a

def transT (u : Level) (A a b c p q : Expr) : Expr := mkAppN (.const ``Eq.trans (List.cons u [])) #[A, a, b, c, p, q]

/-- The proof of `C[new, E]`, from `base : C[old, rfl]` and `E : new = old`, where `C` has the free variables `h` and `e : h = old`. -/
def subst (u : Level) (T old new E h e C base : Expr) : MetaM Expr := do
  let motive ← withLocalDeclD `h T fun h' => withLocalDeclD `e (eqT u T old h') fun e' =>
    mkLambdaFVars #[h', e'] (C.replaceFVars #[h, e] #[h', symmT u T old h' e'])
  return mkAppN (.const ``Eq.rec (List.cons .zero (List.cons u []))) #[T, old, motive, base, new, symmT u T new old E]

/-- What a run has added: the number of declarations, and the theorems about proofs. -/
structure Added where
  count : Nat := 0
  proofs : Array Name := #[]

/-- `v` with `h` for the constant `old`, where `e : h = old`. A proof with `old` in it or in its statement becomes a theorem about every such `h`, with a
name below `pre`. -/
partial def abstractConst (added : IO.Ref Added) (pre : Name) (lps : List Name) (u : Level) (T old h e : Expr) (v : Expr) : MetaM Expr := do
  let has (x : Expr) : Bool := (x.find? (· == old)).isSome
  let toH (x : Expr) : Expr := x.replace fun x => if x == old then some h else none
  let rec go (v : Expr) : MetaM Expr := do
    unless has v do return v
    Meta.transform v (pre := fun x => do
      if x.isSort || x.isLit || x.isFVar || x.isLambda || x.isForall || x.isConst then return .continue
      unless ← isProof x do return .continue
      let P ← instantiateMVars (← inferType x)
      unless has x || has P do return .continue
      let used := (← (collectFVars (collectFVars {} x) P).addDependencies).fvarIds.filter fun i => i != h.fvarId! && i != e.fvarId!
      let used := (← sortFVarIds used).map Expr.fvar
      let stmt := toH (← go (← mkForallFVars used P))
      let n := pre.str s!"_hydropus_proof_{(← added.get).count + 1}"
      added.modify fun a => { a with count := a.count + 1, proofs := a.proofs.push n }
      let proof ← subst u T old h e h e stmt (← mkLambdaFVars used x)
      add n lps (← mkForallFVars #[h, e] stmt) (← mkLambdaFVars #[h, e] proof) true
      let args ← used.filterM fun a => return !(← a.fvarId!.isLetVar)
      return .done (mkAppN (mkApp2 (.const n (params lps)) h e) args))
  return toH (← go v)

/-- The constants with a new version in `v`, each once. -/
def changing (m : NameMap New) (v : Expr) : List (Name × List Level) :=
  ((go v).run ({}, #[])).2.2.toList
where
  /-- the search -/
  go (e : Expr) : StateM (Std.HashSet Expr × Array (Name × List Level)) Unit := do
    if (← get).1.contains e then return
    modify fun (s, a) => (s.insert e, a)
    match e with
    | .const n us => if m.contains n && !(← get).2.contains (n, us) then modify fun (s, a) => (s, a.push (n, us))
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

/-- `v : A` with the new versions, another term `t` that is this by definition, and a proof of `t = orig`, where `orig` is `v` by definition; one
constant after the other. Each step has a definition `λ h, v[h]`, so the proof does not repeat `v`: the check of the environment takes a large literal
in a declaration for a variable, and would then compare it with the numeral in the value of `orig`. -/
def renew (added : IO.Ref Added) (m : NameMap New) (pre : Name) (lps : List Name) (A v orig : Expr) : MetaM (Expr × Expr × Expr) := do
  let w ← getLevel A
  let mut cur := v
  let mut term := orig
  let mut proof := reflT w A orig
  let mut first := true
  for (n, us) in changing m v do
    let some r := m.find? n | continue
    let old : Expr := .const n us
    let new : Expr := .const r.new us
    let E : Expr := .const r.eq us
    let T ← inferType old
    let u ← getLevel T
    let prev := term
    let (next, t, p) ← withLocalDeclD `h T fun h => withLocalDeclD `e (eqT u T h old) fun e => do
      let b ← abstractConst added pre lps u T old h e cur
      let next := b.replaceFVars #[h, e] #[new, E]
      let dep := b.containsFVar e.fvarId!
      let xs := if dep then #[h, e] else #[h]
      let n := pre.str s!"_hydropus_fn_{(← added.get).count + 1}"
      added.modify fun a => { a with count := a.count + 1 }
      add n lps (← mkForallFVars xs A) (← mkLambdaFVars xs b) false
      let fn : Expr := .const n (params lps)
      if dep then
        return (next, mkApp2 fn new E, ← subst u T old new E h e (eqT w A (mkApp2 fn h e) prev) (reflT w A prev))
      else return (next, .app fn new, mkAppN (.const ``congrArg (List.cons u (List.cons w []))) #[T, A, new, old, fn, E])
    proof := if first then p else transT w A t prev orig p proof
    first := false
    cur := next
    term := t
  return (cur, term, proof)

/-! ## The function with a value -/

/-- `f` is recursive, and Lean's kernel does not reduce a call of it to the body. -/
def unfoldable (env : Environment) (f : Name) : Bool :=
  (Middle.FrontProg.EqDef.recorded env f || Middle.FrontProg.EqDef.isPacked env f) &&
    (Middle.FrontProg.EqDef.packedIn env f).isNone && noReduction env.find? f

/-- What `addPairs` gives. -/
structure Pairs where
  /-- The function with a value, and the theorem `@g = @f`. -/
  new : New
  /-- The theorem `@f = F f`. The typed environment does not check its proof. -/
  unfold : Name
  /-- The theorems about the proofs in the body. -/
  proofs : List Name

/-- **The new version of a function `d`**: `N` unfoldings of the body, as pairs with the proof that they are `d`. `stmt` is `∀ xs, d xs = rhs`, and `eq`
proves it. `m` are the new versions of the functions that `rhs` calls. -/
def addPairs (m : NameMap New) (d : DefinitionVal) (stmt eq : Expr) (N : Nat) : MetaM Pairs := do
  let added ← IO.mkRef {}
  let lps := d.levelParams
  let us := params lps
  let T := d.type
  let u ← getLevel T
  let f : Expr := .const d.name us
  let n (s : String) : Name := d.name.str s
  -- the body `λ xs, rhs`, and `f = body`
  let (body, unfold, arity) ← forallTelescope stmt fun xs b => do
    let some (_, lhs, rhs) := b.eq? | throwError "its equation has another form"
    unless lhs == mkAppN f xs do throwError "its equation has another form"
    let mut p := mkAppN eq xs
    for x in xs.reverse do p ← mkFunExt (← mkLambdaFVars #[x] p)
    return (← mkLambdaFVars xs rhs, p, xs.size)
  add (n "_hydropus_body") lps T body false
  let body₀ : Expr := .const (n "_hydropus_body") us
  add (n "_hydropus_unfold") lps (eqT u T f body₀) unfold true
  let (body', t, p) ← renew added m d.name lps T body body₀
  -- `f` with all its arguments: a use without them would be η-expanded (`etaUses`), and the comparison of the two pairs goes through all unfoldings
  add (n "_hydropus_old") lps T (← forallBoundedTelescope T (some arity) fun xs _ => mkLambdaFVars xs (mkAppN f xs)) false
  let old : Expr := .const (n "_hydropus_old") us
  let base := transT u T t body₀ old p (symmT u T f body₀ (.const (n "_hydropus_unfold") us))
  let (new, eqn) := (n "_hydropus_new", n "_hydropus_eq")
  let (g, E) : Expr × Expr := (.const new us, .const eqn us)
  -- `F h e`, and `step h e : F h e = old`
  let F : Expr := .const (n "_hydropus_next") us
  let step : Expr := .const (n "_hydropus_step") us
  let own ← withLocalDeclD `h T fun h => withLocalDeclD `e (eqT u T h old) fun e => do
    let b ← abstractConst added d.name lps u T f h e body'
    add (n "_hydropus_next") lps (← mkForallFVars #[h, e] T) (← mkLambdaFVars #[h, e] b) false
    let C := eqT u T (mkApp2 F h e) old
    add (n "_hydropus_step") lps (← mkForallFVars #[h, e] C) (← mkLambdaFVars #[h, e] (← subst u T old h e h e C base)) false
    return b.replaceFVars #[h, e] #[g, E]
  let l := List.cons u []
  let pred : Expr := .lam `h T (eqT u T (.bvar 0) old) .default
  let sub := mkApp2 (.const ``Subtype l) T pred
  let mk (a q : Expr) : Expr := mkApp4 (.const ``Subtype.mk l) T pred a q
  let next ← withLocalDeclD `n (.const ``Nat []) fun k => withLocalDeclD `ih sub fun ih => do
    let h := mkApp3 (.const ``Subtype.val l) T pred ih
    let e := mkApp3 (.const ``Subtype.property l) T pred ih
    mkLambdaFVars #[k, ih] (mk (mkApp2 F h e) (mkApp2 step h e))
  let pairs := mkApp4 (.const ``Nat.rec (List.cons (← getLevel sub) [])) (.lam `n (.const ``Nat []) sub .default) (mk old (reflT u T old)) next
    (mkRawNatLit N)
  add (n "_hydropus_pair") lps sub pairs false
  let pair : Expr := .const (n "_hydropus_pair") us
  add new lps T (mkApp3 (.const ``Subtype.val l) T pred pair) false
  add eqn lps (eqT u T g f) (mkApp3 (.const ``Subtype.property l) T pred pair) false
  -- `g = f = F g E`, at the arguments
  let (stmt', proof) ← lambdaBoundedTelescope own arity fun xs rhs => do
    let lhs := mkAppN g xs
    let ty ← inferType lhs
    let mut p := transT u T g old (mkApp2 F g E) E (symmT u T (mkApp2 F g E) old (mkApp2 step g E))
    for x in xs do p ← mkCongrFun p x
    return (← mkForallFVars xs (eqT (← getLevel ty) ty lhs rhs), ← mkLambdaFVars xs p)
  add (.str new "eq_def") lps stmt' proof true
  modifyEnv (Middle.FrontProg.EqDef.etaCopyExt.tag · new)
  return ⟨⟨new, eqn⟩, n "_hydropus_unfold", (← added.get).proofs.toList⟩

end RCBDriver.Unfold
