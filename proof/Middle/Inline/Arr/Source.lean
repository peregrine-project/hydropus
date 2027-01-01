import Middle.ComposeK.Word.User
import Middle.Inline.Arr.ImplN
import Middle.Inline.Arr.KernelFront
import Middle.Inline.Arr.Unb
import Middle.Inline.Hyd.DriverFront
import Middle.Inline.Hyd.Fast.Text

/-!
# The source of the front `.kernel` for a program with primitive types

`sourceP e` is the source of the theorem for the closed term `e`, by `RCBDriver.sourceOf`, with these settings:

* the functions with an equation (`Eqs.lean`) are replaced;
* `pre` is `unfoldC`: an instance as that of `a[i]!`, and an `@[inline]` function as the loop over an array, are unfolded, as Lean's compiler does it.
  The functions with an equation stay as they are for the replacement;
* the operations on machine words have their Lean definitions under other names (`adapt`), as in `RCBDriver.wordStep`.

`boxP` is the λ□ program of a source, after `etaOps` and with a word as its number (`unbStageX`). An array and a byte array keep their constructors.
Nothing here is a theorem: the premises of the theorem are checks of the source (`Hyd/PrepCheck.lean`) and of the λ□ program (`boxChecksK`).
-/

open Lean Meta Erasure
open Middle.Word (isCopy renE renSrc swapOf wordB)

namespace Middle.Inline.Arr

/-- The functions that `unfoldC` leaves: operations of the front, and functions with an equation. -/
def staysP (env : Environment) (c : Name) : Bool :=
  (isExtern env c && RCBDriver.natOpName c) || env.contains (Middle.Inline.Hyd.Repl.implEqName c)

/-- The check of the typed environment (`kernelOpsL`) admits a program that declares `n`: it has an equation for the operation, or asks for none. -/
def eqnB (n : Name) : Bool :=
  n == ``Nat.ble || n == ``Nat.add || n == ``Nat.beq || EraseProof.MachineEnv.moreOps.contains n || (EraseProof.Machine.decOp? n).isSome ||
    (Pipeline.Spec.kernelOp? n).isNone

/-- The operations that the source reaches and that are compiled from their Lean definitions under another name: those on words, which have no function
on objects in the run-time system, and those on numbers for which the typed environment has no equation (`Nat.log2`). -/
def wordOpsP (env : Environment) (s : Middle.FrontProg.Closed.FrontSrc) : List Name :=
  s.names.filter fun n => RCBDriver.natOpName n && (!eqnB n || !RCBDriver.hasCode n && !RCBDriver.onNat env n) && !s.view.isExtern n &&
    match env.find? n with
    | some (.defnInfo _) => true
    | _ => false

/-- The user's program and the step with other names. -/
def renUserP (ρ : Name → Name) (u : Middle.Inline.Hyd.Prep.UserSource) : Middle.Inline.Hyd.Prep.UserSource where
  user := renSrc ρ u.user
  new n := (u.new (ρ n)).map (renE ρ)
  main := renE ρ u.main
  axioms := u.axioms.map ρ
  changed := u.changed.map ρ
  repl := u.repl.map fun (e₀, pf) => (renE ρ e₀, renE ρ pf)

/-- The view in which each theorem is an axiom. -/
def hideProofs (v : EnvView) : EnvView :=
  { v with find? := fun n => (v.find? n).map fun ci => match ci with
      | .thmInfo _ => Middle.Inline.Hyd.Prep.forget ci
      | ci => ci }

/-- The names that the compiled program reaches. A proof is erased, so what only the proof of a theorem mentions does not count: such a definition may be
an axiom if the typed environment refuses it (`hideable`), for example `Char.ofNatAux` in the message of a panic. -/
def liveNames (s : RCBDriver.Source) : NameSet := (RCBDriver.srcNames (hideProofs s.src.view) s.main).foldl (·.insert ·) {}

/-- **A definition that the compiled program does not reach keeps its value**, and so does one that is a type. The names of a source are those of the user's
term too, and a new value there is work for the check of the typed environment that nothing needs. -/
def onlyLive (s : RCBDriver.Source) : RCBDriver.Source :=
  let live : NameSet := liveNames s
  let isLive (n : Name) : Bool := live.contains ((Compiler.isUnsafeRecName? n).getD n) && !((s.user.view.find? n).any (Unfold.isKind ·.type))
  { s with new := fun n => if isLive n then s.new n else none, changed := s.changed.filter isLive }

/-- The view in which the definitions `l` are axioms. -/
def hideDefs (l : List Name) (v : EnvView) : EnvView :=
  { v with find? := fun n => (v.find? n).map fun ci => match ci with
      | .defnInfo _ => if l.contains n then Middle.Inline.Hyd.Prep.forget ci else ci
      | ci => ci }

/-- A string literal as Lean's kernel reads it: `String.ofList` of its characters. -/
def strLits (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .lit (.strVal s) => some (.app (mkConst ``String.ofList) (s.toList.foldr
      (fun c l => mkApp3 (mkConst ``List.cons (List.cons .zero .nil)) (mkConst ``Char) (.app (mkConst ``Char.ofNat) (.lit (.natVal c.toNat))) l)
      (.app (mkConst ``List.nil (List.cons .zero .nil)) (mkConst ``Char))))
  | _ => none

/-- The view with `strLits` in each term of each declaration, as `Hydropus.expandView` has it for the class: types, values, proofs and the rules of recursors. -/
def litView (v : EnvView) : EnvView :=
  { v with find? := fun n => (v.find? n).map fun ci => match ci with
      | .axiomInfo d => .axiomInfo { d with type := strLits d.type }
      | .defnInfo d => .defnInfo { d with type := strLits d.type, value := strLits d.value }
      | .thmInfo t => .thmInfo { t with type := strLits t.type, value := strLits t.value }
      | .opaqueInfo d => .opaqueInfo { d with type := strLits d.type, value := strLits d.value }
      | .quotInfo d => .quotInfo { d with type := strLits d.type }
      | .inductInfo d => .inductInfo { d with type := strLits d.type }
      | .ctorInfo d => .ctorInfo { d with type := strLits d.type }
      | .recInfo d => .recInfo { d with type := strLits d.type, rules := d.rules.map fun r => { r with rhs := strLits r.rhs } } }

/-- The type is an inductive type with arguments, after its Π-types. -/
def endsInd (env : Environment) : Lean.Expr → Bool
  | .forallE _ _ b _ => endsInd env b
  | t => match t.getAppFn with
    | .const c _ => (env.find? c matches some (.inductInfo _))
    | _ => false

/-- `Nat.casesOn` as `ImplN.natCases` where the type of the result does not end in an inductive type: the condition that `casesB` asks of a match on a
number, at a level that is no parameter. -/
def natCasesP (env : Environment) (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .app (.const ``Nat.casesOn us) m =>
    let good := (us matches [.param _]) || (match m with | .lam _ _ b _ => endsInd env b | _ => false)
    if good then none else some (.app (.const ``ImplN.natCases us) m)
  | _ => none

/-- A number as a sum and product of literals up to `machineMaxLiteral`: `frontChecksCB` refuses a larger one. -/
def splitLit (n : Nat) : Lean.Expr :=
  if h : n ≤ machineMaxLiteral then .lit (.natVal n) else
    mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) (splitLit (n / 4294967296)) (.lit (.natVal 4294967296))) (.lit (.natVal (n % 4294967296)))
termination_by n
decreasing_by simp only [machineMaxLiteral] at h; omega

/-- The literals above `machineMaxLiteral` of a term, as `RCBDriver.largeLits` (`Words.lean`, which needs a later pure-veir). -/
partial def largeLits (e : Lean.Expr) (s : Std.HashSet Nat) : Std.HashSet Nat :=
  match e.find? (fun | .lit (.natVal k) => machineMaxLiteral < k && !s.contains k | _ => false) with
  | some (.lit (.natVal k)) => largeLits e (s.insert k)
  | _ => s

/-- `splitLit` for each literal. -/
def splitLits (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .lit (.natVal n) => if n ≤ machineMaxLiteral then none else some (splitLit n)
  | _ => none

/-- The definition of each operation on numbers that has no function in the run-time system, in place of the operation: `Nat.pred`. `frontEndB` refuses
a program that mentions such an operation outside of the operations, also in the statement of a theorem. `Nat.sub` is defined by it, so it keeps its name. -/
def natStepP (find? : Name → Option ConstantInfo) (e : Lean.Expr) : Lean.Expr := e.replace fun
  | .const n .nil => if RCBDriver.natOpName n && !RCBDriver.hasCode n then
      match find? n with
      | some (.defnInfo d) => if d.type.getUsedConstants.all (· == ``Nat) then some d.value else none
      | _ => none
    else none
  | _ => none

/-- The view with `splitLits` in each definition and `natStepP` in the statement of each theorem. The typed environment has numbers as constructors, so it
cannot compare a large literal with the sum; it reads the user's program with the sum too. Lean's kernel computes that the literals and the statements
are equal to those of Lean (`sourcePAt` asks it). -/
def numView (v : EnvView) : EnvView :=
  { v with find? := fun n => (v.find? n).map fun ci => match ci with
      | .defnInfo d => .defnInfo { d with value := splitLits d.value }
      | .thmInfo t => .thmInfo { t with type := natStepP v.find? t.type }
      | ci => ci }

/-- `unfoldMatchers` where the result is equal to `e` by definition. It is not for a `match` on a variable with a case for the other constructors: there the
equation needs a proof by cases. Such a function would keep its old value, and all that it calls would have no replacement. So its `match` stays a call,
whose cases are functions. A term with free variables is not asked about. -/
def matchersP (env : Environment) (e : Lean.Expr) : Lean.Expr :=
  let e' := Middle.Inline.Hyd.LazyArgs.unfoldMatchers env e
  if e' == e then e else match Kernel.isDefEq env {} e e' with
    | .ok false => e
    | _ => e'

/-- The source, with the string literals of the user's program as in `strLits` if `lits`. -/
def sourcePAt (lits : Bool) (e : Lean.Expr) (defs : List Name) : MetaM RCBDriver.Source := do
  let env ← getEnv
  let cases := prims.filterMap fun p => (Middle.Inline.Hyd.Repl.equationOf env (fun _ => false) {} p.cases).map (·.1)
  let own := (primImpls ++ prims.map (·.make) ++ cases).filterMap fun f => (env.find? f).bind (·.value?)
  -- the functions of the interface keep their access to the field of a primitive type
  let ownStays (c : Name) : Bool := staysP env c && !primOpens.contains c && !prims.any (·.make == c)
  let make (x : Lean.Expr) : Lean.Expr := x.replace fun
    | .const c us => (prims.find? (·.ctor == c)).map fun p => .const p.make us
    | _ => none
  let pre (x : Lean.Expr) :=
    let isOwn := own.contains x
    let x := betaAtoms (matchersP env (unfoldC env (if isOwn then ownStays else staysP env)
      (if isOwn then x else splitLits (natStepP env.find? x))))
    if isOwn then x else strLits (make (natCasesP env x))
  let view (v : EnvView) :=
    let v := numView (hideDefs defs (RCBDriver.withBodies RCBDriver.natExternView v))
    let v := { v with isExtern := fun n => v.isExtern n && eqnB n }
    if lits then litView v else v
  let adapt (_ : Lean.Expr) (_ : Option (Lean.Expr × Lean.Expr)) (_ : List Name) (s : RCBDriver.Source) : MetaM RCBDriver.Source := do
    let env ← getEnv
    let large := s.user.names.foldl (fun l n => match env.find? n with
      | some (.defnInfo d) => largeLits d.value l
      | _ => l) (largeLits e {})
    for k in large do
      unless ← kernelDefEq List.nil List.nil (.lit (.natVal k)) (splitLit k) `lit do
        throwError "the literal {k} is not equal by definition to its digits"
    for n in s.user.names do
      if let some (.thmInfo t) := env.find? n then
        let type := natStepP env.find? t.type
        unless type == t.type do
          unless ← kernelDefEq t.levelParams List.nil t.type type `pred do throwError "the statement of {n} is not equal by definition to the new one"
    let hidden := s.user.names.filter fun n => defs.contains n && env.find? n matches some (.defnInfo _)
    let s := onlyLive { s with axioms := s.axioms ++ hidden }
    if (wordOpsP env s.src).isEmpty then return s
    let words := wordOpsP env s.src
    if wordB words s.user then return { s with toUserSource := renUserP (swapOf words) s.toUserSource, words, own? := some s.user }
    return s
  RCBDriver.sourceOf (if lits then strLits e else e) view (repls := true) (adapt := adapt) (pre := pre) (unfolds := unfoldsC env ownStays)
    (stay := ofInterface) (uniform := true)

/-- **The source for a program with primitive types.** The definitions `defs` are axioms, and `UserSource.axioms` lists those that the program has. If the
compiled program builds a string from its characters, the user's program has its string literals in this form too (`litView`), since the typed environment
has no literals of strings. In another program a literal is the message of a panic, and it is an axiom (`Prep.messageName`). -/
def sourceP (e : Lean.Expr) (defs : List Name := List.nil) : MetaM RCBDriver.Source := do
  let s ← sourcePAt false e defs
  if (implNames ``String.ofList).any (liveNames s).contains then withCurrHeartbeats <| sourcePAt true e defs else return s

/-- The primitive types keep their constructors. -/
def keepP (i : InductiveId) : Bool := primTypes.any fun n => i.mutualBlockName == mutualBlockKername [n]

/-- The stage for a program that computes with words: a word is its number. The λ□ program decides, as in `Middle.Word.stageFor`. -/
def stageP : Middle.Word.Stage := (unbStageX keepP).when Middle.Word.hasCopies

/-- **The λ□ program of a source.** -/
def boxP (s : Middle.FrontProg.Closed.FrontSrc) : Except EraseError Pipeline.Spec.LProg :=
  (EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e).map fun L => stageP.f (Middle.EtaOps.etaOps L)

end Middle.Inline.Arr
