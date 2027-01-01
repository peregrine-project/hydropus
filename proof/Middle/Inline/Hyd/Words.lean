import Middle.ComposeK.Word.User
import Middle.ComposeK.PrimP1.DivParts
import Middle.Inline.Hyd.DriverFront
import Middle.Inline.Hyd.Fast.Text

/-!
# The source of the theorem for a program with machine words

The kernel table `AsmNat.natOps` has the operations on `UInt64`, …, but the run-time system has no function for them, so the compiler has to
use their Lean definitions. The front asks that an operation of the table has no body (`RealisedAxV`). `sourceW` therefore **renames** each
such operation of the program: `UInt64.add` becomes `Hyd.byDef.UInt64.add`, everywhere (`Middle.Word.renSrc`). `Hydropus.compile_correct_words` is
the theorem about the renamed source: it speaks about the user's own term and declarations (`Source.own?`).

A literal above `2 ^ 62 - 1` in a type or a value that the front reads is written as its digits (`natLimbSplit`), as the front does it later. Lean's kernel checks that
this is equal to the literal by definition. It is a step of the kind of the other changes of `sourceOf` (`LazyArgs.front_step`).

**Theorems.** The Lean definitions reach theorems of the library that the generator of the typed
environment can not type. The parameter `thms` says how a declaration that is no definition enters the source. **Its default changes nothing**, and
the check of the environment then refuses such a program. The tests give `DivM.axOf` (each theorem becomes an axiom with its statement); that
does not check the theorems, so the command must not use it.

For a program that reaches no such operation `sourceW` is `sourceOf`. The only theorem in this file is `runKS_csimp`, for the speed of the command.
-/

open Lean Meta Erasure
open Middle.Word (copyName isCopy stageFor renE renSrc swapOf wordB)

namespace Middle.Inline.Hyd.Fast

/-- `runKS` with the fast stages, as `runKEF`. -/
def runKSF (st : Middle.Word.Stage) (n₀ : Nat) (s : Middle.FrontProg.Closed.FrontSrc) (o : Middle.Red.BoxOpts) :
    Option (Array (Lean.Compiler.LCNF.Decl .impure)) :=
  match EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e with
  | .ok L => tailRun n₀ o (st.f (Middle.EtaOps.etaOps L))
  | .error _ => none

@[csimp] theorem runKS_csimp : @Middle.Word.runKS = @runKSF := by
  funext st n₀ s o; simp only [runKSF, tailRun_eq]; rfl

end Middle.Inline.Hyd.Fast

namespace RCBDriver

/-- `e` with split literals. -/
def splitLits (e : Lean.Expr) : Lean.Expr :=
  e.replace fun e => match e with
    | .lit (.natVal k) => if k ≤ machineMaxLiteral then none else some (natLimbSplit k)
    | _ => none

/-- `f` at each term of a declaration that the front can read: its type, the value of a definition, and the right sides of the rules of a recursor. A proof
stays as it is. -/
def mapTerms (f : Lean.Expr → Lean.Expr) : ConstantInfo → ConstantInfo
  | .axiomInfo d => .axiomInfo { d with type := f d.type }
  | .defnInfo d => .defnInfo { d with type := f d.type, value := f d.value }
  | .thmInfo d => .thmInfo { d with type := f d.type }
  | .opaqueInfo d => .opaqueInfo { d with type := f d.type, value := f d.value }
  | .quotInfo d => .quotInfo { d with type := f d.type }
  | .inductInfo d => .inductInfo { d with type := f d.type }
  | .ctorInfo d => .ctorInfo { d with type := f d.type }
  | .recInfo d => .recInfo { d with type := f d.type, rules := d.rules.map fun r => { r with rhs := f r.rhs } }

/-- The terms that `mapTerms` changes. -/
def termsOf : ConstantInfo → List Lean.Expr
  | .defnInfo d => [d.type, d.value]
  | .thmInfo d => [d.type]
  | .opaqueInfo d => [d.type, d.value]
  | .recInfo d => d.type :: d.rules.map (·.rhs)
  | .axiomInfo d => [d.type]
  | .quotInfo d => [d.type]
  | .inductInfo d => [d.type]
  | .ctorInfo d => [d.type]

/-- The names that `e` reaches in `v` without the proofs of theorems: what the front reads of the program, or more. -/
partial def readNames (v : EnvView) (e : Lean.Expr) : NameSet :=
  let rec go (seen : NameSet) : List Name → NameSet
    | .nil => seen
    | n :: todo => if seen.contains n then go seen todo else
      let seen := seen.insert n
      match v.find? n with
      | none => go seen todo
      | some ci =>
        let more : List Name := match ci with
          | .defnInfo _ => List.cons (Compiler.mkUnsafeRecName n) List.nil
          | .inductInfo d => List.cons (mkRecName n) d.ctors
          | .ctorInfo d => List.cons d.induct List.nil
          | .recInfo d => d.all
          | _ => List.nil
        go seen (more ++ (termsOf ci).flatMap (·.getUsedConstants.toList) ++ todo)
  go {} e.getUsedConstants.toList

/-- The declarations of the view of a program with words: split literals in the terms that the front reads from `e`, and `thms` for what is no definition.
The fragment of the front has no literal above `machineMaxLiteral` in such a term, and the statement of a theorem is one if a definition mentions the
theorem. A theorem that only proofs mention stays as it is: the check of `x < 2 ^ 64` against a bound in digits can take a minute. -/
def wordView (thms : ConstantInfo → ConstantInfo) (viewOf : EnvView → EnvView) (e : Lean.Expr) (v : EnvView) : EnvView :=
  let v := viewOf v
  let reads := readNames v e
  { v with find? := fun n => (v.find? n).map fun ci =>
      let ci' := if ci matches .defnInfo _ then ci else thms ci
      if ci matches .thmInfo _ && !reads.contains n then ci' else mapTerms splitLits ci' }

/-- The operations on words that the source reaches through their Lean definitions. -/
def wordOps (env : Environment) (s : Middle.FrontProg.Closed.FrontSrc) : List Name :=
  s.names.filter fun n => natOpName n && !hasCode n && !onNat env n && !s.view.isExtern n && match env.find? n with
    | some (.defnInfo _) => true
    | _ => false

/-- The large literals of a term. -/
partial def largeLits (e : Lean.Expr) (s : Std.HashSet Nat) : Std.HashSet Nat :=
  let hit := e.find? fun e => match e with
    | .lit (.natVal k) => machineMaxLiteral < k && !s.contains k
    | _ => false
  match hit with
  | some (.lit (.natVal k)) => largeLits e (s.insert k)
  | _ => s

open PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink in
/-- The compiler of the theorem gives a program for the source, and this calls only functions that it has or that the run-time system has. -/
def compiles (s : Middle.FrontProg.Closed.FrontSrc) : Bool :=
  match Middle.Word.runKS (stageFor s) 3 s with
  | none => false
  | some ds =>
    let S := Middle.RouteRR.RcR.srcDs (({} : Middle.Inline.Hyd.Route).ds ds)
    (bsOf (reachD LcnfProof.PassB.mainName S) S).all hasCode

/-- The user's program and the step with other names. -/
def renUser (ρ : Name → Name) (u : Middle.Inline.Hyd.Prep.UserSource) : Middle.Inline.Hyd.Prep.UserSource where
  user := renSrc ρ u.user
  new n := (u.new (ρ n)).map (renE ρ)
  main := renE ρ u.main
  axioms := u.axioms.map ρ
  changed := u.changed.map ρ
  repl := u.repl.map fun (e₀, pf) => (renE ρ e₀, renE ρ pf)

/-- **The argument `adapt` of `sourceOf` for machine words**: the renamed source, if the program `s` reaches operations on words and the renamed
source compiles; else `s`. -/
def wordStep (viewOf : EnvView → EnvView) (panics macros : Bool) (thms : ConstantInfo → ConstantInfo) (e : Lean.Expr)
    (repl : Option (Lean.Expr × Lean.Expr)) (assumed : List Name) (s : Source) : MetaM Source := do
  let env ← getEnv
  if (wordOps env s.src).isEmpty then return s
  let lits := s.src.names.foldl (fun l n => match env.find? n with
    | some ci => (termsOf ci).foldl (fun l e => largeLits e l) l
    | none => l) (largeLits e {})
  for k in lits do
    unless ← kernelDefEq List.nil List.nil (.lit (.natVal k)) (natLimbSplit k) `lit do return s
  for viewOf in [viewOf, withBodies viewOf] do
    let w ← sourceAt (splitLits e) (wordView thms viewOf e) panics macros repl assumed
    let words := wordOps env w.src
    let u := renUser (swapOf words) w.toUserSource
    if wordB words w.user && compiles u.src then return { w with toUserSource := u, words, own? := some w.user }
  return s

/-- **The source of the theorem for a closed term, also with machine words.** Where the renamed source does not compile, it is the one of
`sourceOf`. If it compiles only without the replacements (`repls`), it is the one without them, and `Source.refused` says so. `unfold`: the number of
unfoldings, as for `sourceOf`. `thms`: how a theorem enters the source; the default leaves it as it is. The functions `stay` are not replaced. -/
def sourceW (e : Lean.Expr) (viewOf : EnvView → EnvView := id) (panics : Bool := true) (macros : Bool := true) (repls : Bool := false)
    (thms : ConstantInfo → ConstantInfo := id) (unfold : Nat := 0) (stay : Name → Bool := fun _ => false) : MetaM Source := do
  let adapt := wordStep viewOf panics macros thms
  let s ← sourceOf e viewOf panics macros repls adapt unfold (stay := stay)
  if s.repl.isNone || !s.words.isEmpty || (wordOps (s.replEnv.getD (← getEnv)) s.src).isEmpty then return s
  let s' ← sourceOf e viewOf panics macros false adapt unfold (stay := stay)
  if s'.words.isEmpty then return s
  return { s' with
    refused := s.refused ++ s.replaced.map fun (f, g) => (f, g, "with it the program with machine words does not compile")
    stays := s.stays }

end RCBDriver
