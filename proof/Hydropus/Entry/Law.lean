import Hydropus.Entry.Codec

/-!
# Reading a value gives back the one that was written

`Codec.lean` makes the conversions of each type. This file makes the proofs about them, which Lean's kernel checks:

* for each type `A` of an argument: `decOf A (encOf A x) = some x` for **every** `x : A`;
* **`lawOf`**, for a program `f : A₁ → … → Aₙ → B` and the function `g` on trees that is compiled:

  `∀ a₁ … aₙ, g [encOf Aₙ aₙ, …, encOf A₁ a₁] = some (encOf B (f a₁ … aₙ))`

With `law_trace` this says that **in Lean** the program, at the words of `a₁ … aₙ`, writes the words of `f a₁ … aₙ`. `entry_correct` says that the module does what the
prepared program does in the typed environment (`SrcNum p'`). No theorem joins the two: that the prepared program has these numbers is a premise.

**One proof for all types.** The types of a block (a mutual or nested declaration) are proved together, by induction on the bound of the recursion. A value is a
constructor at fields. There both conversions compute, and what is left are the reading of each field, by the induction hypothesis or the law of the type of the field,
and the decision of each proof, which holds. There is no case for a type or a library function here.
-/

open Lean Meta Elab Tactic

namespace Hydropus.Entry

/-! The proofs are made in the user's environment, which imports `Hydropus.Entry.Val` and need not import this file (the shell tool). So they use only tactics of
Lean, and the lemmas about `Val.size` are in `Val.lean`. -/

/-- Closes the main goal, that a field in the list of fields of `h` is not larger than the bound in `h`. -/
private def fieldSize (h : Ident) : TermElabM (TSyntax `tactic) :=
  `(tactic| · repeat (first | exact size_head $h | replace $h := size_tail $h))

/-- Computes the left side of the goal up to the next conversion or decision. It closes the goal if the two sides are then the same, so the last step of a proof is
`all_goals rfl`. -/
private def computeLeft : TermElabM (TSyntax `tactic) := `(tactic| with_reducible conv => lhs; whnf)

private def ids (ns : Array Name) : Array Ident := ns.map mkIdent

/-- The theorem `n : ty`, by the tactic. -/
private def prove (n : Name) (ty : Lean.Expr) (tac : TSyntax `tactic) : TermElabM Unit := do
  let ty ← instantiateMVars ty
  -- an error in a tactic is a message, and leaves `sorry` in the term
  let before ← Core.getMessageLog
  Core.setMessageLog {}
  let e ← try
      let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType (← `(by $tac:tactic)) (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      let errors := (← Core.getMessageLog).toList.filter (·.severity == .error)
      if let some m := errors.head? then throwError "the law{indentExpr ty}\nis not proved: {m.data}"
      instantiateMVars e
    finally Core.setMessageLog before
  if e.hasSorry then throwError "the law{indentExpr ty}\nis not proved"
  addDecl <| .thmDecl { name := n, levelParams := List.nil, type := ty, value := e }

/-- What is known of a conversion: its law, and whether it has a bound. -/
private abbrev Laws := Array (Name × Bool)

/-- One step for a field: rewrites with a law that applies, or decides a proof by the hypothesis. `own` are the induction hypotheses, `h` the bound of the fields. -/
private def fieldStep (laws : Laws) (own : Array Ident) (h : Ident) : TermElabM (TSyntax `tactic) := do
  let mut alts : Array (TSyntax `tactic) := #[]
  let (size, left) := (← fieldSize h, ← computeLeft)
  for i in own do
    alts := alts.push (← `(tactic| (rewrite [$i:ident]; rotate_left; ($size:tactic); $left:tactic)))
  for (n, bounded) in laws do
    alts := alts.push <| ← if bounded then `(tactic| (rewrite [$(mkIdent n):ident]; rotate_left; exact Nat.le_refl _; $left:tactic))
      else `(tactic| (rewrite [$(mkIdent n):ident]; $left:tactic))
  alts := alts.push (← `(tactic| (rewrite [dite_eq_left]; rotate_left; assumption; $left:tactic)))
  `(tactic| first $[| $alts:tactic]*)

/-- `decOf (encOf x) = some x` for the types of a block, as one theorem for each. -/
private def blockLaw (laws : Laws) (bounded : Bool) (es : Array (Lean.Expr × Name)) (encs : Array Name) : GenM Laws := do
  let names := es.map fun e => e.2.appendAfter "_law"
  -- `∀ xs (x : T), size (enc x) ≤ k → dec xs k (enc xs x) = some x`
  let claim (k? : Option Lean.Expr) (e : Lean.Expr × Name) : GenM Lean.Expr := ExceptT.mk <| lambdaTelescope e.1 fun xs T =>
    withLocalDeclD `x T fun x => ExceptT.run do
      let v ← encOf T x
      let f := mkAppN (mkConst e.2) xs
      let some' ← mkAppM ``Option.some (Array.singleton x)
      let c ← match k? with
        | none => mkEq (.app f v) some'
        | some k => do
          let e ← mkEq (mkApp2 f k v) some'
          mkArrow (← mkAppM ``LE.le #[.app (mkConst ``Val.size) v, k]) e
      mkForallFVars (xs.push x) c
  let decs := es.map (·.2)
  let unfold : Array (TSyntax `tactic) ← (decs.zip encs).mapM fun (d, e) => do
    `(tactic| rewrite [$(mkIdent (d ++ `eq_def)):ident, $(mkIdent (e ++ `eq_def)):ident])
  let x := mkIdent `x
  let h := mkIdent `h
  let left ← computeLeft
  if !bounded then
    for ((e, n), u) in (es.zip names).zip unfold do
      let s ← fieldStep laws #[] h
      prove n (← claim none e) (← `(tactic| (intros; rename_i $x:ident; cases $x:ident <;> ($u:tactic; $left:tactic; (repeat $s:tactic); all_goals rfl))))
    return laws ++ names.map (·, false)
  -- the conjunction of the claims at `k`, by induction on `k`
  let all ← ExceptT.mk <| withLocalDeclD `k (mkConst ``Nat) fun k => ExceptT.run do
    let cs ← es.mapM (claim (some k))
    let c := cs.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) cs.back!
    mkForallFVars (Array.singleton k) c
  let block := names[0]!.appendAfter "s"
  let own := (Array.range es.size).map fun i => mkIdent (.mkSimple s!"ih{i}")
  let s ← fieldStep laws own h
  let ih := mkIdent `ih
  let part (p : Term) (i : Nat) : GenM Term := do
    let mut p := p
    for _ in [0:i] do p ← `(And.right $p)
    if i + 1 < es.size then `(And.left $p) else return p
  let splitIh ← own.mapIdxM fun i n => do `(tactic| have $n:ident := $(← part ih i))
  let holes ← es.mapM fun _ => `(term| ?_)
  let split ← if es.size == 1 then `(tactic| skip) else `(tactic| refine ⟨$holes,*⟩)
  let ones ← (unfold.zip encs).mapM fun (u, e) => do `(tactic| (
    intros
    rename_i $x:ident $h:ident
    cases $x:ident <;> (
      rewrite [$(mkIdent (e ++ `eq_def)):ident] at $h:ident
      replace $h := size_field $h
      $u:tactic
      $left:tactic
      (repeat $s:tactic)
      all_goals rfl)))
  let goals ← ones.mapM fun o => `(tactic| · $o:tactic)
  prove block all (← `(tactic| (
    intro k
    induction k with
    | zero =>
      $split:tactic
      all_goals (intros; rename_i $h:ident; exact absurd $h (Nat.not_le_of_gt (Val.size_pos _)))
    | succ k $ih =>
      $[$splitIh:tactic]*
      $split:tactic
      $[$goals:tactic]*)))
  for h : i in [0:es.size] do
    let p ← part (← `($(mkIdent block) _)) i
    let ty ← ExceptT.mk <| withLocalDeclD `k (mkConst ``Nat) fun k => ExceptT.run do mkForallFVars (Array.singleton k) (← claim (some k) es[i])
    prove names[i]! ty (← `(tactic| (intro k; exact $p)))
  return laws ++ names.map (·, true)

/-- **The laws of the programs `fs`** (see above), as theorems in the environment. The result is their names. `g` is the function on trees of `c`. Each program comes with
its number of arguments and what the stack has above them: nothing, or the number of the function for a library. The error says at which step no proof was
found; it is a limit of this file and no statement that the law is false. -/
def lawsOf (c : Compiled) (fs : List (Lean.Expr × Nat × List Lean.Expr)) : TermElabM (Except MessageData (List Name)) := do
  let some g := c.g? | return .ok List.nil -- a closed value: nothing is read
  let go : GenM (List Name) := do
    let mut laws : Laws := #[]
    for (bounded, es) in c.defs.blocks do
      -- the conversions to trees of the same types
      let encs ← es.mapM fun e => ExceptT.mk <| lambdaTelescope e.1 fun _ T => withLocalDeclD `x T fun x => ExceptT.run do
        return (← encOf T x).getAppFn.constName!
      laws ← blockLaw laws bounded es encs
    let tac ← fieldStep laws #[] (mkIdent `h)
    fs.mapM fun (f, n, above) => do
      let ty ← ExceptT.mk <| forallBoundedTelescope (← inferType f) n fun as r => ExceptT.run do
        let vs ← as.mapM fun a => do encOf (← inferType a) a
        let st ← mkListLit (mkConst ``Val) (above ++ vs.toList.reverse)
        let v ← encOf r (mkAppN f as).headBeta
        mkForallFVars as (← mkEq (.app g st) (← mkAppM ``Option.some (Array.singleton v)))
      let name ← mkAuxDeclName `hydropus_law
      prove name ty (← `(tactic| (intros; $(← computeLeft):tactic; (repeat $tac:tactic); all_goals rfl)))
      return name
  try match ← go.run.run' c.defs with
    | .ok ns => return .ok ns
    | .error r => return .error r.text
  catch e => return .error e.toMessageData

/-- The law of a program. -/
def lawOf (f : Lean.Expr) (c : Compiled) : TermElabM (Except MessageData (List Name)) :=
  lawsOf c (List.cons (f, c.sig.args.length, List.nil) List.nil)

/-- The laws of the functions of a library: `g (.num k :: …)` for the function number `k`. -/
def libraryLaws (c : Compiled) (fs : List (Lean.Expr × Signature)) : TermElabM (Except MessageData (List Name)) :=
  lawsOf c <| fs.zipIdx.map fun ((f, s), k) => (f, s.args.length, List.cons (.app (mkConst ``Val.num) (mkRawNatLit k)) List.nil)

end Hydropus.Entry
