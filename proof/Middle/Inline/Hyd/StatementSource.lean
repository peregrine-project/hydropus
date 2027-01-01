import Middle.ComposeK.Word.User
import Middle.Inline.Hyd.DriverFront
import Middle.Inline.Hyd.Statement

/-!
# The rule of `Statement.lean` for a source of the driver

The command applies it to the source of each program of the front `.kernel`, with and without primitive types.
-/

open Lean
open Middle.FrontProg.Closed

namespace RCBDriver

/-- **The source `o` by the rule of `Middle/Inline/Hyd/Statement.lean`**: a theorem whose proof the typed environment refuses enters by its statement, and an
inductive proposition that it refuses by the types of its constants. They are in `Source.assumed`. An error is the first refused declaration that the
program needs besides its proofs, with the names of all of them. For a program with machine words the axioms are chosen in `user` and made in `own?`, and
`user` is the renaming of this program, as `compile_correct_words` asks. `skip`: theorems of `user` that enter by their statement without a try. -/
def Source.byStatement (o : Source) (fuel : Option Nat) (skip : NameSet := {}) : Except (String × List Name) Source :=
  let r := Middle.Inline.Hyd.Statement.byStatement fuel o.toUserSource skip
  match r.refused with
  | some w => .error (w, r.bad)
  | none =>
    if r.axs.isEmpty then .ok o else
    let assumed := (o.assumed ++ r.axs).eraseDups
    match o.own? with
    | none => .ok { o with toUserSource := r.source, assumed }
    | some s =>
      let ρ := Middle.Word.swapOf o.words
      let s : FrontSrc := { s with names := r.source.user.names.map ρ, view := Middle.Inline.Hyd.Prep.hideDecls (r.axs.map ρ) s.view (r.plain.map ρ) }
      .ok { o with toUserSource := { r.source with user := Middle.Word.renSrc ρ s }, own? := some s, assumed }

/-! ## The names in the messages -/

/-- What is assumed, for the lists of a command: an axiom by its own name, or a theorem with the name of the axiom that is its proof in the program of the theorem. -/
abbrev Assumption : Type := Name × Option Name

/-- The axiom `a` of the program with the view `v`, by the name of the theorem that it proves, if there is one (`Prep.hideThm`). -/
def assumptionOf (v : Erasure.EnvView) (a : Name) : Assumption :=
  if Middle.Inline.Hyd.Prep.statedBy? v a.getPrefix == some a then (a.getPrefix, some a) else (a, none)

/-- The theorems and inductive types that the source has by their statement (`Source.assumed`). -/
def Source.assumptions (o : Source) : List Assumption := o.assumed.map fun n => (n, Middle.Inline.Hyd.Prep.statedBy? o.user.view n)

/-- An assumption in a message. `name`: how the message writes a name. -/
def Assumption.show (x : Assumption) (name : Name → String := fun n => s!"`{n}`") : String := match x with
  | (n, none) => name n
  | (n, some a) => s!"{name n} (as the axiom {name a})"

end RCBDriver
