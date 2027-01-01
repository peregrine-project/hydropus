import Middle.Inline.Arr.KernelEnd
import Middle.Inline.Hyd.StatementSource

/-!
# The source for the theorem, for a program with primitive types

Theorems and inductive propositions that the typed environment refuses enter by their statement, by the rule for all programs
(`RCBDriver.Source.byStatement`, `Hyd/Statement.lean`).

**Definitions.** Beside them a program with primitive types can have a *definition* that the typed environment refuses and that the compiled program does
not reach: a function on arrays that a theorem replaces by another one is in the user's term only. `sourceCheckedP` makes such a definition an axiom. A
definition that is compiled, or whose copy with replacements is, keeps its value, for without it the theorem would say nothing.

`UserSource.axioms` lists all these axioms, and the theorem is about the program with them. The compiled code does not depend on them. Nothing here is a
theorem: the check `srcChecksB` decides.
-/

open Lean Meta

namespace Middle.Inline.Arr

/-- Has the term a numeral that the typed environment does not read? -/
def big (e : Lean.Expr) : Bool := (e.find? fun | .lit (.natVal n) => n > EraseProof.ProgModel.SlowD.litReadMax | _ => false).isSome

/-- For each declaration that `f` uses: does it need such a numeral in its type, its value or those of the declarations that it uses?
`UInt32.size` is one: the check of `UInt32.ofNatLT` would compare it with `2 ^ 32`. -/
partial def needsBig (find? : Name → Option ConstantInfo) (m : NameMap Bool) (f : Name) : NameMap Bool :=
  if m.contains f then m else
  match find? f with
  | none => m.insert f false
  | some ci =>
    let es := List.cons ci.type (match ci with | .defnInfo d => List.cons d.value .nil | .thmInfo t => List.cons t.value .nil | _ => .nil)
    let cs := es.flatMap (·.getUsedConstants.toList)
    let m := cs.foldl (needsBig find?) (m.insert f false)
    m.insert f (es.any big || cs.any fun c => (m.find? c).getD false)

/-- The definitions that have a replacement and that the compiled program does not reach, if the typed environment cannot check them (`needsBig`). -/
def bigP (s : RCBDriver.Source) : List Name :=
  let live := liveNames s
  let back := Middle.Word.swapOf s.words
  let old := (s.replaced.map (·.1)).filter fun f => !live.contains (back f)
  let m := (old.map back).foldl (needsBig s.user.view.find?) {}
  old.filter fun f => (m.find? (back f)).getD false

/-- For each definition that `f` uses: does its unfolding, and so on, bring a numeral that the typed environment does not read? -/
partial def unfoldsBig (find? : Name → Option ConstantInfo) (m : NameMap Bool) (f : Name) : NameMap Bool :=
  if m.contains f then m else
  match find? f with
  | some (.defnInfo d) =>
    let cs := d.value.getUsedConstants
    let m := cs.foldl (unfoldsBig find?) (m.insert f false)
    m.insert f (big d.value || cs.any fun c => (m.find? c).getD false)
  | _ => m.insert f false

/-- **The proofs that are not tried**: the check of the proof itself can meet a numeral that the typed environment does not read, in the statement, in the
proof, or in a definition that they unfold to. The proofs of the theorems that it mentions do not count, for a comparison does not unfold them. The fuel does not
bound the time of such a check: it counts calls, and a call takes time in proportion to the numeral. `ImplW.lt64` (`Nat.mod n size64 < 2 ^ 64`) is one. -/
def unreadProofs (s : RCBDriver.Source) : NameSet :=
  let find? := s.user.view.find?
  let step (st : NameMap Bool × NameSet) (n : Name) : NameMap Bool × NameSet := match find? n with
    | some (.thmInfo t) =>
      let cs := t.type.getUsedConstants ++ t.value.getUsedConstants
      let m := cs.foldl (unfoldsBig find?) st.1
      (m, if big t.type || big t.value || cs.any fun c => (m.find? c).getD false then st.2.insert n else st.2)
    | _ => st
  (s.user.names.foldl step ({}, {})).2

/-- The definitions among the refused declarations `bad` that can be axioms: the compiled program reaches neither them nor a copy of them, and they mention
no other refused definition or type. A definition that is refused since it mentions one keeps its value, if the check accepts it in the next round. -/
def hideable (s : RCBDriver.Source) (bad : List Name) : List Name :=
  let find? := s.user.view.find?
  let live := liveNames s
  let bad := bad.filter fun n => !(find? n matches some (.thmInfo _))
  let copied (n : Name) : Bool := (find? (.str n "_repl")).isSome
  let uses (n : Name) : List Name := match find? n with
    | some ci => (ci.type.getUsedConstants ++ ((ci.value?).map (·.getUsedConstants)).getD #[]).toList
    | none => List.nil
  bad.filter fun n => (find? n matches some (.defnInfo _)) && !live.contains n && !copied n && !(uses n).any fun m => m != n && bad.contains m

/-- What the check of the typed environment says of a source: fuels at which it accepts, or why it refuses. -/
abbrev EnvAns (s : RCBDriver.Source) : Type := Except String { fs : List Nat // envB' fs s.toUserSource = true }

/-- The check at the fuels `fs`. -/
def envAns (s : RCBDriver.Source) (fs : List Nat) : EnvAns s :=
  match h : envOf fs s.toUserSource with
  | .ok _ => .ok ⟨fs, by unfold envB'; rw [h]; rfl⟩
  | .error m => .error m

/-- The user's program of the source is the one with the user's names, `own?`, after the renaming of the operations on words. -/
def OwnOK (s : RCBDriver.Source) : Prop := ∀ o, s.own? = some o → s.user = Middle.Word.renSrc (Middle.Word.swapOf s.words) o

/-- The source with its user's program made from `own?`. `sourceP` has made it in the same way, so nothing changes; here it is so by definition. -/
def ownS (s : RCBDriver.Source) : { s : RCBDriver.Source // OwnOK s } :=
  match h : s.own? with
  | none => ⟨s, fun o ho => by rw [h] at ho; cases ho⟩
  | some o => ⟨{ s with user := Middle.Word.renSrc (Middle.Word.swapOf s.words) o }, fun o' ho => by
      have : o = o' := Option.some.inj (h.symm.trans ho)
      subst this
      rfl⟩

/-- A source, with what the typed environment says of it. -/
structure CheckedSource where
  src : RCBDriver.Source
  own : OwnOK src
  env : EnvAns src

/-- **The source of the term `e` with its axioms, and what the typed environment says of it.** `fuel` is the option `envFuel`. The definitions `defs` are
axioms. Each round adds those of `bigP` or of `hideable`, until the rule accepts the program or no more definition can be an axiom. `s?` is `sourceP e defs`, if the
caller has it: for a program with strings it takes 10 s. The check is made on the source itself, so the result does not rest on this. -/
def sourceCheckedP (e : Lean.Expr) (fuel : Option Nat := none) (rounds : Nat := 8) (defs : List Name := List.nil) (s? : Option RCBDriver.Source := none) :
    MetaM CheckedSource := do
  let s ← match s? with
    | some s => pure s
    | none => withCurrHeartbeats <| sourceP e defs
  let refused (w : String) : CheckedSource := let ⟨s, hs⟩ := ownS s; ⟨s, hs, .error w⟩
  match rounds with
  | 0 => return refused "too many definitions that the typed environment refuses"
  | rounds + 1 =>
    let big := (bigP s).filter (!defs.contains ·)
    if !big.isEmpty then return ← sourceCheckedP e fuel rounds (defs ++ big)
    match s.byStatement fuel (if fuel.isSome then {} else unreadProofs s) with
    | .ok s =>
      let ⟨s, hs⟩ := ownS s
      return ⟨s, hs, envAns s (Middle.Inline.Hyd.envFuels fuel)⟩
    | .error (w, bad) =>
      let new := ((hideable s bad).map (Middle.Word.swapOf s.words)).filter (!defs.contains ·)
      if new.isEmpty then return refused w else sourceCheckedP e fuel rounds (defs ++ new)

/-- The premises of `kernel_correct_words_replaced` for the source `s` that do not hold, other than the typed environment. -/
def failsP (s : RCBDriver.Source) : List String :=
  let u := s.toUserSource
  let one (b : Bool) (n : String) := if b then List.nil else [n]
  one (match s.own? with | some o => Middle.Word.wordB s.words o | none => true) "wordB" ++
    one (Middle.ComposeK.Iface9.frontEndB u.src) "frontEndB" ++ one (Middle.ComposeK.Iface15.frontChecksCB u.src) "frontChecksCB" ++
    one (match boxP u.src with | .ok q => boxChecksK q | .error _ => false) "boxChecksK"

end Middle.Inline.Arr
