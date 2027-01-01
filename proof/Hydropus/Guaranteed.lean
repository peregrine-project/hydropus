import Hydropus.Complete
import Hydropus.ModelView
import NaturalModel.Er.Gen.WalkBuildSrc
import NaturalModel.Er.Gen.WfGen

/-!
# The compiler that returns a program only with its theorem, at the declarations of Lean's environment

**`Guaranteed c`** is a source with its output and all premises of the value theorem: a program of the class. `Guaranteed.correct`: it has a value, and the output is
correct for it. No premise is left open. `guaranteed` finds the premises for the option `guarantee`, and for `validate` where `Hydropus.compile_correct` does not
apply. The search has a time limit and is not trusted: the typed environment that it finds has its proofs (`GEnv P`).

The theorem holds for every list of declarations. The search tries these (`Reading`), and takes the first that the class accepts:

* `own`: Lean's declarations as they are, for a program that is a constant. The conclusion does not mention the preparation, so that need not be trusted;
* `model`: the same in the view of the model (`modelView`), in which `Acc` is a definition. `accReading` lists the declarations that differ;
* `prepared`: the values of the prepared program, in the view of the model. It covers a term that is no constant.

`compileOwn` and `compileLean` are the first and the third as pure functions, without the view of the model and without a time limit.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof
open EraseProof.ProgModel.Gen (GEnv)
open Middle.FrontProg.Closed NaturalModel.E4.Gen.Mach

namespace Hydropus

universe u

/-- The names of the declarations of the model for `e`, the newest first: `GenMachTest.classNames` with the bound `m` on literals. -/
def namesL (m : Nat) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : List Name :=
  let r := match runM view cfg e with
    | some (decls, lenv, _) => match decEnvL m (natTest? lenv) lenv with
      | some lu => decls.map (·.name) ++ (NaturalModel.E4.Gen.eqnsOf view cfg decls lu).1.map (·.name)
      | none => decls.map (·.name)
    | none => .nil
  let roots := (``Eq :: ``Quot :: ``Iff :: ``Nonempty :: ``Quot.sound :: ``propext :: ``Classical.choice :: .nil) ++
    natMachineDeps ++ r ++ e.getUsedConstants.toList
  let ((), (_, order)) := (roots.forM (GenWalkBuildTest.visit view)).run ({}, #[])
  order.toList.reverse

/-- The declarations in the view `v` that the class reads for the source `s`. `m`: the largest literal that is read as a unary numeral. -/
def ClassInput.at (v : EnvView) (s : FrontSrc) (m : Nat := 20000) : ClassInput := { names := namesL m v s.cfg s.e, view := v, maxLit := m }

/-- The declarations of the model for the source `s`: those that its program needs, as they are in `base`, with the values of the prepared
program (`classView`). `m`: the largest literal that is read as a unary numeral. -/
def ClassInput.of (base : EnvView) (s : FrontSrc) (m : Nat := 20000) : ClassInput := .at (classView base s) s m

/-- `compileChecked` at the declarations of the environment `base`. -/
def compileLean (base : EnvView) (c : Config) (s : FrontSrc) : Except Refusal Output := compileChecked c (.of base s) s

/-- **If the compiler returns a program, it is right.** -/
theorem compileLean_correct {base : EnvView} {c : Config} {s : FrontSrc} {o : Output} (h : compileLean base c s = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} (ClassInput.of base s).P s.e n :=
  compileChecked_correct h

/-- Lean's declarations `base` for the source `s`. `hideScripts`: the type `Lean.Syntax` and the tactic scripts of default arguments are
axioms, since the model has no nested inductive types. -/
def ClassInput.own (base : EnvView) (s : FrontSrc) (m : Nat := 20000) : ClassInput := .at (Middle.Inline.Hyd.Prep.hideScripts base) s m

/-- The term is the constant `x` without levels. -/
def isConst0 (x : Name) : Lean.Expr → Bool
  | .const y .nil => y == x
  | _ => false

theorem isConst0_eq {x : Name} {e : Lean.Expr} (h : isConst0 x e = true) : e = .const x .nil := by
  unfold isConst0 at h
  split at h
  · rw [eq_of_beq h]
  · cases h

/-- `compileChecked` for the constant `x` of the environment `base`, at the declarations of `base`. -/
def compileOwn (base : EnvView) (c : Config) (x : Name) (s : FrontSrc) : Except Refusal Output :=
  if isConst0 x s.e then compileChecked c (.own base s) s
  else .error ⟨"theorem", s!"the preparation changed the main term `{x}`"⟩

/-- **If the compiler returns a program for `x`, it is right**: there is a number `n` that is the value of the constant `x` in Lean's
declarations, and the text is that of a module that is correct for `n`. -/
theorem compileOwn_correct {base : EnvView} {c : Config} {x : Name} {s : FrontSrc} {o : Output} (h : compileOwn base c x s = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} (ClassInput.own base s).P (.const x .nil) n := by
  unfold compileOwn at h
  split at h
  · rename_i hx
    have := compileChecked_correct.{u} h
    rwa [isConst0_eq hx] at this
  · cases h

/-! ## A program of the class -/

/-- **A program of the class with its output**: the source `s`, the declarations `P` of the theorem with a typed environment `g`, and the proofs that the checks
hold. -/
structure Guaranteed (c : Config) where
  /-- The declarations of the theorem. -/
  P : List ConstantInfo
  s : FrontSrc
  ds : Array (Decl .impure)
  o : Output
  /-- The typed environment that was found, and the parameters of the checks: the largest unary literal, and that for the operations. -/
  g : GEnv P
  m : Nat
  k : Nat
  q : GlobalDeclarations × LBTerm
  cls : accept m k g s.view s.cfg s.e = .ok q
  box : boxRB s = true
  lpure : kernelPureR c.route.box s = .ok ds
  emits : emit c ds = .ok o

/-- **The program is right**, and nothing is left open: there is a number `n` that is the value of the main term in every standard environment of the declarations,
and the text is that of a module that is correct for `n`. The axiom `Cardinal.exists_inaccessibles` gives the model. -/
theorem Guaranteed.correct {c : Config} (p : Guaranteed c) : ∃ n : Nat, p.o.Correct c n ∧ KernelNatStd.{u} p.P p.s.e n := by
  obtain ⟨κ, hm, hi⟩ := Cardinal.exists_inaccessibles.{u}
  obtain ⟨⟨decls, hr⟩, n, hev, hn⟩ := runs_of_accept hm hi p.cls
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  exact ⟨n, correct_of_value (by simp only [EraseProof.Machine.NV.frontMDOf, h8, h9]) hev p.box p.lpure p.emits, hn⟩

/-- What `compileChecked` returns is a program of the class. So `compileChecked_correct`, `compileLean_correct` and `compileOwn_correct` are cases of
`Guaranteed.correct`. -/
theorem Guaranteed.of_checked {c : Config} {a : ClassInput} {s : FrontSrc} {o : Output} (h : compileChecked c a s = .ok o) :
    ∃ p : Guaranteed c, p.P = a.P ∧ p.s = s ∧ p.o = o := by
  obtain ⟨⟨ds, hds, ho⟩, hb, -, q, hq⟩ := compileChecked_ok_iff.1 h
  obtain ⟨g, k, hk⟩ := classC_ok hq
  exact ⟨⟨a.P, s, ds, o, g, a.maxLit, k, q, hk, hb, hds, ho⟩, rfl, rfl, rfl⟩

example {base : EnvView} {c : Config} {s : FrontSrc} {o : Output} (h : compileLean base c s = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} (ClassInput.of base s).P s.e n := by
  obtain ⟨p, h1, rfl, rfl⟩ := Guaranteed.of_checked h
  exact h1 ▸ p.correct

/-! ## The search, with a time limit -/

/-- A time in ms at which the search stops, and what it says then. -/
structure Deadline where
  ms : Nat
  message : String

/-- The deadline in `seconds`. -/
def Deadline.after (seconds : Nat) : IO Deadline :=
  return ⟨(← IO.monoMsNow) + 1000 * seconds, s!"the time limit of {seconds} s is reached (option `timeLimit`)"⟩

/-- **The typed environment of the declarations `P`**, by the steps of `buildEnvC`, with a look at the clock before each step. One declaration is not interrupted. `ks`:
the parameters of the checker, in the order in which they are tried. -/
def envUntil (d : Deadline) (P : List ConstantInfo) (ks : List Nat := stepParams) : IO (Except String (GEnv P)) :=
  buildEnvM (m := IO) (fun {α} n f => do
    let rec go (why : String) : List Nat → IO (Except String α)
      | .nil => return .error why
      | .cons k ks => do
        if (← IO.monoMsNow) > d.ms then return .error s!"{d.message}, at the declaration `{n}`"
        match ← IO.lazyPure fun _ => f k with
        | .ok a => return .ok a
        | .error m => go m ks
    go "no parameter is left" ks) P.length P

/-- The first parameter at which the check `f` succeeds, with its result; else the last refusal. -/
def firstUntil {κ α : Type} (d : Deadline) (f : κ → Except String α) : List κ → IO (Except String {r : κ × α // f r.1 = .ok r.2})
  | .nil => return .error "no parameter is left"
  | .cons k ks => do
    if (← IO.monoMsNow) > d.ms then return .error d.message
    match h : f k with
    | .ok q => return .ok ⟨(k, q), h⟩
    | .error m => if ks.isEmpty then return .error m else firstUntil d f ks

/-- Which declarations the theorem speaks of; see the head of this file. -/
inductive Reading where
  | own | model | prepared
  deriving BEq

/-- The view of a reading, from Lean's declarations `base` for the source `s`. -/
def Reading.view (base : EnvView) (s : FrontSrc) : Reading → EnvView
  | .own => Middle.Inline.Hyd.Prep.hideScripts base
  | .model => modelView (Middle.Inline.Hyd.Prep.hideScripts base)
  | .prepared => modelView (classView base s)

/-- **The declarations that the theorem reads in another form than Lean**: those of the view of the reading with other terms than in Lean's environment `base`, apart from
the scripts. For `prepared` this includes the values of the prepared program: the comparison is with `base` and not with the view of the program, in which the string literals
are expanded already. -/
def Reading.changed (base : EnvView) (s : FrontSrc) (names : List Name) (r : Reading) : List Name :=
  otherTerms (Middle.Inline.Hyd.Prep.hideScripts base) (r.view base s) names

/-- A result of the search: the program of the class, and what a user should know about its declarations. -/
structure Found (c : Config) where
  p : Guaranteed c
  how : Reading
  /-- See `Reading.changed`. -/
  changed : List Name
  /-- The main term of the theorem is the user's term with its string literals as Lean's kernel reads them. -/
  written : Bool

/-- **The theorem speaks about the user's term** `e` if it was found to be the main term. -/
theorem Guaranteed.correct_written {c : Config} (p : Guaranteed c) {e : Lean.Expr} (h : p.s.e = expand e) :
    ∃ n : Nat, p.o.Correct c n ∧ KernelNatStd.{u} p.P (expand e) n := h ▸ p.correct

/-- The refusals of the class that need no typed environment, for the declarations `P`: `early`, and an axiom that is not one of the three of Lean. A refusal here
costs a program, never a wrong output. -/
def earlyAt (a : ClassInput) (s : FrontSrc) : Option String :=
  let bad := a.P.filterMap fun
    | .axiomInfo v => if (``propext :: ``Classical.choice :: ``Quot.sound :: .nil).contains v.name then none else some v.name
    | _ => none
  if !bad.isEmpty then some s!"axioms: {bad}" else early a s

/-- **The search for the premises** of `Guaranteed.correct`, for the prepared source `s` of the term `e`. `base`: Lean's environment with `modelDecls`. For the declarations as
they are (`own`) the model needs nothing in another form, so where Lean's declarations of `Acc` or `funext` occur this reading is left out. An error is the refusal of
the last reading. -/
def guaranteed (c : Config) (seconds : Nat) (base : EnvView) (e : Lean.Expr) (s : FrontSrc) : IO (Except Refusal (Found c)) := do
  let d ← Deadline.after seconds
  match lpure : kernelPureR c.route.box s with
  | .error r => return .error r
  | .ok ds =>
  if box : boxRB s = true then
    match emits : emit c ds with
    | .error r => return .error r
    | .ok o =>
      let try1 (how : Reading) (a : ClassInput) : IO (Except String (Found c)) := do
        if let some m := earlyAt a s then return .error m
        let P := a.P
        -- the comparison of the emitted program needs no typed environment. Where another reading follows, a refusal by it saves the time of the environment
        if how != .prepared then
          if let .error m := acceptRunL a.maxLit (youngIn P) P s.view s.cfg s.e then return .error s!"erased program: {m}"
        match ← envUntil d P with
        | .error m => return .error s!"environment: {m}"
        | .ok g => match ← firstUntil d (fun k => accept a.maxLit k g s.view s.cfg s.e) a.ops with
          | .error m => return .error m
          | .ok ⟨(k, q), cls⟩ =>
            return .ok ⟨{ P, s, ds, o, g, m := a.maxLit, k, q, cls, box, lpure, emits }, how, how.changed base s a.names, s.e == expand e⟩
      let isConst := match e with
        | .const x .nil => isConst0 x s.e
        | _ => false
      let mut why := "no declarations"
      for how in (if isConst then [Reading.own, .model, .prepared] else [Reading.prepared]) do
        let a := ClassInput.at (how.view base s) s
        if how == .own && a.names.any fun n => accDecls.any (·.name == n) then continue
        -- nothing in another form: this was the reading before
        if how == .model && (how.changed base s a.names).isEmpty then continue
        match ← try1 how a with
        | .ok r => return .ok r
        | .error m =>
          why := m
          if (← IO.monoMsNow) > d.ms then break
      return .error ⟨"theorem", s!"no proof that the program has a value: {why}"⟩
  else return .error ⟨"theorem", "the λ□ program is not well formed (`boxRB`)"⟩

/-- `f` at the right side of an equation under its Πs. -/
def mapRhs (f : Lean.Expr → Lean.Expr) : Lean.Expr → Lean.Expr
  | .forallE n t b bi => .forallE n t (mapRhs f b) bi
  | .app l r => .app l (f r)
  | e => e

/-- **The unfolding equation of `f` as the class reads it.** In the body of a recursive function that is compiled the functions with lazy arguments are unfolded
(`LazyArgs.lean`), for example `&&` in `List.beq`, and in Lean's equation they are not. If it mentions one, the equation with the same unfolding is added as
`WfGen.nEq f`, with Lean's equation as its proof; `WfGen.addWf` does the same for well-founded recursion. The kernel checks the declaration. -/
def addEqn (f : Name) : MetaM Unit := do
  let some h ← Meta.getUnfoldEqnFor? f (nonRec := true) | return
  let env ← getEnv
  let n := NaturalModel.E4.Gen.WfGen.nEq f
  if env.contains n then return
  let some h := env.find? h | return
  let type := mapRhs (fun e => (RCBDriver.unfoldMacros (Middle.Inline.Hyd.LazyArgs.macroTable env) e).1) h.type
  unless type == h.type do
    addDecl (.thmDecl { name := n, levelParams := h.levelParams, type, value := .const h.name (h.levelParams.map .param) })

/-- **The declarations that the class reads beside those of the program**, added to the environment: the unfolding equation of each recursive function of `s`, and for
well-founded recursion the measure and the theorems about the calls (`WfGen.addWf`), and direct proofs of the equations by well-founded recursion that the
declarations of the model reach (`addDirect`). The result is the view of the environment. Nothing here is trusted. The
source has to be made again after this step, since its view has to contain them. The measure of a function is also that of its copy with replacements. -/
def modelDecls (s : FrontSrc) : MetaM EnvView := do
  let mut roots := s.names ++ s.e.getUsedConstants.toList
  for n in s.names do
    let f := match n with
      | .str g "_repl" => g
      | n => n
    if (← getEnv).contains (Compiler.mkUnsafeRecName f) then
      try
        unless ← NaturalModel.E4.Gen.WfGen.addWf f do addEqn f
        if let some h ← Meta.getUnfoldEqnFor? f (nonRec := true) then roots := h :: NaturalModel.E4.Gen.WfGen.nEq f :: roots
      catch _ => pure ()
  -- the direct proofs of the equations that the declarations of the model reach
  let v := modelView (Middle.Inline.Hyd.Prep.hideScripts (EnvView.ofEnvironment (← getEnv)))
  let ((), (_, reached)) := (roots.forM (GenWalkBuildTest.visit v)).run ({}, #[])
  for n in reached do addDirect n
  return EnvView.ofEnvironment (← getEnv)

end Hydropus
