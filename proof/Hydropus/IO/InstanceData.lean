import Hydropus.IO.Open
import Hydropus.Theorem

/-!
# Instances of the theorems for programs with input: the data

`Instance.lean` has an instance of `input_correct`, and `InstanceKit.lean` one of `tree_correct`. The kernel of Lean evaluates all premises about the source:
`checksB`, `plainB`, the form of the main term, and the numbers of the observations (`numsB`). They are numbers of the prepared program `p'` that the theorem
gives (`Programs`), so no premise about it is left. Here are the sources as data and the checks that take a second; the kernel generates the typed
environment in `InstanceGen.lean` and `InstanceKitGen.lean`, one declaration at a time (`GenSteps.lean`).

* `#io_source x := c` adds the source of the constant `c` as data, as `hydropus_theorem` does.
* `opsB1`, `opsB2`, `restB`: the check of the environment and the types of the observations in three parts, for three modules (`opsB_of_parts`,
  `checksB_of_parts`, `numsB_of_parts`).

**Left as premises are two that the kernel does not evaluate**, since they use functions by well-founded recursion: `emit` and `o.whole`. The theorems
say it for each output `o`; compiled code computes that there is one (`outB`, in `#io_source`).
-/

open Lean Elab Command Lean.Compiler.LCNF EraseProof EraseProof.MachineEnv Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.Inline.Hyd.Prep
open Middle.ComposeK.Iface15 (evalMA noOrc runsTo)

namespace Hydropus.IO.Instance

/-- The premises that are left, at the default options with `io`: an output that is a whole module for numbers of any size. -/
def outB (s : FrontSrc) : Bool :=
  match kernelPure ({} : Config).route.box s with
  | .ok ds => match emit { io := if isFunB s then .function else .program } ds with | .ok o => o.whole | .error _ => false
  | .error _ => false

/-- Adds the program `u` as data: `name.source`, `name.new` and `name.main` are the user's source, the new values and the new main term, as those of
`addCorrect`. -/
def addSource (name : Name) (u : UserSource) : CoreM Unit := do
  let env ← getEnv
  let s := u.user
  let add (suffix type : Name) (value : Lean.Expr) := Steps.addData (name ++ suffix) (mkConst type) value
  let addList {α : Type} [ToExpr α] (suffix : Name) (l : List α) := Steps.addData (name ++ suffix) (toTypeExpr (List α)) (toExpr l)
  discard <| addList `new (u.changed.filterMap fun n => (u.new n).map (n, ·))
  discard <| add `main ``Lean.Expr (toExpr u.main)
  let all := (viewNames s ++ viewNames u.src).eraseDups
  let names ← addList `names s.names
  let decls ← Steps.addData (name ++ `decls) Steps.declsTy <| Steps.declsE <| all.filterMap fun n => (s.view.find? n).map toExpr
  let ext ← addList `ext (all.filter s.view.isExtern)
  let inl ← addList `inl (all.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·))
  let term ← add `term ``Lean.Expr (toExpr s.e)
  let view ← add `view ``Erasure.EnvView (mkApp3 (mkConst ``viewOf) decls ext inl)
  discard <| add `source ``FrontSrc (mkApp3 (mkConst ``Hydropus.source) names view term)

/-- `#io_source x := c` adds the source of the constant `c` as data, in constants below `x`. An error if `outB` is false, or if functions are
replaced. -/
elab "#io_source " x:ident " := " c:ident : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let s ← liftCoreM <| (sourceOf {} (mkConst cn)).run'
  unless s.repl.isNone do throwErrorAt c "the source has replacements"
  unless outB s.src do throwErrorAt c "no module for numbers of any size"
  liftCoreM <| addSource ((← getCurrNamespace) ++ x.getId) s.toUserSource

/-- The source from its data. It has no replacements. -/
def userOf (s : FrontSrc) (new : List (Name × Lean.Expr)) (main : Lean.Expr) : UserSource :=
  { user := s, new := newOf new, main, axioms := List.nil, changed := new.map (·.1) }

/-- The check generates an environment, and `b` holds of it. -/
def genB (u : UserSource) (b : FrontOK u.user → Bool) : Bool :=
  match frontGenC (Middle.Inline.Hyd.envFuels none) u.user u.new (prepView u.user.view u.new) u.main with
  | .ok r => b r.1
  | .error _ => false

/-- The check of the kernel operations: the first part of `k1EnvB`. -/
def opsB (u : UserSource) : Bool := genB u fun r => kernelOpsB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B

open Pipeline.Spec EraseProof.Machine in
/-- `opsB` in two parts. -/
def opsB1 (u : UserSource) : Bool := genB u fun r =>
  (kernelOps.all fun op => op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq || moreOps.contains op.name ||
      (decOp? op.name).isSome || (r.1.B op.name).isNone) &&
    bleEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && addEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && beqEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B

def opsB2 (u : UserSource) : Bool := genB u fun r => moreEqB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B && decOpB 300 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B

theorem opsB_of_parts {u : UserSource} (h1 : opsB1 u = true) (h2 : opsB2 u = true) : opsB u = true := by
  unfold opsB1 genB at h1
  unfold opsB2 genB at h2
  unfold opsB genB
  generalize frontGenC (Middle.Inline.Hyd.envFuels none) u.user u.new (prepView u.user.view u.new) u.main = x at h1 h2 ⊢
  match x, h1, h2 with
  | .ok ⟨r, hr⟩, h1, h2 =>
    have h2 := Bool.and_eq_true_iff.1 h2
    exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h1, h2.1⟩, h2.2⟩

/-- The other checks of the environment, and the types of the observations in `l`. -/
def restB (u : UserSource) (l : List (Obs × Nat)) : Bool := genB u fun r =>
  (machineSigmaB r.1.view r.1.cfg r.1.P && natBindsB r.1.B && boolBindsB r.1.B && boolNPB r.1.E r.1.B && foChecksB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B) &&
    EraseProof.Machine.Iface2.opTypesR 300 r && l.all fun a => typedB (Middle.Inline.Hyd.envFuels none) u r a.1

/-- The evaluator of the source gives the numbers in `l`. -/
def runsB (k : Nat) (u : UserSource) (l : List (Obs × Nat)) : Bool :=
  l.all fun a => runsTo (evalMA (evalEnvOf u.src.view u.src.cfg u.src.P) noOrc k (a.1.expr u.main)) a.2

/-- What the check of the environment asks of the declarations. -/
def declsB (u : UserSource) : Bool :=
  EraseProof.Machine.Iface2.boolIndB u.user.P Middle.Typed.lenvS &&
    keptB (evalEnvOf u.user.view u.user.cfg u.user.P) (evalEnvOf (prepView u.user.view u.new) u.user.cfg (prepSrc u.user u.new u.main).P)

theorem sourceEnvB_of_parts {u : UserSource} {l : List (Obs × Nat)} (hr : u.repl = none) (h1 : declsB u = true) (h2 : opsB u = true)
    (h3 : restB u l = true) : Middle.Inline.Hyd.sourceEnvB none u = true := by
  unfold Middle.Inline.Hyd.sourceEnvB prepCheckD prepD
  unfold declsB at h1
  rw [Bool.and_eq_true] at h1
  unfold opsB genB at h2
  unfold restB genB at h3
  rw [hr]
  dsimp only
  rw [dite_eq_left h1.1, dite_eq_left h1.2]
  generalize frontGenC (Middle.Inline.Hyd.envFuels none) u.user u.new (prepView u.user.view u.new) u.main = x at h2 h3
  match x, h2, h3 with
  | .ok ⟨r, hr⟩, h2, h3 =>
    dsimp only at h2 h3 ⊢
    simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, ho⟩, -⟩ := h3
    have hk : k1EnvB 300 r = true := by unfold k1EnvB; rw [a, b, c, d, h2, e]; rfl
    have h4 : Middle.Word.machAny Lazy.driverParams r = true := Middle.Word.machAny_of_B (k := 300) (by decide) hk
    have h5 : Lazy.driverParams.any (EraseProof.Machine.Iface2.opTypesR · r) = true := List.any_eq_true.2 ⟨300, by decide, ho⟩
    rw [dite_eq_left h4, dite_eq_left h5]

theorem numsB_of_parts {u : UserSource} {k : Nat} {l : List (Obs × Nat)} (h3 : restB u l = true)
    (h : runsB k u l = true) : numsB none k u l = true := by
  unfold numsB
  unfold restB genB at h3
  rw [Bool.and_eq_true]
  refine ⟨h, ?_⟩
  split at h3
  · rename_i r hr
    rw [hr]
    exact (Bool.and_eq_true_iff.1 h3).2
  · cases h3

theorem checksB_of_parts {u : UserSource} {l : List (Obs × Nat)} (hr : u.repl = none) (h1 : declsB u = true) (h2 : opsB u = true)
    (h : restB u l = true) (h3 : Middle.ComposeK.Iface9.frontEndB u.src = true) (h4 : Middle.ComposeK.Iface15.frontChecksCB u.src = true) :
    checksB none u = true := by
  unfold checksB
  rw [sourceEnvB_of_parts hr h1 h2 h, h3, h4]; rfl

/-! ## A function: `x + 2` -/

def addTwo (x : Nat) : Nat := x + 2

#io_source two := addTwo

/-- The source of `addTwo`. -/
noncomputable abbrev twoU : UserSource := userOf two.source two.new two.main

theorem two_fun : isFunB twoU.user = true := by decide +kernel
theorem two_plain : plainB twoU.src = true := by decide +kernel
theorem two_end : Middle.ComposeK.Iface9.frontEndB twoU.src = true := by decide +kernel
theorem two_front : Middle.ComposeK.Iface15.frontChecksCB twoU.src = true := by decide +kernel
theorem two_decls : declsB twoU = true := by decide +kernel

def twoL : List (Obs × Nat) := List.cons (.app .main (.num 5), 7) List.nil
theorem two_runs : runsB 300 twoU twoL = true := by decide +kernel

/-! ## A program with operations: it reads a number, writes it and returns it -/

def echoTree : Tree := .op 1 0 fun x => .op 0 x fun _ => .ret x
def echoKit : (i : Nat) → Kit i := kit echoTree

#io_source echo := echoKit

/-- The source of `echoKit`. -/
noncomputable abbrev echoU : UserSource := userOf echo.source echo.new echo.main

theorem echo_kit : ∃ t, kitOf echoU.user = some t := Option.isSome_iff_exists.1 (by decide +kernel)
theorem echo_plain : plainB echoU.src = true := by decide +kernel
theorem echo_end : Middle.ComposeK.Iface9.frontEndB echoU.src = true := by decide +kernel
theorem echo_front : Middle.ComposeK.Iface15.frontChecksCB echoU.src = true := by decide +kernel
theorem echo_decls : declsB echoU = true := by decide +kernel

/-! The trees of `echoKit` at the responses `3, 0`, and their numbers. -/

def e₀ : Obs := .start
def e₁ : Obs := e₀.next 3
def e₂ : Obs := e₁.next 0

def echoL : List (Obs × Nat) :=
  List.cons (e₀.ask 0, 2) <| List.cons (e₀.ask 1, 0) <| List.cons (e₁.ask 0, 1) <| List.cons (e₁.ask 1, 3) <|
    List.cons (e₂.ask 0, 0) <| List.cons (e₂.ask 1, 3) List.nil

theorem echo_runs : runsB 300 echoU echoL = true := by decide +kernel

end Hydropus.IO.Instance
