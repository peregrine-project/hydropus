import Hydropus.Config
import Middle.Inline.Arr.Data
import Middle.Inline.Arr.EndW
import Middle.Inline.Arr.KernelFront
import Middle.Inline.Hyd.Fast.Round

/-!
# Programs with arrays, for the front `.compiler`

`arrayRoute c f` compiles the definition `f` if its code calls Lean's functions on arrays; it gives `none` for the other programs, which keep their
route. `ArrOutput` is a compiled program with the proofs that its text comes from this route, `ArrOutput.premises` computes the checks of the theorem
**`compile_correct_arrays`**, and `ArrOutput.lines` are the lines of `validate`.

This file imports none of the other modules of the command: `Hydropus/Compile.lean` can call it.
-/

open Lean Erasure
open Middle.Inline.Arr
open LcnfProof (progOfComps)

namespace Hydropus

/-- **The options of the route, for all programs**: the optional λ□ passes, and those from λpure to the text. -/
def Config.route (c : Config) : Middle.Inline.Hyd.Route :=
  if c.optimize then
    { inl := if c.inline then some { joinCall := c.joinCall } else none, loops := c.loops, kind := if c.reuse then .br else .brd, natTag := c.tagNat,
      cut := c.borrowLast, box := { inst := c.instances, fixConst := c.closedFix : Middle.Red.BoxOpts }.without c.without, without := c.without }
  else { inl := none, loops := false, kind := .brd, natTag := false, cut := false, box := .off, without := c.without }

/-- The default options are those of `Middle.Inline.Hyd.leanVeirHyd_text`. -/
theorem Config.route_default : ({} : Config).route = {} := rfl

/-- The settings of the emitter for programs with arrays, those of the route: how memory is used again, arithmetic on tagged words, and jumps for calls in
tail position. -/
def Config.arrays (c : Config) : PureVeir.Proof.RcRlink.Kd × Bool × Bool := (c.route.kind, c.route.natTag, c.route.loops)

/-- The lists of passes for programs with arrays, in the order in which they are tried: that of the route, that without the copies for function arguments (as in
`Route.ds`), and no pass. -/
def Config.arrayPasses (c : Config) : List (List Middle.Inline.Passes.Pass) :=
  [Middle.Inline.Passes.itemsPasses c.route.items, Middle.Inline.Passes.itemsPasses { c.route with spec := 0 }.items, .nil]

/-- What to do about a check that fails, for a message. -/
def arrayWhy (a : ArrI) (ds : Array (Compiler.LCNF.Decl .impure)) (m : String) : String :=
  match failedArr a ds with
  | .nil => m
  | l => s!"{m}: {", ".intercalate l}"

/-- **The text of a program of the front**, after the list `passes`. -/
structure Linked (p : ArrProg) where
  passes : List Middle.Inline.Passes.Pass
  link : ArrI
  /-- The text of the smaller module. -/
  text : String
  emitted : textArr link (p.opt passes).ds = .ok text
  /-- Why the lists of passes before this one gave no text, for a message. -/
  refused : List String := .nil

/-- A line for the trace: the passes that ran, and why other lists were refused. -/
def Linked.trace {p : ArrProg} (r : Linked p) : String :=
  s!"passes={" ".intercalate (r.passes.map (·.name))}" ++ String.join (r.refused.map fun w => s!"\npasses refused: {w}")

/-- The text with one list of passes. -/
def linkWith (c : Config) (p : ArrProg) (o : List Middle.Inline.Passes.Pass) : Except String (Linked p) :=
  let ds := (p.opt o).ds
  let (K, on, lp) := c.arrays
  match findArr ds p.want K on lp with
  | .error e => .error e
  | .ok a => match h : textArr a ds with
    | .error e => .error (arrayWhy a ds e)
    | .ok t => .ok ⟨o, a, t, h, .nil⟩

/-- **The linking and the text** with the first list that works, or the error of the last one, the program without passes. -/
def linkFirst (c : Config) (p : ArrProg) : Except String (Linked p) := go c.arrayPasses
where
  go : List (List Middle.Inline.Passes.Pass) → Except String (Linked p)
    | [] => linkWith c p .nil
    | [o] => linkWith c p o
    | o :: l => match linkWith c p o with
      | .ok r => .ok r
      | .error e => (go l).map fun r => { r with refused := .cons e r.refused }

/-- **A compiled program with arrays**, for the definition `f`. -/
structure ArrOutput (f : Name) where
  env : Environment
  /-- The components of Lean's compiler, with `Impl.lean` in place of the functions on arrays. -/
  comps : List FromLCNF.Component
  /-- The program of the front. -/
  src : ArrProg
  front : arrFrontOf env comps f = .ok src
  out : Linked src

section
variable {f : Name} (o : ArrOutput f)
/-- The program of the text: that of the front after the passes. -/
def ArrOutput.prog : ArrProg := o.src.opt o.out.passes
def ArrOutput.link : ArrI := o.out.link
def ArrOutput.text : String := o.out.text

/-- The module of the text. -/
def ArrOutput.module : PureVeir.Compiler.MModule := o.link.part o.prog.ds

theorem ArrOutput.text_eq : o.text = o.module.print := textArr_print o.out.emitted
end

/-- **The route for programs with primitive types.** `none`: Lean's compiler has code for every function that the program calls, or the front has a
builtin for it. The definitions that the front adds do not stay in the environment. -/
def arrayRoute (c : Config) (f : Name) : CoreM (Option (Except String (ArrOutput f))) := do
  if (noCode (← FromLCNF.componentsOf .base cfgP f)).isEmpty then return none
  let (comps, env) ← withoutModifyingEnv do return (← arrComps f, ← getEnv)
  match h : arrFrontOf env comps f with
  | .error e => return some (.error e)
  | .ok src => return some ((linkFirst c src).map (⟨env, comps, src, h, ·⟩))

/-! ## The theorem -/

/-- **The computed premise of `compile_correct_arrays`**, with the name of the check that fails. -/
def ArrOutput.premises {f : Name} (o : ArrOutput f) : Except String Unit :=
  let pc := arrCtx o.env o.comps
  if lcnfChecksW pc o.comps f then .ok ()
  else .error (", ".intercalate (failsW pc o.comps f))

/-- **The theorem of the command for programs with arrays.** If the computed checks hold and the program of LCNF, in which an array is a list, runs to
the number `m`, then the text is that of a module that is correct for `m` (`CorrectArr`): VeIR's run returns the number and leaves no other
object, or an operation of the model fails. There is no bound on `m`. The run of LCNF has no result where an operation on machine words meets a number
above `AsmNat.smallMax`; the theorem says nothing about such a run.

This is about the output of the first phase of Lean's compiler with the functions of `Impl.lean`, not about the kernel term. -/
theorem compile_correct_arrays {f : Name} (o : ArrOutput f) (h : o.premises = .ok ()) {fuel m : Nat}
    (hr : LcnfProof.Sim.evalDeclT (findConst (arrCtx o.env o.comps).decls) (progW (arrCtx o.env o.comps) o.comps) fuel f = .ok (.nat m)) :
    ∃ b b', Middle.RouteRR.RcM.buildModule (o.link.mod o.prog.ds) = some b ∧ Middle.RouteRR.RcM.buildModule o.module = some b' ∧
      o.text = o.module.print ∧ CorrectArr o.link o.prog.ds b b' m := by
  unfold ArrOutput.premises at h
  dsimp only at h
  split at h
  · rename_i hk
    exact textArr_correct (ArrProg.opt_num (arrFront_evalW o.front hk hr)) o.out.emitted
  · cases h

/-! ## `validate` -/

/-- **The lines of `validate`** for a program with arrays, or the check that fails. -/
def ArrOutput.lines {f : Name} (o : ArrOutput f) : Except String (List String) :=
  match o.premises with
  | .error w => .error s!"The correctness theorem for programs with arrays (Hydropus.compile_correct_arrays) does not apply.\nFAILS  {w}"
  | .ok () => .ok [
      "The correctness theorem for programs with arrays applies (Hydropus.compile_correct_arrays).",
      "holds  arrFrontOf gives a program",
      "holds  textArr gives a text: the part of the module that a run can reach",
      "holds  lcnfChecksW",
      "not computed  evalDeclT: the program of LCNF, in which an array is a list, returns a number",
      "The theorem starts from the output of Lean's compiler. That this output computes the value of the kernel term is not proved for programs with arrays. \
        Theorems say that the functions of `Array` are equal to the ones compiled here, and that those of `USize` give the same numbers on a machine with 64 \
        bits (Middle.Inline.Arr.Impl). A function without code and without such a theorem is compiled from its definition. There is no theorem for the \
        dummy value in the loop of `Array.map`, which the front replaces by 0, and none that a structure with one number is that number.",
      "Conclusion (CorrectArr): the program returns its number and frees every other object, or an operation of the model fails. It assumes the contracts \
        of the allocators and the kernels that the module names. The theorem says nothing about a run in which an operation on machine words meets a \
        number above AsmNat.smallMax: there evalDeclT returns nothing."]

/-! ## The front `.kernel`

`arrayRouteK c q` compiles the λ□ program `q` that this front has after `etaOps`, if the source had the replacements of `Arr/KernelFront.lean`. -/

/-- **A compiled program with arrays** from the λ□ program `q`. -/
structure ArrOutputK (q : GlobalDeclarations × LBTerm) where
  src : ArrProg
  front : arrOfBoxK q = .ok src
  out : Linked src
  checks : boxChecksK q = true

section
variable {q : GlobalDeclarations × LBTerm} (o : ArrOutputK q)
def ArrOutputK.prog : ArrProg := o.src.opt o.out.passes
def ArrOutputK.link : ArrI := o.out.link
def ArrOutputK.text : String := o.out.text
def ArrOutputK.module : PureVeir.Compiler.MModule := o.link.part o.prog.ds
end

/-- **The route from λ□ of the front `.kernel`.** -/
def arrayRouteK (c : Config) (q : GlobalDeclarations × LBTerm) : Except String (ArrOutputK q) :=
  if hc : boxChecksK q = true then
    match h : arrOfBoxK q with
    | .error e => .error e
    | .ok src => (linkFirst c src).map (⟨src, h, ·, hc⟩)
  else .error "the program is not closed, or a round of β-reduction meets the binder `limbs` (boxChecksK)"

/-- **The theorem of the command for this route.** `h` is the conclusion of the theorem of the front `.kernel`: the λ□ program returns the number `n`. The
checks `boxChecksK` are part of the output. -/
theorem compile_correct_arrays_kernel {q : GlobalDeclarations × LBTerm} (o : ArrOutputK q) {n : Nat}
    (h : LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS EraseProof.defaultFlags q.1 q.2 (AsmNat.enc n)) :
    ∃ b b', Middle.RouteRR.RcM.buildModule (o.link.mod o.prog.ds) = some b ∧ Middle.RouteRR.RcM.buildModule o.module = some b' ∧
      o.text = o.module.print ∧ CorrectArr o.link o.prog.ds b b' n :=
  arrK_box_correct o.front o.checks h o.out.emitted

end Hydropus
