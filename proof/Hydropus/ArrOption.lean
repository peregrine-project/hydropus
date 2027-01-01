import Hydropus.Compile

/-!
# Primitives on arrays of words need the module for numbers of any size

An array of words is a number, of `2^64` or more as soon as it has a word, since it has a bit after its last word. The conclusion for a module that calls Lean's
functions for large numbers (`Route.Correct`) says nothing about a run that makes a number of `2^63` or more. So for such a module and a program that calls a
primitive of `PureVeir.arrCalls` the theorem would be true and empty. The command refuses the combination (`arrOK`). The theorems about `emit` stay as they are:
they hold for these programs too.
-/

open Lean Lean.Compiler.LCNF

namespace Hydropus

/-- The primitives on arrays of words that the functions of a λpure program call or take as a value. -/
def arrNames (ds : Array (Decl .impure)) : List Name :=
  let calls := ds.toList.flatMap fun d => match d.value with
    | .code b => PureVeir.Compiler.RCB.callees b
    | .extern _ => List.nil
  (PureVeir.arrCalls.map (·.name)).filter calls.contains

/-- **The output, if the theorem says something about it as far as arrays are concerned**: the module is the one for numbers of any size, or the program calls
no primitive on arrays. -/
def arrOK (o : Output) : Except Refusal Output :=
  if o.big then .ok o else match arrNames o.pure with
    | .nil => .ok o
    | ns => .error ⟨"primitives on arrays of words", s!"{", ".intercalate (ns.map (s!"`{·}`"))} takes and gives numbers above 2^63, and about a run with \
        such numbers the correctness theorem says nothing for a module that uses Lean's run-time system for them{
        match o.why with
        | some m => s!". The module for numbers of any size is refused: {m}"
        | none => ". Use the option `numbers := .any`"}"⟩

/-- The C functions of the builtins `Prim.subShift` and `Prim.subMulAddShift`. `runtime/hydropus_rt.c` defines them, and no model of a correctness theorem has them
(`Middle/Inline/Accept/KernSmall.lean`). -/
def kernelSyms : List String := ["prim_sub_shift", "prim_sub_mul_add_shift"]

/-- Those that the text of a module names that calls Lean's number functions. A module with its own number functions names none, since `emit` asks that the model
answers each call (`emit_answers`). -/
def kernelsOf (o : Output) : List String := if o.big then [] else kernelSyms.filter fun k => (o.text.splitOn k).length > 1

/-- The functions of the program whose names the pass `kernels` needs (`Kern.fresh`): with one of them the pass does nothing. -/
def kernelBlockers (ds : Array (Decl .impure)) : List Name := Middle.Inline.Hyd.Kern.names.filter fun f => ds.any (·.name == f)

/-- **The output, if the theorem says something about its runs**: `arrOK`, and the text names no function that the model of `Route.Correct` lacks. At such a call the
model fails, so the theorem would be true and empty. This is for `validate` and the options `checked` and `guarantee`; the text itself is written without it. -/
def modelOK (o : Output) : Except Refusal Output := match kernelsOf o with
  | .nil => arrOK o
  | ks => .error ⟨"functions without a definition", s!"the program calls {", ".intercalate (ks.map (s!"`{·}`"))}, which the model of the correctness theorem does \
      not have, so the theorem says nothing about a run that calls it{
      match kernelBlockers o.pure with
      | .nil => ""
      | fs => s!". The pass `kernels` cannot replace it, since it needs a name that the program has: rename {", ".intercalate (fs.map (s!"`{·}`"))}"}"⟩

/-- `emitFile` with `arrOK`. -/
def emitFileArr (c : Config) (ds : Array (Decl .impure)) : Except Refusal (Config × Output) := do
  let (c', o) ← emitFile c ds
  return (c', ← arrOK o)

/-- `arrOK` changes no output. -/
theorem arrOK_ok {o o' : Output} (h : arrOK o = .ok o') : o' = o := by
  unfold arrOK at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

/-- `modelOK` changes no output. -/
theorem modelOK_ok {o o' : Output} (h : modelOK o = .ok o') : o' = o := by
  unfold modelOK at h
  split at h
  · exact arrOK_ok h
  · cases h

/-- So the theorems about `emitFile` hold for `emitFileArr`. -/
theorem emitFileArr_ok {c c' : Config} {ds : Array (Decl .impure)} {o : Output} (h : emitFileArr c ds = .ok (c', o)) : emitFile c ds = .ok (c', o) := by
  unfold emitFileArr at h
  rcases h1 : emitFile c ds with e | ⟨c₁, o₁⟩
  · rw [h1] at h
    cases h
  · rw [h1] at h
    rcases h2 : arrOK o₁ with e | o₂
    · simp only [bind, Except.bind, h2] at h
      cases h
    · obtain rfl := arrOK_ok h2
      simp only [bind, Except.bind, h2, pure, Except.pure] at h
      exact h

/-- What passes is a module for numbers of any size, or its program calls no primitive on arrays. -/
theorem arrOK_big {o o' : Output} (h : arrOK o = .ok o') : o'.big = true ∨ arrNames o'.pure = List.nil := by
  obtain rfl := arrOK_ok h
  unfold arrOK at h
  split at h
  · exact .inl ‹_›
  · split at h
    · exact .inr ‹_›
    · cases h

end Hydropus
