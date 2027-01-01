import Middle.Inline.Accept.BigFront
import Middle.Inline.Accept.Tool

/-!
# `Reads` keeps only what VeIR's parser does

The theorems of `Main.lean` and `Tool.lean` have the premise `Reads`: `checkedText` accepts the module. That asks that `buildModule` gives a module, and that VeIR's parser
reads the text back as this module. **`reads_class`**: for a program of the class the first half follows from `gepB`, a computed check of the text (each field offset fits in
32 bits). What stays is `ReadBack`, the premise about the parser. **`emits_class`**, **`emitClean_front_read`**, **`emitClean_kernel_read`**: the theorems with this premise.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open Middle.Inline.Hyd Middle.Inline.Big Middle.Inline.Hyd.Prep Middle.Inline.Hyd.LazyArgs
open Middle.Inline.Arr.Copy
open Middle.ComposeK Middle.ComposeK.Iface13
open Middle.FrontProg.Closed Middle.FrontProg.Inst
open EraseProof EraseProof.MachineEnv LcnfProof.LBEnv Pipeline Pipeline.Spec E2E.NatW
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)

namespace Middle.Inline.Accept

/-- **The premise on the text**: the field offsets fit in 32 bits, and VeIR's parser reads the text as the built module. -/
def TextOK (r : Route) (ds' : Array (Decl .impure)) : Prop := ∀ C, moduleOf r ds' = .ok C → gepB C.module = true ∧ ReadBack C

/-- **For a program of the class the module is built**, so only the parser is left. -/
theorem reads_class {r : Route} {ds' : Array (Decl .impure)} (hd : r.direct = false) (hp : r.kind.projB = true) (h : classB r.natTag ds' = true)
    (hT : TextOK r ds') : Reads r ds' := by
  intro C hC
  obtain ⟨h1, h2⟩ := hT C hC
  refine checkedText_iff.2 ⟨?_, h2⟩
  unfold moduleOf at hC
  rcases hE : emitR eV LcnfProof.PassB.mainName (srcDs ds') r.kind with e | C0
  · rw [hE] at hC; cases hC
  · rw [hE] at hC
    cases hC
    exact buildModule_ok (modW_small hd hp h hE h1)

/-- **`emit` gives a text for a program that is of the class after the passes.** -/
theorem emits_class {c : Hydropus.Config} {ds : Array (Decl .impure)} (h : classB c.route.natTag (c.route.pureDs ds) = true)
    (hT : TextOK c.route (c.route.pureDs ds)) : ∃ o, Hydropus.emit c ds = .ok o :=
  emits_of_class' h (reads_class (route_direct c) (route_projB c) h hT)

/-- `Reads` for a program of the front, without the optional passes. -/
theorem reads_front {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds)
    (hw : WfPure ds) (hb : boundB ds = true) (ht : ctP ds = true) (hT : TextOK (bare c).route (cpDs ds)) : Reads (bare c).route (cpDs ds) :=
  reads_class (route_direct _) (route_projB _) (class_of_front hc hw hb ht) hT

/-- **The code generator accepts everything that the front makes.** -/
theorem emitClean_front_read {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)}
    (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds) (hb : boundB ds = true) (ht : ctP ds = true) (hT : TextOK (bare c).route (cpDs ds)) :
    ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := emitClean_front hc hw hb ht (reads_front hc hw hb ht hT)

/-- **The same for the front `.kernel` of the tool**, from its own checks. -/
theorem emitClean_kernel_read {c : Hydropus.Config} {box : Middle.Red.BoxOpts} {st : Middle.Word.Stage} {fuel : Option Nat} {u : UserSource}
    {ds : Array (Decl .impure)} (hcfg : u.user.cfg = cfgK) (h : Hydropus.checksB fuel u = true) (hp : Hydropus.kernelPure box u.src st = .ok ds)
    (hb : boundB ds = true) (ht : ctP ds = true) (hT : TextOK (bare c).route (cpDs ds)) : ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := by
  obtain ⟨L, hL⟩ := kernelPure_tail hp
  exact emitClean_front_read hL (wfPure_kernel hcfg h hp) hb ht hT

end Middle.Inline.Accept
