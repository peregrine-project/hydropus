import Hydropus.Print.MlirProof
import Middle.Inline.Big.Small

/-!
# The text of a module determines the built module

* `text_reads`: the total reader `readMlir`, then `buildModule`, gives from the printed text the module that `buildModule` gives from the emitted one.
  The premise `printableB` is computed on the emitted module.
* `veirReads`: VeIR's own parser reads the built module from the text. This is a computed check, since that parser is `partial`; `checkedText_iff` splits
  `checkedText` into the text and this check.
* `parsed_run`: a theorem on the module that VeIR's parser returned, whatever the parser is, if pure-veir's `usedB` holds between the two modules.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Checks

/-! ## A total reader gives the built module back -/

theorem opD_signed (L : Names) (o : MOp) : opD L (Hydropus.Print.signedConst o) = opD L o := by
  cases o with
  | const r t v =>
    cases t with
    | ptr => rfl
    | i w => simp [Hydropus.Print.signedConst, opD, Hydropus.Print.widthOf, Hydropus.Print.signedOf_signedOf]
  | _ => rfl

theorem buildOps_signed (β : BlockPtr) (P : Labels) (t : MTerm) : ∀ (os : List MOp) (c : WfIRContext OpCode) (L : Names),
    buildOps β P t (os.map Hydropus.Print.signedConst) c L = buildOps β P t os c L
  | [], _, _ => rfl
  | o :: os, c, L => by
    simp only [List.map_cons, buildOps, opD_signed, buildOps_signed β P t os]

theorem buildBlocks_signed (rg : RegionPtr) : ∀ (bs : List MBlock) (c : WfIRContext OpCode) (L : Names) (P : Labels),
    buildBlocks rg (bs.map Hydropus.Print.signedBlock) c L P = buildBlocks rg bs c L P
  | [], _, _, _ => rfl
  | b :: bs, c, L, P => by
    simp only [List.map_cons, buildBlocks, Hydropus.Print.signedBlock, buildBlocks_signed rg bs]

theorem fillBlocks_signed (P : Labels) : ∀ (bs : List MBlock) (c : WfIRContext OpCode) (L : Names),
    fillBlocks P (bs.map Hydropus.Print.signedBlock) c L = fillBlocks P bs c L
  | [], _, _ => rfl
  | b :: bs, c, L => by
    simp only [List.map_cons, fillBlocks, Hydropus.Print.signedBlock, Array.toList_map, buildOps_signed, fillBlocks_signed P bs]

theorem buildFunc_signed (mb : BlockPtr) (fn : MFunc) (c : WfIRContext OpCode) :
    buildFunc mb (Hydropus.Print.signedFunc fn) c = buildFunc mb fn c := by
  have h : entryOK (Hydropus.Print.signedFunc fn) = entryOK fn := by
    unfold entryOK Hydropus.Print.signedFunc
    cases fn.blocks <;> rfl
  unfold buildFunc
  rw [h]
  simp only [Hydropus.Print.signedFunc, buildBlocks_signed, fillBlocks_signed, funcD]

theorem buildFuncs_signed (mb : BlockPtr) : ∀ (fns : List MFunc) (c : WfIRContext OpCode),
    buildFuncs mb (fns.map Hydropus.Print.signedFunc) c = buildFuncs mb fns c
  | [], _ => rfl
  | fn :: fns, c => by
    have h : (Hydropus.Print.signedFunc fn).blocks.isEmpty = fn.blocks.isEmpty := by simp [Hydropus.Print.signedFunc]
    simp only [List.map_cons, buildFuncs, buildFunc_signed, buildFuncs_signed mb fns, h]
    rfl

/-- The builder does not see the difference between a constant and its signed form. -/
theorem buildModule_signed (m : MModule) : buildModule (Hydropus.Print.signedConsts m) = buildModule m := by
  have h1 : (Hydropus.Print.signedConsts m).funcs = m.funcs.map Hydropus.Print.signedFunc := rfl
  have h2 : ((m.funcs.map Hydropus.Print.signedFunc).map (·.name)) = m.funcs.map (·.name) := by simp [Hydropus.Print.signedFunc]
  simp only [buildModule, h1, h2, buildFuncs_signed]

/-- **The text determines the built module**: the total reader, then the builder, gives the module of the theorems. -/
theorem text_reads (m : MModule) (h : Hydropus.Print.printableB m = true) :
    (Hydropus.Print.readMlir m.print).bind buildModule = buildModule m := by
  rw [Hydropus.Print.readMlir_print m h]
  exact buildModule_signed m

/-! ## The check of the text apart from the module -/

/-- **VeIR reads the built module from the text**: the computed check that remains, apart from the text itself. -/
def veirReads (C : Compiled) : Bool :=
  match PureVeirTest.VeirCheck.parseModule C.module.print, buildModule C.module with
  | .ok (c, mop), some b => (moduleDiff c mop b.ctx b.mop).isNone
  | _, _ => false

theorem checkedText_iff (C : Compiled) (txt : String) :
    checkedText C = .ok txt ↔ txt = C.module.print ∧ veirReads C = true := by
  unfold checkedText veirReads
  dsimp only
  rcases PureVeirTest.VeirCheck.parseModule C.module.print with e | ⟨c, mop⟩
  · simp
  · rcases buildModule C.module with _ | b
    · simp
    · dsimp only
      cases moduleDiff c mop b.ctx b.mop <;> simp [eq_comm]

/-- **A theorem about the module that VeIR's parser returned**, whatever the parser is: if the check `usedB` of pure-veir holds
between the built module and the parsed one, a run of the built module that returns is a run of the parsed one. `moduleDiff` has no such
theorem. -/
theorem parsed_run {c c' : WfIRContext OpCode} {M : ModuleEnv c} {M' : ModuleEnv c'} {K : List ByteArray} {k : Nat}
    (h : Used.usedB K k M M' = true) (hE : Used.ExtBelow K M M') {s : ByteArray} (hs : s ∈ K) {a : Array RuntimeValue}
    {m : MemoryState} (hm : Used.GIn K m) {r : MemoryState × Array RuntimeValue} (hr : interpretSym M s a m = .ok r) :
    interpretSym M' s a m = .ok r := Used.used_ok h hE hs hm hr

end Middle.Inline.Checks
