import Hydropus.IO.ReturnsText
import PureVeir.Proof.RcFrontRT.PapLim

/-!
# The symbols of the closures in the start memory

`start_symbols`: the start memory of the module has the symbols of the closures that the program builds. Code that builds a closure reads the address of
such a symbol.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO

theorem symbol_ofModule {ctx : WfIRContext OpCode} {M : ModuleEnv ctx} {s : ByteArray} (h : (M.functions[s]?).isSome) (l : Nat) :
    ((MemoryState.ofModule M l).globals[s]?).isSome := by
  grind only [= isSome_getElem?, MemoryState.contains_ofModule]

/-- **The start memory has the symbols of the closures that the program builds.** -/
theorem start_symbols {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} (hd : r.direct = false)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q))
    (hg : Middle.Inline.Checks.gateT r ds C = true) (L : NumLink) (l : Nat) :
    SymOK (Free.Reu.rtRN (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss)
      ((Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).Cs LcnfProof.PassB.mainName) (q.m₀ L.rt l) := by
  intro g hgC
  have h1 := (Middle.Inline.Checks.shapes_of_gate hk hq hg (M := q.M L.rt) rfl).2 0
  have ht : tableB r ds C = tableGR LcnfProof.PassB.mainName (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)) := by
    simp [tableB, Middle.Inline.Big.tableOn, Loop.tableSD, hd]
  have hm : (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g))
      (Live.Reu.arR (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss g)) ∈ tableB r ds C := by
    rw [ht]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hgC, rfl⟩))
  have h2 := h1.2.2 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
  obtain ⟨-, -, f, -, -, -, -, -, h3, -⟩ := h2
  have hn : (RcTag.tagFn r.natTag (Arena.alcFn false (inlineDec (loopFnIf r.loops (cloLitN (mangle (nameStr g))
      (Live.Reu.arR (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss g)))))).name =
      mangle (nameStr g) ++ "._clo" := by
    have e : ∀ fn : MFunc, (RcTag.tagFn r.natTag fn).name = fn.name := fun fn => by
      unfold RcTag.tagFn; split
      · exact natTagFn_name fn
      · rfl
    rw [e]
    show (loopFnIf r.loops _).name = _
    rw [Middle.Inline.Hyd.loopFnIf_name]; rfl
  rw [hn] at h3
  exact symbol_ofModule (s := sym (mangle (nameStr g) ++ "._clo")) (by rw [h3]; rfl) l

end Hydropus.IO
