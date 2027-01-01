import Middle.Inline.Accept.NoMul
import Hydropus.Correct

/-!
# When the code generator gives a text

`emit c ds` tries the module with its own functions for numbers of any size, and goes back to the module that calls Lean's functions (`emitSmall`). So it gives
a text whenever `Route.text` does. **`emits_of_class`**: if the program after the passes is of the class `classB`, then two checks are left, both of the module
with the text and not of the program:

* `Few`: the module has fewer than `2^59` functions;
* `Reads`: VeIR reads the module back from its text (`checkedText`). VeIR's parser is made of `partial` functions, which have no equations in Lean, so no
  theorem can say that it succeeds. The premise is a check that the compiler runs, and it is named here for that reason.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof.RcRlink
open Middle.Inline.Hyd Middle.Inline.Dir Middle.Inline.Big
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)
open Middle.RouteRR.RcM (checkedText)

namespace Middle.Inline.Accept

/-- **The module that `Route.text` writes** for the program `ds'` after the passes. -/
def moduleOf (r : Route) (ds' : Array (Decl .impure)) : Except CompileError Compiled :=
  (emitR eV LcnfProof.PassB.mainName (srcDs ds') r.kind).map (modD r.direct r.natTag r.loops)

/-- The module has fewer than `2^59` functions. -/
def Few (r : Route) (ds' : Array (Decl .impure)) : Prop := ∀ C, moduleOf r ds' = .ok C → C.module.funcs.length < 2 ^ 59

/-- VeIR reads the module back from its text. -/
def Reads (r : Route) (ds' : Array (Decl .impure)) : Prop := ∀ C, moduleOf r ds' = .ok C → ∃ t, checkedText C = .ok t

/-- **The route gives a text for a program that is of the class after the passes.** -/
theorem text_of_class {r : Route} {ds : Array (Decl .impure)} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag (r.pureDs ds) = true) (hF : Few r (r.pureDs ds)) (hR : Reads r (r.pureDs ds)) : ∃ t, r.text ds = .ok t := by
  obtain ⟨C, hC⟩ := class_emits (K := r.kind) hp h
  have hm : moduleOf r (r.pureDs ds) = .ok (modD r.direct r.natTag r.loops C) := by unfold moduleOf; rw [hC]; rfl
  obtain ⟨t, ht⟩ := hR _ hm
  refine ⟨t, ?_⟩
  have hg : r.dsGate ds = (r.pureDs ds, true) := by
    unfold Route.dsGate
    simp only [class_gateP hd hp h, ite_true]
  unfold Route.text
  simp only [hg, hC, ite_true, class_noMul hp h hC, hF _ hm, ht]

theorem route_direct (c : Hydropus.Config) : c.route.direct = false := by unfold Hydropus.Config.route; split <;> rfl

theorem route_projB (c : Hydropus.Config) : c.route.kind.projB = true := by
  unfold Hydropus.Config.route
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- **The code generator succeeds if the text of the route exists**: the module for numbers of any size can fail, and it costs no program. -/
theorem emit_of_text {c : Hydropus.Config} {ds : Array (Decl .impure)} {t : String} (h : c.route.text ds = .ok t) :
    ∃ o, Hydropus.emit c ds = .ok o := by
  have hs : ∀ why, ∃ o, Hydropus.emitSmall c ds (Fast.coresOf c.route ds) why = .ok o := by
    intro why
    refine ⟨{ pure := ds, text := Fast.partOrC c.route (Fast.coresOf c.route ds) t, why }, ?_⟩
    unfold Hydropus.emitSmall
    rw [Fast.textC_eq, h]
  have hw : ∃ o, Hydropus.emitWith c ds (Fast.coresOf c.route ds) = .ok o := by
    unfold Hydropus.emitWith
    split
    · split <;> split
      · exact ⟨_, rfl⟩
      · exact hs _
      · exact hs _
      · exact ⟨_, rfl⟩
      · exact hs _
      · exact hs _
    · exact hs _
  obtain ⟨o, ho⟩ := hw
  refine ⟨o, ?_⟩
  unfold Hydropus.emit
  dsimp only
  rw [ho]

/-- **For a program that is of the class after the passes the code generator gives a text**, for every configuration, if the module has fewer than `2^59`
functions and VeIR reads it back. -/
theorem emits_of_class {c : Hydropus.Config} {ds : Array (Decl .impure)} (h : classB c.route.natTag (c.route.pureDs ds) = true)
    (hF : Few c.route (c.route.pureDs ds)) (hR : Reads c.route (c.route.pureDs ds)) : ∃ o, Hydropus.emit c ds = .ok o := by
  obtain ⟨t, ht⟩ := text_of_class (route_direct c) (route_projB c) h hF hR
  exact emit_of_text ht

end Middle.Inline.Accept
