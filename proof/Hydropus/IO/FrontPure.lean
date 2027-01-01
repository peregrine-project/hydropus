import Hydropus.IO.Passes

/-!
# From Lean to λpure, for observations: the λpure passes of the front

`m4Ds` follows pass B in the front: known calls, uncurrying, lifting of fixpoints, dead lets, constants as shared values. Each has a relation of values
that holds for every closure, so each keeps the data of observations (`SimDat`, `Passes.lean`). **`keeps_m4`** is their composition.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)

namespace Hydropus.IO

theorem keeps_known (ds : Array (Decl .impure)) : KeepsDat ds (Middle.Known.knownDs ds) :=
  SimDat.keeps (R := Middle.Known.VR (Middle.Known.arOf ds)) {
    main := fun _ _ h => ⟨_, Middle.M4.Known.knownDs_evalDecl natPrimsB_num (pr := PB) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨_, (Middle.M4.Known.stmt_all natPrimsB_num ds k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    data := dataR_V }

theorem keeps_uncurry (spec : Bool) (ds : Array (Decl .impure)) : KeepsDat ds (Middle.M4.Uncurry.uncurryDsP PB spec ds) :=
  SimDat.keeps (R := Middle.Uncurry.VR (progP PB ds) (Middle.M4.Uncurry.stabOfP PB spec ds)) {
    main := fun _ _ h => ⟨_, Middle.M4.Uncurry.uncurryDs_evalDecl Middle.M4.Uncurry.natPrimsB_uprims (pr := PB) (spec := spec) h⟩
    app := fun k _ _ _ _ _ hf hx h =>
      ⟨_, (Middle.M4.Uncurry.stmt_all Middle.M4.Uncurry.natPrimsB_uprims spec ds k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    data := dataR_V }

theorem keeps_glob (ds : Array (Decl .impure)) : KeepsDat ds (Middle.M4.Glob.globDsP PB ds) := by
  cases hok : Middle.Glob.okB ds with
  | false =>
    have e : Middle.M4.Glob.globDsP PB ds = ds := by unfold Middle.M4.Glob.globDsP; simp [hok]
    rw [e]
    exact .refl ds
  | true =>
    have e : Middle.M4.Glob.GRel PB ds =
        Middle.Glob.R (Middle.M4.Glob.kOfP PB ds) (Middle.M4.Glob.eOfP PB ds) (Middle.M4.Glob.GV PB ds) := by
      funext w w'; unfold Middle.M4.Glob.GRel; simp only [hok, ite_true]
    refine SimDat.keeps (R := Middle.M4.Glob.GRel PB ds) ⟨fun _ _ h => Middle.M4.Glob.globDs_evalDecl natPrimsB_num (pr := PB) h, ?_, e ▸ dataR_V⟩
    · intro k f f' x x' v hf hx h
      rw [e] at hf hx ⊢
      have H := (Middle.M4.Glob.stmt_all natPrimsB_num hok k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h
      unfold Middle.M4.Glob.globDsP
      simp only [hok, ite_true]
      exact H

/-- **The λpure passes of the front keep the data of observations** (`RelM4.num` is the case `main` for numbers). -/
theorem keeps_m4 (ds : Array (Decl .impure)) : KeepsDat ds (Middle.M4.m4Ds ds) :=
  (((keeps_known ds).trans (keeps_uncurry false _)).trans (keeps_uncurry true _)).trans ((keepsDat_dead _).trans (keeps_glob _))

end Hydropus.IO
