import NaturalModel.Er.Gen.MachProg

/-!
# The run of the erased program from parts

`acceptRunM` runs the eraser, decodes its output, searches for the kept constants and checks each of them, in one evaluation. `runM_of_parts` gives its result
`RunM` from theorems at literals: the dependencies `decls`, the output `lenv`, `tb`, the decoding `lu`, `ub`, the declarations `ds`, and the kept constants
`S` with the hints `sws`. The two searches (`eqnsOf`, `findS`) are not evaluated, since `RunM` says only that there are such lists.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof NaturalModel.E4 NaturalModel.E4.Gen
open LcnfProof.PassB.N (axResOKB)

/-- The checks of the kept constants in the list `l`, each with the answer to the question whether it is younger than `Nat.add`. -/
def atsB (ds : List ConstantInfo) (lu : GlobalDeclarations) (S : List At) (sws : List SelfW) (l : List (At × Bool)) : Bool :=
  l.all fun p => checkAtM walkC p.2 ds lu (S ++ opsAt lu) sws p.1

/-- One cut of the list of the kept constants. -/
theorem atsB_cut {ds : List ConstantInfo} {lu : GlobalDeclarations} {S : List At} {sws : List SelfW} {l : List (At × Bool)} (n : Nat)
    (h : atsB ds lu S sws (l.take n) = true) (h' : atsB ds lu S sws (l.drop n) = true) : atsB ds lu S sws l = true := by
  unfold atsB at *
  rw [← List.take_append_drop n l, List.all_append, h, h', Bool.and_self]

/-- **The run of the erased program from its parts**, each at literals. -/
theorem runM_of_parts {yg : Name → Bool} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {decls ds : List ConstantInfo} {lenv lu : GlobalDeclarations} {tb ub : LBTerm} {S : List At} {sws : List SelfW} {l : List (At × Bool)}
    (hd : collectDepsMachine view cfg e = .ok decls)
    (he : (match erasePureD view cfg decls e with | .ok (.untyped lenv (some tb), _) => some (lenv, tb) | _ => none) = some (lenv, tb))
    (hl : decEnv (natTest? lenv) lenv = some lu) (hb : (decC (natTest? lenv) tb).map (·.1) = some ub)
    (h1 : axResOKB lenv = true) (h2 : axResOKB lu = true) (hs : declsIn P ds = ds) (h3 : natCk ds lu = true) (h4 : opsCk ds lu = true)
    (hy : S.map (fun a => (a, yg a.1)) = l) (hS : atsB ds lu S sws l = true)
    (hw : walkC true ⟨ds, lu, S ++ opsAt lu, .nil, .nil, none⟩ travFuel .nil .nil 0 e ub = true) : RunM P yg view cfg e lenv tb := by
  have hr : runM view cfg e = some (decls, lenv, tb) := by
    unfold runM
    rw [hd]
    dsimp only
    split at he <;> simp_all
  obtain ⟨⟨u, hu, hc⟩, -, rfl⟩ := Option.map_eq_some_iff.1 hb
  refine ⟨decls, ds, xpEnv lu, xp u, S, sws, hr, hs ▸ declsIn_sub P ds, envUR_of_dec id hl h1 h2, hu, (closedn_xp _ _).trans hc, natCk_xp h3, opsCk_xp h4,
    checkProgM_xp ?_⟩
  have hf : (S.find? fun a => !checkAtM walkC (yg a.1) ds lu (S ++ opsAt lu) sws a) = none := by
    refine List.find?_eq_none.2 fun a ha => ?_
    subst hy
    have := List.all_eq_true.1 hS _ (List.mem_map_of_mem ha)
    simpa using this
  unfold checkProgM
  simp only [hf, hw, ite_true]

end NaturalModel.E4.Gen.Mach
