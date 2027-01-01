import Middle.Inline.Accept.SourceT
import Middle.Inline.Accept.ChainG
import Middle.Inline.Accept.Clean
import Middle.ComposeK.FinalLE

/-!
# The code generator accepts what the front makes

`ds` is a program that the front returns: `(tailK4 n₀ o).compile L = .ok ds`, for every choice `o` of the optional passes of the front.

* **`class_of_front`**: with the bounds `boundB ds` and `ctP ds`, the program without copies of shared constants is of the class of the emitter.
* **`emitClean_front`**: for every configuration `c`, `emitClean c ds` gives a text. `emitClean` is `emit` with a second attempt: without the optional passes, on `cpDs ds`.
* **`emits_of_front`**: `emit` itself gives a text if no function of `ds` makes a copy of a shared constant (`scP false ds`).

The bounds are computed from `ds`, before the passes of the back end. `Reads` is the one premise that is not a bound: VeIR's parser reads the text back.
-/

open Lean Lean.Compiler.LCNF
open EraseProof
open LcnfProof.LBEnv
open Pipeline Pipeline.Spec E2E.NatW
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.Inline.Arr.Copy
open Middle.ComposeK

namespace Middle.Inline.Accept

/-! ## The front's output -/

/-- **What holds of every program of the front**: the shape, the scope with copies, and every function can be freed of copies. -/
theorem front_facts {lenv : GlobalDeclarations} {t : LBTerm} {out : LcnfProof.PassB.PassBOut} (ho : LcnfProof.PassB.N.passBOut lenv t = .ok out)
    (hw : WfPure (Middle.M4.m4Ds out.decls)) :
    Sh (Middle.M4.m4Ds out.decls) ∧ scP true (Middle.M4.m4Ds out.decls) = true ∧ (Middle.M4.m4Ds out.decls).all okDecl = true := by
  obtain ⟨h1, h2⟩ := scDs_m4Ds (scDs_passBOut ho) hw
  have hs : scP true (Middle.M4.m4Ds out.decls) = true := scP_iff.2 h1
  have h3 := LcnfProof.PassB.N.WfB.NT.noTag_passBOut ho
  have hr : RootDs out.decls := fun d hd => rootOK_shapeN (shapeN_wrapDs_passBOut ho (wrapDecl d)
    (by simp only [wrapDs, List.mem_append, List.mem_map]; exact .inl ⟨d, hd, rfl⟩))
  exact ⟨sh_of_wf hw (noTag_m4Ds h3.1 h3.2).1 (root_m4Ds hr) hs, hs, h2⟩

/-- A program of the front is `m4Ds` of a program of pass B. -/
theorem front_eq {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds) :
    ∃ lenv t out, LcnfProof.PassB.N.passBOut lenv t = .ok out ∧ ds = Middle.M4.m4Ds out.decls := by
  obtain ⟨d4, h4, h5⟩ := PassI.comp_compile_ok.mp hc
  obtain ⟨d3, h3, hg⟩ := PassI.comp_compile_ok.mp h4
  obtain ⟨L', -, hb⟩ := PassI.comp_compile_ok.mp h3
  obtain ⟨-, rfl⟩ := chainGuardCompile_ok hg
  obtain ⟨out, ho, rfl⟩ := LcnfProof.PassB.N.WfB.passBCompile_ok hb
  cases h5
  exact ⟨_, _, out, ho, rfl⟩

/-- **The class of the front's output.** -/
theorem class_of_front {on : Bool} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds)
    (hb : boundB ds = true) (ht : ctP ds = true) : classB on (cpDs ds) = true := by
  obtain ⟨lenv, t, out, ho, rfl⟩ := front_eq hc
  obtain ⟨h1, h2, h3⟩ := front_facts ho hw
  exact class_of_copy h1 hb ht h2 h3

/-- **The code generator accepts everything that the front makes**, for every configuration, up to the bounds. -/
theorem emitClean_front {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds)
    (hw : WfPure ds) (hb : boundB ds = true) (ht : ctP ds = true) (hR : Reads (bare c).route (cpDs ds)) : ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := by
  obtain ⟨lenv, t, out, ho, rfl⟩ := front_eq hc
  obtain ⟨h1, h2, h3⟩ := front_facts ho hw
  exact emitClean_of_front h1 hb ht h2 h3 hR

/-- **The same with the class as a check after the passes** (`keepC`). -/
theorem keepC_front {on : Bool} {r : Route} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds)
    (hb : boundB ds = true) (ht : ctP ds = true) : classB on (keepC on r ds) = true := by
  obtain ⟨lenv, t, out, ho, rfl⟩ := front_eq hc
  obtain ⟨h1, h2, h3⟩ := front_facts ho hw
  exact keepC_class h1 hb ht h2 h3

/-- **`emit` without the optional passes** accepts a program of the front that makes no copy. -/
theorem emits_of_front {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds)
    (hb : boundB ds = true) (ht : ctP ds = true) (hs : scP false ds = true) (hR : Reads (bare c).route ds) : ∃ o, Hydropus.emit (bare c) ds = .ok o := by
  obtain ⟨lenv, t, out, ho, rfl⟩ := front_eq hc
  obtain ⟨h1, -, -⟩ := front_facts ho hw
  exact emits_of_class' (by rw [bare_pureDs]; exact class_of_sh h1 hb ht hs) (by rw [bare_pureDs]; exact hR)

/-! ## The compiler from the kernel front -/

/-- **From a λ□ program**: with the precondition of `tailK4`, for every choice of the optional λ□ passes, `WfPure` is a theorem. -/
theorem emitClean_tailK4 {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hp : (tailK4 n₀ o).pre L)
    (hc : (tailK4 n₀ o).compile L = .ok ds) (hb : boundB ds = true) (ht : ctP ds = true) (hR : Reads (bare c).route (cpDs ds)) :
    ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := emitClean_front hc ((tailK4 n₀ o).wf hp hc) hb ht hR

/-- **From the front's own premises**: the compiler `compileK4E` with its precondition; `WfPure` is a theorem here. -/
theorem emitClean_compileK4E (H : K1_frontM_statementLE) {c : Hydropus.Config} {n₀ : Nat} {p : FrontProg} {ds : Array (Decl .impure)} (hp : (pipelineKCLE H n₀).pre p)
    (hc : compileK4E n₀ p = .ok ds) (hb : boundB ds = true) (ht : ctP ds = true) (hR : Reads (bare c).route (cpDs ds)) :
    ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := by
  obtain ⟨L, -, h⟩ := compileK4E_ok hc
  exact emitClean_front h ((pipelineKCLE H n₀).wf hp hc) hb ht hR

end Middle.Inline.Accept
