import Middle.Inline.Accept.BigText
import Middle.Inline.Accept.Builds
import Middle.Inline.Accept.NoOwn
import Middle.Inline.Accept.TypedClass
import Middle.Inline.Accept.PartOK
import Middle.Inline.Accept.Clean
import Middle.Inline.Accept.KernOK

/-!
# The module for numbers of any size, from the class

`emit_big` (`BigText.lean`) has premises on the built module. Here they follow from the class of the program and from checks of the program and of the emitted text:

* `noKernels ds`: the program reaches neither `Prim.subShift` nor `Prim.subMulAddShift`, which the model of the correctness theorem does not have. **With the pass `kernels`
  in the list this is no premise** (`emit_big_passes`).
* `noOwn ds`: no reachable declaration has the symbol of a function of the number run-time. Every program of the front has it (`noOwn_front`).
* `gepB`: the offset of each field access fits in 32 bits. The class has no bound on the index of a projection. The rest of the condition `modW` for the build (each name
  is bound once and is defined before its use with the type of the use, the labels are known, the functions have different names) follows from the class: `modW_class`.
* `printableB`: the total reader `Hydropus.Print.readMlir` takes the printed module back. `emit` computes it, so it is necessary (`big_printable`), and the class does not
  imply it: a function with the name `llvm.foo` is of the class (`BigTest.lean`).
* `ReadBack`: VeIR's parser reads the printed module. **The only premise about VeIR's parser.**

**`bigOK_class`**: the premises of `emit_big`. **`emit_big_class`**: `emit` writes the module for numbers of any size. **`emit_big_front`**: for a program of the front,
with the bounds of the front, without the optional passes. **`emitFile_front`**: the function of the tool for files gives a text for every program of the front.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open PureVeir.Proof.Loop
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.Inline.Arr.Copy
open Middle.ComposeK
open EraseProof LcnfProof.LBEnv Pipeline Pipeline.Spec E2E.NatW
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok buildModule buildModule_spec)
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Accept

/-- The names of the emitted module are few, also with the functions of the number run-time. -/
theorem names_len {X : Cnt} {root : Name} (h : (X.R root).length ≤ maxNames) :
    (allNames X root ++ (NumAlloc.ownFns ++ Big.ownDecls).map (·.name)).length < 2 ^ 59 := by
  have h1 : (List.cons "pg_apply_1" (List.cons arrIncFn.name (auxNames ++ List.cons incFnLit.name (List.cons Ren.decFnNLit.name
      (List.cons freeExtern.name (List.cons freeBigExtern.name List.nil)))))).length < 1000 := by decide +kernel
  have h3 : ((NumAlloc.ownFns ++ Big.ownDecls).map (·.name)).length < 1000 := by decide +kernel
  have h2 : maxNames = 1000000000000 := rfl
  rw [List.length_append]
  unfold allNames
  rw [List.length_append, List.length_append, List.length_map, List.length_map]
  omega

/-- **The module has fewer than `2^59` functions**, for a program of the class. -/
theorem few_big {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag ds = true) (hC : emitR eV mainName (srcDs ds) r.kind = .ok C) (hq : buildC (bigC r.direct r.natTag r.loops C) = some q) :
    q.C.module.funcs.length < 2 ^ 59 := by
  rw [hd] at hq
  obtain ⟨e, hB⟩ := buildC_ok hq
  have hg := (Bool.and_eq_true_iff.1 (class_gate hp h)).1
  unfold rcCheckR at hg
  simp only [Bool.and_eq_true] at hg
  have hfs : q.C.module.funcs = ((Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs.filter
    fun f => !((NumAlloc.ownFns ++ Big.ownDecls).any fun g => g.name == f.name)) ++ (NumAlloc.ownFns ++ Big.ownDecls) := by rw [e]; rfl
  have h1 := nodup_len (buildModule_spec hB).1 (q := allNames (cntR r.kind ds) mainName ++ (NumAlloc.ownFns ++ Big.ownDecls).map (·.name)) fun m hm => by
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hm
    rw [hfs] at hfn
    rcases List.mem_append.1 hfn with hfn | hfn
    · refine List.mem_append_left _ ?_
      have h2 := (List.mem_filter.1 hfn).1
      rw [Arena.arMod_funcs, loopMod_funcs, List.map_map] at h2
      obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 h2
      have e1 : (((fun fn => RcTag.tagFn r.natTag (Arena.alcFn false fn)) ∘ loopFnIf r.loops) g).name = g.name := by
        show (Middle.Inline.Tag.tagF r.natTag (loopFnIf r.loops g)).name = g.name
        rw [Middle.Inline.Tag.tagF_name, loopFnIf_name]
      rw [e1]
      exact names_of_gate rfl hg.1.2 hC g hgm
    · exact List.mem_append_right _ (List.mem_map_of_mem hfn)
  rw [List.length_map] at h1
  exact Nat.lt_of_le_of_lt h1 (names_len (cntGate_sound hg.1.2).size)

/-- **The premises of `emit_big`**, for a program of the class with `noKernels` and `noOwn` whose text has `gepB`. -/
theorem bigOK_class {r : Route} {ds : Array (Decl .impure)} {C : Compiled} (hd : r.direct = false) (hp : r.kind.projB = true) (h : classB r.natTag ds = true)
    (hk : noKernels ds = true) (ho : noOwn ds = true) (hC : emitR eV mainName (srcDs ds) r.kind = .ok C)
    (hg : gepB (bigC r.direct r.natTag r.loops C).module = true) : ∃ q, q.C = bigC r.direct r.natTag r.loops C ∧ BigOK r ds C q := by
  obtain ⟨b, hb⟩ := buildModule_ok (modW_class hd hp h hC hg)
  have hq : buildC (bigC r.direct r.natTag r.loops C) = some ⟨bigC r.direct r.natTag r.loops C, b⟩ := by unfold buildC; rw [hb]
  exact ⟨_, rfl, unanswered_class hp h hk C, hq, few_big hd hp h hC hq, moduleB_class hd hp h ho hC hq,
    ownFree_class hd hp h ho hC⟩

/-- The part of the module, if it is printed. -/
theorem part_class {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (h : BigOK r ds C q) (e : q.C = bigC r.direct r.natTag r.loops C)
    (hm : modW (bigC r.direct r.natTag r.loops C).module = true) : ∃ q', partOf q = some q' := by
  have h1 := h.shapes
  unfold moduleB at h1
  simp only [Bool.and_eq_true] at h1
  exact partOf_some h.built (e ▸ hm) (exts_of_linked h1.1.1)

/-- **The text that is printed**: the module without the functions that no run reaches, or with the option `io` the whole module. -/
def printedC (c : Hydropus.Config) (C : Compiled) : Compiled :=
  let B := bigC c.route.direct c.route.natTag c.route.loops C
  if c.io = .none then partC B else B

/-- **`emit` writes the module for numbers of any size**, for a program that is of the class after the passes. The premises on the emitted module `C` are the check
`gepB` of its text, the check `printableB` of the module that is printed, which `emit` computes itself (`big_printable`: it is necessary), and `ReadBack`, the one premise
about VeIR's parser. -/
theorem emit_big_class {c : Hydropus.Config} {ds : Array (Decl .impure)} (hn : c.numbers = .any) (h : classB c.route.natTag (c.route.pureDs ds) = true)
    (hk : noKernels (c.route.pureDs ds) = true) (ho : noOwn (c.route.pureDs ds) = true)
    (hT : ∀ C, emitR eV mainName (srcDs (c.route.pureDs ds)) c.route.kind = .ok C →
      gepB (bigC c.route.direct c.route.natTag c.route.loops C).module = true ∧
        Hydropus.Print.printableB (printedC c C).module = true ∧ ReadBack (printedC c C)) :
    ∃ o, Hydropus.emit c ds = .ok o ∧ o.big = true := by
  obtain ⟨C, hC⟩ := class_emits (route_projB c) h
  obtain ⟨h1, h2⟩ := hT C hC
  obtain ⟨q, e, hB⟩ := bigOK_class (route_direct c) (route_projB c) h hk ho hC h1
  refine emit_big hn h hC hB ?_
  unfold Printed
  unfold printedC at h2
  by_cases hio : c.io = .none
  · rw [ite_eq_left hio]
    dsimp only at h2
    rw [ite_eq_left hio, ← e] at h2
    have hm : modW (partC q.C).module = true := by
      rw [e]
      exact modW_sub (modW_class (route_direct c) (route_projB c) h hC h1) List.filter_sublist
    obtain ⟨b, hb⟩ := buildModule_ok hm
    have hq' : buildC (partC q.C) = some ⟨partC q.C, b⟩ := by unfold buildC; rw [hb]
    exact ⟨_, hq', h2⟩
  · rw [ite_eq_right hio]
    dsimp only at h2
    rw [ite_eq_right hio, ← e] at h2
    exact h2

/-- The options have the pass `kernels`. -/
theorem hasKernels_config {c : Hydropus.Config} (h1 : c.optimize = true) (h2 : c.inline = true) (h3 : c.without.contains Passes.kernels.name = false) :
    hasKernels c.route = true := by
  unfold hasKernels Hydropus.Config.route
  rw [ite_eq_left h1, ite_eq_left h2]
  dsimp only
  rw [h3]
  rfl

/-- **`emit_big_class` without the premise `noKernels`**, for the options with the pass `kernels`, as the default ones: the program may call `Prim.subShift` and
`Prim.subMulAddShift`. `ready` is a check of the program before the passes: no function has the name of one that the pass adds. A program of the front has it
(`emit_big_front_passes`). -/
theorem emit_big_passes {c : Hydropus.Config} {ds : Array (Decl .impure)} (hn : c.numbers = .any) (hr : hasKernels c.route = true) (hR : ready ds = true)
    (h : classB c.route.natTag (c.route.pureDs ds) = true) (ho : noOwn (c.route.pureDs ds) = true)
    (hT : ∀ C, emitR eV mainName (srcDs (c.route.pureDs ds)) c.route.kind = .ok C →
      gepB (bigC c.route.direct c.route.natTag c.route.loops C).module = true ∧
        Hydropus.Print.printableB (printedC c C).module = true ∧ ReadBack (printedC c C)) :
    ∃ o, Hydropus.emit c ds = .ok o ∧ o.big = true := emit_big_class hn h (noKernels_route hr hR) ho hT

/-- The program that the front returns has what the pass `kernels` needs. -/
theorem ready_front {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds) :
    ready ds = true := by
  obtain ⟨lenv, t, out, ho, rfl⟩ := front_eq hc
  have hr : RootDs out.decls := fun d hd => rootOK_shapeN (shapeN_wrapDs_passBOut ho (wrapDecl d)
    (by simp only [wrapDs, List.mem_append, List.mem_map]; exact .inl ⟨d, hd, rfl⟩))
  exact ready_of_root (root_m4Ds hr) hw.wcheck

/-- **A program of the front reaches no kernel after the passes**, for every route with the pass `kernels`. The premise on the program is `WfPure ds`. It is a theorem for a
source with the precondition of `tailK4` (`Accept/Main.lean`). -/
theorem noKernels_front {r : Route} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hr : hasKernels r = true)
    (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds) : noKernels (r.pureDs ds) = true := noKernels_route hr (ready_front hc hw)

/-- **For a program of the front that is of the class after the passes the model answers each call** that a run can reach. -/
theorem unanswered_front {r : Route} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hp : r.kind.projB = true) (hr : hasKernels r = true)
    (hc : (tailK4 n₀ o).compile L = .ok ds) (hw : WfPure ds) (h : classB r.natTag (r.pureDs ds) = true) (C : Compiled) :
    unansweredOn r (r.pureDs ds) C = List.nil := unanswered_route hp hr h (ready_front hc hw) C

/-- **`emit_big_passes` for a program of the front.** The premises that are left: `WfPure ds`, the class after the passes, `noOwn` after the passes, and in `hT`, on the emitted
module, the checks `gepB` and `printableB` and the premise `ReadBack` about VeIR's parser. -/
theorem emit_big_front_passes {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds)
    (hw : WfPure ds) (hn : c.numbers = .any) (hr : hasKernels c.route = true) (h : classB c.route.natTag (c.route.pureDs ds) = true)
    (ho : noOwn (c.route.pureDs ds) = true)
    (hT : ∀ C, emitR eV mainName (srcDs (c.route.pureDs ds)) c.route.kind = .ok C →
      gepB (bigC c.route.direct c.route.natTag c.route.loops C).module = true ∧
        Hydropus.Print.printableB (printedC c C).module = true ∧ ReadBack (printedC c C)) :
    ∃ o, Hydropus.emit c ds = .ok o ∧ o.big = true := emit_big_passes hn hr (ready_front hc hw) h ho hT

/-! ## The program that a front returns, at every option -/

/-- At the options `c.onlyCopies` the code generator gets the program without its copies. -/
theorem onlyCopies_pureDs (c : Hydropus.Config) (ds : Array (Decl .impure)) : c.onlyCopies.route.pureDs ds = cpDs ds := by
  have h1 : c.onlyCopies.route.without.contains copyprop.name = false := by
    unfold Hydropus.Config.route Hydropus.Config.onlyCopies
    dsimp only
    split <;> simp [copyprop, Passes.trap]
  have h2 : c.onlyCopies.route.without.contains Passes.trap.name = true := by
    unfold Hydropus.Config.route Hydropus.Config.onlyCopies
    dsimp only
    split <;> simp
  have h3 : c.onlyCopies.route.inl = none := by
    unfold Hydropus.Config.route Hydropus.Config.onlyCopies
    dsimp only
    split <;> rfl
  have h4 : c.onlyCopies.route.cut = false := by
    unfold Hydropus.Config.route Hydropus.Config.onlyCopies
    dsimp only
    split <;> rfl
  have h : Passes.itemsPasses c.onlyCopies.route.items = List.cons copyprop List.nil := by
    unfold Route.items Route.allItems Passes.backItems Passes.without
    rw [h3, h4]
    cases c.onlyCopies.route.trap <;> simp only [List.nil_append, List.append_nil, List.filterMap_cons, List.filterMap_nil, h1, h2, ite_true, ite_false,
      Bool.false_eq_true] <;> rfl
  unfold Route.pureDs
  rw [h, runPasses_copyprop]
  rfl

theorem onlyCopies_ok {c : Hydropus.Config} {ds : Array (Decl .impure)} {o : Hydropus.Output} (h : Hydropus.emit c.onlyCopies ds = .ok o) :
    ∃ c' o', Hydropus.emitFile c ds = .ok (c', o') := by
  have hl : ∃ o', Hydropus.emitWith c.onlyCopies ds (Fast.coresOf c.onlyCopies.route ds) = .ok o' := by
    unfold Hydropus.emit at h
    dsimp only at h
    split at h
    · exact ⟨_, by assumption⟩
    · cases h
  obtain ⟨o', hl⟩ := hl
  unfold Hydropus.emitFile
  dsimp only
  rw [hl]
  dsimp only
  repeat' split
  all_goals exact ⟨_, _, rfl⟩

/-- The options `c.onlyKernels` have the pass `kernels` if `c` has it. -/
theorem hasKernels_only {c : Hydropus.Config} (h : hasKernels c.route = true) : hasKernels c.onlyKernels.route = true := by
  have hw : c.route.without = c.without := by unfold Hydropus.Config.route; split <;> rfl
  have hw' : c.onlyKernels.route.without = c.onlyKernels.without := by unfold Hydropus.Config.route; split <;> rfl
  have hi : c.onlyKernels.route.inl = c.route.inl := by unfold Hydropus.Config.route Hydropus.Config.onlyKernels; dsimp only; split <;> rfl
  unfold hasKernels at h ⊢
  rw [hw] at h
  rw [hw', hi]
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine Bool.and_eq_true_iff.2 ⟨h1, ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h2 ⊢
  unfold Hydropus.Config.onlyKernels
  dsimp only
  intro hm
  rcases List.mem_append.1 (List.mem_filter.1 hm).1 with hm | hm
  · simpa using (List.mem_filter.1 hm).2
  · exact h2 hm

/-- **The attempt with `c.onlyKernels` reaches no kernel**, so the model of the correctness theorem answers its calls. -/
theorem noKernels_only {c : Hydropus.Config} {ds : Array (Decl .impure)} (h : hasKernels c.route = true) (hR : ready ds = true) :
    noKernels (c.onlyKernels.route.pureDs ds) = true := noKernels_route (hasKernels_only h) hR

/-- **The tool's function for files, `emitFile`, gives a text for every program of the front**, at every option and whatever the passes do, for `WfPure ds`, within the bounds
`boundB` and `ctP`, which `validate` prints, and if VeIR reads the module back. By `emitFile_ok` it is the text of `emit` at the options that it names, so the theorems about
`emit` are about this text. The last attempt is that without `kernels`. If the program calls a kernel, `emitFile` first tries `c.onlyKernels` (`noKernels_only`); if that is refused
too, the text calls the kernel, the model does not answer the call, and `validate` refuses the program (`Hydropus.modelOK`). -/
theorem emitFile_front {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds)
    (hw : WfPure ds) (hb : boundB ds = true) (ht : ctP ds = true) (hR : Reads c.onlyCopies.route (cpDs ds)) :
    ∃ c' o, Hydropus.emitFile c ds = .ok (c', o) := by
  obtain ⟨o, h⟩ := emits_of_class' (c := c.onlyCopies) (ds := ds) (by rw [onlyCopies_pureDs]; exact class_of_front hc hw hb ht)
    (by rw [onlyCopies_pureDs]; exact hR)
  exact onlyCopies_ok h

/-- **For a program of the front**, with the bounds of the front, without the optional passes and without the copies of shared constants. `noOwn` is no premise here. -/
theorem emit_big_front {c : Hydropus.Config} {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds)
    (hw : WfPure ds) (hb : boundB ds = true) (ht : ctP ds = true) (hn : c.numbers = .any) (hk : noKernels (cpDs ds) = true)
    (hT : ∀ C, emitR eV mainName (srcDs (cpDs ds)) (bare c).route.kind = .ok C →
      gepB (bigC (bare c).route.direct (bare c).route.natTag (bare c).route.loops C).module = true ∧
        Hydropus.Print.printableB (printedC (bare c) C).module = true ∧ ReadBack (printedC (bare c) C)) :
    ∃ o, Hydropus.emit (bare c) (cpDs ds) = .ok o ∧ o.big = true := by
  refine emit_big_class (c := bare c) hn ?_ ?_ ?_ ?_ <;> rw [bare_pureDs]
  · exact class_of_front hc hw hb ht
  · exact hk
  · exact (noOwn_front hc).2
  · exact hT

end Middle.Inline.Accept
