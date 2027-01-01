import Middle.Inline.Accept.ModuleOK
import Middle.Inline.Accept.Main

/-!
# The premise `noOwn` of `moduleB_class`

* **`noOwn_front`**: it holds of every program that the front returns, before and after the removal of copies.
* **`noOwn_needed`**: the class alone does not give `moduleB`. The program `numAlloc` has a function with the name `pg_num_alloc`, is of the class, and `moduleB` is false for
  every module that `buildC` gives.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Proof.Loop PureVeir.Proof.RcLink PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcRlink (emitR tableGR cntOf emit_linkR cntGate)
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok build_noBody)
open Middle.Inline.Big Middle.Inline.Hyd
open Middle.Inline.Arr.Copy
open Middle.ComposeK
open EraseProof LcnfProof.LBEnv Pipeline Pipeline.Spec E2E.NatW
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Accept

/-! ## The front -/

/-- A name of the front has no symbol of the number run-time. -/
theorem rootOK_own {n : Name} (h : rootOK n = true) : mangle (nameStr n) ∉ ownNames := by
  have h5 := root_take5 h
  rw [← sy_toList] at h5
  have hfix : (ownNames.all fun s => !pre5.contains (s.toList.take 5)) = true := by decide +kernel
  intro hc
  have h1 := List.all_eq_true.1 hfix _ hc
  have h2 : pre5.contains ((mangle (nameStr n)).toList.take 5) = true := List.contains_iff_mem.2 h5
  rw [h2] at h1
  cases h1

theorem noOwn_of_root {ds : Array (Decl .impure)} (h : RootDs ds) : noOwn ds = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hd).1
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, apD_name]
  exact rootOK_own (root_wrapDs h d' hd')

theorem root_cpDs {ds : Array (Decl .impure)} (h : RootDs ds) : RootDs (cpDs ds) := by
  unfold cpDs
  split
  · exact root_map (fun d => rfl) h
  · exact h

/-- **The premise holds of every program of the front**, without hypotheses on the program of the user. -/
theorem noOwn_front {n₀ : Nat} {o : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hc : (tailK4 n₀ o).compile L = .ok ds) :
    noOwn ds = true ∧ noOwn (cpDs ds) = true := by
  obtain ⟨lenv, t, out, ho, rfl⟩ := front_eq hc
  have hr : RootDs out.decls := fun d hd => rootOK_shapeN (shapeN_wrapDs_passBOut ho (wrapDecl d)
    (by simp only [wrapDs, List.mem_append, List.mem_map]; exact .inl ⟨d, hd, rfl⟩))
  exact ⟨noOwn_of_root (root_m4Ds hr), noOwn_of_root (root_cpDs (root_m4Ds hr))⟩

/-! ## The class alone is not enough -/

/-- **`moduleB` is false** if a function of the emitted module has a body and the name of a declaration of the number run-time. -/
theorem moduleB_false {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hd : r.direct = false) (hq : buildC (bigC r.direct r.natTag r.loops C) = some q)
    {fn : MFunc} (hf : fn ∈ (Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs) (hb : fn.blocks ≠ List.nil) (hn : fn.name ∈ Big.ownDecls.map (·.name)) :
    moduleB r ds C q = false := by
  rw [hd] at hq
  obtain ⟨e, hB⟩ := buildC_ok hq
  have hown : ((ownFns ++ Big.ownDecls).all fun g => !(Big.ownDecls.map (·.name)).contains g.name || g.blocks.isEmpty) = true := by decide +kernel
  have h1 : q.b.functions[sym fn.name]? = none := by
    refine build_noBody hB fun g hg hname => ?_
    have hfs : q.C.module.funcs = ((Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs.filter
      fun f => !((ownFns ++ Big.ownDecls).any fun g => g.name == f.name)) ++ (ownFns ++ Big.ownDecls) := by rw [e]; rfl
    rw [hfs] at hg
    rcases List.mem_append.1 hg with hg | hg
    · have h2 := (List.mem_filter.1 hg).2
      obtain ⟨g', hg', e'⟩ := List.mem_map.1 hn
      rw [Bool.not_eq_true', List.any_eq_false] at h2
      exact absurd (by simp [hname, e']) (h2 g' (List.mem_append_right _ hg'))
    · have h2 := List.all_eq_true.1 hown g hg
      rw [hname, List.contains_iff_mem.2 hn] at h2
      simpa using h2
  rw [Bool.eq_false_iff]
  intro h
  unfold moduleB at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  rw [hd] at h2
  have h3 := List.all_eq_true.1 h2 fn hf
  rw [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3
  · exact hb (by simpa using h3)
  · have h4 : (Middle.Inline.Big.bare q).functions[sym fn.name]? = none := h1
    unfold shapedB at h3
    split at h3
    · unfold funcShapedA at h3
      rw [h4] at h3
      simp at h3
    · unfold funcShapedB at h3
      rw [h4] at h3
      simp at h3

/-- **So it is false for every program of the class** that compiles a function with such a name. -/
theorem moduleB_taken {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag ds = true) (hC : emitR eV mainName (srcDs ds) r.kind = .ok C) (hq : buildC (bigC r.direct r.natTag r.loops C) = some q)
    {s : String} (hs : s ∈ Big.ownDecls.map (·.name)) (hk : sym s ∈ (tableGR mainName (cntR r.kind ds)).map (·.1)) : moduleB r ds C q = false := by
  obtain ⟨h1, h2, h3, -⟩ := classB_parts h
  obtain ⟨t1, t2⟩ := Gate.classR_text (e := eV) (K := r.kind) (on := r.natTag) (lp := r.loops) hp fresh_eV h1 h2 h3 false C
  have hg := (Bool.and_eq_true_iff.1 (class_gate hp h)).1
  unfold RcRlink.rcCheckR at hg
  simp only [Bool.and_eq_true] at hg
  have hX : cntOf eV mainName (uqP (srcA ds)) r.kind = cntR r.kind ds := by unfold cntR; rw [srcDs_uq]
  rw [hX] at t1 t2
  obtain ⟨p, hpm, e⟩ := List.mem_map.1 hk
  have h4 := (emit_linkR rfl hg.1.2 hC).2.1 p hpm
  have h5 := List.mem_of_find?_eq_some h4
  have h6 : sym (inlineDec p.2).name = p.1 := by simpa using List.find?_some h4
  have h7 : finF r.natTag r.loops p.2 = RcTag.tagFn r.natTag (loopFnIf r.loops (inlineDec p.2)) := by
    rw [(loopChk_sound t1).2 p hpm]; rfl
  have h8 : finF r.natTag r.loops p.2 ∈ (Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs := by
    rw [Arena.arMod_funcs, loopMod_funcs, List.map_map]
    exact List.mem_map.2 ⟨_, h5, h7.symm⟩
  have h9 : (finF r.natTag r.loops p.2).blocks ≠ List.nil := by
    unfold rcOutL at t2
    simp only [Bool.and_eq_true] at t2
    have h10 : (p.1, finF r.natTag r.loops p.2) ∈ tableLT false r.natTag r.loops (tableGR mainName (cntR r.kind ds)) := by
      rw [tableLT_eq]; exact List.mem_map.2 ⟨p, hpm, rfl⟩
    simpa using List.all_eq_true.1 t2.1.2 _ h10
  refine moduleB_false hd hq h8 h9 ?_
  rw [finF_name, show p.2.name = s from sym_inj (h6.trans e)]
  exact hs

/-- A program with a function that has the name of the allocator of numbers. -/
def numAlloc : Array (Decl .impure) := callName `pg_num_alloc

theorem numAlloc_class : classB plain.route.natTag numAlloc = true := by decide +kernel

/-- **`classB` alone does not give `moduleB`**: the premise `noOwn` of `moduleB_class` is needed. -/
theorem noOwn_needed : classB plain.route.natTag numAlloc = true ∧ noOwn numAlloc = false ∧
    ∃ C, emitR eV mainName (srcDs numAlloc) plain.route.kind = .ok C ∧
      ∀ q, buildC (bigC plain.route.direct plain.route.natTag plain.route.loops C) = some q → moduleB plain.route numAlloc C q = false := by
  obtain ⟨C, hC⟩ := class_emits (K := plain.route.kind) (route_projB plain) numAlloc_class
  refine ⟨numAlloc_class, by decide +kernel, C, hC, fun q hq => ?_⟩
  refine moduleB_taken (route_direct plain) (route_projB plain) numAlloc_class hC hq (s := "pg_num_alloc") (by decide +kernel) ?_
  unfold tableGR
  rw [Live.Reu.tableR_fst]
  exact List.mem_map_of_mem (by decide +kernel)

end Middle.Inline.Accept
