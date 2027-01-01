import Middle.Inline.Accept.Emit

/-!
# The number of functions of the module

The theorems on the built module ask fewer than `2^59` functions (`FewFuncs`). **`few_of_gate`**: the emitter reaches at most `10^12` names, and a function of the
module is that of a reached name, its closure code, or one of the fixed functions of the emitter. So with distinct names the bound always holds, and
`buildModule` asks distinct names. **`emits_of_class'`** is `emits_of_class` without the bound.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink
open Middle.Inline.Hyd Middle.Inline.Dir Middle.Inline.Big
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR fuelR rcCheckR0)
open Middle.RouteRR.RcM (checkedText)

namespace Middle.Inline.Accept

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

/-- The names of the functions of the emitted module. -/
def allNames (X : Cnt) (root : Name) : List String :=
  (X.R root).map (fun f => mangle (nameStr f)) ++ ((X.R root).map (fun f => mangle (nameStr f) ++ "._clo") ++
    List.cons "pg_apply_1" (List.cons arrIncFn.name (auxNames ++ List.cons incFnLit.name (List.cons Ren.decFnNLit.name
      (List.cons freeExtern.name (List.cons freeBigExtern.name List.nil))))))

theorem allNames_len (h : (X.R root).length ≤ maxNames) : (allNames X root).length < 2 ^ 59 := by
  have h1 : (List.cons "pg_apply_1" (List.cons arrIncFn.name (auxNames ++ List.cons incFnLit.name (List.cons Ren.decFnNLit.name
      (List.cons freeExtern.name (List.cons freeBigExtern.name List.nil)))))).length < 1000 := by decide +kernel
  unfold allNames
  rw [List.length_append, List.length_append, List.length_map, List.length_map]
  have h2 : maxNames = 1000000000000 := rfl
  omega

/-- **Each function of the emitted module has one of these names.** -/
theorem names_of_gate (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) :
    ∀ fn ∈ C.module.funcs, fn.name ∈ allNames X root := by
  have G := cntGate_sound h
  have hmok : ∀ q ∈ (passR (progC (dsOf e (reachD root ds) ds)) root K).2.2, q.2 ≠ 0 := by
    have h1 := G.mok
    rw [← hX] at h1
    simpa [cntOf] using h1
  obtain ⟨C0, mine, h0, hm, hF⟩ := compileProgRCBR_run hmok hC
  have hOK : CntOK (passR (progC (dsOf e (reachD root ds) ds)) root K).1 X := hX ▸ cntOf_ok e root ds K
  have W := G.work hOK
  have hdecl : ∀ {f : Name} {d : Decl .impure}, f ∈ X.R root → (passR (progC (dsOf e (reachD root ds) ds)) root K).1.decl? f = some d →
      d ∈ X.all ∧ d.name = f := by
    intro f d hf hd
    cases hq : (progC X.all).decl? f with
    | none => rw [W.none f hf hq] at hd; cases hd
    | some d' =>
      have hd' : X.all.find? (fun d => d.name == f) = some d' := hq
      have h1 := List.mem_of_find?_eq_some hd'
      have h2 : d'.name = f := by simpa using List.find?_some hd'
      have h3 := W.decl d' h1
      rw [h2, hd] at h3
      cases h3
      exact ⟨h1, h2⟩
  have hk := compileProg_kinds W.progE (fun r hr => by obtain rfl : r = root := by simpa using hr
                                                       exact W.root_in) (by simp) (fun f d hf hd => (hdecl hf hd).2) h0
  have hcs : ∀ g ∈ X.Cs root, g ∈ X.R root := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((Live.Reu.rcFragR_sound G.frag).clo g hg).1
    exact G.reached d (List.mem_append_left _ hd)
  have h1 : ∀ fn ∈ C0.module.funcs, fn.name ∈ allNames X root := by
    intro fn hfn
    unfold allNames
    rcases hk fn hfn with ⟨f, hf, -, h2⟩ | ⟨g, f, d, b, hf, hd, hb, hg, h2, -⟩ | h2 | h2 | ⟨-, h2⟩
    · rw [h2]; exact List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)
    · rw [h2]
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hcs g ?_, rfl⟩))
      obtain ⟨h3, h4⟩ := hdecl hf hd
      show g ∈ csOf (X.R root) X.all
      unfold csOf
      rw [List.mem_eraseDups]
      refine List.mem_flatMap.2 ⟨d, ?_, ?_⟩
      · unfold keep
        exact List.mem_filter.2 ⟨h3, by simpa [h4] using hf⟩
      · unfold closD
        rw [hb]
        exact List.mem_filterMap.2 ⟨_, hg, rfl⟩
    · rw [h2]; simp
    · rw [h2]; simp
    · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2))))
  intro fn hfn
  rw [hF] at hfn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hfn
  rw [inlineDec_name]
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    unfold repF
    split
    · rw [show applyRCLit.name = "pg_apply_1" from by decide +kernel]
      unfold allNames
      simp
    · split
      · rename_i g'' hf'
        have h3 : g''.name = g'.name := by simpa using List.find?_some hf'
        rw [h3]
        exact h1 g' hg'
      · exact h1 g' hg'
  · unfold allNames
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

/-- **The bound on the number of functions holds for every module with distinct names.** -/
theorem few_of_gate (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C)
    (hn : (C.module.funcs.map (·.name)).Nodup) : C.module.funcs.length < 2 ^ 59 := by
  have h1 := nodup_len hn fun m hm => by
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hm
    exact names_of_gate hX h hC fn hfn
  rw [List.length_map] at h1
  exact Nat.lt_of_le_of_lt h1 (allNames_len (cntGate_sound h).size)

/-- A module that VeIR reads back has fewer than `2^59` functions, for a program of the class. -/
theorem few_of_reads {r : Route} {ds : Array (Decl .impure)} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag ds = true) (hR : Reads r ds) : Few r ds := by
  intro C' hC'
  obtain ⟨t, ht⟩ := hR C' hC'
  obtain ⟨-, b, hb⟩ := Middle.RouteRR.RcR.checkedText_ok ht
  have hn := (Middle.RouteRR.RcM.buildModule_spec hb).1
  obtain ⟨C, hC⟩ := class_emits (K := r.kind) hp h
  unfold moduleOf at hC'
  rw [hC, hd] at hC'
  obtain rfl : modD false r.natTag r.loops C = C' := Except.ok.inj hC'
  rw [modD_off] at hn ⊢
  rw [PureVeir.Proof.RcTag.natTag_funcs, loopMod_funcs] at hn ⊢
  rw [List.length_map, List.length_map]
  have h1 := class_gate hp h
  have h2 := (Bool.and_eq_true_iff.1 h1).1
  unfold rcCheckR at h2
  simp only [Bool.and_eq_true] at h2
  refine few_of_gate rfl h2.1.2 hC ?_
  rw [List.map_map, List.map_map] at hn
  have e : ((fun f : MFunc => f.name) ∘ PureVeir.Proof.RcTag.tagFn r.natTag) ∘ loopFnIf r.loops = fun f : MFunc => f.name := by
    funext f
    show (Middle.Inline.Tag.tagF r.natTag (loopFnIf r.loops f)).name = f.name
    rw [Middle.Inline.Tag.tagF_name, loopFnIf_name]
  rw [e] at hn
  exact hn

/-- **`emits_of_class` without the bound on the number of functions**: the only premise beside the class is that VeIR reads the module back. -/
theorem emits_of_class' {c : Hydropus.Config} {ds : Array (Decl .impure)} (h : classB c.route.natTag (c.route.pureDs ds) = true)
    (hR : Reads c.route (c.route.pureDs ds)) : ∃ o, Hydropus.emit c ds = .ok o :=
  emits_of_class h (few_of_reads (route_direct c) (route_projB c) h hR) hR

end Middle.Inline.Accept
