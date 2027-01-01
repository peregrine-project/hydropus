import Middle.Inline.Accept.Emitted

/-!
# The functions of the emitted module have different names

**`compileProg_nodup`**: the list of the names of `compileProg`, in its order: the reached names, the closures, `pg_apply_1`, and a part of a fixed list. **`emit_nodup`**:
for a program that the gate accepts, the functions of the emitted module have different names.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skFn tableR namesR)
open Middle.EmitWf (realFnOf_name forIn_list_inv_mem forIn_array_inv_mem forIn_range_inv except_bind_ok)
open Veir.Data

namespace Middle.Inline.Accept

/-- The name of a function and of the closure code of a function. -/
abbrev fnN (f : Name) : String := mangle (nameStr f)
abbrev cloN (g : Name) : String := mangle (nameStr g) ++ "._clo"

theorem applE_clos_nodup : ∀ {l : List MEff} {s : ModState}, s.clos.toList.Nodup → (applE l s).clos.toList.Nodup
  | [], _, h => h
  | o :: l, s, h => by
    refine applE_clos_nodup (l := l) (s := o.app s) ?_
    cases o with
    | ref g => simp only [MEff.app]; split <;> exact h
    | clo g =>
      simp only [MEff.app]
      split
      · exact h
      · rename_i hg
        exact nodup_push h fun hm => hg (by simpa using hm)
    | width c k w => simp only [MEff.app]; split <;> exact h

/-- A loop that adds some of the elements of a list. -/
theorem forIn_some {ε : Type} {base : List String} {f : MFunc → Array MFunc → Except ε (ForInStep (Array MFunc))}
    (hf : ∀ e b r, f e b = .ok r → r = .yield (b.push e) ∨ r = .yield b) {l : List MFunc} {a a' : Array MFunc} (ha : a.toList.map (·.name) = base)
    (h : forIn l a f = .ok a') : ∃ ex : List String, ex.Sublist (l.map (·.name)) ∧ a'.toList.map (·.name) = base ++ ex := by
  have := ex_forIn_list (I := fun pre s => ∃ ex : List String, ex.Sublist (pre.map (·.name)) ∧ s.toList.map (·.name) = base ++ ex) (f := f) ?_ l List.nil a a'
    ⟨List.nil, List.Sublist.refl _, by rw [ha]; simp⟩ h
  · simpa using this
  · rintro pre e s r ⟨ex, h1, h2⟩ hr
    rcases hf e s r hr with rfl | rfl
    · refine ⟨_, rfl, ex ++ [e.name], ?_, by simp [h2]⟩
      rw [List.map_append]; exact h1.append (List.Sublist.refl _)
    · refine ⟨_, rfl, ex, ?_, h2⟩
      rw [List.map_append]; exact h1.trans (List.sublist_append_left _ _)

/-- The names that `compileProg` can add at the end. -/
def tailN : List String := rtExterns.map (·.name) ++ (realExterns.map (·.name) ++ [arrIncFn.name])

/-- **The names of a compiled module**, in its order. -/
theorem compileProg_nodup {P : IProg} {roots : List Name} {S : Name → Prop} {C : Compiled} (hP : ProgE S P) (hr : ∀ r ∈ roots, S r)
    (hnd : roots.Nodup) (hname : ∀ f d, S f → P.decl? f = some d → d.name = f) (h : compileProg P roots false false = .ok C) :
    ∃ (don cs : List Name) (ex : List String), don.Nodup ∧ cs.Nodup ∧ (∀ f ∈ don, S f) ∧
      (∀ g ∈ cs, ∃ f d b, S f ∧ P.decl? f = some d ∧ d.value = .code b ∧ MEff.clo g ∈ effC b) ∧ ex.Sublist tailN ∧
      C.module.funcs.map (·.name) = don.map fnN ++ cs.map cloN ++ ["pg_apply_1", "pg_alloc", "pg_unsupported"] ++ ex := by
  unfold compileProg at h
  simp only at h
  obtain ⟨s1, hs1, h⟩ := except_bind_ok h
  have I1 : WInv P roots S s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 ∧ s1.2.1.toList.Nodup ∧ s1.1.clos.toList.Nodup ∧
      s1.2.2.1.toList.map (·.name) = s1.2.1.toList.map fnN := by
    refine forIn_range_inv (I := fun s => WInv P roots S s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s.2.1.toList.Nodup ∧ s.1.clos.toList.Nodup ∧
      s.2.2.1.toList.map (·.name) = s.2.1.toList.map fnN) _ _ _ ?_ ?_ hs1
    · intro x b r hb hr
      obtain ⟨hW, h1, h2, h3⟩ := hb
      split at hr
      · rename_i hi
        have hS0 : S b.1.refs[b.2.2.2] := hW.inS _ (Array.getElem_mem hi)
        split at hr
        · rename_i hc
          cases hr
          exact ⟨hW.skip hi (by simpa using hc), h1, h2, h3⟩
        · rename_i hnc
          have h1' : (b.2.1.push b.1.refs[b.2.2.2]).toList.Nodup := nodup_push h1 fun hm => hnc (by simpa using hm)
          split at hr
          · rename_i d hd
            obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
            cases hr
            refine ⟨hW.stepD hP hi hd hc, h1', ?_, ?_⟩
            · obtain ⟨c, hv, hself, hdist, -⟩ := hP.code _ d hS0 hd
              obtain ⟨l, rfl, -, -⟩ := compileDecl_eff hv hself hdist hc
              exact applE_clos_nodup h2
            · have hfn : fn.name = fnN b.1.refs[b.2.2.2] := by rw [Middle.EmitWf.compileDecl_name hc, hname _ _ hS0 hd]
              simp only [ForInStep.value, Array.toList_push, List.map_append, h3, List.map_cons, List.map_nil, hfn]
          · rename_i hd
            split at hr
            · rename_i hbi
              obtain ⟨fn, hfn, hr⟩ := except_bind_ok hr
              cases hr
              refine ⟨hW.stepB hi hd (.inr (.inl ⟨hd, hbi, hfn⟩)), h1', h2, ?_⟩
              simp only [ForInStep.value, Array.toList_push, List.map_append, h3, List.map_cons, List.map_nil, Middle.EmitWf.compileBuiltin_name hfn]
            · rename_i hbi
              split at hr
              · rename_i hre
                cases hr
                have hC : ∀ fn, Comp P b.1.refs[b.2.2.2] fn := fun fn => .inr (.inr ⟨hd, by simpa using hbi, by rw [hre]; rfl⟩)
                refine ⟨hW.stepB hi hd (hC _), h1', h2, ?_⟩
                simp only [ForInStep.value, Array.toList_push, List.map_append, h3, List.map_cons, List.map_nil, realFnOf_name]
              · split at hr <;> (obtain ⟨u, hu, -⟩ := except_bind_ok hr; cases hu)
      · cases hr; exact ⟨hW, h1, h2, h3⟩
    · exact ⟨WInv.init hr hnd, by simp, by simp, by simp⟩
  obtain ⟨hW1, hn1, hn2, hN1⟩ := I1
  split at h
  · cases h
  obtain ⟨s2, hs2, h⟩ := except_bind_ok h
  have I2 : s2.2.1.toList.map (·.name) = s1.2.1.toList.map fnN ++ s1.1.clos.toList.map cloN := by
    rw [← Array.forIn_toList] at hs2
    have := ex_forIn_list (I := fun pre s => s.2.1.toList.map (·.name) = s1.2.1.toList.map fnN ++ pre.map cloN) ?_ _ List.nil _ _ (by simpa using hN1) hs2
    · simpa using this
    · intro pre f b r hb hr
      obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
      cases hr
      refine ⟨_, rfl, ?_⟩
      simp only [Array.toList_push, List.map_append, hb, List.map_cons, List.map_nil, Middle.EmitWf.compileClo_name hc, List.append_assoc]
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨fa, hfa, h⟩ := except_bind_ok h
  obtain ⟨s3, hs3, h⟩ := except_bind_ok h
  obtain ⟨e1, he1, I3⟩ := forIn_some (base := s1.2.1.toList.map fnN ++ s1.1.clos.toList.map cloN ++ ["pg_apply_1", "pg_alloc", "pg_unsupported"]) (by
    intro e b r hr
    split at hr
    · cases hr; exact .inl rfl
    · cases hr; exact .inr rfl) (by
    simp only [Array.toList_push, List.map_append, I2, List.map_cons, List.map_nil, Middle.EmitWf.applyFn_name hfa, List.append_assoc]; rfl) hs3
  obtain ⟨s4, hs4, h⟩ := except_bind_ok h
  obtain ⟨e2, he2, I4⟩ := forIn_some (by
    intro e b r hr
    split at hr
    · cases hr; exact .inl rfl
    · cases hr; exact .inr rfl) I3 hs4
  have hcl : ∀ g ∈ s1.1.clos.toList, ∃ f d b, S f ∧ P.decl? f = some d ∧ d.value = .code b ∧ MEff.clo g ∈ effC b := fun g hg => by
    obtain ⟨f', d, b, h1, h2, h3, h4⟩ := hW1.clos g (by simpa using hg)
    exact ⟨f', d, b, hW1.inS _ (hW1.sub _ h1), h2, h3, h4⟩
  have hin : ∀ f ∈ s1.2.1.toList, S f := fun f hf => hW1.inS _ (hW1.sub _ (by simpa using hf))
  split at h
  · cases h
    refine ⟨_, _, e1 ++ (e2 ++ [arrIncFn.name]), hn1, hn2, hin, hcl, he1.append (he2.append (List.Sublist.refl _)), ?_⟩
    simp only [Array.toList_push, List.map_append, I4, List.map_cons, List.map_nil, List.append_assoc]
  · cases h
    refine ⟨_, _, e1 ++ (e2 ++ List.nil), hn1, hn2, hin, hcl, he1.append (he2.append (List.nil_sublist _)), ?_⟩
    simp only [I4, List.append_nil, List.append_assoc]

/-! ## The emitted module -/

/-- The fixed names at the end of the module. -/
def fixN : List String := ["pg_alloc", "pg_unsupported"] ++ (tailN ++ [incFnLit.name, Ren.decFnNLit.name, freeExtern.name, freeBigExtern.name])

theorem fixN_ok : fixN.Nodup ∧ "pg_apply_1" ∉ fixN ∧ ∀ s ∈ fixN, s ∈ auxNamesB := by decide +kernel

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

/-- **The functions of the emitted module have different names.** -/
theorem emit_nodup (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) : (C.module.funcs.map (·.name)).Nodup := by
  have G := cntGate_sound h
  have hmok : ∀ q ∈ (passR (progC (dsOf e (reachD root ds) ds)) root K).2.2, q.2 ≠ 0 := by
    have h1 := G.mok
    rw [← hX] at h1
    simpa [cntOf] using h1
  obtain ⟨C0, mine, h0, -, hF⟩ := compileProgRCBR_run hmok hC
  have O : CntOK (passR (progC (dsOf e (reachD root ds) ds)) root K).1 X := hX ▸ cntOf_ok e root ds K
  have W := G.work O
  have hnd := (Live.Reu.rcFragR_sound G.frag).nodup
  have hdecl : ∀ {f : Name} {d : Decl .impure}, f ∈ X.R root → (passR (progC (dsOf e (reachD root ds) ds)) root K).1.decl? f = some d →
      d ∈ X.all ∧ d.name = f := fun hf hd => W.look_mem hf hd
  obtain ⟨don, cs, ex, n1, n2, m1, m2, hex, hN⟩ := compileProg_nodup W.progE (fun r hr => by rw [List.mem_singleton.1 hr]; exact W.root_in) (by simp) (fun f d hf hd => (hdecl hf hd).2) h0
  -- the names of the reached functions and of the closures
  have hR : ∀ f ∈ X.R root, f ∈ X.dr.map (·.name) ++ (X.Bs root ++ X.ss.map skName) := by
    intro f hf
    cases hd : (progC X.all).decl? f with
    | none => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.2 ⟨hf, by rw [hd]; rfl⟩))
    | some d =>
      obtain ⟨hm, rfl⟩ := W.look_mem hf ((W.look hf).trans hd)
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ (List.mem_map_of_mem hm)
      · obtain ⟨s, hs, hr⟩ := (all2_left G.rd).1 d hm
        simp only [rdOK, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, hr.1.1.1.symm⟩))
  have hCs : ∀ g ∈ cs, g ∈ X.Cs root := by
    intro g hg
    obtain ⟨f, d, b, hfR, hd, hb, hg⟩ := m2 g hg
    obtain ⟨h3, h4⟩ := hdecl hfR hd
    show g ∈ csOf (X.R root) X.all
    unfold csOf
    rw [List.mem_eraseDups]
    refine List.mem_flatMap.2 ⟨d, ?_, ?_⟩
    · unfold keep
      exact List.mem_filter.2 ⟨h3, by simpa [h4] using hfR⟩
    · unfold closD
      rw [hb]
      exact List.mem_filterMap.2 ⟨_, hg, rfl⟩
  have hp : (namesR X.dr X.ss (X.Cs root) (X.Bs root)).Perm
      ((X.dr.map (·.name) ++ (X.Bs root ++ X.ss.map skName)).map fnN ++ ((X.Cs root).map cloN ++ ["pg_apply_1"])) := by
    rw [List.perm_iff_count]
    intro a
    have e1 : (X.Bs root).map fnN = (X.Bs root).map fun f => mangle (nameStr f) := rfl
    have e2 : (X.Cs root).map cloN = (X.Cs root).map fun g => mangle (nameStr g) ++ "._clo" := rfl
    simp only [namesR, fnN, e1, e2, List.map_append, List.map_map, List.count_append, List.count_cons, List.count_nil, Function.comp_def]
    omega
  have hn' := hp.nodup_iff.1 hnd
  have haux : ∀ s ∈ (X.dr.map (·.name) ++ (X.Bs root ++ X.ss.map skName)).map fnN ++ ((X.Cs root).map cloN ++ ["pg_apply_1"]), s ∉ fixN := fun s hs hm =>
    G.aux s (hp.mem_iff.2 hs) (fixN_ok.2.2 s hm)
  obtain ⟨p1, p2, p3⟩ := List.nodup_append.1 hn'
  obtain ⟨q1, -, q3⟩ := List.nodup_append.1 p2
  have hd1 : ∀ s ∈ don.map fnN, s ∈ (X.dr.map (·.name) ++ (X.Bs root ++ X.ss.map skName)).map fnN := fun s hs => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
    exact List.mem_map_of_mem (hR f (m1 f hf))
  have hd2 : ∀ s ∈ cs.map cloN, s ∈ (X.Cs root).map cloN := fun s hs => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    exact List.mem_map_of_mem (hCs g hg)
  have k1 : (don.map fnN).Nodup := n1.map_on fun f hf f' hf' e => inj_of_nodup_map p1 (hR f (m1 f hf)) (hR f' (m1 f' hf')) e
  have k2 : (cs.map cloN).Nodup := n2.map_on fun g hg g' hg' e => inj_of_nodup_map q1 (hCs g hg) (hCs g' hg') e
  have k3 : (don.map fnN ++ (cs.map cloN ++ ["pg_apply_1"])).Nodup := by
    refine List.nodup_append.2 ⟨k1, List.nodup_append.2 ⟨k2, by simp, fun s hs t ht => q3 s (hd2 s hs) t ht⟩, fun s hs t ht => p3 s (hd1 s hs) t ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact List.mem_append_left _ (hd2 t ht)
    · exact List.mem_append_right _ ht
  -- the names of the module
  have hE : C.module.funcs.map (·.name) = (don.map fnN ++ (cs.map cloN ++ ["pg_apply_1"])) ++
      (["pg_alloc", "pg_unsupported"] ++ (ex ++ [incFnLit.name, Ren.decFnNLit.name, freeExtern.name, freeBigExtern.name])) := by
    rw [hF, List.map_map]
    have e1 : ((fun fn => fn.name) ∘ inlineDec : MFunc → String) = fun fn => fn.name := funext fun fn => inlineDec_name fn
    rw [e1, List.map_append, List.map_map]
    have e2 : ((fun fn => fn.name) ∘ repF mine : MFunc → String) = fun fn => fn.name := funext fun fn => repF_name fn
    rw [e2, hN]
    simp only [List.append_assoc, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have hS : (["pg_alloc", "pg_unsupported"] ++ (ex ++ [incFnLit.name, Ren.decFnNLit.name, freeExtern.name, freeBigExtern.name])).Sublist fixN :=
    (List.Sublist.refl _).append (hex.append (List.Sublist.refl _))
  rw [hE]
  refine List.nodup_append.2 ⟨k3, fixN_ok.1.sublist hS, fun s hs t ht e => ?_⟩
  subst e
  refine haux s ?_ (hS.subset ht)
  rcases List.mem_append.1 hs with hs | hs
  · exact List.mem_append_left _ (hd1 s hs)
  · refine List.mem_append_right _ ?_
    rcases List.mem_append.1 hs with hs | hs
    · exact List.mem_append_left _ (hd2 s hs)
    · exact List.mem_append_right _ hs

end Middle.Inline.Accept
