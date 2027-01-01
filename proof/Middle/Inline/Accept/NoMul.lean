import Middle.Inline.Accept.Small
import Middle.EmitWf.PrimsProg

/-!
# The emitted module does not define the linked multiplication

`Route.text` asks `noMulB C`: no function of the output `C` of the emitter has the name `lean_nat_overflow_mul` and a body. **`class_noMul`**: this holds for
every program of the class.

`compileProg_kinds`: a function of `compileProg` is that of a reached name, the closure code of a name, `pg_apply_1`, `pg_arr_inc`, or a declaration without
a body.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink
open Middle.EmitWf (realFnOf_name forIn_list_inv_mem forIn_array_inv_mem forIn_range_inv except_bind_ok)
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR fuelR rcCheckR0)

namespace Middle.Inline.Accept

/-- What a function of a compiled module is; `S`: the reached names. -/
def Kind (P : IProg) (S : Name → Prop) (fn : MFunc) : Prop :=
  (∃ f, S f ∧ Comp P f fn ∧ fn.name = mangle (nameStr f)) ∨ 
    (∃ g f d b, S f ∧ P.decl? f = some d ∧ d.value = .code b ∧ MEff.clo g ∈ effC b ∧ fn.name = mangle (nameStr g) ++ "._clo" ∧
      ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∨
    fn.name = "pg_apply_1" ∨ fn = arrIncFn ∨ (fn.blocks = List.nil ∧ fn.name ∈ auxNames)

theorem rtExterns_nil : ∀ e ∈ rtExterns, e.blocks = List.nil := by
  intro e he
  unfold rtExterns at he
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | h) | ⟨_, -, rfl⟩)
  · rfl
  · rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

theorem realExterns_nil : ∀ e ∈ realExterns, e.blocks = List.nil := by
  intro e he
  unfold realExterns at he
  obtain ⟨⟨n, k⟩, -, rfl⟩ := List.mem_map.1 he
  rfl

/-- **What the functions of a compiled module are.** -/
theorem compileProg_kinds {P : IProg} {roots : List Name} {S : Name → Prop} {C : Compiled} (hP : ProgE S P) (hr : ∀ r ∈ roots, S r)
    (hnd : roots.Nodup) (hname : ∀ f d, S f → P.decl? f = some d → d.name = f) (h : compileProg P roots false false = .ok C) :
    ∀ fn ∈ C.module.funcs, Kind P S fn := by
  unfold compileProg at h
  simp only at h
  obtain ⟨s1, hs1, h⟩ := except_bind_ok h
  have I1 : WInv P roots S s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 ∧ ∀ fn ∈ s1.2.2.1, Kind P S fn := by
    refine forIn_range_inv (I := fun s => WInv P roots S s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ ∀ fn ∈ s.2.2.1, Kind P S fn) _ _ _ ?_ ?_ hs1
    · intro x b r hb hr
      obtain ⟨hW, hN⟩ := hb
      split at hr
      · rename_i hi
        have hS0 : S b.1.refs[b.2.2.2] := hW.inS _ (Array.getElem_mem hi)
        split at hr
        · rename_i hc
          cases hr
          exact ⟨hW.skip hi (by simpa using hc), hN⟩
        · split at hr
          · rename_i d hd
            obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
            cases hr
            refine ⟨hW.stepD hP hi hd hc, fun g hg => ?_⟩
            rcases Array.mem_push.mp hg with hg | rfl
            · exact hN g hg
            · exact .inl ⟨_, hS0, .inl ⟨d, _, _, hd, hc⟩, by rw [Middle.EmitWf.compileDecl_name hc, hname _ _ hS0 hd]⟩
          · rename_i hd
            split at hr
            · rename_i hbi
              obtain ⟨fn, hfn, hr⟩ := except_bind_ok hr
              cases hr
              refine ⟨hW.stepB hi hd (.inr (.inl ⟨hd, hbi, hfn⟩)), fun g hg => ?_⟩
              rcases Array.mem_push.mp hg with hg | rfl
              · exact hN g hg
              · exact .inl ⟨_, hS0, .inr (.inl ⟨hd, hbi, hfn⟩), Middle.EmitWf.compileBuiltin_name hfn⟩
            · rename_i hbi
              split at hr
              · rename_i hre
                cases hr
                have hC : ∀ fn, Comp P b.1.refs[b.2.2.2] fn := fun fn => .inr (.inr ⟨hd, by simpa using hbi, by rw [hre]; rfl⟩)
                refine ⟨hW.stepB hi hd (hC _), fun g hg => ?_⟩
                rcases Array.mem_push.mp hg with hg | rfl
                · exact hN g hg
                · exact .inl ⟨_, hS0, hC _, realFnOf_name _ _ _ _ _⟩
              · split at hr <;> (obtain ⟨u, hu, -⟩ := except_bind_ok hr; cases hu)
      · cases hr; exact ⟨hW, hN⟩
    · exact ⟨WInv.init hr hnd, fun fn hfn => by simp at hfn⟩
  obtain ⟨hW1, hN1⟩ := I1
  split at h
  · cases h
  obtain ⟨s2, hs2, h⟩ := except_bind_ok h
  have I2 : ∀ fn ∈ s2.2.1, Kind P S fn := by
    refine forIn_array_inv_mem (I := fun s => ∀ fn ∈ s.2.1, Kind P S fn) _ _ _ ?_ hN1 hs2
    intro f hf b r hb hr
    obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
    cases hr
    intro g hg
    rcases Array.mem_push.mp hg with hg | rfl
    · exact hb g hg
    · obtain ⟨f', d, b, h1, h2, h3, h4⟩ := hW1.clos f hf
      exact .inr (.inl ⟨f, f', d, b, hW1.inS _ (hW1.sub _ h1), h2, h3, h4, Middle.EmitWf.compileClo_name hc, _, _, hc⟩)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨fa, hfa, h⟩ := except_bind_ok h
  obtain ⟨s3, hs3, h⟩ := except_bind_ok h
  have I3 : ∀ fn ∈ s3, Kind P S fn := by
    refine forIn_list_inv_mem (I := fun s => ∀ fn ∈ s, Kind P S fn) _ _ _ ?_ ?_ hs3
    · intro e he b r hb hr
      split at hr
      · cases hr
        intro g hg
        rcases Array.mem_push.mp hg with hg | rfl
        · exact hb g hg
        · exact .inr (.inr (.inr (.inr ⟨rtExterns_nil _ he, by
            unfold auxNames; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, he, rfl⟩))⟩)))
      · cases hr; exact hb
    · intro g hg
      simp only [Array.mem_push] at hg
      rcases hg with ((hg | rfl) | rfl) | rfl
      · exact I2 g hg
      · exact .inr (.inr (.inl (Middle.EmitWf.applyFn_name hfa)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, by simp [auxNames]⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, by simp [auxNames]⟩)))
  obtain ⟨s4, hs4, h⟩ := except_bind_ok h
  have I4 : ∀ fn ∈ s4, Kind P S fn := by
    refine forIn_list_inv_mem (I := fun s => ∀ fn ∈ s, Kind P S fn) _ _ _ ?_ I3 hs4
    intro e he b r hb hr
    split at hr
    · cases hr
      intro g hg
      rcases Array.mem_push.mp hg with hg | rfl
      · exact hb g hg
      · exact .inr (.inr (.inr (.inr ⟨realExterns_nil _ he, by
          unfold auxNames; exact List.mem_append_right _ (List.mem_map.2 ⟨_, he, rfl⟩)⟩)))
    · cases hr; exact hb
  split at h
  · cases h
    intro g hg
    simp only [Array.toList_push, List.mem_append, List.mem_singleton, Array.mem_toList_iff] at hg
    rcases hg with hg | rfl
    · exact I4 g hg
    · exact .inr (.inr (.inr (.inl rfl)))
  · cases h
    intro g hg
    exact I4 g (by simpa using hg)

theorem inlineDec_nil {f : MFunc} (h : f.blocks = List.nil) : (inlineDec f).blocks = List.nil := by
  unfold inlineDec
  rw [h]
  rfl

theorem mulName_rt : mulName ∈ rtNames := by decide +kernel

/-- The name of a reset or reuse function is not that of the multiplication. -/
theorem skName_ne_mul (s : Live.Reu.Sk) : mangle (nameStr (Live.Reu.skName s)) ≠ mulName := by
  intro h
  obtain ⟨t, ht⟩ := Middle.RouteRR.RcR.nameL_skName s
  have h1 := congrArg String.toList h
  unfold mangle nameStr at h1
  rw [String.toList_ofList, String.toList_ofList, ht] at h1
  have h2 : mangleL ('_' :: t) = '_' :: mangleL t := rfl
  rw [h2] at h1
  have h3 : mulName.toList = 'l' :: "ean_nat_overflow_mul".toList := by decide +kernel
  rw [h3] at h1
  exact absurd (List.cons.inj h1).1 (by decide)

theorem clo_ne_mul (s : String) : s ++ "._clo" ≠ mulName := by
  intro h
  have h1 := congrArg (fun x => x.toList.reverse.take 1) h
  simp only [String.toList_append, List.reverse_append] at h1
  have h2 : "._clo".toList.reverse = List.cons 'o' "lc_.".toList := by decide +kernel
  have h3 : mulName.toList.reverse.take 1 = List.cons 'l' List.nil := by decide +kernel
  rw [h2, h3] at h1
  simp at h1

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

/-- **The module does not define the linked multiplication**, if the gate accepts the counted program. -/
theorem noMul_of_gate (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) : noMulB C = true := by
  have G := cntGate_sound h
  have hmok : ∀ q ∈ (passR (progC (dsOf e (reachD root ds) ds)) root K).2.2, q.2 ≠ 0 := by
    have h1 := G.mok
    rw [← hX] at h1
    simpa [cntOf] using h1
  obtain ⟨C0, mine, h0, hm, hF⟩ := compileProgRCBR_run hmok hC
  have hOK : CntOK (passR (progC (dsOf e (reachD root ds) ds)) root K).1 X := hX ▸ cntOf_ok e root ds K
  have W := G.work hOK
  have hnames := (Live.Reu.rcFragR_sound G.frag).names
  have hdecl : ∀ {f : Name} {d : Decl .impure}, (progC X.all).decl? f = some d → d ∈ X.all ∧ d.name = f := by
    intro f d hd
    have hd' : X.all.find? (fun d => d.name == f) = some d := hd
    exact ⟨List.mem_of_find?_eq_some hd', by simpa using List.find?_some hd'⟩
  have hk := compileProg_kinds W.progE (fun r hr => by obtain rfl : r = root := by simpa using hr
                                                       exact W.root_in) (by simp) (fun f d hf hd => by
    cases hq : (progC X.all).decl? f with
    | none => rw [W.none f hf hq] at hd; cases hd
    | some d' =>
      obtain ⟨h1, h2⟩ := hdecl hq
      have h3 := W.decl d' h1
      rw [h2, hd] at h3
      cases h3
      exact h2) h0
  -- a function of the first module with this name has no body
  have h1 : ∀ fn ∈ C0.module.funcs, fn.name = mulName → fn.blocks = List.nil := by
    intro fn hfn hn
    rcases hk fn hfn with ⟨f, hf, hc, h2⟩ | ⟨f, -, -, -, -, -, -, -, h2, -⟩ | h2 | h2 | ⟨h2, -⟩
    · exfalso
      rw [hn] at h2
      cases hq : (progC X.all).decl? f with
      | none =>
        have hB : f ∈ X.Bs root := List.mem_filter.2 ⟨hf, by rw [hq]; rfl⟩
        refine (hnames mulName ?_).2 mulName_rt
        rw [h2]
        unfold Live.Reu.namesR
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hB, rfl⟩))))
      | some d =>
        obtain ⟨hd, rfl⟩ := hdecl hq
        rcases List.mem_append.1 hd with hd | hd
        · refine (hnames mulName ?_).2 mulName_rt
          rw [h2]
          exact List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
        · obtain ⟨s, -, -, h3⟩ := G.comp_rd hOK hd hc
          exact skName_ne_mul s (h3.symm.trans hn)
    · exact absurd (h2.symm.trans hn) (clo_ne_mul _)
    · rw [hn] at h2; exact absurd h2 (by decide +kernel)
    · rw [h2] at hn; exact absurd hn (by decide +kernel)
    · exact h2
  unfold noMulB
  rw [hF]
  refine List.all_eq_true.2 fun f hf => ?_
  rw [Bool.or_eq_true, bne_iff_ne, List.isEmpty_iff]
  by_cases hn : f.name = mulName
  · refine .inr ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    rw [inlineDec_name] at hn
    refine inlineDec_nil ?_
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      unfold repF at hn ⊢
      by_cases ha : (g'.name == "pg_apply_1") = true
      · rw [ite_eq_left ha] at hn
        exact absurd hn (by decide +kernel)
      · rw [ite_eq_right ha] at hn ⊢
        cases hf' : mine.find? (·.name == g'.name) with
        | some g'' =>
          rw [hf'] at hn
          obtain ⟨s, -, hs⟩ := (hm g'').1 (List.mem_of_find?_eq_some hf')
          have hn : g''.name = mulName := hn
          rw [hs, skFn_name] at hn
          exact absurd hn (skName_ne_mul s)
        | none =>
          rw [hf'] at hn
          exact h1 g' hg' hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact absurd hn (by decide +kernel)
      · exact absurd hn (by decide +kernel)
      · rfl
      · rfl
  · exact .inl hn

/-- **For a program of the class the module does not define the linked multiplication.** -/
theorem class_noMul {on : Bool} {ds : Array (Decl .impure)} (hp : K.projB = true) (h : classB on ds = true)
    (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C) : noMulB C = true := by
  have h1 := class_gate hp h
  have h2 := (Bool.and_eq_true_iff.1 h1).1
  unfold rcCheckR at h2
  simp only [Bool.and_eq_true] at h2
  exact noMul_of_gate rfl h2.1.2 hC

end Middle.Inline.Accept
