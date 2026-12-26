import LcnfProof.PassBN.WNames

/-!
# `namesP2` of pass B's output

The assembly of `namesP2` from the classes of names (`WNames.lean`): the symbols of pass B's
declarations are distinct (`S_eq_app` with `compileProgramM_names`), no symbol is a companion's,
and every symbol begins with a class prefix that none of the reserved symbols, runtime entry
points and builtins has (`Bad8`, checked on those finite lists).

Counterpart: none in CertiRocq.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-- The class prefixes. -/
def pfx8 : List (List Char) :=
  [['p', 'a', 's', 's', 'B', '.', 'l', 'a'], ['p', 'a', 's', 's', 'B', '.', 'f', 'i'],
   ['p', 'a', 's', 's', 'B', '.', 'c', '.'], ['p', 'a', 's', 's', 'B', '.', 'c', 't'],
   ['p', 'a', 's', 's', 'B', '.', 'm', 'a'], ['p', 'a', 's', 's', 'B', '.', 'b', 'o'],
   ['$', '5', 'b', '$', 'a', 'n', 'o', 'n'], ['p', 'a', 's', 's', 'B', '.', 'n', 'a']]

/-- A symbol of no class: shorter than eight characters or with another prefix. -/
def Bad8 (X : List Char) : Bool := decide (X.length < 8) || !(pfx8.contains (X.take 8))

theorem ShapeN.pfx {lenv : GlobalDeclarations} {n : Name} (h : ShapeN lenv n) : (S n).take 8 ∈ pfx8 := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨kn, -, rfl⟩ | rfl | rfl | ⟨i, j, c, rfl⟩ | rfl | ⟨g, hg, rfl⟩
  · rw [(take8_lam k).1]; simp [pfx8]
  · rw [(take8_fix k).1]; simp [pfx8]
  · rw [(take8_const lenv kn).1]; simp [pfx8]
  · rw [take8_main.1]; simp [pfx8]
  · rw [take8_box.1]; simp [pfx8]
  · rw [(take8_ctor i j c).1]; simp [pfx8]
  · rw [take8_anon.1]; simp [pfx8]
  · rw [(S_wname g hg).1]; simp [pfx8]

theorem ne_of_bad {lenv : GlobalDeclarations} {n : Name} (h : ShapeN lenv n) {X : List Char}
    (hX : Bad8 X = true) : S n ≠ X ∧ S n ++ clo ≠ X := by
  have hp := h.pfx
  have hl := h.take8
  have key : ∀ Y : List Char, Y.take 8 = (S n).take 8 → 8 ≤ Y.length → Bad8 Y = false := by
    intro Y e hY
    simp only [Bad8, e, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']
    exact ⟨by omega, List.elem_iff.mpr hp⟩
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e; rw [key _ rfl hl] at hX; cases hX
  · subst e
    rw [key _ (List.take_append_of_le_length hl) (by simp; omega)] at hX; cases hX

theorem ofList_ne {a b : List Char} (h : a ≠ b) : String.ofList a ≠ String.ofList b :=
  fun e => h (by simpa using congrArg String.toList e)

theorem ofList_clo (a : List Char) : String.ofList a ++ "._clo" = String.ofList (a ++ clo) := by
  apply String.toList_inj.mp
  simp

theorem lit_ofList (s : String) : s = String.ofList s.toList := by simp

theorem bad_reserved : Bad8 "pg_unsupported".toList = true ∧ Bad8 "pg_alloc".toList = true ∧
    Bad8 "pg_apply_1".toList = true := by decide

theorem bad_rt : ∀ r ∈ rtNames, Bad8 r.toList = true := by decide +kernel

theorem bad_spec : ∀ g ∈ specPrims, Bad8 (S g) = true ∧ Bad8 (S g ++ clo) = true := by decide +kernel

theorem spec_nd : (List.map (fun g => mangle (nameStr g)) specPrims).Nodup := by decide +kernel

theorem spec_conc : ∀ x ∈ specPrims,
    ((((mangle (nameStr x) ≠ "pg_alloc" ∧ mangle (nameStr x) ≠ "pg_apply_1") ∧
      mangle (nameStr x) ≠ "pg_unsupported") ∧ mangle (nameStr x) ++ "._clo" ≠ "pg_alloc") ∧
      mangle (nameStr x) ++ "._clo" ≠ "pg_apply_1") ∧
    ∀ x_1 ∈ specPrims, mangle (nameStr x_1) ≠ mangle (nameStr x) ++ "._clo" := by decide +kernel

theorem spec_rt : ∀ x ∈ specPrims, mangle (nameStr x) ∉ rtNames ∧
    mangle (nameStr x) ++ "._clo" ∉ rtNames := by decide +kernel

theorem ofList_inj {a b : List Char} (h : String.ofList a = String.ofList b) : a = b := by
  simpa using congrArg String.toList h

theorem str_ne_of {l : List Char} {s : String} (h : l ≠ s.toList) : String.ofList l ≠ s :=
  fun e => h (by rw [← e]; simp)

/-- **Pass B's output passes `namesP2`** when its input satisfies `opsB` and pass B's input
condition (which give the names of the declarations apart from the wrappers, `WCheck`). -/
theorem namesP2_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hops : opsB lenv t = true) (hin : inputCheck lenv t = true)
    (hout : passBOut lenv t = .ok out) : namesP2 (wrapDs out.decls) = true := by
  obtain ⟨s, hrun, rfl⟩ := passBOut_inv hout
  have hN : StN lenv s := ((compileProgramM_nm t).run _ _ _ hrun (fun d hd => by simp at hd)).1
  have hG : StG s := ((compileProgramM_inv (opsR_of_opsB hops) hin).run _ _ _ hrun
    (fun d hd => by simp at hd)).1
  obtain ⟨hnd, -, -, -⟩ := compileProgramM_names hrun
  have hsh : ∀ d ∈ wrapDs s.decls, ShapeN lenv d.name := by
    intro d hd
    simp only [wrapDs, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨d0, hd0, rfl⟩ | ⟨g, hg, rfl⟩
    · exact hN d0 hd0
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨g, hg, rfl⟩))))))
  have hndn : ((wrapDs s.decls).map (·.name)).Nodup := by
    simp only [wrapDs, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨by simpa [Function.comp_def, E2E.NatW.wrapDecl] using hnd, by decide, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map, Function.comp_apply] at hx hy
    obtain ⟨d0, hd0, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    have hw := (hG d0 hd0).2
    simp only [notW, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at hw
    exact hw g hg (by simpa [E2E.NatW.wrapDecl, E2E.NatW.wrapper, mkDecl] using e.symm)
  have hnd' := hndn.of_map
  have hinj : ∀ x ∈ wrapDs s.decls, ∀ y ∈ wrapDs s.decls, S x.name = S y.name → x = y :=
    fun x hx y hy e => List.inj_on_of_nodup_map hndn hx hy
      (S_eq_app (hsh x hx) (hsh y hy) (.inl rfl) (by simpa using e)).1
  have hclo : ∀ x ∈ wrapDs s.decls, ∀ y ∈ wrapDs s.decls, S x.name ≠ S y.name ++ clo :=
    fun x hx y hy e => by
      have := (S_eq_app (hsh x hx) (hsh y hy) (.inr rfl) e).2
      simp [clo] at this
  unfold namesP2 namesB2
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, spec_nd⟩, fun g hg => ⟨spec_conc g hg, fun d hd => ?_⟩⟩, ?_⟩, spec_rt⟩
  · simp only [mangle_nameStr, ofList_clo]
    rw [List.nodup_append]
    refine ⟨hnd'.map_on fun x hx y hy e => hinj x hx y hy (ofList_inj e),
      hnd'.map_on fun x hx y hy e => hinj x hx y hy (List.append_cancel_right (ofList_inj e)), ?_⟩
    intro a ha b hb e
    simp only [List.mem_map] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact hclo x hx y hy (ofList_inj e)
  · intro x hx
    have h1 := ne_of_bad (hsh x hx) bad_reserved.2.1
    have h2 := ne_of_bad (hsh x hx) bad_reserved.2.2
    simp only [mangle_nameStr, ofList_clo]
    exact ⟨⟨⟨str_ne_of h1.1, str_ne_of h2.1⟩, str_ne_of h1.2⟩, str_ne_of h2.2⟩
  · intro x hx
    have h1 := ne_of_bad (hsh x hx) bad_reserved.1
    simp only [mangle_nameStr, ofList_clo]
    exact ⟨str_ne_of h1.1, str_ne_of h1.2⟩
  · have h1 := ne_of_bad (hsh d hd) (bad_spec g hg).1
    have h2 := ne_of_bad (hsh d hd) (bad_spec g hg).2
    simp only [mangle_nameStr, ofList_clo]
    refine ⟨⟨⟨ofList_ne h1.1, ofList_ne h1.2⟩, ofList_ne h2.1⟩, ofList_ne fun e => h1.1 ?_⟩
    exact List.append_cancel_right e
  · intro x hx
    simp only [mangle_nameStr, ofList_clo]
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · exact (ne_of_bad (hsh x hx) (bad_rt _ hm)).1 (by simp)
    · exact (ne_of_bad (hsh x hx) (bad_rt _ hm)).2 (by simp; rfl)

end LcnfProof.PassB.N.WfB

namespace LcnfProof.PassB.N.WfB

/-! ## The third corrected invariant reduced to `InFragment` -/

/-- **The open part of the third corrected invariant**: the emitter's fragment. The five other
conjuncts of `WfPure` are proved (`wcheck_of_wfLBE`, `srcProgB_passBOut`, `namesP2_passBOut`,
`arB_of_wfLBE2`, `sigBP_passBOut`). -/
def B_wf_frag_statement : Prop :=
  ∀ (p : Pipeline.Spec.LProg) (out : PassBOut), WfLBE3 p → passBOut p.1 p.2 = .ok out →
    PureVeir.Proof.InFragment (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls))
      (IProg.ofDeclsP (wrapDs out.decls)) (wrapDs out.decls) = true

/-- **The third corrected invariant from the fragment condition.** -/
theorem B_wf_corrected3_of_frag (H : B_wf_frag_statement) : B_wf_corrected3_statement :=
  B_wf_corrected3_of_rest5 fun p out hp ho =>
    ⟨H p out hp ho, namesP2_passBOut hp.toWfLBE2.toWfLBE.ops hp.toWfLBE2.toWfLBE.wf.input ho⟩

/-- Pass B as a pass with invariants (`pre := WfLBE3`, `post := WfPure`) from the fragment
condition. -/
def passBPassF (H : B_wf_frag_statement) : PassI LBoxN PureN :=
  passBPassE3 (B_wf_corrected3_of_frag H)

/-- Non-vacuity of the fragment condition's hypotheses and conclusion. -/
theorem B_wf_frag_instances :
    (WfLBE3 (AsmNat.NonVacuity.L1, AsmNat.NonVacuity.T1) ∧
      PureVeir.Proof.InFragment (rtOfP (wrapDs Instance.out1.decls) (EmitRelN.widthsN Instance.out1.decls))
        (IProg.ofDeclsP (wrapDs Instance.out1.decls)) (wrapDs Instance.out1.decls) = true) ∧
    (WfLBE3 (Instance.LR3, Instance.TR3) ∧
      PureVeir.Proof.InFragment (rtOfP (wrapDs Instance.out3.decls) (EmitRelN.widthsN Instance.out3.decls))
        (IProg.ofDeclsP (wrapDs Instance.out3.decls)) (wrapDs Instance.out3.decls) = true) :=
  ⟨⟨B_wf_corrected3_instances.1.1, wfPure_out1.frag⟩, ⟨B_wf_corrected3_instances.2.1, wfPure_out3.frag⟩⟩

end LcnfProof.PassB.N.WfB
