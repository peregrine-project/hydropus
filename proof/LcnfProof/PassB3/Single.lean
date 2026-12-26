import LcnfProof.PassB3.WrapCheck

/-!
# `ProgHyp` for programs whose only lifted global is the `λ` of a constant

When the body of a reachable constant is a `λ` and the compilation records exactly one origin,
that origin is the global lifted from this `λ`, and its `LamCode` follows from the compilation
(`lambda_code`); no fixpoint global exists, so `CalleeSim` holds vacuously. `progHyp_single`
assembles `ProgHyp` from Boolean checks only.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB

open LcnfProof.LBEnv LcnfProof.Impure

/-- The body of a constant, if it is a `λ`. -/
def lamBody? (lenv : GlobalDeclarations) (kn : Kername) : Option (BinderName × LBTerm) :=
  match lookupConst lenv kn with
  | some { cst_body := some (.lambda na b) } => some (na, b)
  | _ => none

theorem originOf_mem {out : PassBOut} {f : Name} {o : Origin} (h : originOf out f = some o) :
    (f, o) ∈ out.origins := by
  simp only [originOf, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have h1 := List.mem_of_find?_eq_some hp
  have h2 := List.find?_some hp
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact h1

theorem progHyp_single {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut} {kn : Kername}
    (hout : passBOut lenv t = .ok out) (hchk : progCheck lenv t out = true)
    (hw : wrapsOK lenv (progOfDecls out.decls) = true) (hone : out.origins.length = 1)
    (hkn : memK kn (reachable lenv t) = true) (hlam : (lamBody? lenv kn).isSome = true) :
    ProgHyp lenv t out := by
  obtain ⟨⟨na, b⟩, hnb⟩ := Option.isSome_iff_exists.mp hlam
  have hl : lookupConst lenv kn = some ⟨some (.lambda na b)⟩ := by
    simp only [lamBody?] at hnb
    split at hnb
    · rename_i na' b' h; cases hnb; exact h
    · cases hnb
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  have hchk' := hchk
  simp only [progCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, memK_iff] at hchk'
  obtain ⟨⟨⟨⟨hn, ho⟩, _⟩, _⟩, hreach⟩ := hchk'
  have hst := stIn_final hn ho
  have hkn' := memK_iff.mp hkn
  obtain ⟨s0, s1, s2, c0, a0, c, x, h1, h2, hle, _⟩ := (compileProgramM_inv hs).1 kn hkn' _ _ hl rfl
  have hr := hreach kn hkn'
  rw [hl] at hr
  simp only [Bool.and_eq_true, List.all_eq_true, memK_iff] at hr
  obtain ⟨hcl, hR⟩ := hr
  have hst1 := hst.mono (((Mono.mat _).le _ _ _ _ h2).trans hle)
  obtain ⟨hmem, hcode⟩ := lambda_code (R := reachable lenv t) h1 hst1
    (fun i hi => by
      simp only [closedn] at hcl
      rw [occ_of_closedn b 1 (i + 1) hcl (by omega)] at hi; cases hi)
    (fun k hk => hR k (by simpa [constsOf] using hk))
  have hmem' : (Name.num `passB.lam s0.nextFun, Origin.lam 0 b) ∈ s.origins := by
    obtain ⟨os, hos⟩ := (((Mono.mat _).le _ _ _ _ h2).trans hle).origins
    rw [hos]; exact List.mem_append_right _ hmem
  have hsingle : ∀ f o, originOf ⟨s.decls, s.origins⟩ f = some o →
      f = Name.num `passB.lam s0.nextFun ∧ o = .lam 0 b := by
    intro f o ho'
    have hfo := originOf_mem ho'
    simp only at hfo hone
    match hso : s.origins, hone with
    | [q], _ =>
      rw [hso] at hfo hmem'
      simp only [List.mem_singleton] at hfo hmem'
      rw [← hfo] at hmem'
      simp only [Prod.mk.injEq] at hmem'
      exact ⟨hmem'.1.symm, hmem'.2.symm⟩
  refine ⟨hchk, wraps_of_wrapsOK hw, fun f n b' hf => ?_, fun f n mfix i hf => ?_⟩
  · obtain ⟨rfl, ho⟩ := hsingle f _ hf
    simp only [Origin.lam.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact hcode
  · obtain ⟨-, ho⟩ := hsingle f _ hf
    cases ho

end LcnfProof.PassB
