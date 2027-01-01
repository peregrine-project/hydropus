import Middle.Shrink.Unrec.Wf
import Middle.LBoxNat.Preserve
import Middle.LBoxNat.RecS

/-!
# A recursor without its induction hypotheses is a `case`: programs from λ□ files

A program from a file has no `WfLB`, but the check `frontCheckR`, and its value can be a constructor tree.

* `frontCheckR_unrecProg`: `unrecProg n` keeps the check;
* `unrecProg_eval`: it keeps every argument value (`RArg`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat

namespace Middle.Unrec

theorem stage_uf {q : GlobalDeclarations × LBTerm} (h : inv0 q = true) : inv0 (ufProg q) = true ∧ EnvSame q.1 (ufProg q).1 := by
  have hE := ufProg_env (inv0_envNoLimbs h)
  exact ⟨inv0_map (fun _ => rfl) (fun b hc hn => (ufT_uf b hn).closedn 0 hc) (fun b _ hn => ufT_noLimbs b hn) h, hE.ind, hE.ax⟩

variable {R : LcnfProof.Sim.Realizer} [RealizerCheck R] {I : InductiveId → Bool} {q : GlobalDeclarations × LBTerm}

theorem ufProg_stageV (h : inv0 q = true) (hg : RealizerCheck.good R q.1 = true) : StageV R I ufProg q := by
  intro w hw hv
  have hc := (inv0_spec h).1
  have hn := (inv0_spec h).2
  simp only [shrinkCheck, Bool.and_eq_true] at hc
  simp only [noLimbsProg, Bool.and_eq_true] at hn
  obtain ⟨v', ev, sv⟩ := uf_eval (inv0_bodiesClosed h) (RealizerCheck.good_sound hg) (ufProg_env (inv0_envNoLimbs h)) hv hc.1
    (ufT_uf q.2 hn.1)
  rw [rarg_uf_eq hw sv] at ev
  exact ev

/-- **`unrecProg n` keeps the check on the program.** -/
theorem frontCheckR_unrecProg (n : Nat) (h : frontCheckR R q = true) : frontCheckR R (unrecProg n q) = true := by
  simp only [frontCheckR, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, e1⟩ := stage_rec h.1
  obtain ⟨h2, e2⟩ := stage_uf h1
  obtain ⟨h3, e3⟩ := stage_shrIter {} (ufRounds n q) h2
  obtain ⟨h4, e4⟩ := stage_uf h3
  exact ⟨h4, ((e1.trans (e2.trans (e3.trans e4))).good (R := R)).trans h.2⟩

/-- **`unrecProg n` keeps the values** that are numbers, or constructor trees. -/
theorem unrecProg_eval (n : Nat) (h : frontCheckR R q = true) : StageV R I (unrecProg n) q := by
  intro w hw hv
  simp only [frontCheckR, Bool.and_eq_true] at h
  obtain ⟨h1, e1⟩ := stage_rec h.1
  obtain ⟨h2, e2⟩ := stage_uf h1
  obtain ⟨h3, e3⟩ := stage_shrIter {} (ufRounds n q) h2
  have g1 := (e1.good (R := R)).trans h.2
  have g3 := ((e2.trans e3).good (R := R)).trans g1
  have v1 := recProg_stageV (I := I) (inv0_spec h.1).1 (inv0_spec h.1).2 w hw hv
  have v2 := ufProg_stageV (I := I) h1 g1 w hw v1
  have v3 := shrIter_stageV (I := I) (n := ufRounds n q) (inv0_spec h2).1 (noLimbsStages_of_inv0 h2) w hw v2
  exact ufProg_stageV (I := I) h3 g3 w hw v3

end Middle.Unrec
