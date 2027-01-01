import Middle.LcnfCert.Tables
import Middle.HeadlineL.RunE

/-!
# Soundness of the certified comparison

The end statements. A certificate that the check accepts shows that the kernel front's program and the LCNF program compute the same
number; the search that finds it (`Search.lean`) is not trusted. The parts:

* `Rel.lean` the relation, `Cert.lean` the check, `Table.lean` the tables of builtins and equations
* `Eval`, `Ty`, `Step`, `Let`, `Code`, `Decl`: the relation is sound (`vrt_cand`, `vrt_subst`, `kstep_sound`, `evals_sound`,
  `letr_sound`, `crel_sound`, `ents_sound`)
* `CheckT`, `CheckK`, `CheckL`, `CheckC`, `CheckE`: an accepted certificate is a derivation (`certRun_sound`)
* `Runs`, `Tables`: the tables of the tested builtins are sound (`tables_ok`)
* this file: `related_sound`, `runSound_certB` (in place of `runSound_klSimE`), `runSound_certBy`, `certRun_tag`
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

theorem progOf_decl (ci : Option (Name → Option Nat)) (P : Prog) : (progOf ci P).decl? = P.decl? := by
  cases ci <;> rfl

/-- **Related programs compute the same number.** -/
theorem related_sound {L : Tab → Array Lem} {C0 : Tab → Array Ent} (hLC : TablesOK L C0) {ci : Option (Name → Option Nat)}
    {lenvE : GlobalDeclarations} {tb : LBTerm} {P : Prog} {f : Name} (h : Related L C0 ci lenvE tb P f) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    ∃ k, evalDecl (progOf ci P) k f = .ok (.nat n) := by
  obtain ⟨C, d, body, hT, hE, hsc, hd, hv, hpar, hr⟩ := h
  obtain ⟨hL, h0⟩ := hLC ci lenvE P hT
  have hents := ents_sound hT hL (fun e he => by
    obtain ⟨h1, h2, h3, -⟩ := h0 e he
    have hp : PreScoped e := fun p hp => by rw [h2] at hp; cases hp
    exact ⟨h1, hp, h3⟩) hE
  have hf : fsub [] tb = tb := fmap_fvar tb
  obtain ⟨k, w, hk, hw⟩ := crel_sound (σ := fun _ _ _ => False) (θ := []) (ρ := []) hT hL (fun e he => (hents e he).2.1) hr
    (by simp [Ctx.all])
    (fun _ => ⟨fun _ _ h => h.elim, fun _ _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := h 0; exact h⟩)
    (fun e he => (hents e he).2.2) invG_empty (by rw [hf]; exact hev)
  simp only [VRT] at hw
  obtain ⟨m, hm, rfl⟩ := hw
  have e1 := LcnfProof.AllProg.numOfL?_numL Middle.AllProg.natIndP' n
  have hm' : LM.Init.numL Middle.AllProg.natIndP' n = LM.Init.numL Middle.AllProg.natIndP' m := hm
  rw [hm', LcnfProof.AllProg.numOfL?_numL] at e1
  cases e1
  refine ⟨k, ?_⟩
  unfold evalDecl
  rw [progOf_decl, hd]
  simp only [hv, hpar, ite_true]
  exact hk

/-- The check with the certificate `c`, in the form of `klSimE`. -/
def certB (c : PCert) (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  match certRun provedLems provedEnts none lenvE tb p.prog p.f c with
  | .ok _ => true
  | .error _ => false

/-- **In place of `runSound_klSimE`**: the hypothesis `RunSound chk` of the compiler front's theorem (`lcnf_pure_all`,
`lcnfVeirHyd_text`), for every certificate, also a wrong one or one of an untrusted search. -/
theorem runSound_certB (c : PCert) : Middle.HeadlineL.RunSound (certB c) := by
  intro lenvE tb p n h hev
  unfold certB at h
  split at h
  · rename_i hc
    exact related_sound tables_ok (certRun_sound tables_ok hc) hev
  · cases h

/-- **The same for a certificate that is computed from the input**, by any function `s`: the check is then one function of the
two programs, as `klSimE` is. -/
theorem runSound_certBy (s : GlobalDeclarations → LBTerm → Front.Lcnf.LcnfProg → PCert) :
    Middle.HeadlineL.RunSound fun lenvE tb p => certB (s lenvE tb p) lenvE tb p :=
  fun lenvE tb p n h hev => runSound_certB (s lenvE tb p) lenvE tb p n h hev

/-- **For a program that calls `getObjTagNat`**: the same with the builtin in the program, from a table `ci` of the constructors' numbers.
`RunSound` is about `Prog.withNat`, which has no such builtin; the typed run and the later passes need it before this can stand in
the front's theorem. -/
theorem certRun_tag {ci : Name → Option Nat} {lenvE : GlobalDeclarations} {tb : LBTerm} {P : Prog} {f : Name} {c : PCert}
    (h : certRun provedLems provedEnts (some ci) lenvE tb P f c = .ok ()) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    ∃ k, evalDecl (withTag ci P.withNat) k f = .ok (.nat n) :=
  related_sound tables_ok (certRun_sound tables_ok h) hev

end LcnfGen
