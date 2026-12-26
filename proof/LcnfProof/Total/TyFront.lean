import Front.Lcnf.CheckFront

/-!
# The checked LCNF front with run-time types

`lcnfFrontT : Pass LeanLcnfC LBoxPT`: `lcnfFrontC` with the typed signature of the program
(`LcnfSrc.tsig`, `tsigOf` from the LCNF types of its declarations, validated by `tsigOKB`) given
to the decision procedure `chk`, so that the code relation of programs on lists of numbers is
decided (`casesT`, typed parameters). `hypBT` decides `LcnfHyp` (`hyp_of_hypBT`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline
open Front.Lcnf.Ex9 (freshB fresh_top)

namespace Front.Lcnf.Check

/-- The code hypothesis of `LcnfHyp`, decided by `chk` with the typed signature `T`. -/
noncomputable def codeHypBT (p : LcnfProg) (S : Sig) (T : TSig) (n : Nat) : Bool :=
  match p.prog.decl? p.f, p.σ.unfold? p.f with
  | some d, some (ci, e) =>
    d.params.isEmpty &&
      match d.value with
      | .code body =>
        chk p.σ p.progS S T [] n (.code [] RCtx.none [] (Pure.instLevels ci.levelParams [] e) body) &&
          freshB freshFuel [] body
      | _ => false
  | _, _ => false

theorem codeHyp_of_BT {p : LcnfProg} {S : Sig} {T : TSig} {F n : Nat} (hS : SuccOK p.progS)
    (hN : NatOK p.σ p.progS) (hsig : sigOKB S p.progS F = true)
    (htsig : tsigOKB p.progS T F = true) (h : codeHypBT p S T n = true) :
    ∃ (d : Decl .pure) (body : Code .pure) (ci : ConstantInfo) (e : Expr),
      p.prog.decl? p.f = some d ∧ d.params.isEmpty = true ∧ d.value = .code body ∧
      p.σ.unfold? p.f = some (ci, e) ∧
      VCode p.σ p.C p.progS [] RCtx.none [] [] (Pure.instLevels ci.levelParams [] e) body ∧
      LetFresh [] body := by
  unfold codeHypBT at h
  cases hd : p.prog.decl? p.f with
  | none => simp [hd] at h
  | some d =>
    cases hu : p.σ.unfold? p.f with
    | none => simp [hd, hu] at h
    | some ce =>
      obtain ⟨ci, e⟩ := ce
      simp only [hd, hu, Bool.and_eq_true] at h
      obtain ⟨hp, h⟩ := h
      cases hv : d.value with
      | extern _ => simp [hv] at h
      | code body =>
        simp only [hv, Bool.and_eq_true] at h
        exact ⟨d, body, ci, e, rfl, hp, hv, rfl,
          chk_sound (C := p.C) hS hN hsig htsig (fun _ h => by cases h) n _ h.1, fresh_top h.2⟩

/-- The typed signature of the program (`tsigOf`, as many rounds as declarations). -/
def LcnfSrc.tsig (p : LcnfSrc) : TSig :=
  let names := p.comps.flatten.map (·.1)
  tsigOf p.toProg.progS freshFuel names (names.length + 1)

/-- The hypotheses of `LcnfHyp`, decided with the typed signature. -/
noncomputable def hypBT (p : LcnfSrc) : Bool :=
  ctorsWFB p.pc.decls && natOKB p.toProg.σ p.toProg.prog &&
    sigOKB p.sig p.toProg.progS freshFuel && tsigOKB p.toProg.progS p.tsig freshFuel &&
    codeHypBT p.toProg p.sig p.tsig p.chkFuel

theorem hyp_of_hypBT {p : LcnfSrc} (h : hypBT p = true) : LcnfHyp p.toProg := by
  simp only [hypBT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hwf, hn⟩, hsig⟩, htsig⟩, hc⟩ := h
  exact { hdecls := fun _ => rfl
          hwf := ctorsWF_of hwf
          hN := natOK_of_B hn
          hcode := codeHyp_of_BT (succOK_of_B hn) (natOK_of_B hn) hsig htsig hc }

/-- **The LCNF front with a decidable check and run-time types.** -/
noncomputable def lcnfFrontT : Pipeline.Pass LeanLcnfC LBoxPT where
  Err := EraseError
  compile p := lcnfCompile p.toProg
  check p := lcnfCheck p.toProg && hypBT p
  Rel p v w := w = srcErase p.toProg.σ v []
  correct := by
    intro p q v hk hq hv
    simp only [Bool.and_eq_true] at hk
    exact lcnfFront.correct (p := ⟨p.toProg, hyp_of_hypBT hk.2⟩) hk.1 hq hv

end Front.Lcnf.Check
