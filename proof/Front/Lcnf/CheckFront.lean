import Front.Lcnf.Check

/-!
# The LCNF front with a decidable check

`lcnfFrontC : Pass LeanLcnfC LBoxPT`: the LCNF front of `Pass.lean` on source programs whose
evaluation environment is built from the context of `#erase_lcnf` (`LcnfSrc.toProg`), with the
check `lcnfCheck` (the decidable hypotheses of `erase_lcnf_correct` and the typed run) and
`hypB`, which decides `LcnfHyp` (`hyp_of_hypB`): the constructors well formed, `NatOK`
(`natOKB`), and the code relation of the program's declaration by the decision procedure `chk`
(`Check.lean`) with the signature of number-returning declarations that `sigOf` computes and
`sigOKB` validates (`RtNatCheck.lean`). A program of `chk`'s fragment needs no proof besides the kernel evaluation of the
check. `lcnfPureC` composes it with `noAxBridge` and pass B.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline
open Front.Lcnf.Ex9 (freshB fresh_top)

namespace Front.Lcnf.Check

/-- A source program: the evaluation environment's declarations are those of the context. -/
structure LcnfSrc where
  ax : ConstantInfo → Bool
  recPre : ConstantInfo → Option Expr
  C : Expr → Expr → Prop
  pc : PureCtx
  comps : List Component
  f : Name
  /-- The clock of the typed run. -/
  fuel : Nat
  /-- The fuel of the decision procedure. -/
  chkFuel : Nat

/-- The program of `Pass.lean`. -/
def LcnfSrc.toProg (p : LcnfSrc) : LcnfProg :=
  ⟨⟨p.pc.decls, p.ax, p.recPre⟩, p.C, p.pc, p.comps, p.f, p.fuel⟩

/-- `NatOK`, decided (for the program with the unbounded successor). -/
def natOKB (σ : EvalEnv) (P0 : Prog) : Bool :=
  Ex.natCtorB σ.decls ``Nat.zero 0 0 0 && Ex.natCtorB σ.decls ``Nat.succ 0 1 1 &&
    (σ.casesOn? ``Nat.zero).isNone && (σ.casesOn? ``Nat.succ).isNone &&
    P0.withSucc.ctor? ``Nat.zero == some (0, 0) && (P0.ctor? ``Nat.succ).isNone &&
    (P0.decl? ``Nat.succ).isNone

theorem natOK_of_B {σ : EvalEnv} {P0 : Prog} (h : natOKB σ P0 = true) : NatOK σ P0.withSucc := by
  simp only [natOKB, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hs⟩, hzc⟩, hsc⟩, hpz⟩, hpc⟩, hpd⟩ := h
  exact { zero := (Ex.natCtorB_spec hz).1
          succ := (Ex.natCtorB_spec hs).1
          zeroCases := hzc
          succCases := hsc
          pzero := hpz
          psucc := withSucc_psucc hpc hpd
          zeroIdx := (Ex.natCtorB_spec hz).2
          succIdx := (Ex.natCtorB_spec hs).2 }

theorem succOK_of_B {σ : EvalEnv} {P0 : Prog} (h : natOKB σ P0 = true) : SuccOK P0.withSucc := by
  simp only [natOKB, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  exact withSucc_succOK h.1.2 h.2

/-- The code hypothesis of `LcnfHyp`, decided by `chk` with fuel `n`. -/
noncomputable def codeHypB (p : LcnfProg) (S : Sig) (n : Nat) : Bool :=
  match p.prog.decl? p.f, p.σ.unfold? p.f with
  | some d, some (ci, e) =>
    d.params.isEmpty &&
      match d.value with
      | .code body =>
        chk p.σ p.progS S [] [] n (.code [] RCtx.none [] (Pure.instLevels ci.levelParams [] e) body) &&
          freshB freshFuel [] body
      | _ => false
  | _, _ => false

theorem codeHyp_of_B {p : LcnfProg} {S : Sig} {F n : Nat} (hS : SuccOK p.progS)
    (hN : NatOK p.σ p.progS) (hsig : sigOKB S p.progS F = true) (h : codeHypB p S n = true) :
    ∃ (d : Decl .pure) (body : Code .pure) (ci : ConstantInfo) (e : Expr),
      p.prog.decl? p.f = some d ∧ d.params.isEmpty = true ∧ d.value = .code body ∧
      p.σ.unfold? p.f = some (ci, e) ∧
      VCode p.σ p.C p.progS [] RCtx.none [] [] (Pure.instLevels ci.levelParams [] e) body ∧
      LetFresh [] body := by
  unfold codeHypB at h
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
        exact ⟨d, body, ci, e, rfl, hp, hv, rfl, chk_sound (C := p.C) hS hN hsig rfl (fun _ h => by cases h) n _ h.1, fresh_top h.2⟩

/-- The signature of number-returning declarations of the program (`sigOf`, as many rounds as
declarations). -/
def LcnfSrc.sig (p : LcnfSrc) : Sig :=
  let names := p.comps.flatten.map (·.1)
  sigOf p.toProg.progS freshFuel names (names.length + 1)

/-- The hypotheses of `LcnfHyp`, decided. -/
noncomputable def hypB (p : LcnfSrc) : Bool :=
  ctorsWFB p.pc.decls && natOKB p.toProg.σ p.toProg.prog &&
    sigOKB p.sig p.toProg.progS freshFuel && codeHypB p.toProg p.sig p.chkFuel

theorem hyp_of_hypB {p : LcnfSrc} (h : hypB p = true) : LcnfHyp p.toProg := by
  simp only [hypB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hwf, hn⟩, hsig⟩, hc⟩ := h
  exact { hdecls := fun _ => rfl
          hwf := ctorsWF_of hwf
          hN := natOK_of_B hn
          hcode := codeHyp_of_B (succOK_of_B hn) (natOK_of_B hn) hsig hc }

/-- Lean declarations with their LCNF components, evaluated by `SrcEval` with first-order
results. -/
def LeanLcnfC : Lang where
  Prog := LcnfSrc
  Val := Expr
  Eval p v := SrcEval p.toProg.σ p.C (.const p.f []) v ∧ FirstOrderValue p.toProg.σ v

/-- **The LCNF front with a decidable check.** -/
noncomputable def lcnfFrontC : Pipeline.Pass LeanLcnfC LBoxPT where
  Err := EraseError
  compile p := lcnfCompile p.toProg
  check p := lcnfCheck p.toProg && hypB p
  Rel p v w := w = srcErase p.toProg.σ v []
  correct := by
    intro p q v hk hq hv
    simp only [Bool.and_eq_true] at hk
    exact lcnfFront.correct (p := ⟨p.toProg, hyp_of_hypB hk.2⟩) hk.1 hq hv

/-- **Lean to λpure**: the checked LCNF front, the bridge to λ□env and pass B. -/
noncomputable def lcnfPureC : Pipeline.Pass LeanLcnfC PureL :=
  lcnfFrontC.comp (noAxBridge.comp passBPass)

end Front.Lcnf.Check
