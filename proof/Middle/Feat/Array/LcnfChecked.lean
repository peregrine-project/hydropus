import Middle.Feat.Array.LcnfFront
import LcnfProof.Checked.Checks

/-!
# The LCNF front for programs with `Array` operations, with decidable hypotheses

`LcnfProof.Checked.checked_correct` states the LCNF front theorem with
its hypotheses decided by twelve Boolean checks (`checkAll`). This file does the same for
`erase_lcnf_correct_arr` (`LcnfFront.lean`):

* `ctxOfA`: the context `ctxOf` with the builtin arities of `primsA`;
* `nsAgreeB` (with `nsAgree_of_B`): the check of `NsAgree` for the context of the program;
* `checkAllA`: `checkAll` with `checkFragA` in place of `checkFrag`, and `nsAgreeB`;
* `checked_correct_arr`: **the LCNF front for programs with `Array` operations**: if the checks
  pass, the typed run of `progA` returns a first-order value and the translation succeeds, then the
  λ□ program evaluates to the readback of the value under the realizer `RA`.

The checks are computable; the census evaluates `checkFragA` (cell `hfragA (InFragmentA)`) next to
the other conjuncts (cells `hE`, `hC`, …).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof (Val Prog ctorTab readback FirstOrder)
open LcnfProof.Sim LcnfProof.Sim.Adequacy LcnfProof.Checked

namespace Middle.Feat.Array

open Middle.MachineFrag

/-- `ctx0` with the builtin arities of `primsA`. -/
def ctx0A (pc : PureCtx) (comps : List Component) (ns : NSig) (sig : Sig) : Ctx :=
  { ctx0 pc comps with Ar := fun c => (primsA ns sig c).map (·.1) }

/-- `ctxOf` with the builtin arities of `primsA`. -/
def ctxOfA (pc : PureCtx) (comps : List Component) (ns : NSig) (sig : Sig) : Ctx :=
  { ctx0A pc comps ns sig with
    H := fun c h => c ∈ names comps ∧ (h = .const (toKername c) ∨
      ∃ defs j, h = .fix defs j ∧ FixShape (ctx0A pc comps ns sig) (names comps) c defs j) }

theorem ctxOfA_heads (pc : PureCtx) (comps : List Component) (ns : NSig) (sig : Sig) :
    HeadsRec (ctxOfA pc comps ns sig) comps :=
  fun _ _ => Iff.rfl

/-- The check of `NsAgree` for the context of the program: each name of the signature is a
constructor met by the program, other than `Nat.zero` and `Nat.succ`, whose `ctorTab` entry has the
signature's inductive, index and number of arguments. -/
def nsAgreeB (pc : PureCtx) (comps : List Component) (ns : NSig) : Bool :=
  ns.all fun e => e.1 != ``Nat.zero && e.1 != ``Nat.succ &&
    (match findConst pc.decls e.1 with
      | some (.ctorInfo ci) => ctorMetB pc comps e.1 ci.induct
      | _ => false) &&
    (match ctorTab (findConst pc.decls) e.1 with
      | some (i, c, np, nf) => indEq i e.2.1 && c == e.2.2.1 && np + nf == e.2.2.2
      | none => false)

theorem nsAgree_of_B {pc : PureCtx} {comps : List Component} {ns : NSig} {sig : Sig}
    (h : nsAgreeB pc comps ns = true) : NsAgree (ctxOfA pc comps ns sig) ns := by
  intro e he
  have h := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hz, hs⟩, hmet⟩, htab⟩ := h
  refine ⟨hz, hs, ?_, ?_⟩
  · revert hmet
    split
    · intro hmet
      exact ctorMetB_sound hmet
    · intro hmet
      cases hmet
  · revert htab
    cases ht : ctorTab (findConst pc.decls) e.1 with
    | none => intro h; cases h
    | some x =>
      obtain ⟨i, c, np, nf⟩ := x
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hi, hc⟩, hn⟩ := h
      refine ⟨np, nf, ?_, hn⟩
      show ctorTab (findConst pc.decls) e.1 = _
      rw [ht, indEq_eq hi, hc]

/-- `checkAll` with the operations of the realiser table admitted (`checkFragA`) and the check of
the named signature. -/
def checkAllA (pc : PureCtx) (comps : List Component) (f : Name) (ns : NSig) : Bool :=
  checkFragA comps && checkEnv pc && checkComps pc comps && checkNoPure comps && checkBool pc &&
  checkDec pc && checkLast comps f && checkNc pc f && checkInj pc comps && checkBlk pc comps &&
  checkBR pc comps && checkProp pc comps && nsAgreeB pc comps ns

/-- **The LCNF front for programs with `Array` operations, with decidable hypotheses.** If the
checks pass, the run of the typed semantics of `progA` at clock `fuel` returns the first-order
value `v`, and the translation succeeds, the λ□ program evaluates to the readback of `v` under the
realizer `RA` (the operations of the realiser table and the `Nat` builtins). -/
theorem checked_correct_arr (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat)
    (v : Val) (ns : NSig) (sig : Sig)
    (hchk : checkAllA pc comps f ns = true)
    (hTyped : evalDeclT (findConst pc.decls) (progA ns sig (findConst pc.decls) comps) fuel f =
      .ok v)
    (hfo : firstOrderB v = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (RA sig (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) := by
  simp only [checkAllA, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr, hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN⟩, hI⟩, hK⟩, hR⟩, hP⟩, hA⟩ := hchk
  exact erase_lcnf_correct_arr pc comps f fuel v ns sig (checkFragA_sound hfr)
    (firstOrderB_sound hfo) (ctxOfA pc comps ns sig) rfl (check_env_sound hE)
    (ctxOfA_heads pc comps ns sig) (check_bool_sound (comps := comps) hB) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Iff.rfl) (check_dec_sound hD) (check_comps_sound hC) (check_noPure_sound hNP)
    (check_last_sound hL) (check_nc_sound hN) (check_inj_sound hI) (check_blk_sound hK)
    (check_BR_sound hR) (check_prop_sound hP) (nsAgree_of_B hA) hTyped hTrans

/-- **The limit of the `Array.mk` encoding on the LCNF front**: under `EnvWf`, every
name of a named signature in agreement with the program's context is a constructor that is not
`@[extern]` (`EnvWf.noExternCtor`). `Array.mk` is `@[extern "lean_array_mk"]`, so a signature with
it is never in agreement, and an `Array` value encoded as `Array.mk □ l` has no LCNF value
(`FV.toV`); `ListOps.lean` encodes arrays on this front by their lists instead. -/
theorem nsAgree_not_extern {pc : PureCtx} {comps : List Component} {ns : NSig} {sig : Sig}
    (hE : EnvWf pc) (hA : NsAgree (ctxOfA pc comps ns sig) ns) :
    ∀ e ∈ ns, pc.view.isExtern e.1 = false := by
  intro e he
  obtain ⟨-, -, -, np, nf, htab, -⟩ := hA e he
  change ctorTab (findConst pc.decls) e.1 = _ at htab
  unfold ctorTab at htab
  split at htab
  · rename_i ci hci
    exact hE.noExternCtor _ ci hci
  · cases htab

end Middle.Feat.Array
