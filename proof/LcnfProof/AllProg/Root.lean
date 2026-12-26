import LcnfProof.Init.FrontS
import NaturalModel.LBEvalFuel.MachineSound
import EraseProof.Test.LBEval
import LM.Init.Numeral

/-!
# The LCNF front without source evaluation, and the root relation

The LCNF route (`Middle.LcnfInit.lean_veir_lcnf_correctF`) reaches the strict λ□ evaluation of the
program that `lcnfCompile` returns through the pass `lcnfFrontKSF`, whose correctness is a forward
simulation from the kernel's source evaluation (`hev`). The front of this file does not assume
that evaluation. The file also states the relation between the λ□ program of `lcnfCompile` and the
λ□ program of the kernel front (the entry point of `#erase`) that the composite of
`Middle/LcnfSim/` uses.

* `rootNat? p`: the number that the typed run `evalDeclT` of the root returns, at the program's
  clock (the run that the check `lcnfCheck` already performs).
* `lcnf_front_typed`, `lcnf_front_typedS`: from `lcnfCheck` (the decided hypotheses `checkAll` of
  `erase_lcnf_correct` and the success of the typed run), the translation and `rootNat? p = some m`,
  the λ□ program of `lcnfCompile` evaluates to the 63-bit integer of `m` (`LBEvalPD` with
  `natRealizer`), and, under the bridge check, strictly to `enc (m % 2 ^ 63)` (`LBEvalS RNatS`).
  The proof is `erase_lcnf_correct_evalDeclTD` (the simulation of the LCNF semantics by λ□; no
  source evaluation and no `VCode` obligation); `hev` was needed only to connect the typed run to
  the kernel value, which the composite obtains from `ErasedAdequacy` instead.
* `numOfL? iid`: the number of a unary λ□ numeral at the inductive `iid`.
* `RootRel kE iid (lenvE, tb) p` and its decision `rootRelB`: the root relation between the two λ□
  programs of a constant at a first-order result. The kernel front's program `(lenvE, tb)` runs on
  the checked environment machine at fuel `kE` to a unary numeral at `iid`, the
  typed run of the LCNF program returns a number, and the two numbers are equal.
* `rootRelB_sound`: if the kernel front's program evaluates (`LBEval defaultFlags`) to the numeral
  of `n`, then `rootRelB … = true` gives `rootNat? p = some n` (soundness of that
  machine and determinism of λ□ evaluation `LBEval.deterministic`).

The relation is decided per program by running both programs; it is not a syntactic relation
between them.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline LcnfProof.Total
open Front.Lcnf Front.Lcnf.Check LcnfProof.LBEnv LcnfProof.Init AsmNat
open LcnfProof.PassB.N (LBEvalS RNatS)

namespace LcnfProof.AllProg

/-! ## The LCNF front from the typed run -/

/-- The number that the typed run of the root returns at the program's clock. -/
def rootNat? (p : LcnfProg) : Option Nat :=
  match evalDeclT (findConst p.pc.decls) (progOfComps (findConst p.pc.decls) p.comps) p.fuel p.f with
  | .ok (.nat m) => some m
  | _ => none

theorem rootNat?_spec {p : LcnfProg} {m : Nat} (h : rootNat? p = some m) :
    evalDeclT (findConst p.pc.decls) (progOfComps (findConst p.pc.decls) p.comps) p.fuel p.f =
      .ok (.nat m) := by
  unfold rootNat? at h
  split at h
  · cases h; assumption
  · cases h

/-- **The LCNF front without source evaluation.** If the decided hypotheses of the front hold
(`lcnfCheck`), the translation returns `(F, lenv, main)` and the typed run of the root returns the
number `m`, the λ□ program evaluates (deterministic semantics with the realised builtins) to the
63-bit integer of `m`. -/
theorem lcnf_front_typed {p : LcnfProg} {F : Name → Option ConstantInfo}
    {lenv : GlobalDeclarations} {main : LBTerm} {m : Nat} (hk : lcnfCheck p = true)
    (hf : lcnfCompile p = .ok (F, lenv, main)) (hr : rootNat? p = some m) :
    LBEvalPD (natRealizer F) defaultFlags lenv main (natTerm m) := by
  obtain ⟨rfl, ws, htr⟩ := lcnfCompile_ok hf
  simp only [lcnfCheck, lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨hchk, -⟩ := hk
  have hTyped := rootNat?_spec hr
  simp only [checkAll, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr', hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN'⟩, hI⟩, hK⟩, hR⟩, hP⟩ := hchk
  obtain ⟨lenv', main', ws', htr', hlb⟩ := erase_lcnf_correct_evalDeclTD p.pc p.comps p.f p.fuel
    (.nat m) (check_frag_sound hfr') (.nat m) (ctxOf p.pc p.comps) rfl (check_env_sound hE)
    (ctxOf_heads p.pc p.comps) (check_bool_sound hB) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Iff.rfl) (check_dec_sound hD) (check_comps_sound hC) (check_noPure_sound hNP)
    (check_last_sound hL) (check_nc_sound hN') (check_inj_sound hI) (check_blk_sound hK)
    (check_BR_sound hR) (check_prop_sound hP) hTyped ⟨lenv, main, ws, htr⟩
  rw [htr] at htr'
  cases htr'
  exact hlb

/-- **The LCNF front without source evaluation, into the strict binary semantics**: with the
bridge check, the λ□ program evaluates strictly to `enc (m % 2 ^ 63)`. -/
theorem lcnf_front_typedS {p : LcnfProg} {F : Name → Option ConstantInfo}
    {lenv : GlobalDeclarations} {main : LBTerm} {m : Nat} (hk : lcnfCheck p = true)
    (hf : lcnfCompile p = .ok (F, lenv, main)) (hb : bridgeChk (F, lenv, main) = true)
    (hr : rootNat? p = some m) :
    LBEvalS RNatS defaultFlags lenv main (enc (m % 2 ^ 63)) := by
  have hw := lcnf_front_typed hk hf hr
  obtain ⟨w, hw', hrel⟩ := natBridge.correct (p := (F, lenv, main)) (q := (lenv, main))
    (v := natTerm m) hb rfl ⟨hw, .prim _⟩
  change w = encT (natTerm m) at hrel
  rw [hrel, encT_natTerm_mod] at hw'
  exact hw'

/-! ## Unary numerals -/

/-- The number of a unary λ□ numeral at the inductive `iid`. -/
def numOfL? (iid : InductiveId) : LBTerm → Option Nat
  | .construct i 0 List.nil => if i = iid then some 0 else none
  | .app (.construct i 1 List.nil) t => if i = iid then (numOfL? iid t).map (· + 1) else none
  | _ => none

theorem numOfL?_numL (iid : InductiveId) : ∀ n, numOfL? iid (LM.Init.numL iid n) = some n
  | 0 => by simp [LM.Init.numL, numOfL?]
  | n + 1 => by simp [LM.Init.numL, numOfL?, numOfL?_numL iid n]

/-! ## The root relation -/

/-- **The root relation between the two λ□ programs of a constant.** The kernel front's program
`(lenvE, tb)` evaluates on the checked environment machine at fuel `kE` to a unary numeral at
`iid` whose number is the number that the typed run of the LCNF program `p` returns. -/
def RootRel (kE : Nat) (iid : InductiveId) (lenvE : GlobalDeclarations) (tb : LBTerm)
    (p : LcnfProg) : Prop :=
  ∃ w m, NaturalModel.LBEvalFuel.lbEvalEnv kE lenvE tb = some w ∧ numOfL? iid w = some m ∧
    rootNat? p = some m

/-- The decision of `RootRel`. -/
def rootRelB (kE : Nat) (iid : InductiveId) (lenvE : GlobalDeclarations) (tb : LBTerm)
    (p : LcnfProg) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalEnv kE lenvE tb with
  | some w =>
    match numOfL? iid w, rootNat? p with
    | some m, some m' => m == m'
    | _, _ => false
  | none => false

theorem rootRel_of_B {kE : Nat} {iid : InductiveId} {lenvE : GlobalDeclarations} {tb : LBTerm}
    {p : LcnfProg} (h : rootRelB kE iid lenvE tb p = true) : RootRel kE iid lenvE tb p := by
  unfold rootRelB at h
  split at h
  · rename_i w hw
    split at h
    · rename_i m m' h1 h2
      rw [beq_iff_eq] at h
      subst h
      exact ⟨w, m, hw, h1, h2⟩
    · cases h
  · cases h

/-- **Soundness of the root relation.** If the kernel front's program evaluates to the numeral of
`n`, the root relation gives that the typed run of the LCNF program returns `n`. -/
theorem rootRel_sound {kE : Nat} {iid : InductiveId} {lenvE : GlobalDeclarations} {tb : LBTerm}
    {p : LcnfProg} {n : Nat} (h : RootRel kE iid lenvE tb p)
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL iid n)) : rootNat? p = some n := by
  obtain ⟨w, m, hw, hm, hr⟩ := h
  have hw' := NaturalModel.LBEvalFuel.lbEvalEnv_sound hw
  have e : w = LM.Init.numL iid n := EraseProof.Test.LBEval.deterministic hw' hev
  subst e
  rw [numOfL?_numL] at hm
  cases hm
  exact hr

theorem rootRelB_sound {kE : Nat} {iid : InductiveId} {lenvE : GlobalDeclarations} {tb : LBTerm}
    {p : LcnfProg} {n : Nat} (h : rootRelB kE iid lenvE tb p = true)
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL iid n)) : rootNat? p = some n :=
  rootRel_sound (rootRel_of_B h) hev

/-- **The LCNF front at the kernel front's number.** If the kernel front's program evaluates to the
numeral of `n` and the root relation holds, the λ□ program of `lcnfCompile` evaluates strictly to
`enc (n % 2 ^ 63)`. -/
theorem lcnf_front_rootS {p : LcnfProg} {F : Name → Option ConstantInfo}
    {lenv : GlobalDeclarations} {main : LBTerm} {kE : Nat} {iid : InductiveId}
    {lenvE : GlobalDeclarations} {tb : LBTerm} {n : Nat} (hk : lcnfCheck p = true)
    (hf : lcnfCompile p = .ok (F, lenv, main)) (hb : bridgeChk (F, lenv, main) = true)
    (hR : rootRelB kE iid lenvE tb p = true)
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL iid n)) :
    LBEvalS RNatS defaultFlags lenv main (enc (n % 2 ^ 63)) :=
  lcnf_front_typedS hk hf hb (rootRelB_sound hR hev)

end LcnfProof.AllProg
