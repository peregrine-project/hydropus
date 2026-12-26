import LBoxEntry.FoTree
import PureVeir.Proof.SimCfgCases.Sim
import LcnfProof.PassBN.FuelS

/-!
# The route from λ□ with the split simulation proved

`SimCfgStatement` is proved by pure-veir's `sim_cfg_split` (one case lemma per
constructor of the fragment), so the only open step of the route from λ□ is the adequacy of
the run-time model for the run (`ModelAdequate`).

`lbox_veir_correct_checked`: the source evaluation as a check. The fuel evaluator
`evalS RNatS k` is sound for the strict semantics (`evalS_sound`), which on a program without axioms
is included in `LBEval defaultFlags` (`lbevalS_toLBEval`): a run of the evaluator to a first-order
value gives MetaRocq's evaluation of the program (the hypothesis of Peregrine's theorems) and the
composite's conclusion.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E E2E.NatW E2E.NatE2E
open LcnfProof.Impure
open Middle.Contract (RuntimeContract)
open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound)

namespace LBoxEntry

/-- **The route from λ□ to VeIR with one open step.** For a λ□ program `p` that the checked route
`routeLB l n` compiles to `ds` and `q`, whose evaluation `LBEval defaultFlags` returns a first-order
value `v`, under a runtime contract `C` and the open step `ModelAdequate`: the run runs out of
memory, or it returns a result that represents the λpure constructor tree of `v`. -/
theorem lbox_veir_correct_split (C : RuntimeContract) (l n : Nat)
    {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {v : LBTerm}
    (h : routeLB l n p = .ok (ds, q))
    (hev : LBEval defaultFlags p.1 p.2 v) (hfo : FoVal v) (hA : C.ModelAdequate q l) :
    ∃ pq', Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧
      (C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧
        ∃ w, ReprLB pq' ds v w ∧ FoTree pq'.1 v w ∧ C.Represents ds w r) :=
  lbox_veir_correct_tree C l n h hev hfo ⟨sim_cfg_split, hA⟩

/-- **The strict semantics is included in `LBEval` on a program without axioms.** -/
theorem lbevalS_toLBEval {R : LcnfProof.Sim.Realizer} {lenv : GlobalDeclarations}
    (hax : axFree lenv = true) {t v : LBTerm} (h : LBEvalS R defaultFlags lenv t v) :
    LBEval defaultFlags lenv t v := by
  induction h with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 => exact .iota a ih1 c d e f ih2
  | iotaSing a _ c d _ ih1 ih2 => exact .iotaSing a ih1 c d ih2
  | fix a _ _ d _ ih1 ih2 ih3 => exact .fix a ih1 ih2 d ih3
  | fixValue a _ _ d e ih1 ih2 => exact .fixValue a ih1 ih2 d e
  | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 c ih2 ih3
  | delta a b _ ih => exact .delta a b ih
  | proj a _ c d e _ ih1 ih2 => exact .proj a ih1 c d e ih2
  | projProp a _ c ih => exact .projProp a ih c
  | construct a b _ d _ ih1 ih2 => exact .construct a b ih1 d ih2
  | appCong _ b _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    simp only [Bool.or_eq_false_iff] at b ⊢
    exact b.1
  | prim => exact .prim
  | atom a => exact .atom a
  | axConst a _ _ => exact absurd (axFree_spec hax a) (by simp)
  | axPartial _ b _ _ _ _ _ => exact absurd (axFree_spec hax b) (by simp)
  | axFull _ b _ _ _ _ _ _ => exact absurd (axFree_spec hax b) (by simp)

/-- **The route from λ□ to VeIR with the source evaluation checked.** For a λ□ program `p` that
`routeLB l n` compiles to `ds` and `q`, and on which the fuel evaluator returns a
first-order value `v` (`evalS RNatS k p.1 p.2 = some v`): the program evaluates to `v` by
`LBEval defaultFlags` (MetaRocq's `eval` under `default_wcbv_flags`, `eeval_emb_iff`), and under
the open step `ModelAdequate` the run runs out of memory or returns a result that represents the
λpure constructor tree of `v`. -/
theorem lbox_veir_correct_checked (C : RuntimeContract) (l n k : Nat)
    {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {v : LBTerm}
    (h : routeLB l n p = .ok (ds, q)) (hk : evalS RNatS k p.1 p.2 = some v) (hfo : FoVal v)
    (hA : C.ModelAdequate q l) :
    LBEval defaultFlags p.1 p.2 v ∧
      ∃ pq', Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧
        (C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧
          ∃ w, ReprLB pq' ds v w ∧ FoTree pq'.1 v w ∧ C.Represents ds w r) := by
  obtain ⟨hs, -, -⟩ := routeLB_ok h
  have hax : axFree p.1 = true := by
    simp only [srcOK, Bool.and_eq_true] at hs
    exact hs.1.1.1
  have hev := lbevalS_toLBEval hax (evalS_sound hk)
  exact ⟨hev, lbox_veir_correct_split C l n h hev hfo hA⟩

end LBoxEntry
