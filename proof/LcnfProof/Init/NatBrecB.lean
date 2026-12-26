import LcnfProof.Init.NatBrec
import LcnfProof.Init.SrcSelf

/-!
# The decision of `BrecEnv`

`brecEnvB σ` decides the facts about the environment of `natAddK_numeral` (`brecEnv_of_B`);
`Init/HAddCheck.lean` evaluates it on the declarations of `Nat.add`'s kernel definition.
-/

open Lean EraseProof Erasure

namespace LcnfProof.Init.NatBrec

open LcnfProof LcnfProof.Keq LcnfProof.Keq.NatAdd LcnfProof.Init.HAddInv

/-- The facts about `Nat.rec`. -/
def natRecB (σ : EvalEnv) : Bool :=
  match findDecl σ.decls ``Nat.rec with
  | some (.recInfo rv) =>
    rv.all == [``Nat] && rv.numParams == 0 && rv.numMotives == 1 && rv.numMinors == 2 &&
      rv.numIndices == 0 &&
      (match σ.recBlock? rv with
        | some (_, cvs) =>
          (match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
            | some (_, minors) => minors.map (fun mi => mi.ihs.map (·.field)) == [[], [0]]
            | none => true)
        | none => true)
  | _ => false

theorem natRec_of_B {σ : EvalEnv} (h : natRecB σ = true) :
    ∃ rv, findDecl σ.decls ``Nat.rec = some (.recInfo rv) ∧ rv.all = [``Nat] ∧
      rv.numParams = 0 ∧ rv.numMotives = 1 ∧ rv.numMinors = 2 ∧ rv.numIndices = 0 ∧
      ∀ ivs cvs motives minors, σ.recBlock? rv = some (ivs, cvs) →
        recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
        minors.map (fun mi => mi.ihs.map (·.field)) = [[], [0]] := by
  unfold natRecB at h
  split at h
  · rename_i rv hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨rv, hf, h1, h2, h3, h4, h5, fun ivs cvs motives minors hb hs => ?_⟩
    rw [hb] at h6
    simp only [hs, beq_iff_eq] at h6
    exact h6
  · cases h

/-- The decision of `BrecEnv`. -/
def brecEnvB (σ : EvalEnv) : Bool :=
  unfB σ `Nat.add.match_1 [l1] matchNA &&
  (match findDecl σ.decls ``Nat.casesOn with | some (.defnInfo _) => true | _ => false) &&
  (match σ.casesOn? ``Nat.casesOn with
    | some iv => iv.name == ``Nat && casesArity iv == 4 && casesMajor iv == 1 &&
        (casesSortLevel iv [l1]).all (fun l => !EvidentZero l)
    | none => false) &&
  ctorB σ ``PProd.mk ``PProd 2 2 && (σ.casesOn? ``PProd.mk).isNone && !σ.propInd ``PProd &&
  natRecB σ && (σ.casesOn? ``Nat.rec).isNone &&
  (match σ.indOf? ``Nat with | some iv => iv.numNested == 0 | none => true) &&
  ctorB σ ``PUnit.unit ``PUnit 0 0 && (σ.casesOn? ``PUnit.unit).isNone &&
  unfB σ ``Nat.add [] addRaw && unfB σ ``Nat.brecOn [l1] brecI && unfB σ `Nat.brecOn.go [l1] goI &&
  unfB σ `Nat.add._f [] fRaw

theorem brecEnv_of_B {σ : EvalEnv} (h : brecEnvB σ = true) : BrecEnv σ := by
  unfold brecEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  refine ⟨unf_of_B h1, ?_, ?_, ?_, h5, h6, natRec_of_B h7, h8, ?_, ?_, h11, unf_of_B h12,
    unf_of_B h13, unf_of_B h14, unf_of_B h15⟩
  · split at h2
    · rename_i dv hf; exact ⟨dv, hf⟩
    · cases h2
  · split at h3
    · rename_i iv hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨iv, hc, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
    · cases h3
  · obtain ⟨cv, hf, hp, hn, -, -⟩ := ctor_of_B h4; exact ⟨cv, hf, hp, hn⟩
  · intro iv h0
    rw [h0] at h9
    simpa using h9
  · obtain ⟨cv, hf, hp, hn, -, -⟩ := ctor_of_B h10; exact ⟨cv, hf, hp, hn⟩

/-- **`+` on `Nat` on numerals**: every value of the kernel term of `a + b` is the numeral of the
sum, under the source environment's facts `HAddEnv` and `BrecEnv` (both decided, and true under
`recPreSat`, `Init/HAddCheck.lean`). -/
theorem natPlus_numeral {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} (hH : HAddEnv σ)
    (hB : BrecEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (h : SrcEval σ C (.app (.app (mkAppN (.const ``HAdd.hAdd [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const ``instHAdd [.zero]) [natC, .const ``instAddNat []].toArray].toArray)
      a) b) v) :
    NatShape v ∧ numVal v = numVal a + numVal b :=
  natAddK_numeral hB hN ha hb (natHAdd_inv hH h)

/-- **`AddSem` through `Nat.add`'s kernel definition**: the semantic premise of `VConv.natAdd`
holds in a source environment with `BrecEnv` (under `recPreSat`), not only through the
pre-definition (`addSem_of_env`). -/
theorem addSem_of_brec {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} (hB : BrecEnv σ)
    (hN : NatOK σ P) : AddSem σ C := by
  intro a b v h
  obtain ⟨cA, eA, huA, heA⟩ := hB.uAdd
  obtain ⟨vs, hl, hargs, hv⟩ := DeltaInv.srcEval_unfold_spine_inv huA _ v
    (by rw [heA, lams.1]; simp) h
  match vs, hl with
  | [va, vb], _ =>
  have hva := hargs 0 _ _ rfl rfl
  have hvb := hargs 1 _ _ rfl rfl
  refine ⟨va, vb, hva, hvb, fun m n hm hn => ?_⟩
  have hsa := natShape_of_vrel' hm m rfl
  have hsb := natShape_of_vrel' hn n rfl
  have h' : SrcEval σ C (mkAppN (.const ``Nat.add []) [va, vb].toArray) v :=
    DeltaFwd.srcEval_unfold_spine huA [va, vb] [va, vb] v (by rw [heA, lams.1]; simp) rfl
      (fun i x y h1 h2 => by
        rw [h1] at h2; cases h2
        match i, h1 with
        | 0, h1 => simp at h1; subst h1; exact SrcSelf.srcEval_self hva
        | 1, h1 => simp at h1; subst h1; exact SrcSelf.srcEval_self hvb
        | _ + 2, h1 => simp at h1) hv
  obtain ⟨hs, hval⟩ := natAddK_numeral hB hN hsa hsb h'
  rw [vrel_numVal' hm m rfl, vrel_numVal' hn n rfl] at hval
  rw [← hval]
  exact vrel_of_shape hs

end LcnfProof.Init.NatBrec
