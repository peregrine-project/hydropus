import LcnfProof.Nest.CasesRel

/-!
# Inversion of the recursor ι of a single inductive type

The counterpart of `srcEval_recMut_inv` (`Nest/CasesRel.lean`) for a recursor of a single
inductive type without nested types (`Nat.rec`, the recursor that `brecOn` definitions such as
`Nat.add`'s unfold to): a saturated spine evaluates by `recIota` or by
`recIotaMut` at the block `[T]`, and both give the same premises: the minors and the major
evaluate, the major to a constructor value, the induction hypotheses are values of the recursor
at the recursive fields, and the value of the constructor's minor applied to the fields and the
induction hypotheses is the value of the spine.
-/

open Lean Erasure EraseProof EraseProof.Nest

namespace LcnfProof.Init.RecInv

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **The recursor ι of a single inductive type, inverted.** -/
theorem srcEval_recIota_inv {c T : Name} {us : List Level} {rv : RecursorVal}
    {ps ms mins : List Expr} {maj w : Expr}
    (hrec : findDecl σ.decls c = some (.recInfo rv)) (hco : σ.casesOn? c = none)
    (hT : rv.all = [T]) (hnn : ∀ iv₀, σ.indOf? T = some iv₀ → iv₀.numNested = 0)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hidx : rv.numIndices = 0)
    (h : SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) w) :
    ∃ (mvs fs ihvs rfs : List Expr) (mj mk : Expr) (k : Nat)
      (ivs : List InductiveVal) (cvs : List ConstructorVal) (motives : List (List Name))
      (minors : List RecMinor) (mi : RecMinor),
      mins.length = mvs.length ∧
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) ∧
      SrcEval σ C maj mj ∧ σ.recBlock? rv = some (ivs, cvs) ∧
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) ∧
      CtorValue σ T (natLitCtor mj) k fs ∧ minors[k]? = some mi ∧ mvs[k]? = some mk ∧
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs ∧ rfs.length = ihvs.length ∧
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) ∧
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) w := by
  have har : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1) := by unfold specialArity; rw [hrec]
  have hlen : (ps ++ ms ++ mins ++ [maj]).length = rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1 := by simp [hps, hms, hmins, hidx]; omega
  generalize hx : mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray = x at h
  cases h with
  | beta hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_eq hlen)) hs
  | appCong hs => exact absurd (SimCases.shortSpine_of hx.symm har (Nat.le_of_eq hlen)) hs
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ h13 h14 h15 h16 h17 h18 h19 h20 =>
    obtain ⟨rfl, rfl, hl⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1
    rw [hT] at h2; cases h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := append4_inj hl (by rw [hps, h8]) (by rw [hms, h9])
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, h11, h12, h13, h4, h6, h14, h15, h16, h17, h18,
      fun i _ f w _ h1 h2 => h19 i f w h1 h2, h20⟩
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h24 h25 =>
    obtain ⟨rfl, rfl, hl⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1
    rw [hT] at h2 h7
    simp only [List.mem_singleton] at h2
    subst h2
    simp at h7
    subst h7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := append4_inj hl (by rw [hps, h13]) (by rw [hms, h14])
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] at h20 h21
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, h16, h17, h18, h4, h8, h19, h20, h21, h22, h23,
      fun i hh f w hi h1 h2 => ?_, h25⟩
    have hm := h10 _ (List.mem_of_getElem? h20) hh (List.mem_of_getElem? hi)
    rw [hT] at hm
    have h0 : hh.member = 0 := by simpa using hm
    have := h24 i hh f w hi h1 h2
    rw [h0, hT] at this
    simp only [List.getD_cons_zero] at this
    rwa [← h3] at this
  | recIotaNested h1 h2 h3 h4 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1
    rw [hT] at h2; cases h2
    exact absurd (hnn _ h3) h4
  | eta h1 =>
    obtain ⟨rfl, -, rfl⟩ := mkAppN_const_inj' hx
    obtain ⟨ar, har', hlt⟩ := SimCases.etaSpine?_lt h1
    rw [har] at har'; cases har'; omega
  | deltaRec h1 h2 =>
    obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
    rw [hrec] at h1; cases h1; cases h2
  | ctor h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hrec] at h1; cases h1
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hco] at h1; cases h1
  | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hrec] at h1; cases h1
  | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hrec] at h1; cases h1
  | delta h1 =>
    obtain ⟨-, -, h0⟩ := mkAppN_const_inj' (as' := []) hx
    simp at h0
  | constAtom h1 =>
    obtain ⟨-, -, h0⟩ := mkAppN_const_inj' (as' := []) hx
    simp at h0
  | zeta => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | lit => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | proj => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | projProp => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | mdata => exact (getAppFn_ne_const_of hx fun _ _ h => by cases h).elim
  | atom ha =>
    subst hx
    rw [mkAppN_toArray] at ha
    simp [List.foldl_append, SrcAtom] at ha

end LcnfProof.Init.RecInv
