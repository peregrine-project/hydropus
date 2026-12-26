import NaturalModel.Norm.Norm3IndDF
import NaturalModel.Norm.Norm2Fund

/-!
# The relation of the field types, by recursion on the environment

`indRulesValid_of_recr`: the field `fieldTyRel` of `IndRulesValid` follows from `IndRecrValid`,
so the rule `indDF` preserves validity at every block (with `indDF_fieldTyRel_valid_all`). The
proof is a strong induction on the length of the prefix (`prefixRules`, together with the
validity of the definitions as in `defRelP2`): the field types of a block are typed in the
shorter prefix that `EnvWF.block_spec` gives, so the fundamental lemma there (`fundB2`, at that
prefix mapped into `E`) makes them valid, and `fieldTyRel_of_block` turns their validity into
`FieldTyRel`. Its relational substitution for the block's context `params ++ fields` is
`semSubEq2_ofLeft`: two substitutions for a well-formed context are related when each component
is related to the other at the left instance of its type, the right instance having the same
relation by its validity at the earlier components.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₂ : Sigs}

/-- **Related substitutions from left-relatedness**, by induction on the context. -/
theorem semSubEq2_ofLeft {E : Env ζ} (hE : EnvWF E) {E₂ : Env ζ₂} (q : E₂.as ⟶ E.as)
    (hV : ∀ {n : Nat} {Ξ : Ctx ζ₂ 0 0 n} {A : Expr ζ₂ 0 n} {u : Level 0},
      E₂[Ξ] ⊢ A : .sort u → ValidP E q Ξ A A (.sort u)) :
    ∀ {n : Nat} (Ξ : Ctx ζ₂ 0 0 n), E₂[Ξ] ⊢ ok → ∀ {k : Nat} {Θ : Ctx ζ 0 0 k}
      (σ σ' : Subst ζ 0 n k), E[Θ] ⊢ ok →
      (∀ v : Fin n, ∃ (K : Nat) (P : Expr ζ 0 k → Expr ζ 0 k → Prop),
        TyB2 E K Θ (((Ξ.map q.sigs).get v).subst σ) P ∧ P (σ v) (σ' v)) →
      SemSubEq2 E Θ (Ξ.map q.sigs) σ σ'
  | _, .nil, _, _, _, _, _, hΘ, _ => ⟨hΘ, fun v => v.elim0⟩
  | n + 1, .snoc Ξ A, hok, k, Θ, σ, σ', hΘ, hrel => by
    cases hok with
    | snoc hΞ hA =>
    obtain ⟨u, hAu⟩ := hA
    have hσ : σ = Subst.extend (fun v => σ v.castSucc) (σ (Fin.last n)) := by
      funext v
      cases v using Fin.lastCases with
      | last => simp
      | cast v => simp
    have hσ' : σ' = Subst.extend (fun v => σ' v.castSucc) (σ' (Fin.last n)) := by
      funext v
      cases v using Fin.lastCases with
      | last => simp
      | cast v => simp
    have hIH : SemSubEq2 E Θ (Ξ.map q.sigs) (fun v => σ v.castSucc) (fun v => σ' v.castSucc) :=
      semSubEq2_ofLeft hE q hV Ξ hΞ _ _ hΘ fun v => by
        obtain ⟨K, P, h1, h2⟩ := hrel v.castSucc
        refine ⟨K, P, ?_, h2⟩
        have e : ((Ctx.snoc Ξ A).map q.sigs).get v.castSucc =
            ((Ξ.map q.sigs).get v).wk := Ctx.get_castSucc _ _ v
        rw [e, hσ, Expr.wk_subst_extend] at h1
        exact h1
    have hv := hV hAu Θ _ _ hIH
    simp only [Expr.map, Expr.subst] at hv
    obtain ⟨hconv, hU, -⟩ := VOut2.sort_inv hE hΘ hv
    obtain ⟨K, P, h1, h2⟩ := hrel (Fin.last n)
    have e : ((Ctx.snoc Ξ A).map q.sigs).get (Fin.last n) = (A.map q.sigs).wk :=
      Ctx.get_last _ _
    rw [e, hσ, Expr.wk_subst_extend] at h1
    have hout := VOut2.of_univ hE hΘ hU h1 h2
    rw [hσ, hσ']
    exact SemSubEq2.extend hIH hconv hU hout

/-- **The field types of a well-formed block are related** (`FieldTyRel`), from the fundamental
lemma in a prefix of the environment that types the block (`fundB2` at `q`): the block's context
`params ++ fields` is related at related parameters and earlier fields (`semSubEq2_ofLeft`,
`Ctor.forall_ordinarySubst`), and the field's type is valid in it (`FieldWF.typeExact`). The
universe bound is `LevelOK`. -/
theorem fieldTyRel_of_block {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
    {E₂ : Env ζ₂} (q : E₂.as ⟶ E.as) (hD : DefRelP2 E q) (hF : FieldTyRelAt E q)
    {ι : IndSig} {I : Inductive ζ₂ ι} (hI : InductiveWF E₂ I) {η : Head ζ (.inductive ι)}
    (hget : (E.get η).block = I.map q.sigs) {ls : Fin ι.nlevels → Level 0}
    (hl : I.level{ls} ≠ .zero) : FieldTyRel E η ls := by
  have hV : ∀ {n : Nat} {Ξ : Ctx ζ₂ 0 0 n} {A : Expr ζ₂ 0 n} {u : Level 0},
      E₂[Ξ] ⊢ A : .sort u → ValidP E q Ξ A A (.sort u) := fun hA => fundB2 hE hN hR q hD hF hA
  intro k Θ qs qs' hΘ hpr s c f fds fds' hpre
  have hok : E₂[(I.params ++ (I.ctors s c).ordinaryTeleAux f.val f.isLt.le){ls}] ⊢ ok := by
    have hP : E₂[I.params] ⊢ ok := by simpa using hI.params.appendCtxWF .nil
    exact CtxWF.instLevel ls (((hI.ctors s c).ordinaryTeleAux _ _).appendCtxWF hP)
  have D := (((hI.ctors s c).ordinary f).typeExact).instLevel ls
  have hs : SemSubEq2 E Θ
      (((I.params ++ (I.ctors s c).ordinaryTeleAux f.val f.isLt.le){ls}).map q.sigs)
      (Fin.append qs fun g : Fin f.val => fds (g.castLE f.isLt.le))
      (Fin.append qs' fun g : Fin f.val => fds' (g.castLE f.isLt.le)) := by
    refine semSubEq2_ofLeft hE q hV _ hok _ _ hΘ fun v => ?_
    have e : ((I.params ++ (I.ctors s c).ordinaryTeleAux f.val f.isLt.le){ls}).map q.sigs =
        ((I.map q.sigs).params ++
          ((I.map q.sigs).ctors s c).ordinaryTeleAux f.val f.isLt.le){ls} := by
      simp [Ctx.map_instL, Ctx.map_append, Inductive.map]
      rfl
    rw [e]
    exact Ctor.forall_ordinarySubst (ctor := (I.map q.sigs).ctors s c)
      (motive := fun x x' T => ∃ (K : Nat) (P : Expr ζ 0 k → Expr ζ 0 k → Prop),
        TyB2 E K Θ T P ∧ P x x')
      f.isLt.le (fun p => by rw [← hget]; exact hpr p)
      (fun g => by
        have h := hpre (g.castLE f.isLt.le) g.isLt
        simp only [fieldTy, hget] at h
        exact h) v
  have hv := hV D Θ _ _ hs
  simp only [Expr.map, Expr.subst] at hv
  obtain ⟨-, hU, -⟩ := VOut2.sort_inv hE hΘ hv
  obtain ⟨P, h1, h2⟩ := hU.at_id hΘ
  have e1 : ∀ (ps : Fin ι.nparams → Expr ζ 0 k) (fs : Fin (ι.ctors s c).nfields → Expr ζ 0 k),
      Expr.subst (Fin.append ps fun g : Fin f.val => fs (g.castLE f.isLt.le))
        ((((I.ctors s c).ordinary f).type{ls}).map q.sigs) = fieldTy E η s c ls ps fs f := by
    intro ps fs
    simp only [fieldTy, hget]
    simp [Inductive.map, Ctor.map, Field.map, Expr.map_instL]
  rw [e1] at h1 h2
  have hlev : (E.get η).block.level = I.level := by rw [hget]; rfl
  have hOK := ((hI.ctors s c).ordinary f).levelOK
  have hne : I.level.eval (fun i => lev (ls i)) ≠ 0 := by
    intro h0
    apply hl
    apply Level.ext
    intro ν
    have hν : ν = fun _ => 0 := funext fun i => i.elim0
    subst hν
    simpa [lev, Level.eval_inst, Function.comp_def] using h0
  have hK : lev (((I.ctors s c).ordinary f).level{ls}) ≤ lev ((E.get η).block.level{ls}) := by
    rw [hlev]
    -- `LevelOK`: the block's level is `0` (excluded by `hne`) or bounds the field's level
    have hle : ((I.ctors s c).ordinary f).level.eval (fun i => lev (ls i)) ≤
        I.level.eval (fun i => lev (ls i)) := by
      rcases hOK with h0 | h
      · exact absurd (by rw [h0]; rfl) hne
      · exact h _
    simpa [lev, Level.eval_inst, Function.comp_def] using hle
  exact ⟨P, TyB2.cumul hK h1, TyB2.cumul hK h2⟩

section
variable {E : Env ζ}

/-- **The definitions and the field types of every prefix**, by strong induction on the length of
the prefix: its definitions are valid (`DefRelP2`, as in `defRelP2`, with `EnvWF.def_spec`), and
the field types of its blocks are related (`fieldTyRel_of_block` in the shorter prefix that types
each block, `EnvWF.block_spec`). -/
theorem prefixRules (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E) (N : Nat) :
    ∀ {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre : E₀.as ⟶ E.as), ζ₀.length ≤ N →
      DefRelP2 E pre ∧ FieldTyRelAt E pre := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ζ₀ E₀ pre hlenN
    refine ⟨fun {k} η ls n Δ hΔ => ?_, fun {ι} {η} {s} {ls} hsimple _ _ => ?_⟩
    · obtain ⟨ζ₂, E₂, pre₂, t, e, hlen, he, hget⟩ := EnvWF.def_spec (hE.comap pre) pre η
      obtain ⟨ih1, ih2⟩ := ih ζ₂.length (by omega) E₂ (pre₂ ≫ pre) le_rfl
      have h := fundB2 hE hN hR (pre₂ ≫ pre) ih1 ih2 (he.instLevel ls) Δ (fun v => v.elim0)
        (fun v => v.elim0) ⟨hΔ, fun v => v.elim0⟩
      rw [hget]
      simp only [closed_subst, Expr.map_instL] at h
      exact h
    · obtain ⟨ζ₂, E₂, pre₂, I, hlen, hI, hget⟩ := EnvWF.block_spec (hE.comap pre) pre η
      obtain ⟨ih1, ih2⟩ := ih ζ₂.length (by omega) E₂ (pre₂ ≫ pre) le_rfl
      refine fieldTyRel_of_block hE hN hR (pre₂ ≫ pre) ih1 ih2 hI hget fun h0 => ?_
      apply hsimple
      left
      have h1 : (E.get (η.map pre.sigs)).block = (E₀.get η).block.map pre.sigs := by
        rw [Env.get_map, Entry.block_map]
      rw [hget] at h1
      have h2 := congrArg Inductive.level h1
      have h3 : (E₀.get η).block.level = I.level := h2.symm
      rw [h3]
      exact h0

/-- **The open steps of the fundamental lemma reduce to those of the recursor rule**: the field
types of every block of every prefix are related (`prefixRules`), so `IndRulesValid` follows
from `IndRecrValid`. -/
theorem indRulesValid_of_recr (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E) :
    IndRulesValid E where
  toIndRecrValid := hR
  fieldTyRel p _ := (prefixRules hE hN hR _ _ p le_rfl).2

end

end NaturalModel.Norm
