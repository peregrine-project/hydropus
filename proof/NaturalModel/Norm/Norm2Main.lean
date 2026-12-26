import NaturalModel.Norm.Norm2Recr
import NaturalModel.Norm.Norm2Fund
import NaturalModel.Norm.Norm3IndDFRec
import NaturalModel.Norm.Norm2Witness
import NaturalModel.Norm.Norm1BinSpine
import NaturalModel.CanNatIT

/-!
# Normalization for NF-A from named open steps

`NormNFASteps E` collects the open steps of normalization over `E`, all properties of the
binary relation `TyB2` (`Norm2BinTy.lean`):

* the two fields of `IndRecrValid E` (`Norm2BinFund.lean`): the rules `recrDF` (recursors with a motive not into `Prop`, of blocks
  of level other than `0`, at sorts other than structures with a recursive field or with indices;
  `recrDFProp`: of propositions, other than structures without fields) of Metalean's `Defeq`
  preserve validity. With them the fundamental lemma holds (`fundId2`, `Norm2Fund.lean`, through
  `indRulesValid_of_recr`, `Norm3IndDFRec.lean`, which proves the relation of the field types of
  every block from the fundamental lemma in the shorter prefix that types it: the
  core rules, `ctorDF`, ι, `etaStruct`, the recursors into `Prop`, the recursors of sorts
  without constructors (`recr_empty_valid`) and of sorts whose constructors have no fields
  (`recr_nullary_valid`, `Norm2Nullary.lean`), and the other inductive types are proved). The
  recursor case is reduced to the ι-reducts in `Norm2Recr.lean` (`recr_rel`).
* `reify`: an element related to itself has a normal form. `Norm1BinFund.lean` and its
  imports prove the corresponding property of the unary relation (`Ty.reflect_reify`), whose neutral case stores normal forms
  (`NeK`); `TyB2`'s neutral case compares spines only, so this step needs the neutral case to
  carry normal forms of the spines' arguments.
* `uniq`: normal forms related at a reducible type are equal. Over core environments the
  corresponding property is proved along renamings for `≡` (`Nf.uniqRen`); over NF-A it needs the new cases of `Nf`
  (constructors, inductive types, neutrals at inductive types) and of `Ne` (recursors,
  projections, large eliminations on markers).

`normResult_of_nfaSteps`: normalization over `E` follows (existence from the fundamental lemma and
`reify`, uniqueness from the fundamental lemma and `uniq`); `normNFA_etaCover_of_steps`:
normalization over every NF-A environment whose propositional subsingleton blocks with a constructor
are structures (`EtaCover`) follows from the steps over these environments. `TyB2` is built on
`WHRedX` (structure η at the major of a recursor); over environments with a non-structure
propositional subsingleton with a constructor, a large elimination on a variable is stuck while
proof irrelevance equates it with an ι-reduct (see `EtaCover`). Every NF-A environment is
`EtaCover` (`NFAEnv.etaCover`, `Norm2MutualProp.lean`).

Witnesses: `normNFASteps_core`: the steps hold over every well-formed core environment (the
inductive fields are vacuous there; `reify` and `uniq` follow from
`normCoreStatement`); `indDF_nat`: over the environment of `Nat`, the hypotheses of
`indDF_simple_valid` hold at `Nat`, and so does its conclusion; `indDF_listNat`: the same for
`indDF_param_valid` at `List Nat` over `[Nat, List]` (an `EtaFree` NF-A environment:
`nfAEnv_natList`, `etaFree_natListEnv`); `indDF_prodNat`, `indDF_optNat`: the
hypotheses of the rule `indDF` outside these two cases hold at `Prod Nat Nat` over
`[Nat, List, Prod]` (a structure) and at `OptNat` over `[Nat, OptNat]` (a field of inductive
type), and so does its conclusion; `fieldTyRel_optNat`: the relation of the field types of
`OptNat` (`FieldTyRel`);
`ctorDF_nat`: the same for the hypotheses of
`ctorDF_valid` at `0`;
`normNFASteps_nat_instances`: the hypotheses and conclusions of `reify` and `uniq` at `0 : Nat`;
`normNFASteps_unit_instances` (`Norm2Refute.lean`): the same at
`Unit.rec (fun _ => Type) Prop x` over `[Unit]`, an `EtaCover` environment with a structure.
`normCoreStatement` has a direct proof (`Norm1BinUniq.lean`).
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory

variable {ζ : Sigs}

/-- **The open steps of normalization over `E`**, as properties of the binary relation `TyB2`. -/
structure NormNFASteps (E : Env ζ) : Prop extends IndRecrValid E where
  /-- Reification: an element related to itself at a reducible type has a normal form. -/
  reify : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) (T : Expr ζ 0 n)
    (P : Expr ζ 0 n → Expr ζ 0 n → Prop), E[Γ] ⊢ ok → TyB2 E K Γ T P → ∀ t, P t t →
      ∃ v, Nf E Γ v T ∧ E[Γ] ⊢ t ≡ v : T
  /-- Uniqueness: normal forms related at a reducible type are equal. -/
  uniq : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) (T : Expr ζ 0 n)
    (P : Expr ζ 0 n → Expr ζ 0 n → Prop) (v w : Expr ζ 0 n), E[Γ] ⊢ ok → TyB2 E K Γ T P →
      Nf E Γ v T → Nf E Γ w T → P v w → v = w

/-- The fundamental lemma at the identity substitution, from the inductive rules. -/
theorem fund_of_rules {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRulesValid E)
    {n : Nat} (Γ : Ctx ζ 0 0 n) (t t' T : Expr ζ 0 n) (hΓ : E[Γ] ⊢ ok)
    (d : E[Γ] ⊢ t ≡ t' : T) :
    ∃ (K : Nat) (P : Expr ζ 0 n → Expr ζ 0 n → Prop), TyB2 E K Γ T P ∧ P t t' :=
  let ⟨K, P, h1, _, h3⟩ := fundId2 hE hN hR hΓ d
  ⟨K, P, h1, h3⟩

/-- Normalization over `E` from the open steps. -/
theorem normResult_of_nfaSteps {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ)
    (h : NormNFASteps E) : NormResult E where
  exists_nf Γ A t hΓ ht :=
    let ⟨K, P, hT, hP⟩ := fund_of_rules hE hN (indRulesValid_of_recr hE hN h.toIndRecrValid) Γ t t A hΓ ht
    h.reify Γ K A P hΓ hT t hP
  unique Γ A v w hΓ hv hw d :=
    let ⟨K, P, hT, hP⟩ := fund_of_rules hE hN (indRulesValid_of_recr hE hN h.toIndRecrValid) Γ v w A hΓ d
    h.uniq Γ K A P v w hΓ hT hv hw hP

/-! ## Environments whose propositional subsingletons are structures

Metalean's weak-head reduction has no structure η: over a structure, or an inhabited subsingleton
proposition, a recursor on a variable major is stuck for that reduction while `≡` (by
`etaStruct` or proof irrelevance, then ι) equates it with an ι-reduct (`Norm2Refute.lean`:
`recU_defeq`, `not_neCompatW_recU`). `TyB2` is built on `WHRedX`, which η-expands the
neutral major of a recursor of a structure (`IsStructure`, at every level: `Unit`, `Prod`, and
the propositions `True` and `And`), so the instance over `[Unit]` holds (`fund_recU`).

What remains of the restriction is `EtaCover`: every subsingleton block with a constructor that can
be a proposition is a structure. Metalean's `Subsingleton` admits at most one sort (Lean's kernel
eliminates a mutual block of propositions only into `Prop`); a propositional subsingleton with a
constructor that is not a structure has a recursive field (`Acc`) or indices (`Eq`),
and the propositions of NF-A have neither, so every NF-A environment is
`EtaCover` (`NFAEnv.etaCover`). Subsingletons in `Type` that are not structures (indexed families
with one constructor) are not restricted: no proof irrelevance applies to their elements. For the
propositional ones, `x ≡ c` by proof irrelevance, and a large elimination on `x` reduces by no rule
of `WHRedX`; a K-like rule (major replaced by the constructor when it has no fields) would change
both the reduction and the statement. `EtaFree` (no structure, no subsingleton with a constructor),
the stronger restriction, implies `EtaCover` (`EtaFree.etaCover`), and `[Unit]` is `EtaCover` but not
`EtaFree` (`etaCover_unitEnv`, `not_etaFree_unitEnv`). -/

/-- No block of `E` has a structure constructor or is a subsingleton with a constructor. -/
def EtaFree (E : Env ζ) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    ¬ (E.get η).block.IsStructure s c ∧ ¬ (E.get η).block.Subsingleton

/-- Every subsingleton block of `E` with a constructor that is a proposition at some
instantiation of its universe parameters is a structure (its recursors on neutral majors reduce
by `WHRedX.eta`). -/
def EtaCover (E : Env ζ) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    (E.get η).block.Subsingleton →
      (∃ ls : Fin ι.nlevels → Level 0, ((E.get η).block.level{ls}).eval ![] = 0) →
      (E.get η).block.IsStructure s c

theorem EtaFree.etaCover {E : Env ζ} (h : EtaFree E) : EtaCover E :=
  fun η s c hs _ => ((h η s c).2 hs).elim

theorem CoreSigs.etaFree {E : Env ζ} (hC : CoreSigs ζ) : EtaFree E :=
  fun η => (hC.not_ind η).elim

theorem CoreSigs.etaCover {E : Env ζ} (hC : CoreSigs ζ) : EtaCover E :=
  EtaFree.etaCover (CoreSigs.etaFree (E := E) hC)

/-- **Normalization over the NF-A environments whose propositional subsingletons are structures,
from the open steps.** -/
theorem normNFA_etaCover_of_steps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EtaCover E → EnvWF E → NormNFASteps E)
    {ζ : Sigs} (E : Env ζ) (hN : NFAEnv E) (hF : EtaCover E) (hE : EnvWF E) : NormResult E :=
  normResult_of_nfaSteps hE hN.sigs (h E hN hF hE)

/-- `NormCoreStatement` from the open steps (core environments are `EtaCover`); `Norm1` proves it
directly (`normCoreStatement`). -/
theorem normCore_of_nfaSteps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EtaCover E → EnvWF E → NormNFASteps E) :
    NormCoreStatement :=
  fun E hC hE => normNFA_etaCover_of_steps h E hC.toNFA hC.sigs.etaCover hE

/-! ## Beyond NF-A: `TBlock`s -/

open NaturalModel.Can in
/-- NF-A with `TBlock`s (recursive fields of arity `0`, a level never `0`, any
ordinary fields: also fields of block types with parameters, such as `Array`'s `List α`):
every inductive entry other than `Eq` is a block of NF-A's kinds or a `TBlock`. No quotients,
no axioms. -/
inductive NFAPEnv : {ζ : Sigs} → Env ζ → Prop
  | nil : NFAPEnv .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} :
      NFAPEnv E → NFAPEnv (E.snoc (.def t e))
  | opaque {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t : Expr ζ ℓ 0} :
      NFAPEnv E → NFAPEnv (E.snoc (.opaque t))
  | block {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hI : EnumBlock I ∨ FBlock I ∨ GBlock I ∨ PBlockW I ∨ IBlock I ∨
        TBlock I) :
      NFAPEnv E → NFAPEnv (E.snoc (.inductive I))

theorem NFAEnv.toNFAP {E : Env ζ} (h : NFAEnv E) : NFAPEnv E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | «opaque» _ ih => exact .opaque ih
  | enum hne hEn _ ih => exact .block hne (.inl hEn) ih
  | fblock hne hF _ _ ih => exact .block hne (.inr (.inl hF)) ih
  | gblock hne hG _ _ ih => exact .block hne (.inr (.inr (.inl hG))) ih
  | pblock hne hP _ ih => exact .block hne (.inr (.inr (.inr (.inl hP)))) ih
  | iblock hne hI _ _ _ ih => exact .block hne (.inr (.inr (.inr (.inr (.inl hI))))) ih

theorem NFAPEnv.sigs {E : Env ζ} (h : NFAPEnv E) : NFASigs ζ := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | «opaque» _ ih => exact .opaque ih
  | block _ hI _ ih =>
    refine .ind ih fun s c f => ?_
    rcases hI with h | h | h | h | h | h
    · exact (Fin.cast (h.noRec s c) f).elim0
    · exact h.arity0 s c f
    · exact h.arity0 s c f
    · exact (Fin.cast (h.noRec s c) f).elim0
    · exact h.arity0 s c f
    · exact h.arity0 s c f

/-- **NormNFAPStatement**: normalization for NF-A with `TBlock`s. -/
def NormNFAPStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ), NFAPEnv E → EnvWF E → NormResult E

theorem normNFA_of_normNFAP (h : NormNFAPStatement) : NormNFAStatement :=
  fun E hN hE => h E hN.toNFAP hE

/-- **Normalization over the `NFAPEnv` environments whose propositional subsingletons are
structures, from the open steps** (the same structure as for NF-A; `TSmall`, a
smallness condition of the set model, is not used by the logical relation). -/
theorem normNFAP_etaCover_of_steps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAPEnv E → EtaCover E → EnvWF E → NormNFASteps E)
    {ζ : Sigs} (E : Env ζ) (hN : NFAPEnv E) (hF : EtaCover E) (hE : EnvWF E) : NormResult E :=
  normResult_of_nfaSteps hE hN.sigs (h E hN hF hE)

/-! ## Witness: core environments -/

/-- Over core signatures the inductive rules are vacuous. -/
theorem indRulesValid_core {E : Env ζ} (hC : CoreSigs ζ) : IndRulesValid E where
  fieldTyRel := by intro _ _ p _ _ η; exact (hC.not_ind (η.map p.sigs)).elim
  recrDF := by intro _ _ p _ _ _ _ η; exact (hC.not_ind (η.map p.sigs)).elim
  recrDFProp := by intro _ _ p _ _ _ _ η; exact (hC.not_ind (η.map p.sigs)).elim

/-- **The open steps hold over every well-formed core environment.** -/
theorem normNFASteps_core {E : Env ζ} (hC : CoreEnv E) (hE : EnvWF E) : NormNFASteps E where
  toIndRecrValid := (indRulesValid_core hC.sigs).toIndRecrValid
  reify Γ _ T _ hΓ hT t ht :=
    (normCoreStatement E hC hE).exists_nf Γ T t hΓ
      (TyB2U.typed (by rw [TyB2_eq] at hT; exact hT) ht).left
  uniq Γ _ T _ v w hΓ hT hv hw hP :=
    (normCoreStatement E hC hE).unique Γ T v w hΓ hv hw
      (TyB2U.typed (by rw [TyB2_eq] at hT; exact hT) hP)

/-- **`uniq` is the uniqueness of normal forms up to `≡`**: it follows from
`NormCoreUnique E`, which mentions no logical relation, since related elements are convertible
(`TyB2U.typed`); over core environments that is `Nf.uniqB` (`normNFASteps_core`). -/
theorem uniq_of_unique {E : Env ζ} (h : NormCoreUnique E) {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat)
    (T : Expr ζ 0 n) (P : Expr ζ 0 n → Expr ζ 0 n → Prop) (v w : Expr ζ 0 n) (hΓ : E[Γ] ⊢ ok)
    (hT : TyB2 E K Γ T P) (hv : Nf E Γ v T) (hw : Nf E Γ w T) (hP : P v w) : v = w :=
  h.unique Γ T v w hΓ hv hw (TyB2U.typed (by rw [TyB2_eq] at hT; exact hT) hP)

/-! ## Witness: `Nat` -/

section Witness
open CaseTrees.Indexed.NatBlock

/-- The environment of `Nat` has no definitions. -/
theorem defRelP2_natEnv : DefRelP2 natEnv (𝟙 natEnv.as) := by
  intro k η
  cases η with
  | there η => cases η

theorem natEnv_block : (natEnv.get (Head.here : Head (Sigs.nil.snoc (.inductive natSig))
    (.inductive natSig))).block = natBlock := by
  show ((Entry.inductive _).map _).block = _
  rw [Entry.block_map]
  simp only [Entry.block, Inductive.map]
  unfold natBlock
  congr 1
  funext s c
  match c with
  | ⟨0, _⟩ =>
    simp only [Ctor.map]
    congr 1 <;> funext i <;> exact i.elim0
  | ⟨1, _⟩ =>
    simp only [Ctor.map, RecField.map]
    congr 1 <;> funext i <;> first | exact i.elim0 | (congr 1; funext j; exact j.elim0)

variable {E : Env ζ} {ηN : Head ζ (.inductive natSig)}

/-- The levels of `Nat` (none). -/
abbrev ls0 : Fin 0 → Level 0 := Fin.elim0

theorem natT_subst {n m : Nat} (σ : Subst ζ 0 n m) :
    (natT ηN : Expr ζ 0 n).subst σ = natT ηN := by
  unfold natT
  simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem zeroT_subst {n m : Nat} (σ : Subst ζ 0 n m) :
    (zeroT ηN : Expr ζ 0 n).subst σ = zeroT ηN := by
  unfold zeroT
  simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem natBlock_level (hb : (E.get ηN).block = natBlock) :
    (E.get ηN).block.level{ls0} = Level.succ Level.zero := by
  rw [hb]
  rfl

/-- **The conclusion of `indDF_simple_valid` at `Nat`**: `Nat` is valid at its sort. -/
theorem validP_natT (hb : (E.get ηN).block = natBlock) :
    ValidP E (𝟙 E.as) (.nil : Ctx ζ 0 0 0) (natT ηN) (natT ηN)
      (.sort (E.get ηN).block.level{ls0}) := by
  intro m Δ σ σ' hs
  have hid : (𝟙 E.as : E.as ⟶ E.as).sigs = 𝟙 ζ := rfl
  simp only [hid, expr_map_refl, natT_subst, Expr.subst]
  rw [natBlock_level hb]
  have hU : UnivB2 E (.succ .zero) Δ (natT ηN) (natT ηN) := by
    intro k Θ ρ _
    rw [show Norm.ren ρ (natT ηN : Expr ζ 0 m) = natT ηN from natT_subst _]
    exact ⟨_, tyB2_nat hb Θ _, tyB2_nat hb Θ _⟩
  have hK : lev (Level.succ Level.zero : Level 0) < lev (Level.succ Level.zero) + 1 :=
    Nat.lt_succ_self _
  exact ⟨_, _, tyB2_sort _ hK, tyB2_sort _ hK, natT_typed hb, hU,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h)
      (fun h => by cases h)⟩

/-- **`indDF_simple_valid` at `Nat`** (a block without ordinary fields): its hypotheses hold
(no definitions; the derivation of `Nat : Type`; no parameters and no indices), and so does its
conclusion. -/
theorem indDF_nat :
    DefRelP2 natEnv (𝟙 natEnv.as) ∧
      natEnv[(.nil : Ctx _ 0 0 0)] ⊢ natT Head.here ≡ natT Head.here :
        .sort (natEnv.get Head.here).block.level{ls0} ∧
      ValidP natEnv (𝟙 natEnv.as) (.nil : Ctx _ 0 0 0) (natT Head.here) (natT Head.here)
        (.sort (natEnv.get Head.here).block.level{ls0}) :=
  ⟨defRelP2_natEnv, by rw [natBlock_level natEnv_block]; exact natT_typed natEnv_block,
    validP_natT natEnv_block⟩

/-- **The conclusion of the step `ctorDF` at `0`**: `0` is valid at `Nat`. -/
theorem validP_zeroT (hb : (E.get ηN).block = natBlock) :
    ValidP E (𝟙 E.as) (.nil : Ctx ζ 0 0 0) (zeroT ηN) (zeroT ηN) (natT ηN) := by
  intro m Δ σ σ' hs
  have hid : (𝟙 E.as : E.as ⟶ E.as).sigs = 𝟙 ζ := rfl
  simp only [hid, expr_map_refl, natT_subst, zeroT_subst]
  exact ⟨0, _, tyB2_nat hb Δ 0, tyB2_nat hb Δ 0, natRel_zero hb Δ⟩

/-- **The step `ctorDF` at `0`**: the derivation of `0 : Nat` and the validity of `Nat` (its
other hypotheses are over the empty fields of `0`), and its conclusion. -/
theorem ctorDF_nat :
    natEnv[(.nil : Ctx _ 0 0 0)] ⊢ zeroT Head.here ≡ zeroT Head.here : natT Head.here ∧
      ValidP natEnv (𝟙 natEnv.as) (.nil : Ctx _ 0 0 0) (natT Head.here) (natT Head.here)
        (.sort (natEnv.get Head.here).block.level{ls0}) ∧
      ValidP natEnv (𝟙 natEnv.as) (.nil : Ctx _ 0 0 0) (zeroT Head.here) (zeroT Head.here)
        (natT Head.here) :=
  ⟨zeroT_typed natEnv_block, validP_natT natEnv_block, validP_zeroT natEnv_block⟩

/-- Over an environment whose head `ηN` is the `Nat` block, at the numeral `0` in the empty
context: the hypotheses of `reify` and `uniq` hold, and so do their conclusions. -/
theorem normNFASteps_nat_instances (hb : (E.get ηN).block = natBlock) :
    let Γ : Ctx ζ 0 0 0 := .nil
    -- `reify`: hypotheses and conclusion
    (TyB2 E 0 Γ (natT ηN) (NatRel E ηN Γ) ∧ NatRel E ηN Γ (zeroT ηN) (zeroT ηN) ∧
      ∃ v, Nf E Γ v (natT ηN) ∧ E[Γ] ⊢ zeroT ηN ≡ v : natT ηN) ∧
    -- `uniq`: hypotheses and conclusion
    (Nf E Γ (zeroT ηN) (natT ηN) ∧ NatRel E ηN Γ (zeroT ηN) (zeroT ηN) ∧
      zeroT ηN = (zeroT ηN : Expr ζ 0 0)) :=
  ⟨⟨tyB2_nat hb _ 0, natRel_zero hb _, _, nf_zero hb _, zeroT_typed hb⟩,
    ⟨nf_zero hb _, natRel_zero hb _, rfl⟩⟩

/-- **The environment of `Nat` is `EtaFree`** (two constructors: neither a structure nor a
subsingleton). -/
theorem etaFree_natEnv : EtaFree natEnv := by
  intro ι η s c
  cases η with
  | here =>
    match s with
    | ⟨0, h0⟩ =>
      have hne : (⟨0, (by decide : 0 < 2)⟩ : Fin (natSig.nctors ⟨0, h0⟩)) ≠
          ⟨1, (by decide : 1 < 2)⟩ := by simp
      exact ⟨fun h => hne ((h.ctor_unique _).trans (h.ctor_unique _).symm),
        fun h => hne (h.unique _ _ _)⟩
  | there η => cases η

/-! ## Witness: `List Nat` (a block with an ordinary field) -/

open CaseTrees.Rec NaturalModel.Can

/-- `[Nat, List]`. -/
abbrev natListEnv := (Env.nil.snoc (.inductive natBlock)).snoc (.inductive listBlock)

theorem nfAEnv_natList : NFAEnv natListEnv :=
  .gblock listSig_ne_eq' listBlock_gblock (listBlock_sideOKI _) nfAEnv_nat

theorem natBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) : (natBlock : Inductive ζ₁ natSig).map pre = natBlock := by
  simp only [Inductive.map]
  unfold natBlock
  congr 1
  funext s c
  match c with
  | ⟨0, _⟩ =>
    simp only [Ctor.map]
    congr 1 <;> funext i <;> exact i.elim0
  | ⟨1, _⟩ =>
    simp only [Ctor.map, RecField.map]
    congr 1 <;> funext i <;> first | exact i.elim0 | (congr 1; funext j; exact j.elim0)

theorem natList_nat : (natListEnv.get (.there .here : Head _ (.inductive natSig))).block =
    natBlock := by
  show ((natEnv.get .here).map _).block = _
  rw [Entry.block_map, natEnv_block, natBlock_map]

theorem natList_list : (natListEnv.get (.here : Head _ (.inductive listSig))).block =
    listBlock := by
  show ((Entry.inductive _).map _).block = _
  rw [Entry.block_map]
  simp only [Entry.block, Inductive.map]
  unfold listBlock
  congr 1
  funext s c
  match c with
  | ⟨0, _⟩ =>
    simp only [Ctor.map]
    congr 1 <;> funext i <;> exact i.elim0
  | ⟨1, _⟩ =>
    simp only [Ctor.map, RecField.map, Field.map]
    congr 1 <;> funext i <;> first | exact i.elim0 | (congr 1; funext j; exact j.elim0)

/-- **`[Nat, List]` is `EtaFree`** (both blocks have two constructors). -/
theorem etaFree_natListEnv : EtaFree natListEnv := by
  intro ι η s c
  cases η with
  | here =>
    rw [natList_list]
    match s with
    | ⟨0, h0⟩ =>
      have hne : (⟨0, (by decide : 0 < 2)⟩ : Fin (listSig.nctors ⟨0, h0⟩)) ≠
          ⟨1, (by decide : 1 < 2)⟩ := by simp
      exact ⟨fun h => hne ((h.ctor_unique _).trans (h.ctor_unique _).symm),
        fun h => hne (h.unique _ _ _)⟩
  | there η =>
    cases η with
    | here =>
      rw [natList_nat]
      match s with
      | ⟨0, h0⟩ =>
        have hne : (⟨0, (by decide : 0 < 2)⟩ : Fin (natSig.nctors ⟨0, h0⟩)) ≠
            ⟨1, (by decide : 1 < 2)⟩ := by simp
        exact ⟨fun h => hne ((h.ctor_unique _).trans (h.ctor_unique _).symm),
          fun h => hne (h.unique _ _ _)⟩
    | there η => cases η

/-- `[Nat, List]` has no definitions. -/
theorem defRelP2_natListEnv : DefRelP2 natListEnv (𝟙 natListEnv.as) := by
  intro k η
  cases η with
  | there η => cases η with
    | there η => cases η

variable {ηL : Head ζ (.inductive listSig)}

theorem listNatT_subst {n m : Nat} (σ : Subst ζ 0 n m) :
    (listT ηL (natT ηN) : Expr ζ 0 n).subst σ = listT ηL (natT ηN) := by
  unfold listT
  simp only [Expr.subst]
  congr 1 <;> funext i <;> first | exact i.elim0 | (match i with | ⟨0, _⟩ => exact natT_subst σ)

theorem listBlock_level (hb : (E.get ηL).block = listBlock) :
    (E.get ηL).block.level{ls0} = Level.succ Level.zero := by
  rw [hb]
  rfl

/-- **`List Nat` is valid at its sort.** -/
theorem validP_listNatT (hbN : (E.get ηN).block = natBlock) (hb : (E.get ηL).block = listBlock) :
    ValidP E (𝟙 E.as) (.nil : Ctx ζ 0 0 0) (listT ηL (natT ηN)) (listT ηL (natT ηN))
      (.sort (E.get ηL).block.level{ls0}) := by
  intro m Δ σ σ' hs
  have hid : (𝟙 E.as : E.as ⟶ E.as).sigs = 𝟙 ζ := rfl
  simp only [hid, expr_map_refl, listNatT_subst, Expr.subst]
  rw [listBlock_level hb]
  have hU : UnivB2 E (.succ .zero) Δ (listT ηL (natT ηN)) (listT ηL (natT ηN)) := by
    intro k Θ ρ _
    rw [show Norm.ren ρ (listT ηL (natT ηN) : Expr ζ 0 m) = listT ηL (natT ηN) from
      listNatT_subst _]
    exact ⟨_, tyB2_listNat hbN hb Θ _, tyB2_listNat hbN hb Θ _⟩
  have hK : lev (Level.succ Level.zero : Level 0) < lev (Level.succ Level.zero) + 1 :=
    Nat.lt_succ_self _
  exact ⟨_, _, tyB2_sort _ hK, tyB2_sort _ hK, listT_typed hb (natT_typed hbN), hU,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h)
      (fun h => by cases h)⟩

/-- The head of `List` in `[Nat, List]`. -/
abbrev ηLL : Head ((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive listSig))
  (.inductive listSig) := .here
/-- The head of `Nat` in `[Nat, List]`. -/
abbrev ηNL : Head ((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive listSig))
  (.inductive natSig) := .there .here

/-- **`indDF_param_valid` at `List Nat`** (the field `head` is the parameter): over `[Nat, List]`
the hypotheses of `indDF` other than `¬ ParamFields` hold (no definitions; `List` has level `1`
and the ordinary field `head`; the derivation of `List Nat : Type`; the parameter `Nat` is valid
at `Type`; no indices), and so does the conclusion. -/
theorem indDF_listNat :
    DefRelP2 natListEnv (𝟙 natListEnv.as) ∧
      ¬ ((natListEnv.get ηLL).block.level{ls0} = .zero ∨
        ∀ s c, (listSig.ctors s c).nfields = 0) ∧
      natListEnv[(.nil : Ctx _ 0 0 0)] ⊢ listT ηLL (natT ηNL) ≡ listT ηLL (natT ηNL) :
        .sort (natListEnv.get ηLL).block.level{ls0} ∧
      (∀ q, ValidP natListEnv (𝟙 natListEnv.as) (.nil : Ctx _ 0 0 0) (![natT ηNL] q)
        (![natT ηNL] q) ((natListEnv.get ηLL).block.paramType ls0 ![natT ηNL] q)) ∧
      ValidP natListEnv (𝟙 natListEnv.as) (.nil : Ctx _ 0 0 0) (listT ηLL (natT ηNL))
        (listT ηLL (natT ηNL)) (.sort (natListEnv.get ηLL).block.level{ls0}) := by
  refine ⟨defRelP2_natListEnv, fun h => h.elim (fun h0 => ?_) (fun hf => ?_), ?_, fun q => ?_,
    validP_listNatT natList_nat natList_list⟩
  · rw [listBlock_level natList_list] at h0
    exact Level.succ_ne_zero _ h0
  · exact absurd (hf 0 1) (by decide)
  · rw [listBlock_level natList_list]
    exact listT_typed natList_list (natT_typed natList_nat)
  · obtain rfl : q = 0 := Subsingleton.elim _ _
    have e : (natListEnv.get ηLL).block.paramType ls0 (![natT ηNL] : Fin 1 → Expr _ 0 0) 0 =
        (.sort (natListEnv.get ηNL).block.level{ls0} : Expr _ 0 0) := by
      rw [natList_list, natBlock_level natList_nat]; rfl
    rw [e]
    intro m Δ σ σ' hs
    exact validP_natT natList_nat Δ σ σ' hs

/-! ## Witness: `Prod Nat Nat` (a structure, the remaining case of `indDF`) -/

open NaturalModel.Asm in
theorem natListProd_prod : (natListProdEnv.get (.here : Head _ (.inductive prodSig))).block =
    prodBlock := by
  show ((Entry.inductive _).map _).block = _
  rw [Entry.block_map]
  simp only [Entry.block, Inductive.map]
  unfold prodBlock
  congr 1
  funext s c
  simp only [Ctor.map, prodPairCtor]
  congr 1
  · funext f
    match f with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · funext f; exact f.elim0
  · funext i; exact i.elim0

theorem natListProd_nat : (natListProdEnv.get
    (.there (.there .here) : Head _ (.inductive natSig))).block = natBlock := by
  show ((natListEnv.get (.there .here)).map _).block = _
  rw [Entry.block_map, natList_nat, natBlock_map]

section ProdW
open NaturalModel.Asm

variable {ηP : Head ζ (.inductive prodSig)}

/-- `Prod Nat Nat`. -/
def prodNatT (ηP : Head ζ (.inductive prodSig)) (ηN : Head ζ (.inductive natSig)) {n : Nat} :
    Expr ζ 0 n :=
  .ind ηP 0 ls0 ![natT ηN, natT ηN] Fin.elim0

theorem prodNatT_subst {n m : Nat} (σ : Subst ζ 0 n m) :
    (prodNatT ηP ηN : Expr ζ 0 n).subst σ = prodNatT ηP ηN := by
  unfold prodNatT
  simp only [Expr.subst]
  congr 1 <;> funext i <;> first | exact i.elim0 |
    (match i with | ⟨0, _⟩ => exact natT_subst σ | ⟨1, _⟩ => exact natT_subst σ)

theorem prod_fieldTy (hb : (E.get ηP).block = prodBlock) {m : Nat} (ps : Fin 2 → Expr ζ 0 m)
    (fds : Fin 2 → Expr ζ 0 m) (f : Fin 2) : fieldTy E ηP 0 0 ls0 ps fds f = ps f := by
  match f with
  | ⟨0, _⟩ => exact fieldTy_param (q := 0) (by rw [hb]; rfl)
  | ⟨1, _⟩ => exact fieldTy_param (q := 1) (by rw [hb]; rfl)

theorem prod_structure (hb : (E.get ηP).block = prodBlock) :
    (E.get ηP).block.IsStructure 0 0 := by
  rw [hb]; exact prodBlock_isStructure

theorem prodNatT_typed (hbN : (E.get ηN).block = CaseTrees.Indexed.NatBlock.natBlock) (hb : (E.get ηP).block = prodBlock)
    {n : Nat} {Γ : Ctx ζ 0 0 n} : E[Γ] ⊢ prodNatT ηP ηN : .sort (E.get ηP).block.level{ls0} := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηP) (s := 0) (ls := ls0)
    (ps₁ := ![natT ηN, natT ηN]) (ps₂ := ![natT ηN, natT ηN]) (is₁ := Fin.elim0)
    (is₂ := Fin.elim0) (fun q => by
      rw [hb]
      match q with
      | ⟨0, _⟩ => exact natT_typed hbN
      | ⟨1, _⟩ => exact natT_typed hbN) (fun i => i.elim0)
  exact h

/-- **`Prod Nat Nat` is reducible** (the structure case, with the relation of `Nat` at both
fields). -/
theorem tyB2_prodNat (hbN : (E.get ηN).block = CaseTrees.Indexed.NatBlock.natBlock) (hb : (E.get ηP).block = prodBlock)
    {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) :
    TyB2 E K Γ (prodNatT ηP ηN) fun t t' => E[Γ] ⊢ t ≡ t' : prodNatT ηP ηN ∧
      StructEl E ηP (prod_structure hb) ls0 ![natT ηN, natT ηN]
        (fun _ _ _ _ => NatRel E ηN Γ) t t' := by
  rw [TyB2_eq]
  refine .struct (prod_structure hb) (fun Θ _ _ _ _ _ => NatRel E ηN Θ) (fun q => ?_)
    (by rw [hb]; simp) (prodNatT_typed hbN hb) .refl (fun Θ ρ _ f fds _ => ?_)
    (fun _ _ _ _ _ _ _ => fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  · rw [hb]
    match q with
    | ⟨0, _⟩ => exact natT_typed hbN
    | ⟨1, _⟩ => exact natT_typed hbN
  · rw [prod_fieldTy hb]
    have e : Norm.ren ρ (![natT ηN, natT ηN] f) = natT ηN := by
      match f with
      | ⟨0, _⟩ => exact natT_subst _
      | ⟨1, _⟩ => exact natT_subst _
    rw [e]
    have := tyB2_nat (E := E) hbN Θ K
    rwa [TyB2_eq] at this

theorem prodBlock_level (hb : (E.get ηP).block = prodBlock) :
    (E.get ηP).block.level{ls0} = Level.succ Level.zero := by
  rw [hb]
  rfl

/-- **`Prod Nat Nat` is valid at its sort.** -/
theorem validP_prodNatT (hbN : (E.get ηN).block = CaseTrees.Indexed.NatBlock.natBlock) (hb : (E.get ηP).block = prodBlock) :
    ValidP E (𝟙 E.as) (.nil : Ctx ζ 0 0 0) (prodNatT ηP ηN) (prodNatT ηP ηN)
      (.sort (E.get ηP).block.level{ls0}) := by
  intro m Δ σ σ' hs
  have hid : (𝟙 E.as : E.as ⟶ E.as).sigs = 𝟙 ζ := rfl
  simp only [hid, expr_map_refl, prodNatT_subst, Expr.subst]
  have hT := prodNatT_typed (Γ := Δ) hbN hb
  rw [prodBlock_level hb] at hT ⊢
  have hU : UnivB2 E (.succ .zero) Δ (prodNatT ηP ηN) (prodNatT ηP ηN) := by
    intro k Θ ρ _
    rw [show Norm.ren ρ (prodNatT ηP ηN : Expr ζ 0 m) = prodNatT ηP ηN from prodNatT_subst _]
    exact ⟨_, tyB2_prodNat hbN hb Θ _, tyB2_prodNat hbN hb Θ _⟩
  have hK : lev (Level.succ Level.zero : Level 0) < lev (Level.succ Level.zero) + 1 :=
    Nat.lt_succ_self _
  exact ⟨_, _, tyB2_sort _ hK, tyB2_sort _ hK, hT, hU,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h)
      (fun h => by cases h)⟩

end ProdW

/-- `[Nat, List, Prod]` has no definitions. -/
theorem defRelP2_natListProdEnv : DefRelP2 natListProdEnv (𝟙 natListProdEnv.as) := by
  intro k η
  cases η with
  | there η => cases η with
    | there η => cases η with
      | there η => cases η

/-- The head of `Prod` in `[Nat, List, Prod]`. -/
abbrev ηPP : Head (((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive listSig)).snoc
  (.inductive NaturalModel.Asm.prodSig)) (.inductive NaturalModel.Asm.prodSig) := .here
/-- The head of `Nat` in `[Nat, List, Prod]`. -/
abbrev ηNP : Head (((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive listSig)).snoc
  (.inductive NaturalModel.Asm.prodSig)) (.inductive natSig) := .there (.there .here)

/-- **`indDF` at `Prod Nat Nat`**: over `[Nat, List, Prod]` (NF-A) the hypotheses of the open step
of `Norm2` hold (no definitions; `Prod` has level `1` and ordinary fields; it is a structure, so
its fields are not `ParamFields`; the derivation of `Prod Nat Nat : Type`; the parameters `Nat`
valid at `Type`; no indices), and so does its conclusion. `Prod` is a `ParamStruct`, a case of
`indDF_paramStruct_valid` (`Norm2IndStruct.lean`). -/
theorem indDF_prodNat :
    DefRelP2 natListProdEnv (𝟙 natListProdEnv.as) ∧
      ¬ ((natListProdEnv.get ηPP).block.level{ls0} = .zero ∨
        ∀ s c, (NaturalModel.Asm.prodSig.ctors s c).nfields = 0) ∧
      ¬ ParamFields (natListProdEnv.get ηPP).block ls0 ∧
      natListProdEnv[(.nil : Ctx _ 0 0 0)] ⊢ prodNatT ηPP ηNP ≡ prodNatT ηPP ηNP :
        .sort (natListProdEnv.get ηPP).block.level{ls0} ∧
      (∀ q, ValidP natListProdEnv (𝟙 natListProdEnv.as) (.nil : Ctx _ 0 0 0)
        (![natT ηNP, natT ηNP] q) (![natT ηNP, natT ηNP] q)
        ((natListProdEnv.get ηPP).block.paramType ls0 ![natT ηNP, natT ηNP] q)) ∧
      ValidP natListProdEnv (𝟙 natListProdEnv.as) (.nil : Ctx _ 0 0 0) (prodNatT ηPP ηNP)
        (prodNatT ηPP ηNP) (.sort (natListProdEnv.get ηPP).block.level{ls0}) := by
  refine ⟨defRelP2_natListProdEnv, fun h => h.elim (fun h0 => ?_) (fun hf => ?_),
    fun h => h.1 0 0 (prod_structure natListProd_prod),
    prodNatT_typed natListProd_nat natListProd_prod, fun q => ?_,
    validP_prodNatT natListProd_nat natListProd_prod⟩
  · rw [prodBlock_level natListProd_prod] at h0
    exact Level.succ_ne_zero _ h0
  · exact absurd (hf 0 0) (by decide)
  · have e : (natListProdEnv.get ηPP).block.paramType ls0
        (![natT ηNP, natT ηNP] : Fin 2 → Expr _ 0 0) q =
        (.sort (natListProdEnv.get ηNP).block.level{ls0} : Expr _ 0 0) := by
      rw [natListProd_prod, natBlock_level natListProd_nat]
      match q with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    rw [e]
    intro m Δ σ σ' hs
    have h := validP_natT natListProd_nat Δ σ σ' hs
    match q with
    | ⟨0, _⟩ => exact h
    | ⟨1, _⟩ => exact h

/-! ## Witness: `OptNat` (a field of inductive type) -/

/-- The signature of `OptNat`: `none` and `some` with one ordinary field. -/
abbrev optSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 1, nindices := fun _ => 0, nctors := fun _ => 2,
    ctors := fun _ c => if c.val = 0 then csig 0 0 else csig 1 0 }

/-- `inductive OptNat | none | some (n : Nat)`, over the signature of `Nat`. -/
@[reducible] def optBlock : Inductive (Sigs.nil.snoc (.inductive natSig)) optSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }
    | ⟨1, _⟩ => { ordinary := fun _ => ⟨natT .here, .succ .zero⟩, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }

/-- `[Nat, OptNat]`. -/
abbrev natOptEnv := (Env.nil.snoc (.inductive natBlock)).snoc (.inductive optBlock)

/-- The head of `OptNat` in `[Nat, OptNat]`. -/
abbrev ηOO : Head ((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive optSig))
  (.inductive optSig) := .here
/-- The head of `Nat` in `[Nat, OptNat]`. -/
abbrev ηNO : Head ((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive optSig))
  (.inductive natSig) := .there .here

theorem natOpt_nat : (natOptEnv.get ηNO).block = natBlock := by
  show ((natEnv.get .here).map _).block = _
  rw [Entry.block_map, natEnv_block, natBlock_map]

theorem natOpt_fieldTy {m : Nat} (ps : Fin 0 → Expr _ 0 m) (s : Fin 1) (h : 1 < 2)
    (fds : Fin (optSig.ctors s ⟨1, h⟩).nfields → Expr _ 0 m)
    (f : Fin (optSig.ctors s ⟨1, h⟩).nfields) :
    fieldTy natOptEnv ηOO s ⟨1, h⟩ Fin.elim0 ps fds f = natT ηNO := by
  have hft : (((natOptEnv.get ηOO).block.ctors s ⟨1, h⟩).ordinary f).type = natT ηNO := by
    show Expr.map _ (natT (Head.here : Head (Sigs.nil.snoc (.inductive natSig)) _)) = _
    simp only [natT, Expr.map]
    congr 1 <;> funext i <;> exact i.elim0
  simp only [fieldTy, hft]
  unfold natT
  simp [Expr.subst]
  refine ⟨?_, ?_⟩ <;> funext i <;> exact i.elim0

/-- `OptNat` as a type. -/
def optT {n : Nat} : Expr ((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive optSig)) 0 n :=
  .ind ηOO 0 ls0 Fin.elim0 Fin.elim0

theorem optT_subst {n m : Nat}
    (σ : Subst ((Sigs.nil.snoc (.inductive natSig)).snoc (.inductive optSig)) 0 n m) :
    (optT : Expr _ 0 n).subst σ = optT := by
  unfold optT
  simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem opt_not_structure (s : Fin 1) (c : Fin 2) :
    ¬ (natOptEnv.get ηOO).block.IsStructure s c := by
  intro h
  have := congrArg Fin.val ((h.ctor_unique 0).trans (h.ctor_unique 1).symm)
  simp at this

theorem optBlock_level : (natOptEnv.get ηOO).block.level{ls0} = Level.succ Level.zero := rfl

theorem optT_typed {n : Nat} {Γ : Ctx _ 0 0 n} :
    natOptEnv[Γ] ⊢ optT : .sort (natOptEnv.get ηOO).block.level{ls0} :=
  Defeq.indDF (E := natOptEnv) (Γ := Γ) (η := ηOO) (s := 0) (ls := ls0) (ps₁ := Fin.elim0)
    (ps₂ := Fin.elim0) (is₁ := Fin.elim0) (is₂ := Fin.elim0) (fun p => p.elim0) (fun i => i.elim0)

/-- **`OptNat` is reducible**, with the relation of `Nat` at the field of `some`. -/
theorem tyB2_optNat {n : Nat} (Γ : Ctx _ 0 0 n) (K : Nat) :
    TyB2 natOptEnv K Γ optT fun t t' => natOptEnv[Γ] ⊢ t ≡ t' : optT ∧
      IndEl natOptEnv Γ ηOO ls0 (fun _ _ _ _ => NatRel natOptEnv ηNO Γ) 0 t t' := by
  rw [TyB2_eq]
  refine .ind (ps := Fin.elim0) (is := Fin.elim0) (fun Θ _ _ _ _ _ => NatRel natOptEnv ηNO Θ)
    (fun s c => opt_not_structure s c) (by rw [optBlock_level]; exact Level.succ_ne_zero _)
    optT_typed (show natOptEnv ⊢ (optT : Expr _ 0 n) ⤳ₓ* .ind ηOO 0 ls0 Fin.elim0 Fin.elim0 from .refl)
    (fun Θ ρ _ s c f fds _ => ?_)
    (fun _ _ _ _ _ _ _ _ _ => fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  match c with
  | ⟨0, _⟩ => exact f.elim0
  | ⟨1, h⟩ =>
    rw [natOpt_fieldTy _ s h]
    have := tyB2_nat (E := natOptEnv) natOpt_nat Θ K
    rwa [TyB2_eq] at this

/-- **`OptNat` is valid at its sort.** -/
theorem validP_optT :
    ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx _ 0 0 0) optT optT
      (.sort (natOptEnv.get ηOO).block.level{ls0}) := by
  intro m Δ σ σ' hs
  have hid : (𝟙 natOptEnv.as : natOptEnv.as ⟶ natOptEnv.as).sigs = 𝟙 _ := rfl
  simp only [hid, expr_map_refl, optT_subst, Expr.subst]
  have hT := optT_typed (Γ := Δ)
  rw [optBlock_level] at hT ⊢
  have hU : UnivB2 natOptEnv (.succ .zero) Δ optT optT := by
    intro k Θ ρ _
    rw [show Norm.ren ρ (optT : Expr _ 0 m) = optT from optT_subst _]
    exact ⟨_, tyB2_optNat Θ _, tyB2_optNat Θ _⟩
  have hK : lev (Level.succ Level.zero : Level 0) < lev (Level.succ Level.zero) + 1 :=
    Nat.lt_succ_self _
  exact ⟨_, _, tyB2_sort _ hK, tyB2_sort _ hK, hT, hU,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h)
      (fun h => by cases h)⟩

/-- `[Nat, OptNat]` has no definitions. -/
theorem defRelP2_natOptEnv : DefRelP2 natOptEnv (𝟙 natOptEnv.as) := by
  intro k η
  cases η with
  | there η => cases η with
    | there η => cases η

/-- **The rule `indDF` at `OptNat`** (a field of inductive type, `Nat`; the case of
`indDF_fieldTyRel_valid_all`): over
`[Nat, OptNat]` its hypotheses hold (no definitions; level `1`; the ordinary field of `some`,
not a parameter; not a structure; the derivation of `OptNat : Type`; no parameters and no
indices), and so does its conclusion. -/
theorem indDF_optNat :
    DefRelP2 natOptEnv (𝟙 natOptEnv.as) ∧
      ¬ ((natOptEnv.get ηOO).block.level{ls0} = .zero ∨ ∀ s c, (optSig.ctors s c).nfields = 0) ∧
      ¬ ParamFields (natOptEnv.get ηOO).block ls0 ∧ ¬ ParamStruct (natOptEnv.get ηOO).block ls0 0 ∧
      natOptEnv[(.nil : Ctx _ 0 0 0)] ⊢ optT ≡ optT : .sort (natOptEnv.get ηOO).block.level{ls0} ∧
      ValidP natOptEnv (𝟙 natOptEnv.as) (.nil : Ctx _ 0 0 0) optT optT
        (.sort (natOptEnv.get ηOO).block.level{ls0}) := by
  refine ⟨defRelP2_natOptEnv, fun h => h.elim (fun h0 => ?_) (fun hf => ?_), fun h => ?_,
    fun h => ?_, optT_typed, validP_optT⟩
  · rw [optBlock_level] at h0
    exact Level.succ_ne_zero _ h0
  · exact absurd (hf 0 1) (by decide)
  · obtain ⟨q, _⟩ := h.2 0 1 ⟨0, by decide⟩
    exact q.elim0
  · obtain ⟨c, hc⟩ := h.1
    have h01 := (hc.ctor_unique 0).trans (hc.ctor_unique 1).symm
    exact absurd h01 (by decide)


/-- **The relation of the field types at `OptNat`** (the field `fieldTyRel` of `IndRulesValid`,
proved in general by `indRulesValid_of_recr`): over `[Nat, OptNat]` its hypotheses hold (no
definitions; level `1`; the ordinary field of `some` is not a parameter; not a structure), and so
does its conclusion: the field type of `some` is `Nat` on both sides, reducible with `NatRel`. -/
theorem fieldTyRel_optNat :
    DefRelP2 natOptEnv (𝟙 natOptEnv.as) ∧
      ¬ ((natOptEnv.get ηOO).block.level{ls0} = .zero ∨ ∀ s c, (optSig.ctors s c).nfields = 0) ∧
      ¬ ParamFields (natOptEnv.get ηOO).block ls0 ∧ ¬ ParamStruct (natOptEnv.get ηOO).block ls0 0 ∧
      FieldTyRel natOptEnv (ηOO.map (𝟙 natOptEnv.as : natOptEnv.as ⟶ natOptEnv.as).sigs) ls0 := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := indDF_optNat
  refine ⟨h1, h2, h3, h4, ?_⟩
  show FieldTyRel natOptEnv ηOO ls0
  intro k Θ qs qs' _ _ s c f fds fds' _
  match c with
  | ⟨0, _⟩ => exact f.elim0
  | ⟨1, h⟩ =>
    rw [natOpt_fieldTy _ s h, natOpt_fieldTy _ s h]
    exact ⟨_, tyB2_nat natOpt_nat Θ _, tyB2_nat natOpt_nat Θ _⟩

end Witness

end NaturalModel.Norm
