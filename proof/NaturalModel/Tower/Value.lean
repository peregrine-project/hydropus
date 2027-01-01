import NaturalModel.Tower.CompareFix

/-!
# The first form of the value theorem

`Certd.value`: in a certified environment, the erasure `erS` of a closed term of type `Nat` has a
value, the encoding `enc k` of a number, and `k` is the number that the term denotes in **every**
structural set model of the environment, not only in those where the kernel computes.

The proof uses two towers. The λ□ tower of the certificate gives the value and a number `k`
(`Certd.real`, `relO_nat`). The comparison tower over the names of the λ□ tower and of a given set
model `N` gives one number for the two (`cmp_value`).

* `TowerModels E`: the environment has a model in every assembly tower. It holds for every
  axiom-free extension of the empty environment and of `ClassicalEnv.E`, which has `propext`,
  `Quot.sound` and `Classical.choice`.
* `InLang pf A η`: the heads outside proofs are the constructors of the `Nat` block `η` and its
  recursor, `Eq.rec`, `False.rec`, operations on numbers, `WellFounded.fix`, and definitions whose
  values keep such heads only.

"Every set model" means every structural model in the universe of `κ`. The theorem speaks of the
erasure `erS` with the parameters `Ep` of the certificate, not of the eraser of the compiler. Outside
this first form: constructors and recursors of other data (`Bool`, `Decidable`, structures), quotients
and `Classical.choice`, except in proofs and types.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open CategoryTheory Metalean Metalean.StructSemantics
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.Struct3 (WfFix.fixTy WfFix.indTy WfFix.eqnTy snd ν0 AsmStruct RealizerAlg asmTower asmQuot ProofOracle OracleOK Allow Uses
  Certd HeadClass erS)
open NaturalModel.Struct3.SK (TreeRelK asmSmallKK asmIndKK recrVal BlockOK)
open EraseProof (natLitM)

universe u v

variable {ζ : Sigs}

/-! ## The language -/

/-- `θ` is an operation on numbers: a constant of type `Nat → … → Nat` whose values at the literals
are literals, up to conversion. Beyond this conversion its definition plays no role; an axiom or an
opaque constant is not such an operation. -/
def NatOpC (E : Env ζ) (η : Head ζ (.inductive nSig)) {k : ConstKind} {nl : ℕ}
    (θ : Head ζ (.const k nl)) : Prop :=
  ∃ (ar : ℕ) (f : List ℕ → ℕ), (∀ ls : Fin nl → Level 0, (E.get θ).constType{ls} = natArr η ar) ∧
    ∀ (ls : Fin nl → Level 0) (ys : List ℕ), ys.length = ar →
      E[.nil] ⊢ litApps η (.const θ ls) ys ≡ natLitM η (f ys) : mN η

/-- `θ` is `WellFounded.fix`: a constant of its type, for a proposition `W ls` as `WellFounded r`, such
that the environment proves induction along `r` into propositions and the unfolding equation of `θ`.
These are the premises of `Certd.snocWfFixDef`. The definition of `θ` plays no role: it may use
`Classical.choice`. -/
def FixC (E : Env ζ) {k : ConstKind} {nl : ℕ} (θ : Head ζ (.const k nl)) : Prop :=
  ∃ (ηeq : Head ζ (.inductive Eq.sig)) (u v : (Fin nl → Level 0) → Level 0)
    (W : (Fin nl → Level 0) → Expr ζ 0 3), (E.get ηeq).block = Eq.block ∧
    (∀ ls : Fin nl → Level 0, (E.get θ).constType{ls} = WfFix.fixTy (u ls) (v ls) (W ls)) ∧
    (∀ ls, ∃ t, E[.nil] ⊢ t : WfFix.indTy (u ls) (v ls) (W ls)) ∧
    ∀ ls, ∃ p, E[.nil] ⊢ p : WfFix.eqnTy ηeq (u ls) (v ls) (W ls) (.const θ ls)

/-- **The heads that programs of the first form keep.** -/
structure InLang (E : Env ζ) (pf : ProofOracle ζ) (A : Allow ζ) (η : Head ζ (.inductive nSig)) :
    Prop where
  ctor : ∀ {ι : IndSig} (θ : Head ζ (.inductive ι)), A.ctor θ →
    (⟨ι, θ⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨nSig, η⟩
  recr : ∀ {ι : IndSig} (θ : Head ζ (.inductive ι)), A.recr θ →
    (⟨ι, θ⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨nSig, η⟩ ∨
    (∃ θ' : Head ζ (.inductive Eq.sig), (⟨ι, θ⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨Eq.sig, θ'⟩ ∧
      (E.get θ').block = Eq.block) ∨
    ((E.get θ).block.level = .zero ∧ ∀ s, ι.nctors s = 0)
  quot : ∀ θ : Head ζ .quot, ¬ A.quot θ
  const : ∀ {k : ConstKind} {nl : ℕ} (θ : Head ζ (.const k nl)), A.const θ → NatOpC E η θ ∨
    FixC E θ ∨ ∃ e : k = .def, ∀ ls : Fin nl → Level 0,
      Uses pf A .nil ((E.get (e ▸ θ : Head ζ (.const .def nl))).defValue{ls})

/-! ## Models in the assembly towers -/

section models

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- `E` has a model in every assembly tower over `κ`. -/
def TowerModels (E : Env ζ) : Prop :=
  ∀ {Λ : Type} (hΛ : Cardinal.lift.{u} (Cardinal.mk Λ) < κ 0) (P : RealizerAlg.{u} Λ)
    (W : TreeRelK (asmTower κ hm hi hΛ P) Λ),
    ∃ H, Models (asmQuot hm hi hΛ P) (asmIndKK hm hi hΛ P W) E H

theorem towerModels_of_extension {E : Env ζ} (pre : E₀.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) : TowerModels hm hi E :=
  fun hΛ P W => NaturalModel.Struct3.SK.asmKK_models_of_extension hm hi hΛ P W pre hax hE

theorem towerModels_of_classical_extension {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) : TowerModels hm hi E :=
  fun hΛ P W => NaturalModel.Struct3.SK.asmKK_models_of_classical_extension hm hi hΛ P W pre hax hE

end models

/-- A structural set model with a model of the environment. -/
structure SetModelOf (E : Env ζ) where
  M : StructModel.{u}
  Q : QuotModel M
  Ind : IndInterp M
  H : HeadSem ζ M
  models : Models Q Ind E H

/-- The value of a closed term. -/
noncomputable def SetModelOf.val {E : Env ζ} (N : SetModelOf.{u} E) (t : Expr ζ 0 0) : N.M.Obj :=
  den E N.M N.H ν0 .nil t Fin.elim0

/-! ## The comparison -/

section cmp

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  {E : Env ζ} (hE : EnvWF E) (hT : TowerModels hm hi E) {η : Head ζ (.inductive nSig)}
  (hn : (E.get η).block = nBlock) {pf : ProofOracle ζ} (hpf : OracleOK E pf) {A : Allow ζ}
  (hL : InLang E pf A η)
include hm hi hE hT hn hpf hL

/-- **A closed term of type `Nat` denotes one number in every family of set models.** -/
theorem cmp_value {J : Type v} (N : J → SetModelOf.{u} E) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : mN η)
    (hu : Uses pf A .nil t) : ∃ k : ℕ, ∀ j, (N j).val t = (N j).val (natLitM η k) := by
  have HS₂ : ∀ j, HeadSound E (N j).M (N j).H ν0 := fun j => headSound_of_ok hE ((N j).models.ok hE) ν0
  obtain ⟨hull⟩ := Hull.exists E (fun j => (N j).M) (fun j => (N j).H)
  have hsm := hull.small
  have hΛ : Cardinal.lift.{u} (Cardinal.mk hull.Λ) < κ 0 := by
    refine lt_of_le_of_lt ?_ (hi 0).aleph0_lt
    rw [← Cardinal.lift_aleph0.{u, 0}]
    exact Cardinal.lift_le.2 (Cardinal.mk_le_aleph0_iff.2 hsm)
  obtain ⟨H₁, hM⟩ := hT hΛ (cmpAlg.{u} hull.val)
    (WC hm hi hΛ (cmpAlg.{u} hull.val) (VN hull η))
  have hOK := hM.ok hE
  have HS₁ : HeadSound E (MC hm hi hull hΛ) H₁ ν0 := headSound_of_ok hE hOK ν0
  have hb : ∀ {ι : IndSig} (θ : Head ζ (.inductive ι)),
      BlockOK (KC hm hi hull hΛ η) (recrVal (KC hm hi hull hΛ η)) E H₁ θ := fun θ => hOK.ind θ
  have HG : Good E H₁ hull (SC hm hi hull hΛ) A := by
    refine constGood_all hE HS₁ HS₂ hpf hL.quot (fun θ hθ => ?_) (fun θ hθ => ?_) fun θ hθ => ?_
    · cases hL.ctor θ hθ
      exact natGood_ctor hm hi hull hΛ hE HS₁ hn (hb η)
    · rcases hL.recr θ hθ with h | ⟨θ', h, heq⟩ | ⟨h0, hc⟩
      · cases h
        exact natGood_recr hm hi hull hΛ hE HS₁ HS₂ hn (hb η)
      · cases h
        exact eqGood_recr hE heq HS₁ HS₂ (IndInterp.eqValid _ _ hE (hOK.ind _) heq)
          fun j => IndInterp.eqValid _ _ hE (((N j).models.ok hE).ind _) heq
      · exact emptyGood_recr hm hi hull hΛ hE HS₁ (hb θ) h0 hc
    · rcases hL.const θ hθ with ⟨ar, f, h1, h2⟩ | ⟨θ', u, v, W, heq, h1, h2, h3⟩ | h
      · exact .inl (constGood_natOp hm hi hull hΛ hE HS₁ HS₂ hn (hb η) ar f h1 h2)
      · exact .inl (constGood_fix hE HS₁ HS₂ (IndInterp.eqValid _ _ hE (hOK.ind _) heq)
          (fun j => IndInterp.eqValid _ _ hE (((N j).models.ok hE).ind _) heq) u v W h1 h2 h3)
      · exact .inr h
  obtain ⟨r, hr⟩ := hull.den .nil t Fin.elim0
  have R := fundamentalN hE HS₁ HS₂ hpf HG .nil ht hu Fin.elim0 Fin.elim0 (RC.nil _ _) r hr
  obtain ⟨k, -, hk⟩ := (relO_natC hm hi hΛ _ hE HS₁ hn (hb η) Fin.elim0).1 R
  refine ⟨k, fun j => ?_⟩
  have e : ∀ δ : Fin 0 → (N j).M.Obj, δ = Fin.elim0 := fun δ => funext fun i => i.elim0
  have h := (hr j).symm.trans (hk j)
  rw [e fun i => hull.val (Fin.elim0 i) j] at h
  exact h.trans (den_lit k).symm

end cmp

/-! ## The value theorem -/

section value

open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi (QL)
open NaturalModel.Struct3.SK.NT (NatAt relO_nat)
open NaturalModel.Struct3.SK.GP
open AsmNat (enc)

variable {κ : ℕ → Cardinal.{u}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible} {ρ : RParams}
  {W : TreeRelK (MR hm hi ρ) LBTerm} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
  {C : HeadClass ζ}

/-- **The first form of the value theorem.** For a certified environment and a closed term `t` of
type `Nat`: the erasure of `t` has a value, the encoding of a number `k`, and `t` denotes the number
`k` in every set model of the environment. -/
theorem _root_.NaturalModel.Struct3.Certd.value
    (h : Certd (SR hm hi ρ) (QL hm hi ρ) (NaturalModel.Struct3.SK.structInterpK (SKX hm hi W)) E H Ep C)
    (hT : TowerModels hm hi E) {η : Head ζ (.inductive nSig)} (hN : NatAt hm hi W E H η)
    {A : Allow ζ} (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) (hL : InLang E pf A η) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : mN η)
    (hu : Uses pf A .nil t) :
    ∃ k : ℕ, Ev ρ (erS Ep pf .nil t) (enc k) ∧
      ∀ N : SetModelOf.{u} E, N.val t = N.val (natLitM η k) := by
  obtain ⟨⟨v, hv⟩, hR⟩ := h.real hA hpf ht hu
  obtain ⟨k, hk, rfl⟩ := (relO_nat hm hi h.wf (h.sound ν0) hN .nil trivial).1 (hR v hv).2
  refine ⟨k, hv, fun N => ?_⟩
  let N₁ : SetModelOf.{u} E := ⟨_, _, _, H, h.model⟩
  obtain ⟨k', hk'⟩ := cmp_value hm hi h.wf hT hN.1 hpf hL
    (fun b : Bool => cond b N₁ N) ht hu
  have h1 : N₁.val t = N₁.val (natLitM η k') := hk' true
  have h2 : N.val t = N.val (natLitM η k') := hk' false
  have h3 : N₁.val (natLitM η k) = N₁.val (natLitM η k') := hk.symm.trans h1
  obtain rfl : k = k' := by
    refine vnum_inj hm hi _ _ h.wf (h.sound ν0) hN.1 (W := W) ((h.model.ok h.wf).ind η) ?_
    exact (den_lit k).symm.trans (h3.trans (den_lit k'))
  exact h2

end value

end NaturalModel.Tower.Cmp
