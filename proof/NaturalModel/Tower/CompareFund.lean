import NaturalModel.Tower.Compare
import NaturalModel.Tower.ExprCount

/-!
# The fundamental theorem of the comparison

* `Hull.exists`: every set model has a countable set of names closed under the interpretation.
* `Good`: the kept heads of a program respect the relation: constants, constructors, recursors. The
  operations of quotients are not covered (a quotient may occur in types and in proofs).
* `fundamentalN`: every well-typed term whose kept heads are good satisfies `RT`.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open Metalean Metalean.StructSemantics
open NaturalModel.Struct3 (snd decode_of_typ ν0 AsmStruct RealizerAlg ProofOracle OracleOK Allow Uses)

universe u v w

/-! ## Names exist -/

section hull

variable {ζ : Sigs} (E : Env ζ) {J : Type v} (N : J → StructModel.{w}) (H₂ : ∀ j, HeadSem ζ (N j))

/-- The families of values reached after `k` steps. -/
noncomputable def reach : ℕ → Set (∀ j, (N j).Obj)
  | 0 => ∅
  | k + 1 => reach k ∪ Set.range fun p : Σ n, Ctx ζ 0 0 n × Expr ζ 0 n × (Fin n → ↥(reach k)) =>
      fun j => den E (N j) (H₂ j) ν0 p.2.1 p.2.2.1 fun i => (p.2.2.2 i).1 j

theorem reach_countable : ∀ k, (reach E N H₂ k).Countable
  | 0 => Set.countable_empty
  | k + 1 => by
    have h1 : Countable ↥(reach E N H₂ k) := (reach_countable k).to_subtype
    have h2 := fun n => ExprCount.countable_expr ζ 0 n
    have h3 := fun n => ExprCount.countable_ctx ζ 0 n
    exact (reach_countable k).union (Set.countable_range _)

theorem reach_mono {k m : ℕ} (h : k ≤ m) : reach E N H₂ k ⊆ reach E N H₂ m := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- **Names exist** for every family of set models. -/
theorem Hull.exists : Nonempty (Hull E N H₂) := by
  let U : Set (∀ j, (N j).Obj) := ⋃ k, reach E N H₂ k
  have hU : Countable ↥U := (Set.countable_iUnion (reach_countable E N H₂)).to_subtype
  have hs : Small.{0} ↥U := inferInstance
  refine ⟨⟨Shrink.{0} ↥U, Countable.of_equiv _ (equivShrink _), fun r => ((equivShrink ↥U).symm r).1,
    fun a b h => (equivShrink ↥U).symm.injective (Subtype.ext h), fun {n} Γ e δ => ?_⟩⟩
  have h1 : ∀ i, ∃ k, ((equivShrink ↥U).symm (δ i)).1 ∈ reach E N H₂ k := fun i =>
    Set.mem_iUnion.1 ((equivShrink ↥U).symm (δ i)).2
  choose k hk using h1
  have h2 : ∀ i, ((equivShrink ↥U).symm (δ i)).1 ∈ reach E N H₂ (Finset.univ.sup k) := fun i =>
    reach_mono E N H₂ (Finset.le_sup (Finset.mem_univ i)) (hk i)
  have h3 : (fun j => Metalean.StructSemantics.den E (N j) (H₂ j) ν0 Γ e
      (fun i => ((equivShrink ↥U).symm (δ i)).1 j)) ∈ U :=
    Set.mem_iUnion.2 ⟨Finset.univ.sup k + 1, Or.inr ⟨⟨n, Γ, e, fun i => ⟨_, h2 i⟩⟩, rfl⟩⟩
  exact ⟨equivShrink ↥U ⟨_, h3⟩, by simp⟩

end hull

/-! ## Good heads -/

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {J : Type v} {N : J → StructModel.{w}}
  {H₁ : HeadSem ζ M} {H₂ : ∀ j, HeadSem ζ (N j)} (hull : Hull E N H₂)
  (S : AsmStruct M (cmpAlg.{u} hull.val))

variable (E H₁) in
/-- The values of a constant in the `N j` realise its value in the tower, at every universe argument
where its type is no proposition. -/
def ConstGood {k : ConstKind} {nl : ℕ} (η : Head ζ (.const k nl)) : Prop :=
  ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ (E.get η).constType{ls} : .sort u →
    u.eval ν0 ≠ 0 → ∀ r, (∀ j, hull.val r j = (H₂ j).const η (fun i => (ls i).eval ν0)) →
    S.RelO (M.decode (den E M H₁ ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (H₁.const η fun i => (ls i).eval ν0) r

variable (E H₁) in
/-- The constructors of the block `η` respect the relation. -/
def CtorGood {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {s c ls ps fds recFds}, E[Γ] ⊢ ok →
    E[Γ] ⊢ .ctor η s c ls ps fds recFds :
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds) →
    (∀ f, RT H₁ hull S Γ (fds f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, RT H₁ hull S Γ (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    RT H₁ hull S Γ (.ctor η s c ls ps fds recFds)
      (.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds))

variable (E H₁) in
/-- The recursors of the block `η` respect the relation. -/
def RecrGood {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {s ls l ps ms mins is maj}, E[Γ] ⊢ ok →
    (E.get η).block.RecAllowed l →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    (∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s) →
    (∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c) →
    (∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l →
    (∀ s c, RT H₁ hull S Γ (mins s c) ((E.get η).block.caseFnType η ls ps ms s c)) →
    RT H₁ hull S Γ maj (.ind η s ls ps is) →
    RT H₁ hull S Γ (.recr η s ls l ps ms mins is maj) (Inductive.motiveResult (ms s) is maj)

variable (E H₁) in
/-- **The kept heads allowed by `A` respect the relation.** -/
structure Good (A : Allow ζ) : Prop where
  const : ∀ {k : ConstKind} {nl : ℕ} (η : Head ζ (.const k nl)), A.const η → ConstGood E H₁ hull S η
  ctor : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.ctor η → CtorGood E H₁ hull S η
  recr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.recr η → RecrGood E H₁ hull S η
  quot : ∀ η : Head ζ .quot, ¬ A.quot η

/-! ## The fundamental theorem -/

section fund

variable {hull S}
variable (hE : EnvWF E) (HS₁ : HeadSound E M H₁ ν0)
  (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0) {pf : ProofOracle ζ} (hpf : OracleOK E pf)
include hE HS₁ hpf

/-- Terms that the oracle takes for proofs. -/
theorem rt_pf {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e T : Expr ζ 0 n} (he : E[Γ] ⊢ e : T)
    (hp : pf Γ e = true) : RT H₁ hull S Γ e T := by
  obtain ⟨l, hT⟩ := he.regular
  exact rt_zero hE HS₁ hΓ he hT ((hpf _ _ _ _ hΓ he hT).1 hp)

omit hpf in
/-- A good constant, in every context. -/
theorem rt_const {k : ConstKind} {nl : ℕ} {η : Head ζ (.const k nl)} (h : ConstGood E H₁ hull S η)
    (ls : Fin nl → Level 0) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    RT H₁ hull S Γ (.const η ls) (E.get η).constType{ls}.wkClosed := by
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hTls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u{ls}) := by simpa using hT.instLevel ls
  have hTΓ : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort (u{ls}) := by
    simpa using hTls.wkClosed (Γ := Γ)
  by_cases h0 : (u{ls}).eval ν0 = 0
  · exact rt_zero hE HS₁ hΓ (.constDF hTΓ) hTΓ h0
  intro γ δ hr r hv
  simp only [den_const] at hv ⊢
  rw [den_wkClosed hE hTls hΓ γ]
  exact h ls _ hTls h0 r hv

include HS₂

variable (H₁ hull S) in
/-- The motive: the left side satisfies the relation when one of the two sides keeps good heads only.
-/
def FTN (pf : ProofOracle ζ) (A : Allow ζ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  E[Γ] ⊢ ok → (Uses pf A Γ e₁ ∨ Uses pf A Γ e₂) → RT H₁ hull S Γ e₁ t

/-- **The fundamental theorem of the comparison.** -/
theorem fundamentalN' {A : Allow ζ} (HG : Good E H₁ hull S A) {n : ℕ} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ t : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : FTN H₁ hull S pf A Γ e₁ e₂ t := by
  -- the right side of a conversion that is a proof
  have pfR : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ e₁ ≡ e₂ : t →
      pf Γ e₂ = true → RT H₁ hull S Γ e₁ t := fun hΓ h hp =>
    rt_conv_tm hE HS₁ HS₂ hΓ h (rt_pf hE HS₁ hpf hΓ h.right hp)
  have cv : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ e₁ ≡ e₂ : t →
      RT H₁ hull S Γ e₂ t → RT H₁ hull S Γ e₁ t := fun hΓ h => rt_conv_tm hE HS₁ HS₂ hΓ h
  induction h with
  | var _ => exact fun hΓ _ => rt_var hE HS₁ hΓ _
  | symm h ih => exact fun hΓ hu => cv hΓ h.symm (ih hΓ hu.symm)
  | trans h₁ h₂ ih₁ ih₂ =>
    exact fun hΓ hu => hu.elim (fun hu => ih₁ hΓ (.inl hu)) fun hu => cv hΓ h₁ (ih₂ hΓ (.inr hu))
  | sortDF => exact fun hΓ _ => rt_sort hE HS₁ hΓ .sortDF
  | indDF hps his => exact fun hΓ _ => rt_sort hE HS₁ hΓ (Defeq.indDF hps his).left
  | appDF ht ht' hf ha hti _ _ ihf iha _ =>
    intro hΓ hu
    have hd := Defeq.appDF ht ht' hf ha hti
    have key := fun h₁ h₂ => rt_app hE HS₁ HS₂ hΓ ht ht' hf.left ha.left (ihf hΓ h₁) (iha hΓ h₂)
    rcases hu with hu | hu <;> rw [Uses] at hu <;> rcases hu with hp | ⟨hu₁, hu₂⟩
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    · exact key (.inl hu₁) (.inl hu₂)
    · exact pfR hΓ hd hp
    · exact key (.inr hu₁) (.inr hu₂)
  | lamDF ht ht₁ ht₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    intro hΓ hu
    have hd := Defeq.lamDF ht ht₁ ht₂ he₁ he₂
    rcases hu with hu | hu <;> rw [Uses] at hu <;> rcases hu with hp | hu
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    · exact rt_lam hE HS₁ HS₂ hΓ ht.left ht₁ he₁.left (ihe₁ (hΓ.snoc ⟨_, ht.left⟩) (.inl hu))
    · exact pfR hΓ hd hp
    · refine cv hΓ (Defeq.lamDF ht ht₁ ht₂ he₁.left he₂.left) ?_
      exact rt_conv_ty hE HS₁ hΓ (Defeq.forallEDF ht.symm ht₂ ht₁)
        (rt_lam hE HS₁ HS₂ hΓ ht.right ht₂ he₂.left (ihe₂ (hΓ.snoc ⟨_, ht.right⟩) (.inr hu)))
  | forallEDF ht h₁ h₂ => exact fun hΓ _ => rt_sort hE HS₁ hΓ (Defeq.forallEDF ht h₁ h₂).left
  | defeqDF ht _ _ ihe => exact fun hΓ hu => rt_conv_ty hE HS₁ hΓ ht (ihe hΓ hu)
  | beta ht ht' he' he hti hb _ _ ihe' ihe _ ihb =>
    intro hΓ hu
    have hd := Defeq.beta ht ht' he' he hti hb
    have hlam := Defeq.lamDF ht ht' ht' he' he'
    rcases hu with hu | hu
    swap
    · exact cv hΓ hd (ihb hΓ (.inr hu))
    rw [Uses] at hu
    rcases hu with hp | ⟨hu₁, hu₂⟩
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    rw [Uses] at hu₁
    rcases hu₁ with hp | hu₁
    · have h0 := (hpf _ _ _ _ hΓ hlam (Defeq.forallEDF ht ht' ht')).1 hp
      rw [Level.eval_imax] at h0
      exact rt_zero hE HS₁ hΓ hd.left hti (by by_contra hb; exact ModelCore.imax_ne_zero hb h0)
    · exact rt_app hE HS₁ HS₂ hΓ ht ht' hlam he
        (rt_lam hE HS₁ HS₂ hΓ ht ht' he' (ihe' (hΓ.snoc ⟨_, ht⟩) (.inl hu₁))) (ihe hΓ (.inl hu₂))
  | @eta n Γ l₁ l₂ e t t' ht ht' htw hew he _ _ _ ihew ihe =>
    intro hΓ hu
    have hd := Defeq.eta ht ht' htw hew he
    rcases hu with hu | hu
    swap
    · exact cv hΓ hd (ihe hΓ (.inr hu))
    have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have hvar := hΓt.var (Fin.last n)
      rwa [Ctx.get_last] at hvar
    have htwk' := ht'.wkFrom Γ #t[t] t
    have hti : E[Γ.snoc t] ⊢ (t'.wkFrom n).inst (.var (Fin.last n)) : .sort l₂ := by
      rw [Expr.inst_wkFrom_last]; exact ht'
    have hbody := Defeq.appDF htw htwk' hew hvar hti
    rw [Expr.inst_wkFrom_last] at hbody
    rw [Uses] at hu
    rcases hu with hp | hu
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    rw [Uses] at hu
    rcases hu with hp | ⟨hu₁, -⟩
    · have h0 := (hpf _ _ _ _ hΓt hbody ht').1 hp
      exact rt_zero hE HS₁ hΓ hd.left (Defeq.forallEDF ht ht' ht')
        (by rw [Level.eval_imax, h0, Nat.imax_zero_right])
    · have hb := rt_app hE HS₁ HS₂ hΓt htw htwk' hew hvar (ihew hΓt (.inl hu₁))
        (by
          have h := rt_var (hull := hull) (S := S) hE HS₁ hΓt (Fin.last _)
          rwa [Ctx.get_last] at h)
      rw [Expr.inst_wkFrom_last] at hb
      exact rt_lam hE HS₁ HS₂ hΓ ht ht' hbody hb
  | zeta ht hv hr hb _ _ _ ihb =>
    intro hΓ hu
    have hd := Defeq.zeta ht hv hr hb
    rcases hu with hu | hu
    swap
    · exact cv hΓ hd (ihb hΓ (.inr hu))
    rw [Uses] at hu
    rcases hu with hp | hu
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    · exact cv hΓ hd (ihb hΓ (.inl hu))
  | proofIrrel hp h₁ h₂ => exact fun hΓ _ => rt_zero hE HS₁ hΓ h₁ hp rfl
  | @quotDF _ _ η _ _ _ _ _ hα hr _ _ =>
    exact fun hΓ _ => rt_sort hE HS₁ hΓ (Defeq.quotDF (η := η) hα hr).left
  | quotIndDF hα hr hβ hf ha hap =>
    exact fun hΓ _ => rt_zero hE HS₁ hΓ (Defeq.quotIndDF hα hr hβ hf ha hap).left hap.left rfl
  | @constDF _ _ _ _ η ls _ ht _ =>
    intro hΓ hu
    have hu : Uses pf A _ (.const η ls) := hu.elim id id
    rw [Uses] at hu
    rcases hu with hp | hu
    · exact rt_pf hE HS₁ hpf hΓ (.constDF ht) hp
    · exact rt_const hE HS₁ (HG.const η hu) ls hΓ
  | @ctorDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ hps hfds hrec hfl hrl htgt _ ihfds ihrec _ _ _ =>
    intro hΓ hu
    have hd := Defeq.ctorDF hps hfds hrec hfl hrl htgt
    rcases hu with hu | hu <;> rw [Uses] at hu <;> rcases hu with hp | ⟨hA, hu₁, hu₂⟩
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    · exact HG.ctor η hA hΓ hd.left (fun f => ihfds f hΓ (.inl (hu₁ f)))
        fun f => ihrec f hΓ (.inl (hu₂ f))
    · exact pfR hΓ hd hp
    · exact HG.ctor η hA hΓ hd.left (fun f => ihfds f hΓ (.inr (hu₁ f)))
        fun f => ihrec f hΓ (.inr (hu₂ f))
  | @recrDF _ _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ hal hps hms hmins his hmaj hres _ _ ihmins _ ihmaj _ =>
    intro hΓ hu
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    have key := fun hA (h₁ : ∀ s c, _ ∨ _) h₂ => HG.recr η hA hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
      (fun s c => (hmins s c).left) (fun i => (his i).left) hmaj.left hres.left
      (fun s c => ihmins s c hΓ (h₁ s c)) (ihmaj hΓ h₂)
    rcases hu with hu | hu <;> rw [Uses] at hu <;> rcases hu with hp | ⟨hA, hu₁, hu₂⟩
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    · exact key hA (fun s c => .inl (hu₁ s c)) (.inl hu₂)
    · exact pfR hΓ hd hp
    · exact key hA (fun s c => .inr (hu₁ s c)) (.inr hu₂)
  | etaStruct h hps hmaj hreb _ ihmaj ihreb =>
    exact fun hΓ hu => hu.elim (fun hu => ihreb hΓ (.inl hu)) fun hu =>
      cv hΓ (Defeq.etaStruct h hps hmaj hreb) (ihmaj hΓ (.inl hu))
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 _ _ _ _ _ _ ihl ihr =>
    exact fun hΓ hu => hu.elim (fun hu => ihl hΓ (.inl hu)) fun hu =>
      cv hΓ (Defeq.iota h1 h2 h3 h4 h5 h6 h7 h8 h9) (ihr hΓ (.inl hu))
  | @quotMkDF _ _ η _ _ _ _ _ _ _ hα hr ha _ _ _ =>
    intro hΓ hu
    have hd := Defeq.quotMkDF (η := η) hα hr ha
    rcases hu with hu | hu <;> rw [Uses] at hu <;> rcases hu with hp | ⟨hA, -⟩
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    · exact absurd hA (HG.quot _)
    · exact pfR hΓ hd hp
    · exact absurd hA (HG.quot _)
  | quotLiftDF hα hr hβ hf hh ha _ _ _ _ _ _ =>
    intro hΓ hu
    have hd := Defeq.quotLiftDF hα hr hβ hf hh ha
    rcases hu with hu | hu <;> rw [Uses] at hu <;> rcases hu with hp | ⟨hA, -⟩
    · exact rt_pf hE HS₁ hpf hΓ hd.left hp
    · exact absurd hA (HG.quot _)
    · exact pfR hΓ hd hp
    · exact absurd hA (HG.quot _)
  | quotIota h1 h2 h3 h4 h5 h6 h7 h8 _ _ _ _ _ _ ihl ihap =>
    exact fun hΓ hu => hu.elim (fun hu => ihl hΓ (.inl hu)) fun hu =>
      cv hΓ (Defeq.quotIota h1 h2 h3 h4 h5 h6 h7 h8) (ihap hΓ (.inl hu))
  | @delta _ _ _ η ls _ ht hv _ ihv =>
    intro hΓ hu
    rcases hu with hu | hu
    swap
    · exact cv hΓ (Defeq.delta ht hv) (ihv hΓ (.inl hu))
    rw [Uses] at hu
    rcases hu with hp | hu
    · exact rt_pf hE HS₁ hpf hΓ (.constDF ht) hp
    · exact rt_const hE HS₁ (HG.const η hu) ls hΓ

/-- Every well-typed term whose kept heads are good satisfies the relation. -/
theorem fundamentalN {A : Allow ζ} (HG : Good E H₁ hull S A) {n : ℕ} {Γ : Ctx ζ 0 0 n}
    {e t : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ e : t) (hu : Uses pf A Γ e) :
    RT H₁ hull S Γ e t := fundamentalN' hE HS₁ HS₂ hpf HG h hΓ (.inl hu)

end fund

end NaturalModel.Tower.Cmp
