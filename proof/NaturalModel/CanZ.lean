import NaturalModel.CanEnc
import NaturalModel.AsmZ
import MetaleanExt.Compat.Typing.TypeEq
import Metalean.Typing.TypeEq

open Metalean.OldSet

/-!
# The glued model, presented in ZF

`canZ E : ZModel`. As in `AsmZ.lean`, a type denotes a code `(C, R)`, with carrier `C = fst T`
and a relation `R ⊆ C × Lam` read by `RelC`; the realizers are now pairs `(T, t)` of closed
Metalean expressions over the environment `E` (a type and a term, coded by `eset`), and
evaluation is replaced by definitional equality.

Every relation of a code in the carrier of a universe is *saturated* (`SatP`): a realizer
`(T, t)` is typed, `E[.nil] ⊢ t : T`, and the relation is closed under `≡` of types and of terms.
`Sort ℓ` denotes the code of the set `VC E ℓ` of saturated codes, with relation "is a type"
(`⊢ t : T`); `∀` denotes the code with Kleene-style relation on typed terms (`cpiRel`):
`(T, t)` realises `f` when `T ≡ ∀ x : A₀, B₀` and for every `x` and every realizer `(A₀, a)` of
`x`, `(B₀[a], t a)` realises `f x`.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- The realizer relation of the denotation `T` of a type. -/
def RelC (T z : ZFSet.{u}) (r : CR ζ) : Prop := pair z (eset r) ∈ snd T

/-- The code with carrier `C` and relation `P`. -/
noncomputable def mkCodeC (C : ZFSet.{u}) (P : ZFSet.{u} → CR ζ → Prop) : ZFSet.{u} :=
  pair C ((prod C Lam).sep fun p => ∃ x r, p = pair x (eset r) ∧ P x r)

theorem fst_mkCodeC (C : ZFSet.{u}) (P : ZFSet.{u} → CR ζ → Prop) : fst (mkCodeC C P) = C :=
  fst_pair _ _

theorem relC_mkCodeC {C z : ZFSet.{u}} {P : ZFSet.{u} → CR ζ → Prop} {r : CR ζ} :
    RelC (mkCodeC C P) z r ↔ z ∈ C ∧ P z r := by
  unfold RelC mkCodeC
  rw [snd_pair, mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨⟨hz, _⟩, x, w, he, hP⟩
    obtain ⟨h1, h2⟩ := pair_inj.mp he
    rw [h1, eset_injective h2]
    exact ⟨h1 ▸ hz, hP⟩
  · rintro ⟨hz, hP⟩
    exact ⟨⟨hz, eset_mem_Lam r⟩, z, r, rfl, hP⟩

theorem mkCodeC_congr {C : ZFSet.{u}} {P Q : ZFSet.{u} → CR ζ → Prop}
    (h : ∀ x ∈ C, ∀ r, P x r ↔ Q x r) : mkCodeC C P = mkCodeC C Q := by
  unfold mkCodeC
  congr 1
  ext p
  simp only [mem_sep]
  constructor
  · rintro ⟨hp, x, v, rfl, hP⟩
    exact ⟨hp, x, v, rfl, (h x (pair_mem_prod.mp hp).1 v).mp hP⟩
  · rintro ⟨hp, x, v, rfl, hP⟩
    exact ⟨hp, x, v, rfl, (h x (pair_mem_prod.mp hp).1 v).mpr hP⟩

variable (E : Env ζ)

/-- Saturation of a relation (D4): realizers are typed, and the relation is closed under
definitional equality of types and of terms. -/
def SatP (P : ZFSet.{u} → CR ζ → Prop) : Prop :=
  ∀ x T t, P x (T, t) → E[.nil] ⊢ t : T ∧
    ∀ T' t', E[.nil] ⊢ T ≡ T' typ → E[.nil] ⊢ t ≡ t' : T → P x (T', t')

/-- The saturated codes of level `ℓ`. -/
noncomputable def VC (ℓ : Nat) : ZFSet.{u} :=
  (prod (S_ ℓ) (powerset (prod (⋃₀ S_ ℓ) Lam))).sep fun c =>
    ∃ C ∈ S_ ℓ, ∃ P : ZFSet.{u} → CR ζ → Prop, SatP E P ∧ c = mkCodeC C P

theorem mkCodeC_mem {ℓ : Nat} {C : ZFSet.{u}} (hC : C ∈ S_ ℓ) {P : ZFSet.{u} → CR ζ → Prop}
    (hP : SatP E P) : mkCodeC C P ∈ VC E ℓ := by
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hC, mem_powerset.mpr fun z hz => ?_⟩, C, hC, P, hP, rfl⟩
  have hz' := sep_subset hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hz'
  exact pair_mem_prod.mpr ⟨mem_sUnion.mpr ⟨C, hC, hx⟩, hy⟩

theorem VC_mem (ℓ : Nat) : VC.{u} E ℓ ∈ S_ (ℓ + 1) := by
  show VC.{u} E ℓ ∈ U_ ℓ
  have hS : S_ ℓ ∈ U_ ℓ := sort_mem_succ.{u} ℓ
  exact sep_mem_type (prod_mem_type hS (powerset_mem_type
    (prod_mem_type (sUnion_mem_type hS) (Lam_mem_type ℓ))))

/-- Inversion of membership in `VC`. -/
theorem mem_VC {ℓ : Nat} {T : ZFSet.{u}} (h : T ∈ VC E ℓ) :
    ∃ C ∈ S_ ℓ, ∃ P : ZFSet.{u} → CR ζ → Prop, SatP E P ∧ T = mkCodeC C P :=
  (mem_sep.mp h).2

theorem fst_mem_of_mem_VC {ℓ : Nat} {T : ZFSet.{u}} (h : T ∈ VC E ℓ) : fst T ∈ S_ ℓ := by
  obtain ⟨C, hC, P, -, rfl⟩ := mem_VC E h
  rwa [fst_mkCodeC]

/-- The relation of a saturated code is saturated. -/
theorem sat_of_mem_VC {ℓ : Nat} {T : ZFSet.{u}} (h : T ∈ VC E ℓ) :
    SatP E (fun z r => RelC T z r) := by
  obtain ⟨C, hC, P, hP, rfl⟩ := mem_VC E h
  intro x A t hr
  rw [relC_mkCodeC] at hr
  obtain ⟨hty, hcl⟩ := hP x A t hr.2
  exact ⟨hty, fun A' t' hA ht => relC_mkCodeC.mpr ⟨hr.1, hcl A' t' hA ht⟩⟩

theorem mem_of_relC {ℓ : Nat} {T z : ZFSet.{u}} {r : CR ζ} (hT : T ∈ VC E ℓ) (h : RelC T z r) :
    z ∈ fst T := by
  obtain ⟨C, hC, P, -, rfl⟩ := mem_VC E hT
  rw [fst_mkCodeC]
  exact (relC_mkCodeC.mp h).1

/-- The relation of a universe: typed terms (D4). -/
def sortRel (_ : ZFSet.{u}) (r : CR ζ) : Prop := E[.nil] ⊢ r.2 : r.1

theorem sat_sortRel : SatP.{u} E (sortRel E) := by
  intro x T t h
  refine ⟨h, fun T' t' hT ht => ?_⟩
  exact TypeEq.conv hT ht.right

/-- The denotation of `Sort ℓ`. -/
noncomputable def csort (ℓ : Nat) : ZFSet.{u} := mkCodeC (VC E ℓ) (sortRel E)

/-- The relation of `∀` (D3). -/
def cpiRel (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) (f : ZFSet.{u}) (r : CR ζ) : Prop :=
  E[.nil] ⊢ r.2 : r.1 ∧ ∃ (A₀ : Expr ζ 0 0) (B₀ : Expr ζ 0 1) (l₁ l₂ : Level 0),
    E[.nil] ⊢ A₀ : .sort l₁ ∧ E[Tele.nil.snoc A₀] ⊢ B₀ : .sort l₂ ∧
    E[.nil] ⊢ r.1 ≡ .forallE A₀ B₀ typ ∧
    ∀ x ∈ fst A, ∀ a, RelC A x (A₀, a) → RelC (F x) (Aczel.app f x) (B₀.inst a, .app r.2 a)

/-- The denotation of `∀`. -/
noncomputable def cpi (A : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  mkCodeC (Aczel.pi (fst A) fun x => fst (F x)) (cpiRel E A F)

theorem sat_cpiRel {l₁ l₂ : Nat} {A : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} (hA : A ∈ VC E l₁)
    (hF : ∀ x ∈ fst A, F x ∈ VC E l₂) : SatP E (cpiRel E A F) := by
  intro f T t ⟨hty, A₀, B₀, k₁, k₂, hA₀, hB₀, hT, hrel⟩
  refine ⟨hty, fun T' t' hTT' htt' => ?_⟩
  have htt'' : E[.nil] ⊢ t ≡ t' : .forallE A₀ B₀ := TypeEq.conv hT htt'
  refine ⟨TypeEq.conv hTT' htt'.right, A₀, B₀, k₁, k₂, hA₀, hB₀, hTT'.symm.trans hT,
    fun x hx a ha => ?_⟩
  have h1 := hrel x hx a ha
  obtain ⟨hty1, hcl1⟩ := sat_of_mem_VC E (hF x hx) _ _ _ h1
  have ha' : E[.nil] ⊢ a : A₀ := (sat_of_mem_VC E hA _ _ _ ha).1
  have hBa : E[.nil] ⊢ B₀.inst a : .sort k₂ := Defeq.inst_congr hB₀ ha'
  exact hcl1 _ _ (TypeEq.ofDefEq hBa) (.appDF hA₀ hB₀ htt'' ha' hBa)

/-- **The glued model, presented in ZF.** -/
noncomputable def canZ : ZModel.{u} where
  car := fst
  sort := csort E
  pi := cpi E
  sort_mem l := by
    show csort E l ∈ fst (csort E (l + 1))
    rw [csort, fst_mkCodeC]
    exact mkCodeC_mem E (VC_mem E l) (sat_sortRel E)
  pi_congr A F G h := by
    unfold cpi
    rw [Aczel.pi_congr (fun x hx => congrArg fst (h x hx))]
    refine mkCodeC_congr fun f _ v => ?_
    unfold cpiRel
    refine and_congr_right fun _ => exists_congr fun A₀ => exists_congr fun B₀ =>
      exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [h x hx]
  car_pi _ _ A F _ _ := fst_mkCodeC _ _
  pi_mem l₁ l₂ A F hA hF := by
    show cpi E A F ∈ fst (csort E _)
    rw [csort, fst_mkCodeC]
    have hA' : A ∈ VC E l₁ := by rwa [csort, fst_mkCodeC] at hA
    have hF' : ∀ x ∈ fst A, F x ∈ VC E l₂ := fun x hx => by
      have := hF x hx; rwa [csort, fst_mkCodeC] at this
    refine mkCodeC_mem E (pi_mem_sort_imax (fst_mem_of_mem_VC E hA') fun x hx => ?_)
      (sat_cpiRel E hA' hF')
    exact fst_mem_of_mem_VC E (hF' x hx)
  prop_irrel p hp a ha b hb := by
    have hp' : p ∈ VC.{u} E 0 := by
      have := hp
      simp only [csort, fst_mkCodeC] at this
      exact this
    exact eq_of_mem_truth (fst_mem_of_mem_VC E hp') ha hb

theorem canZ_car : (canZ.{u} E).car = fst := rfl
theorem canZ_sort (l : Nat) : (canZ.{u} E).sort l = csort E l := rfl
theorem canZ_pi : (canZ.{u} E).pi = cpi E := rfl

/-- Soundness of Metalean's typing for the glued model (`zsoundness` at `canZ`). -/
theorem can_zsoundness {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}
    (hrule : ZRules (canZ E) E ε ν) (hE : EnvWF E) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    ∀ γ, ZCtx (canZ E) ε ν γ Γ → ZDefeq (canZ E) ε ν γ e₁ e₂ t :=
  zsoundness (canZ E) hrule hE h

end NaturalModel.Can
