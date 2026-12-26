import NaturalModel.RelEq
import NaturalModel.AsmQuotSem

open Metalean.OldSet

/-!
# The quotient in the relational model

Set atoms of a quotient head: Metalean's set-level quotient (`SetQuotAtoms`). Relational atoms
(`RelQuotAtoms`), with arguments triples `((x₁, x₂), xR)`:

* at level `0` the set-level quotient of a proposition is the proposition, and the relation of
  `Quot α r` is that of `α`, `Quot.mk` keeps the witness; the quotient is typed in
  `Sort (max 1 l)` (Lean kernel lean4#14977, lean4#16595), and a relation with values in `S_ 0`
  has values in `S_ 1` (`relSet_max_one`);
* above level `0` the witnesses that classes `c₁`, `c₂` are related are the triples
  `((a₁, a₂), w)` of representatives `a₁ ∈ c₁`, `a₂ ∈ c₂` and a witness `w` that they are related
  in `α` (`qWit`); the witness of `Quot.mk a` is the triple of `a`;
* `Quot.lift f h` and `Quot.ind f` apply the witness of `f` to the components of the witness of the
  class.

The rules with set-level premises hold (`relQuotRulesS_of`), when the equality atoms of the set
models are those of `SetEqAtoms` (which makes the set-level `Quot.lift` well defined).
-/

namespace NaturalModel.SetModel

open Metalean ZFSet NaturalModel.Asm

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- A bound for the witnesses of `αR`. -/
noncomputable def wBound (α₁ α₂ αR : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ image (fun p => Aczel.app (Aczel.app αR (fst p)) (snd p)) (prod α₁ α₂)

/-- The witnesses that the classes `c₁`, `c₂` are related. -/
noncomputable def qWit (n : Nat) (α₁ α₂ αR r₁ r₂ c₁ c₂ : ZFSet.{u}) : ZFSet.{u} :=
  (prod (prod α₁ α₂) (wBound α₁ α₂ αR)).sep fun t =>
    ∃ a₁ ∈ α₁, ∃ a₂ ∈ α₂, ∃ w ∈ Aczel.app (Aczel.app αR a₁) a₂,
      t = pair (pair a₁ a₂) w ∧ c₁ = quotientMk n α₁ r₁ a₁ ∧ c₂ = quotientMk n α₂ r₂ a₂

/-- The relation of `Quot α r`, from the triples of `α` and `r`. -/
noncomputable def qR (n : Nat) (Ta Tr : ZFSet.{u}) : ZFSet.{u} :=
  if n = 0 then snd Ta else
    Aczel.lam (quotientCarrier n (fst (fst Ta)) (fst (fst Tr))) fun c₁ =>
      Aczel.lam (quotientCarrier n (snd (fst Ta)) (snd (fst Tr))) fun c₂ =>
        qWit n (fst (fst Ta)) (snd (fst Ta)) (snd Ta) (fst (fst Tr)) (snd (fst Tr)) c₁ c₂

/-- The witness of `Quot.mk a`. -/
noncomputable def qmkR (n : Nat) (Tx : ZFSet.{u}) : ZFSet.{u} := if n = 0 then snd Tx else Tx

/-- The witness of `Quot.lift f h c` and of `Quot.ind f c`. -/
noncomputable def qliftR (n : Nat) (Tf Tc : ZFSet.{u}) : ZFSet.{u} :=
  if n = 0 then
    Aczel.app (Aczel.app (Aczel.app (snd Tf) (fst (fst Tc))) (snd (fst Tc))) (snd Tc)
  else
    Aczel.app (Aczel.app (Aczel.app (snd Tf) (fst (fst (snd Tc)))) (snd (fst (snd Tc))))
      (snd (snd Tc))

/-- Metalean's set atoms of a quotient head. -/
structure SetQuotAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ .quot) : Prop where
  quot : ∀ (l : Level 0) (a r : ZFSet.{u}), ε (.quot η l a r) = quotientCarrier (l.eval ![]) a r
  quotMk : ∀ (l : Level 0) (a r x : ZFSet.{u}),
    ε (.quotMk η l a r x) = quotientMk (l.eval ![]) a r x
  quotLift : ∀ (l₁ l₂ : Level 0) (a r b f h c : ZFSet.{u}),
    ε (.quotLift η l₁ l₂ a r b f h c) = quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) f c
  quotInd : ∀ (l : Level 0) (a r m f c : ZFSet.{u}), ε (.quotInd η l a r m f c) = proof

/-- The relational atoms of a quotient head. -/
structure RelQuotAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ .quot) : Prop where
  quot : ∀ (l : Level 0) (Ta Tr : ZFSet.{u}), εR (.quot η l Ta Tr) = qR (l.eval ![]) Ta Tr
  quotMk : ∀ (l : Level 0) (Ta Tr Tx : ZFSet.{u}), εR (.quotMk η l Ta Tr Tx) = qmkR (l.eval ![]) Tx
  quotLift : ∀ (l₁ l₂ : Level 0) (Ta Tr Tb Tf Th Tc : ZFSet.{u}),
    εR (.quotLift η l₁ l₂ Ta Tr Tb Tf Th Tc) = qliftR (l₁.eval ![]) Tf Tc
  quotInd : ∀ (l : Level 0) (Ta Tr Tm Tf Tc : ZFSet.{u}),
    εR (.quotInd η l Ta Tr Tm Tf Tc) = qliftR (l.eval ![]) Tf Tc

theorem qWit_mem {k : Nat} {α₁ α₂ αR r₁ r₂ c₁ c₂ : ZFSet.{u}} (h₁ : α₁ ∈ S_ (k + 1))
    (h₂ : α₂ ∈ S_ (k + 1)) (hR : αR ∈ relSet (k + 1) α₁ α₂) :
    qWit (k + 1) α₁ α₂ αR r₁ r₂ c₁ c₂ ∈ S_ (k + 1) := by
  have h₁' : α₁ ∈ U_ k := h₁
  have h₂' : α₂ ∈ U_ k := h₂
  have hW : wBound α₁ α₂ αR ∈ U_ k := by
    refine sUnion_mem_type (image_mem_type (prod_mem_type h₁' h₂') fun p hp => ?_)
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_prod.mp hp
    have hR' : αR ∈ Aczel.pi α₁ fun _ => Aczel.pi α₂ fun _ => S_ (k + 1) := hR
    have k1 : Aczel.app αR a₁ ∈ Aczel.pi α₂ fun _ => S_ (k + 1) := aczel_app_mem_pi hR' ha₁
    have h3 : Aczel.app (Aczel.app αR a₁) a₂ ∈ S_ (k + 1) := aczel_app_mem_pi k1 ha₂
    have h4 : Aczel.app (Aczel.app αR a₁) a₂ ∈ U_ k := h3
    rw [fst_pair, snd_pair]
    exact h4
  have : qWit (k + 1) α₁ α₂ αR r₁ r₂ c₁ c₂ ∈ U_ k :=
    sep_mem_type (prod_mem_type (prod_mem_type h₁' h₂') hW)
  exact this

theorem mem_qWit {n : Nat} {α₁ α₂ αR r₁ r₂ a₁ a₂ w : ZFSet.{u}} (ha₁ : a₁ ∈ α₁) (ha₂ : a₂ ∈ α₂)
    (hw : w ∈ Aczel.app (Aczel.app αR a₁) a₂) :
    pair (pair a₁ a₂) w ∈ qWit n α₁ α₂ αR r₁ r₂ (quotientMk n α₁ r₁ a₁) (quotientMk n α₂ r₂ a₂) := by
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ha₁, ha₂⟩, ?_⟩,
    a₁, ha₁, a₂, ha₂, w, hw, rfl, rfl, rfl⟩
  refine mem_sUnion.mpr ⟨_, mem_image.mpr ⟨pair a₁ a₂, pair_mem_prod.mpr ⟨ha₁, ha₂⟩, rfl⟩, ?_⟩
  rwa [fst_pair, snd_pair]

theorem of_mem_qWit {n : Nat} {α₁ α₂ αR r₁ r₂ c₁ c₂ t : ZFSet.{u}}
    (h : t ∈ qWit n α₁ α₂ αR r₁ r₂ c₁ c₂) :
    ∃ a₁ ∈ α₁, ∃ a₂ ∈ α₂, ∃ w ∈ Aczel.app (Aczel.app αR a₁) a₂,
      t = pair (pair a₁ a₂) w ∧ c₁ = quotientMk n α₁ r₁ a₁ ∧ c₂ = quotientMk n α₂ r₂ a₂ :=
  (mem_sep.mp h).2

variable {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}

theorem denote_compatType {ε : Atom ζ 0 → ZFSet.{u}} {n : Nat} (γ : Fin n → ZFSet.{u})
    (eqHead : Head ζ (.inductive Eq.sig)) (l : Level 0) (α r β f : Expr ζ 0 n) :
    ε[![]; γ]⟦Quot.compatType eqHead l α r β f⟧ =
      Aczel.pi ε[![]; γ]⟦α⟧ fun x => Aczel.pi ε[![]; γ]⟦α⟧ fun y =>
        Aczel.pi (Aczel.app (Aczel.app ε[![]; γ]⟦r⟧ x) y) fun _ =>
          ε (.ind eqHead 0 ![l] ![ε[![]; γ]⟦β⟧, Aczel.app ε[![]; γ]⟦f⟧ x]
            ![Aczel.app ε[![]; γ]⟦f⟧ y]) := by
  simp! [Quot.compatType, Quot.eqApp, Expr.appList]
  refine Aczel.pi_congr fun x _ => Aczel.pi_congr fun y _ => Aczel.pi_congr fun w _ => ?_
  congr 2
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp!
    · obtain rfl := Fin.eq_zero i
      simp!
  · funext i
    obtain rfl := Fin.eq_zero i
    rfl

/-- Compatibility at the set level, when the equality atoms are those of `SetEqAtoms`. -/
theorem set_compat {ε : Atom ζ 0 → ZFSet.{u}} {eqHead : Head ζ (.inductive Eq.sig)}
    (S : SetEqAtoms ε eqHead) {n : Nat} (γ : Fin n → ZFSet.{u}) (l : Level 0)
    (α r β f : Expr ζ 0 n) {h : ZFSet.{u}}
    (hh : h ∈ ε[![]; γ]⟦Quot.compatType eqHead l α r β f⟧) :
    ∀ a₁ ∈ ε[![]; γ]⟦α⟧, ∀ a₂ ∈ ε[![]; γ]⟦α⟧,
      Aczel.app (Aczel.app ε[![]; γ]⟦r⟧ a₁) a₂ = verum →
      Aczel.app ε[![]; γ]⟦f⟧ a₁ = Aczel.app ε[![]; γ]⟦f⟧ a₂ := by
  intro a₁ h₁ a₂ h₂ hr
  rw [denote_compatType] at hh
  have k1 := aczel_app_mem_pi hh h₁
  have k2 := aczel_app_mem_pi k1 h₂
  have k3 := aczel_app_mem_pi k2 (show proof ∈ Aczel.app (Aczel.app ε[![]; γ]⟦r⟧ a₁) a₂ by
    rw [hr]; exact proof_mem_verum)
  rw [S.ind] at k3
  exact (mem_eqCar.mp k3).1

/-- A relation with values in `S_ n` has values in `S_ (max 1 n)`: the level at which upstream's
`quotDF` types a quotient (`Sort (max 1 l)`, Lean kernel lean4#16595). -/
theorem relSet_max_one {n : Nat} {a₁ a₂ R : ZFSet.{u}} (h : R ∈ relSet n a₁ a₂) :
    R ∈ relSet (max 1 n) a₁ a₂ :=
  ZFSet.Aczel.pi_mono_cod (fun _ _ => ZFSet.Aczel.pi_mono_cod fun _ _ _ hx => mem_sort_max_one hx) h

variable {η : Head ζ .quot}

theorem rel_quot (S₁ : SetQuotAtoms ε₁ η) (S₂ : SetQuotAtoms ε₂ η) (R : RelQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0} {α₁ α₂ r₁ r₂ : Expr ζ 0 n}
    (hα : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁)) :
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quot η l α₁ r₁) (.quot η l α₂ r₂) (.sort (.max .one l)) := by
  refine ⟨?_, ?_⟩
  · simp only [tmR, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq]
  · have hA := hα.1.2
    have hA1 := hα.2.1.mem
    have hA2 := hα.2.2.mem
    simp only [wit, tmR, Expr.denote] at hA hA1 hA2 ⊢
    rw [app_relU hA1 hA2] at hA
    have he : (Level.max .one l).eval ![] = max 1 (l.eval ![]) := by
      rw [Level.eval_max]; rfl
    rw [he, S₁.quot, S₂.quot, R.quot, app_relU (mem_sort_max_one (quotientCarrier_mem_sort hA1))
      (mem_sort_max_one (quotientCarrier_mem_sort hA2))]
    refine relSet_max_one ?_
    unfold qR
    simp only [fst_pair, snd_pair]
    split_ifs with h0
    · rw [h0] at hA1 hA2 hA ⊢
      rw [quotientCarrier_zero hA1, quotientCarrier_zero hA2]
      exact hA
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk] at hA1 hA2 hA ⊢
      exact aczel_lam_mem_pi fun c₁ _ => aczel_lam_mem_pi fun c₂ _ => qWit_mem hA1 hA2 hA

theorem rel_quotMk (S₁ : SetQuotAtoms ε₁ η) (S₂ : SetQuotAtoms ε₂ η) (R : RelQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0} {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ 0 n}
    (hα : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (ha : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ α₁) :
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁) := by
  refine ⟨?_, ?_⟩
  · simp only [tmR, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, ha.1.1,
      ha.2.1.eq, ha.2.2.eq]
  · have hA1 := hα.2.1.mem
    have hA2 := hα.2.2.mem
    have hx := ha.1.2
    have hx1 := ha.2.1.mem
    have hx2 := ha.2.2.mem
    simp only [Expr.denote] at hA1 hA2
    simp only [wit] at hx
    simp only [wit, tmR, Expr.denote, S₁.quot, S₂.quot, S₁.quotMk, S₂.quotMk, R.quot, R.quotMk]
    unfold qR qmkR
    simp only [fst_pair, snd_pair]
    split_ifs with h0
    · rw [h0] at hA1 hA2 ⊢
      rw [quotientMk_zero hA1 hx1, quotientMk_zero hA2 hx2]
      exact hx
    · rw [Aczel.app_lam (quotientMk_mem hx1), Aczel.app_lam (quotientMk_mem hx2)]
      exact mem_qWit hx1 hx2 hx

theorem wit_forallE' {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {α : Expr ζ 0 n}
    {b : Expr ζ 0 (n + 1)} {f₁ f₂ x : ZFSet.{u}} (h₁ : f₁ ∈ ε₁[![]; γ₁]⟦.forallE α b⟧)
    (h₂ : f₂ ∈ ε₂[![]; γ₂]⟦.forallE α b⟧) (hx : x ∈ wit ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE α b) f₁ f₂)
    {a₁ a₂ w : ZFSet.{u}} (ha₁ : a₁ ∈ ε₁[![]; γ₁]⟦α⟧) (ha₂ : a₂ ∈ ε₂[![]; γ₂]⟦α⟧)
    (hw : w ∈ Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ α) a₁) a₂) :
    Aczel.app (Aczel.app (Aczel.app x a₁) a₂) w ∈
      Aczel.app (Aczel.app (tmR ε₁ ε₂ εR (Fin.snoc γ₁ a₁) (Fin.snoc γ₂ a₂) (Fin.snoc ρ w) b)
        (Aczel.app f₁ a₁)) (Aczel.app f₂ a₂) := by
  have hx' : x ∈ Aczel.pi ε₁[![]; γ₁]⟦α⟧ fun x₁ => Aczel.pi ε₂[![]; γ₂]⟦α⟧ fun x₂ =>
      Aczel.pi (Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ α) x₁) x₂) fun r =>
        Aczel.app (Aczel.app (tmR ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) b)
          (Aczel.app f₁ x₁)) (Aczel.app f₂ x₂) := by
    unfold wit at hx
    rw [tmR, Aczel.app_lam h₁, Aczel.app_lam h₂] at hx
    exact hx
  have k1 := aczel_app_mem_pi hx' ha₁
  have k2 := aczel_app_mem_pi k1 ha₂
  exact aczel_app_mem_pi k2 hw

theorem rel_quotLift (S₁ : SetQuotAtoms ε₁ η) (S₂ : SetQuotAtoms ε₂ η) (R : RelQuotAtoms εR η)
    {eqHead : Head ζ (.inductive Eq.sig)} (E₁ : SetEqAtoms ε₁ eqHead)
    (E₂ : SetEqAtoms ε₂ eqHead)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ 0 n}
    (hα : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l₁))
    (hr : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (hβ : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ β₁ β₂ (.sort l₂))
    (hf : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ f₁ f₂ (.forallE α₁ β₁.wk))
    (hh : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ h₁ h₂ (Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁))
    (ha : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ (.quot η l₁ α₁ r₁)) :
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁)
      (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁ := by
  refine ⟨?_, ?_⟩
  · simp only [tmR, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, hβ.1.1,
      hβ.2.1.eq, hβ.2.2.eq, hf.1.1, hf.2.1.eq, hf.2.2.eq, hh.1.1, hh.2.1.eq, hh.2.2.eq, ha.1.1,
      ha.2.1.eq, ha.2.2.eq]
  · have hA1 := hα.2.1.mem
    have hA2 := hα.2.2.mem
    have hB1 := hβ.2.1.mem
    have hB2 := hβ.2.2.mem
    have hf1 := hf.2.1.mem
    have hf2 := hf.2.2.mem
    have hc1 := ha.2.1.mem
    have hc2 := ha.2.2.mem
    have hcR := ha.1.2
    have hfR := hf.1.2
    have hcomp1 := set_compat E₁ γ₁ l₂ α₁ r₁ β₁ f₁ hh.2.1.mem
    have hcomp2 := set_compat E₂ γ₂ l₂ α₁ r₁ β₁ f₁ hh.2.2.mem
    simp only [Expr.denote] at hA1 hA2 hB1 hB2
    simp only [Expr.denote, S₁.quot, S₂.quot] at hc1 hc2
    have hf1' : ε₁[![]; γ₁]⟦f₁⟧ ∈ quotientArrow ε₁[![]; γ₁]⟦α₁⟧ ε₁[![]; γ₁]⟦β₁⟧ := by
      simpa! [quotientArrow] using hf1
    have hf2' : ε₂[![]; γ₂]⟦f₁⟧ ∈ quotientArrow ε₂[![]; γ₂]⟦α₁⟧ ε₂[![]; γ₂]⟦β₁⟧ := by
      simpa! [quotientArrow] using hf2
    simp only [wit, tmR, R.quot] at hcR
    simp only [wit, tmR, Expr.denote, S₁.quotLift, S₂.quotLift, R.quotLift]
    unfold qR at hcR
    unfold qliftR
    simp only [fst_pair, snd_pair] at hcR ⊢
    split_ifs at hcR ⊢ with h0
    · rw [h0] at hA1 hA2 hc1 hc2 ⊢
      rw [quotientCarrier_zero hA1] at hc1
      rw [quotientCarrier_zero hA2] at hc2
      have e1 := liftResult_mk hA1 hB1 hf1' hcomp1 hc1
      have e2 := liftResult_mk hA2 hB2 hf2' hcomp2 hc2
      rw [quotientMk_zero hA1 hc1] at e1
      rw [quotientMk_zero hA2 hc2] at e2
      rw [e1, e2]
      have := wit_forallE' hf1 hf2 hfR hc1 hc2 hcR
      simpa [tmR_wk] using this
    · rw [Aczel.app_lam hc1, Aczel.app_lam hc2] at hcR
      obtain ⟨b₁, hb₁, b₂, hb₂, w, hw, hcRe, hcb₁, hcb₂⟩ := of_mem_qWit hcR
      rw [hcRe, fst_pair, fst_pair, snd_pair, snd_pair, hcb₁, hcb₂,
        liftResult_mk hA1 hB1 hf1' hcomp1 hb₁, liftResult_mk hA2 hB2 hf2' hcomp2 hb₂]
      have := wit_forallE' hf1 hf2 hfR hb₁ hb₂ hw
      simpa [tmR_wk] using this

theorem rel_quotInd (S₁ : SetQuotAtoms ε₁ η) (S₂ : SetQuotAtoms ε₂ η) (R : RelQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ 0 n}
    (hα : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (hβ : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ β₁ β₂ (Quot.motiveType η l α₁ r₁))
    (hf : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁))
    (ha : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ (.quot η l α₁ r₁)) :
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂)
      (.app β₁ a₁) := by
  refine ⟨?_, ?_⟩
  · simp only [tmR, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, hβ.1.1,
      hβ.2.1.eq, hβ.2.2.eq, hf.1.1, hf.2.1.eq, hf.2.2.eq, ha.1.1, ha.2.1.eq, ha.2.2.eq]
  · have hA1 := hα.2.1.mem
    have hA2 := hα.2.2.mem
    have hm1 := hβ.2.1.mem
    have hm2 := hβ.2.2.mem
    have hf1 := hf.2.1.mem
    have hf2 := hf.2.2.mem
    have hc1 := ha.2.1.mem
    have hc2 := ha.2.2.mem
    have hcR := ha.1.2
    have hfR := hf.1.2
    simp only [Expr.denote] at hA1 hA2
    simp only [Expr.denote, S₁.quot, S₂.quot] at hc1 hc2
    -- the values of the minor premise are proofs
    have hval1 : ∀ b ∈ ε₁[![]; γ₁]⟦α₁⟧, Aczel.app ε₁[![]; γ₁]⟦f₁⟧ b = proof := fun b hb => by
      have k := aczel_app_mem_pi (by simpa! [S₁.quotMk] using hf1) hb
      have km := aczel_app_mem_pi (by simpa! [S₁.quot] using hm1) (quotientMk_mem (r :=
        ε₁[![]; γ₁]⟦r₁⟧) (n := l.eval ![]) hb)
      exact mem_verum.mp (eq_verum_of_mem km k ▸ k)
    have hval2 : ∀ b ∈ ε₂[![]; γ₂]⟦α₁⟧, Aczel.app ε₂[![]; γ₂]⟦f₁⟧ b = proof := fun b hb => by
      have k := aczel_app_mem_pi (by simpa! [S₂.quotMk] using hf2) hb
      have km := aczel_app_mem_pi (by simpa! [S₂.quot] using hm2) (quotientMk_mem (r :=
        ε₂[![]; γ₂]⟦r₁⟧) (n := l.eval ![]) hb)
      exact mem_verum.mp (eq_verum_of_mem km k ▸ k)
    simp only [wit, tmR, R.quot] at hcR
    simp only [wit, tmR, Expr.denote, S₁.quotInd, S₂.quotInd, R.quotInd]
    unfold qR at hcR
    unfold qliftR
    simp only [fst_pair, snd_pair] at hcR ⊢
    split_ifs at hcR ⊢ with h0
    · rw [h0] at hA1 hA2 hc1 hc2
      rw [quotientCarrier_zero hA1] at hc1
      rw [quotientCarrier_zero hA2] at hc2
      have := wit_forallE' hf1 hf2 hfR hc1 hc2 hcR
      simp only [tmR, tmR_wk, Expr.denote, R.quotMk, S₁.quotMk, S₂.quotMk, qmkR, h0,
        Fin.snoc_last, fst_pair, snd_pair, if_true, Expr.denote_wk, hval1 _ hc1, hval2 _ hc2,
        quotientMk_zero hA1 hc1, quotientMk_zero hA2 hc2] at this
      exact this
    · rw [Aczel.app_lam hc1, Aczel.app_lam hc2] at hcR
      obtain ⟨b₁, hb₁, b₂, hb₂, w, hw, hcRe, hcb₁, hcb₂⟩ := of_mem_qWit hcR
      rw [hcRe, fst_pair, fst_pair, snd_pair, snd_pair, hcb₁, hcb₂]
      have := wit_forallE' hf1 hf2 hfR hb₁ hb₂ hw
      simp only [tmR, tmR_wk, Expr.denote, R.quotMk, S₁.quotMk, S₂.quotMk, qmkR, h0,
        Fin.snoc_last, if_false, Expr.denote_wk, hval1 _ hb₁, hval2 _ hb₂] at this
      exact this

theorem rel_quotIota (S₁ : SetQuotAtoms ε₁ η) (S₂ : SetQuotAtoms ε₂ η) (R : RelQuotAtoms εR η)
    {eqHead : Head ζ (.inductive Eq.sig)}
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ : Level 0} {α r β f h a : Expr ζ 0 n}
    (hα : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ α α (.sort l₁))
    (ha : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ a a α)
    (hlift : RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β) :
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a) β := by
  refine ⟨?_, hlift.1.2⟩
  have hA1 := hα.2.1.mem
  have hA2 := hα.2.2.mem
  have hx1 := ha.2.1.mem
  have hx2 := ha.2.2.mem
  simp only [Expr.denote] at hA1 hA2
  simp only [tmR, Expr.denote, R.quotLift, R.quotMk, S₁.quotMk, S₂.quotMk]
  unfold qliftR qmkR
  split_ifs with h0
  · rw [h0] at hA1 hA2
    simp only [fst_pair, snd_pair, h0, quotientMk_zero hA1 hx1, quotientMk_zero hA2 hx2]
  · simp only [fst_pair, snd_pair]

theorem relQuotRulesS_of (S₁ : SetQuotAtoms ε₁ η) (S₂ : SetQuotAtoms ε₂ η)
    (R : RelQuotAtoms εR η) {eqHead : Head ζ (.inductive Eq.sig)} (E₁ : SetEqAtoms ε₁ eqHead)
    (E₂ : SetEqAtoms ε₂ eqHead) : RelQuotRulesS ε₁ ε₂ εR η eqHead where
  quot hα hr := rel_quot S₁ S₂ R hα hr
  quotMk hα hr ha := rel_quotMk S₁ S₂ R hα hr ha
  quotLift hα hr hβ hf hh ha := rel_quotLift S₁ S₂ R E₁ E₂ hα hr hβ hf hh ha
  quotInd hα hr hβ hf ha := rel_quotInd S₁ S₂ R hα hr hβ hf ha
  quotIota hα _ _ _ _ ha hlift _ := rel_quotIota S₁ S₂ R (eqHead := eqHead) hα ha hlift

end NaturalModel.SetModel
