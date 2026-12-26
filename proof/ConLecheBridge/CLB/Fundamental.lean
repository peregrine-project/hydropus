import CLB.Syntax

open Metalean.OldSet

/-!
# The motive of the fundamental lemma

* `TyFree v e`: the relation of `e` does not read the relation of the variable `v`
  (`rel_tyFree`).
* `Small si e`: the types whose relation is a correspondence: variables (their slots are
  correspondences when they are types), Π of small types whose codomain does not read the bound
  variable's relation, and the inductive types `si` names. A universe is not small: the universe
  relation relates codes, it is not one-to-one (`not_corr_univRel`).
* `EnvRel Γ δ`: the displayed environment `δ` is related at `Γ`: each variable's two values are
  related at its type, and its slot is admissible (a correspondence when its type is a universe).
* `Valid Γ e₁ e₂ t`: the fundamental property of the judgement `Γ ⊢ e₁ ≡ e₂ : t`. In every
  related environment, both sides are related at `t`; when `t` is a universe (its relation is the
  universe relation), both sides decode to the same relation, a correspondence for small codes.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}

/-! ## Facts about correspondences -/

/-- Two correspondences with the same relation have the same carriers. -/
theorem Corr.carrier_eq {X X' : ZFSet.{u}} {Y Y' : V} {R : Rel.{u} V}
    (h : Corr X Y R) (h' : Corr X' Y' R) : X = X' ∧ Y = Y' := by
  refine ⟨ZFSet.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨y, hy⟩ := h.total x hx; exact (h'.dom hy).1
  · obtain ⟨y, hy⟩ := h'.total x hx; exact (h.dom hy).1
  · obtain ⟨x, hx⟩ := h.surj y hy; exact (h'.dom hx).2
  · obtain ⟨x, hx⟩ := h'.surj y hy; exact (h.dom hx).2

/-- Restricting a correspondence to the members changes nothing. -/
theorem Corr.restrict {X : ZFSet.{u}} {Y : V} {R : Rel.{u} V} (h : Corr X Y R) :
    Corr X Y (fun a b => a ∈ X ∧ b ∈ˢ Y ∧ R a b) :=
  ⟨fun hr => ⟨hr.1, hr.2.1⟩, fun x hx => let ⟨y, hy⟩ := h.total x hx; ⟨y, hx, (h.dom hy).2, hy⟩,
    fun y hy => let ⟨x, hx⟩ := h.surj y hy; ⟨x, (h.dom hx).1, hy, hx⟩,
    fun h₁ h₂ => h.func h₁.2.2 h₂.2.2, fun h₁ h₂ => h.inj h₁.2.2 h₂.2.2⟩

theorem empty_mem_sort (k : Nat) : (∅ : ZFSet.{u}) ∈ ZFSet.sort k := by
  cases k with
  | zero => exact ZFSet.falsum_mem_truth
  | succ k => exact ZFSet.empty_mem_type

theorem truth_mem_univ (k : Nat) {T : V} (h : T ∈ˢ (univZero : V)) : T ∈ˢ (univ k : V) :=
  univ_mono (Nat.zero_le k) _ (by rw [univ_zero]; exact h)

/-- **The universe relation is not a correspondence**: it relates `∅` to both `∅` and `{pt}`. -/
theorem not_corr_univRel {X : ZFSet.{u}} {Y : V} (k : Nat) : ¬ Corr X Y (univRel.{u} k) := by
  intro h
  have h₁ : univRel.{u} k (∅ : ZFSet.{u}) (empty : V) :=
    ⟨empty_mem_sort k, truth_mem_univ k empty_mem_univZero'⟩
  have h₂ : univRel.{u} k (∅ : ZFSet.{u}) (unitSet : V) :=
    ⟨empty_mem_sort k, truth_mem_univ k unitSet_mem_univZero'⟩
  exact unitSet_ne_empty (h.func h₂ h₁)

/-- A correspondence is not a universe relation, so every slot is admissible for it. -/
theorem slotOK_of_corr {X : ZFSet.{u}} {Y : V} {R : Rel.{u} V} (h : Corr X Y R) (s : Slot.{u} V) :
    SlotOK R s := fun k hk => absurd (hk ▸ h) (not_corr_univRel k)

/-! ## Contexts -/

theorem Ctx.get_snoc_castSucc {n : Nat} (Γ : Ctx ζ 0 0 n) (t : Expr ζ 0 n) (v : Var n) :
    (Γ.snoc t).get v.castSucc = (Γ.get v).wk := by
  change dite _ _ _ = _
  simp [Nat.ne_of_lt v.isLt]

variable (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)

/-! ## Freedom from a variable's relation -/

/-- `e`'s relation does not read the relation of the variable `v`. -/
def TyFree : {n : Nat} → Fin n → Expr ζ 0 n → Prop
  | _, v, .var w => w ≠ v
  | _, _, .sort _ => True
  | _, v, .forallE t b => TyFree v t ∧ TyFree v.castSucc b
  | _, v, .ind _ _ _ ps is => (∀ i, TyFree v (ps i)) ∧ ∀ i, TyFree v (is i)
  | _, v, .app (.lam _ b) a => TyFree v.castSucc b ∧ TyFree v a
  | _, _, _ => True

/-- The statement of `rel_tyFree`, for the induction. -/
def TyFreeStmt {n : Nat} (e : Expr ζ 0 n) : Prop :=
  ∀ (v : Fin n), TyFree v e → ∀ (δ δ' : Fin n → Slot.{u} V), mlEnv δ = mlEnv δ' →
    clEnv δ = clEnv δ' → (∀ w, w ≠ v → SlotEquiv (δ w) (δ' w)) → rel ε A D δ e = rel ε A D δ' e

theorem slotEquiv_snoc {n : Nat} {v : Fin n} {δ δ' : Fin n → Slot.{u} V}
    (hs : ∀ w, w ≠ v → SlotEquiv (δ w) (δ' w)) (s : Slot.{u} V) :
    ∀ w, w ≠ v.castSucc → SlotEquiv ((Fin.snoc δ s : Fin (n + 1) → Slot.{u} V) w)
      ((Fin.snoc δ' s : Fin (n + 1) → Slot.{u} V) w) := fun w hw => by
  cases w using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact SlotEquiv.rfl' _
  | cast w =>
    simp only [Fin.snoc_castSucc]
    exact hs w fun h => hw (h ▸ rfl)

theorem rel_tyFree_aux {n : Nat} (e : Expr ζ 0 n) :
    TyFreeStmt ε A D e ∧ OnLamBody (fun b => TyFreeStmt ε A D b) e := by
  induction e with
  | var w =>
    refine ⟨fun v he δ δ' hml hcl hs => ?_, trivial⟩
    obtain ⟨h1, h2, h3⟩ := hs w he
    funext a b
    simp only [rel]
    rw [h1, h2]
    exact propext ⟨fun ⟨ha, hb, hr⟩ => ⟨ha, hb, (h3 a b (h1 ▸ ha) (h2 ▸ hb)).mp hr⟩,
      fun ⟨ha, hb, hr⟩ => ⟨ha, hb, (h3 a b (h1 ▸ ha) (h2 ▸ hb)).mpr hr⟩⟩
  | sort l => exact ⟨fun _ _ _ _ _ _ _ => rfl, trivial⟩
  | forallE t b iht ihb =>
    refine ⟨fun v he δ δ' hml hcl hs => ?_, trivial⟩
    funext f g
    simp only [rel, hml, hcl, iht.1 v he.1 δ δ' hml hcl hs]
    refine propext (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      forall_congr' fun y => imp_congr Iff.rfl (forall_congr' fun R => imp_congr Iff.rfl ?_))))
    rw [ihb.1 v.castSucc he.2 (Fin.snoc δ (Slot.of x y R)) (Fin.snoc δ' (Slot.of x y R))
      (by simp [hml]) (by simp [hcl]) (slotEquiv_snoc hs _)]
  | ind η s ls ps is ihps ihis =>
    refine ⟨fun v he δ δ' hml hcl hs => ?_, trivial⟩
    funext a b
    simp only [rel, hml, hcl, fun i => (ihps i).1 v (he.1 i) δ δ' hml hcl hs,
      fun i => (ihis i).1 v (he.2 i) δ δ' hml hcl hs]
  | lam t b _ ihb => exact ⟨fun _ _ _ _ _ _ _ => rfl, ihb.1⟩
  | app f a ihf iha =>
    refine ⟨fun v he δ δ' hml hcl hs => ?_, trivial⟩
    cases f with
    | lam t b =>
      funext x y
      simp only [rel, hml, hcl, iha.1 v he.2 δ δ' hml hcl hs]
      rw [ihf.2 v.castSucc he.1 _ (Fin.snoc δ' _) (by simp [hml]) (by simp [hcl])
        (slotEquiv_snoc hs _)]
    | _ => rfl
  | _ => exact ⟨fun _ _ _ _ _ _ _ => rfl, trivial⟩

theorem rel_tyFree {n : Nat} (v : Fin n) (e : Expr ζ 0 n) (he : TyFree v e)
    (δ δ' : Fin n → Slot.{u} V) (hml : mlEnv δ = mlEnv δ') (hcl : clEnv δ = clEnv δ')
    (hs : ∀ w, w ≠ v → SlotEquiv (δ w) (δ' w)) : rel ε A D δ e = rel ε A D δ' e :=
  (rel_tyFree_aux ε A D e).1 v he δ δ' hml hcl hs

/-! ## Small types -/

/-- The types whose relation is a correspondence (`si` names the small inductive types). -/
def Small (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop) : {n : Nat} → Expr ζ 0 n → Prop
  | _, .var _ => True
  | n, .forallE t b => Small si t ∧ Small si b ∧ TyFree (Fin.last n) b
  | _, .ind η _ _ _ _ => si η
  | _, _ => False

/-! ## Related environments and the motive -/

/-- The displayed environment `δ` is related at `Γ`. -/
def EnvRel {n : Nat} (Γ : Ctx ζ 0 0 n) (δ : Fin n → Slot.{u} V) : Prop :=
  ∀ v, rel ε A D δ (Γ.get v) (δ v).ml (δ v).cl ∧ SlotOK (rel ε A D δ (Γ.get v)) (δ v)

/-- Metalean's value of a term in a displayed environment. -/
noncomputable abbrev dml {n : Nat} (δ : Fin n → Slot.{u} V) (e : Expr ζ 0 n) : ZFSet.{u} :=
  Expr.denote ε ν₀ (mlEnv δ) e

/-- con-leche's value of a term in a displayed environment. -/
noncomputable abbrev dcl {n : Nat} (δ : Fin n → Slot.{u} V) (e : Expr ζ 0 n) : V :=
  cden A (clEnv δ) e

/-- **The fundamental property of `Γ ⊢ e₁ ≡ e₂ : t`.** In every related environment: the two
sides have the same value in each model, the value is related at `t`, and, when `t` is a universe,
the two sides decode to the same relation, a correspondence for a small code. -/
def Valid (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop) {n : Nat} (Γ : Ctx ζ 0 0 n)
    (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  ∀ δ, EnvRel ε A D Γ δ →
    dml ε δ e₁ = dml ε δ e₂ ∧ dcl A δ e₁ = dcl A δ e₂ ∧
    rel ε A D δ t (dml ε δ e₁) (dcl A δ e₁) ∧
    ∀ k, rel ε A D δ t = univRel k →
      rel ε A D δ e₁ = rel ε A D δ e₂ ∧
      (Small si e₁ → Corr (dml ε δ e₁) (dcl A δ e₁) (rel ε A D δ e₁))

/-- Extending a related environment by a related value. -/
theorem EnvRel.snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {δ : Fin n → Slot.{u} V} (h : EnvRel ε A D Γ δ)
    {t : Expr ζ 0 n} {x : ZFSet.{u}} {y : V} {R : Rel.{u} V} (hxy : rel ε A D δ t x y)
    (hR : SlotOK (rel ε A D δ t) (Slot.of x y R)) :
    EnvRel ε A D (Γ.snoc t) (Fin.snoc δ (Slot.of x y R)) := by
  intro v
  cases v using Fin.lastCases with
  | last =>
    simp only [Ctx.get_last, rel_wk, Fin.snoc_last]
    exact ⟨hxy, hR⟩
  | cast v =>
    simp only [Ctx.get_snoc_castSucc, rel_wk, Fin.snoc_castSucc]
    exact h v

end CLB
