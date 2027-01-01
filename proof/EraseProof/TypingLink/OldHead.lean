import Metalean.Normalisation.Fundamental
import Metalean.Normalisation.Coherence
import Metalean.NormalForm.Determinism
import NaturalModel.CanEnvL

/-!
# A type of the older environment is not the inductive type of the next block

`Defeq` has no syntactic conversion rule, so a term over the older heads might be convertible to `ind here` by a chain of steps through
new terms. It is not: head reduction of an old term gives old terms (`step_old`), every typed term has a normal form, and convertible
terms have the same one (`Metalean/Normalisation/`).
-/

set_option autoImplicit false

namespace TypingLink

open CategoryTheory
open Metalean Metalean.Normalisation

variable {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}

/-- `e` is a term over the older heads. -/
def Old (pre : E₀.as ⟶ E.as) {ℓ n : Nat} (e : Expr ζ ℓ n) : Prop := ∃ e₀ : Expr ζ₀ ℓ n, e₀.map pre.sigs = e

theorem isStructure_old (pre : E₀.as ⟶ E.as) {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : (E.get (η.map pre.sigs)).block.IsStructure s c) : (E₀.get η).block.IsStructure s c := by
  have e : (E.get (η.map pre.sigs)).block = (E₀.get η).block.map pre.sigs := by
    rw [Env.get_map pre, Entry.block_map]
  rw [e] at h
  exact ⟨h.sort_unique, h.ctor_unique, h.no_indices, h.no_recursive, ((E₀.get η).block.largeElim_map pre.sigs).mp h.largeElim⟩

/-- The right side of ι is old if its parts are. -/
theorem iota_old (pre : E₀.as ⟶ E.as) {ℓ n : Nat} {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (u : Level ℓ) (ps : Fin ι.nparams → Expr ζ₀ ℓ n) (ms : Fin ι.nsorts → Expr ζ₀ ℓ n)
    (cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ ℓ n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hf : ∀ i, Old pre (fs i)) (hr : ∀ i, Old pre (rs i)) :
    Old pre ((E.get (η.map pre.sigs)).block.iotaRhs (η.map pre.sigs) ls u (fun p => (ps p).map pre.sigs)
      (fun t => (ms t).map pre.sigs) (fun t j => (cs t j).map pre.sigs) s c fs rs) := by
  choose fs₀ hf using hf
  choose rs₀ hr using hr
  obtain rfl := funext hf
  obtain rfl := funext hr
  refine ⟨(E₀.get η).block.iotaRhs η ls u ps ms cs s c fs₀ rs₀, ?_⟩
  rw [Inductive.iotaRhs_map, Env.get_map pre, Entry.block_map]

/-- **A head step of an old term gives an old term.** -/
theorem step_old (pre : E₀.as ⟶ E.as) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b : Expr ζ ℓ n} (h : Step E Γ a b) :
    ∀ a₀ : Expr ζ₀ ℓ n, a₀.map pre.sigs = a → Old pre b := by
  match h with
  | .beta =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    obtain ⟨hf, rfl⟩ := Expr.app.inj h
    rename_i f a
    cases f <;> simp only [Expr.map, reduceCtorEq] at hf
    obtain ⟨-, rfl⟩ := Expr.lam.inj hf
    exact ⟨Expr.inst _ _, Expr.map_inst ..⟩
  | .zeta =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    cases h
    exact ⟨Expr.inst _ _, Expr.map_inst ..⟩
  | .delta (ls := ls) =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    rename_i η _
    cases h
    refine ⟨Expr.wkClosed (n := n) ((E₀.get η).defValue{ls}), ?_⟩
    rw [Env.get_map pre, Expr.map_wkClosed, Expr.map_instL]
    generalize E₀.get η = x
    cases x; rfl
  | .app h' =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    rename_i a
    obtain ⟨hf, rfl⟩ := Expr.app.inj h
    obtain ⟨f', rfl⟩ := step_old pre h' _ hf
    exact ⟨.app f' a, rfl⟩
  | .quotLift h' =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    rename_i η u v α r β f p _
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h9⟩ := Expr.quotLift.inj h
    obtain ⟨a', rfl⟩ := step_old pre h' _ h9
    exact ⟨.quotLift η u v α r β f p a', rfl⟩
  | .quotIota =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    rename_i f _ m
    obtain ⟨-, -, -, -, -, -, rfl, -, h9⟩ := Expr.quotLift.inj h
    cases m <;> simp only [Expr.map, reduceCtorEq] at h9
    rename_i a
    obtain ⟨-, -, -, -, rfl⟩ := Expr.quotMk.inj h9
    exact ⟨.app f a, rfl⟩
  | .recr (s := s) (ls := ls) (u := u) _ h' =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    rename_i η _ _ _ ps ms mins is m
    generalize hm : m.map pre.sigs = m' at h
    cases h
    obtain ⟨a', rfl⟩ := step_old pre h' _ hm
    exact ⟨.recr η s ls u ps ms mins is a', rfl⟩
  | .iota _ =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    rename_i m
    generalize hm : m.map pre.sigs = m' at h
    cases h
    cases m <;> simp only [Expr.map, reduceCtorEq] at hm
    simp only [Expr.ctor.injEq] at hm
    obtain ⟨rfl, -, h1, h2, -, -, h3, h4⟩ := hm
    cases eq_of_heq h1
    cases eq_of_heq h2
    cases eq_of_heq h3
    cases eq_of_heq h4
    exact iota_old pre _ _ _ _ _ _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
  | .eta hs _ _ _ | .proofStruct hs _ =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    cases h
    exact iota_old pre _ _ _ _ _ _ _ _
      (fun f => ⟨_, Env.IsStructure.projTerm_map pre (isStructure_old pre hs) _ _ f _⟩) hs.no_recursive.elim
  | .transport _ hs _ _ _ =>
    intro a₀ h
    cases a₀ <;> simp only [Expr.map, reduceCtorEq] at h
    cases h
    exact iota_old pre _ _ _ _ _ _ _ _ hs.fields.elim hs.recursive.elim

theorem reduces_old (pre : E₀.as ⟶ E.as) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b A : Expr ζ ℓ n} (h : HeadReduces E Γ a b A)
    (ha : Old pre a) : Old pre b := by
  match h with
  | .refl _ _ => exact ha
  | .step h₁ _ h₂ =>
    obtain ⟨a₀, h₀⟩ := ha
    exact reduces_old pre h₂ (step_old pre h₁ a₀ h₀)

/-- Convertible types have the same normal form. -/
theorem normal_typeEq (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {a b : Expr ζ ℓ n} (h : E[Γ] ⊢ a ≡ b typ) :
    ∃ x u v, Normalises E Γ a x (.sort u) ∧ Normalises E Γ b x (.sort v) := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨u, h⟩ := h
    obtain ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ h.left
    obtain ⟨y, hy⟩ := (validity hE ℓ).total hE hΓ h.right
    exact ⟨x, u, u, hx, Normalises.eq_of_defeq hE hΓ h hx hy ▸ hy⟩
  | trans _ _ h₁ h₂ =>
    obtain ⟨x, u, v, hx, hy⟩ := h₁
    obtain ⟨x', u', v', hx', hy'⟩ := h₂
    have e := Normalises.eq_of_defeq hE hΓ hy.typed hy hx'
    exact ⟨x, u, v', hx, e ▸ hy'⟩

/-- **An old type that is convertible to an inductive type is convertible to one with an old head.** -/
theorem ind_old (hE : EnvWF E) (pre : E₀.as ⟶ E.as) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {a : Expr ζ ℓ n} (ha : Old pre a)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} (h : E[Γ] ⊢ a ≡ .ind η s ls ps is typ) :
    ∃ η₀ : Head ζ₀ (.inductive ι), η₀.map pre.sigs = η := by
  obtain ⟨x, u, v, hx, hy⟩ := normal_typeEq hE hΓ h
  obtain ⟨-, ps', is', rfl⟩ := hy.ind_inv
  obtain ⟨b, hr, hc⟩ := hx.type_inv
  obtain ⟨b₀, rfl⟩ := reduces_old pre hr ha
  generalize hb : b₀.map pre.sigs = b at hc
  cases hc with
  | ind =>
    obtain ⟨η₀, -, -, -, h⟩ := NaturalModel.Can.expr_map_ind_inv pre.sigs b₀ _ _ _ _ _ hb
    exact ⟨η₀, h⟩

end TypingLink
