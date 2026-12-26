import EraseProof.Metatheory.NoConf
import EraseProof.Bridge.Apps
import EraseProof.Source.Defeq

/-!
# Why Lean 4.37's `Quot` is not in the typed environment

Lean 4.37 declares `Quot : {α : Sort u} → (α → α → Prop) → Sort u`. Metalean's rule for the quotient type (`Defeq.quotDF`) gives it
the sort `max 1 u`. `ProgEnv.quot` asks `ConstTyped` for each of the four constants, that is, that Metalean's term has the
translation of Lean's declared type. For `Quot` this would make the levels `u` and `max 1 u` equal, which is false at `u = 0`:
`not_constTyped_quot`. So no `ProgEnv` holds the four constants as Lean 4.37 declares them, and no generator and no fuel can
change this. `stepQuot` (`EnvQuot.lean`) is the generator's step; it succeeds where `Quot` is declared at `Sort (max 1 u)`.

Counterpart: none.
-/

open Metalean

namespace EraseProof

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The level `u` is not `max 1 u`. -/
theorem max_one_param_ne {ℓ : Nat} (i : Param ℓ) : Level.max .one (.param i) ≠ (.param i : Level ℓ) := by
  intro h
  have h' : (Level.max .one (.param i) : Level ℓ) ≤ .param i := le_of_eq h
  have := h' (fun _ => 0)
  exact absurd (show (1 : Nat) ≤ 0 from this) (by decide)

/-- The translation of a sort is the sort at the translated level. -/
theorem trM_sort_level {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {u : Lean.Level}
    {X : Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.sort u) X) : ∃ l, TrLevel lps u = some l ∧ X = .sort l := by
  generalize hX : Lean.Expr.sort u = Y at h
  cases h with
  | sort hl => cases hX; exact ⟨_, hl, rfl⟩
  | special => exact absurd hX (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hX

/-- Metalean's term of `Quot` does not have the type `A → D → Sort u`. -/
theorem not_quotTerm_typed (hE : EnvWF E) {ℓ : Nat} {i : Param ℓ} {η : Head ζ .quot} {eqHead : Head ζ (.inductive Metalean.Eq.sig)}
    {t₀ A : Expr ζ ℓ 0} {D : Expr ζ ℓ 1} (hq : Frontend.quotTerm η eqHead .type [.param i] = .ok t₀) :
    ¬ E[.nil] ⊢ t₀.wkClosed : .forallE A (.forallE D (.sort (.param i))) := by
  cases hq
  intro h
  have ctxWF_nil : E[(.nil : Ctx ζ ℓ 0 0)] ⊢ ok := .nil
  obtain ⟨T₁, ⟨_, hA⟩, h₁, e₁⟩ := Defeq.lam_inv h
  have hΓ₁ : E[Ctx.nil.snoc _] ⊢ ok := .snoc ctxWF_nil ⟨_, hA⟩
  obtain ⟨T₂, ⟨_, hD⟩, h₂, e₂⟩ := Defeq.lam_inv h₁
  have hΓ₂ : E[(Ctx.nil.snoc _).snoc _] ⊢ ok := .snoc hΓ₁ ⟨_, hD⟩
  have e₃ := Defeq.quot_inv h₂
  have f₁ := (TypeEq.forallE_inj hE ctxWF_nil e₁).2.2
  have f₂ := (TypeEq.forallE_inj hE hΓ₁ (f₁.trans e₂)).2.2
  exact max_one_param_ne i (TypeEq.sort_inj hE hΓ₂ (f₂.trans e₃)).symm

/-- `not_constTyped_quot` with the data of the constant as arguments. -/
theorem not_quot_typed (hE : EnvWF E) {c u x y : Lean.Name} {D : Lean.Expr} {bi bi' : Lean.BinderInfo}
    {η : Head ζ .quot} (hB : B c = some (.quot η .type)) {T t₀ : Expr ζ [u].length 0}
    (hT : TrM E B [u] .nil [] (.forallE x (.sort (.param u)) (.forallE y D (.sort (.param u)) bi') bi) T)
    (ht₀ : TrM E B [u] .nil [] (.const c [.param u]) t₀) : ¬ E[.nil] ⊢ t₀ : T := by
  obtain ⟨A, b, rfl, -, hb⟩ := SrcDefeq.trM_forallE_inv hT
  obtain ⟨D', c', rfl, -, hc⟩ := SrcDefeq.trM_forallE_inv hb
  obtain ⟨l, hl, rfl⟩ := trM_sort_level hc
  obtain ⟨bs, hlen, -, hs⟩ := TrM.special_inv (bs := []) hB rfl ht₀
  obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen.symm
  cases hs with
  | quotEta hls _ hq =>
    rw [List.mapM_cons, hl] at hls
    cases hls
    have hl' := hl
    simp only [TrLevel, Option.map_eq_some_iff] at hl'
    obtain ⟨i, -, rfl⟩ := hl'
    exact not_quotTerm_typed hE hq

/-- **The obstacle at `Quot`**: the constant with Lean's type `∀ α : Sort u, D → Sort u` is not typed in Metalean. -/
theorem not_constTyped_quot (hE : EnvWF E) {q : Lean.QuotVal} {u x y : Lean.Name} {D : Lean.Expr} {bi bi' : Lean.BinderInfo}
    (hl : q.levelParams = [u])
    (ht : q.type = .forallE x (.sort (.param u)) (.forallE y D (.sort (.param u)) bi') bi)
    {η : Head ζ .quot} (hB : B q.name = some (.quot η .type)) : ¬ ConstTyped E B (.quotInfo q) := by
  obtain ⟨⟨c, lps, ty⟩, k⟩ := q
  cases hl
  cases ht
  rintro ⟨T, t₀, hT, ht₀, h⟩
  exact not_quot_typed hE hB hT ht₀ h

/-- Lean's declaration of `Quot` meets the premises of `not_constTyped_quot`. -/
def quotData : Lean.MetaM Bool := do
  match (← Lean.getEnv).find? ``Quot with
  | some (.quotInfo q) =>
    match q.levelParams, q.type with
    | [u], .forallE _ (.sort (.param v)) (.forallE _ _ (.sort (.param w)) _) _ => return u == v && u == w
    | _, _ => return false
  | _ => return false

/-- info: true -/
#guard_msgs in
#eval quotData

end EraseProof
