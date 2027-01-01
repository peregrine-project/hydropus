import NaturalModel.Er.Gen.Self
import NaturalModel.Er.Gen.CheckG
import EraseProof.Core.StepsCasesCase

/-!
# The walk is sound

If `walk` accepts a Lean term `e` and a λ□ term `tb` at the zero pattern of the level arguments `us`, then the kernel
term of `e` at `us` has the erasure `tb` (without binder names) in the general relation.

`Node`: the state of a walk. The source stands in a context `Γ₀` with level parameters; `us` and the substitution `τ`
take it to the context `C` of the relation. The proof of the main theorem is by induction on the fuel.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an)

variable {ζ : Sigs}

/-! ## Levels -/

theorem fin_eval_max (x y : Nat) : Nat.max x y = 0 ↔ x = 0 ∧ y = 0 := by
  show max x y = 0 ↔ _
  omega

/-- **`zAt` decides whether the level is `0` at the level arguments `us`.** -/
theorem zAt_iff {lps : List Name} {p : List Bool} {us : Fin lps.length → Metalean.Level 0}
    (hp : ∀ i, p.getD i.val false = zpat us i) : ∀ {u : Level} {l : Metalean.Level lps.length},
    TrLevel lps u = some l → (zAt lps p u = true ↔ (l{us}).eval ν0 = 0)
  | .zero, l, h => by cases h; simp [zAt]
  | .succ u, l, h => by
    simp only [TrLevel, Option.map_eq_some_iff] at h
    obtain ⟨l₀, -, rfl⟩ := h
    simp [zAt]
  | .max a b, l, h => by
    simp only [TrLevel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [zAt, Bool.and_eq_true, zAt_iff hp ha, zAt_iff hp hb]
    simp
  | .imax a b, l, h => by
    simp only [TrLevel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [zAt, zAt_iff hp hb]
    simp only [Metalean.Level.inst_imax, Metalean.Level.eval_imax]
    unfold Nat.imax
    split
    · simp [*]
    · simp [*]
  | .param n, l, h => by
    simp only [TrLevel, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp only [zAt, hi, hp i, zpat, decide_eq_true_eq]
    simp
  | .mvar _, l, h => by cases h

/-! ## Arities -/

theorem synArity_of_pi {ℓ : Nat} {n k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {u : Metalean.Level ℓ} :
    SynArity (Ctx.pi (.sort u) Δ) := synArity_pi Δ (.sort u)

theorem SynArity.inst {ℓ : Nat} (us : Fin ℓ → Metalean.Level 0) {n : Nat} {T : Metalean.Expr ζ ℓ n}
    (h : SynArity T) : ∀ {m : Nat} (τ : Subst ζ 0 n m), SynArity ((T{us}).subst τ) := by
  induction h with
  | sort u => intro m τ; exact .sort _
  | forallE A _ ih => intro m τ; exact .forallE _ (ih τ.lift)

/-- An equation of types at level arguments. -/
theorem typeEq_instL {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {T T' : Metalean.Expr ζ ℓ n}
    (us : Fin ℓ → Metalean.Level 0) (h : E[Γ] ⊢ T ≡ T' typ) : E[Γ{us}] ⊢ T{us} ≡ T'{us} typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨u, h⟩ := h
    exact TypeEq.ofDefEq (u := u{us}) (h.instLevel us)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An arity stays one under level arguments and a substitution. -/
theorem IsArity.inst {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ 0 0 m} {T : Metalean.Expr ζ ℓ n}
    {us : Fin ℓ → Metalean.Level 0} {τ : Subst ζ 0 n m} (hτ : SubstWF E Γ{us} Δ τ) (h : IsArity E Γ T) :
    IsArity E Δ ((T{us}).subst τ) := by
  obtain ⟨k, Θ, u, hT⟩ := h
  have h2 := TypeEq.substitution hτ (typeEq_instL us hT)
  obtain ⟨l, hl⟩ := h2.right
  exact isArity_typeEq h2 (isArity_of_syn hl (SynArity.inst us (synArity_pi Θ (.sort u)) τ))

/-! ## The state of a walk -/

section node

variable {R : Option (Rc ζ)} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name}

/-- The kernel term at the level arguments `us` and the substitution `τ`. -/
abbrev tm {ℓ : Nat} (us : Fin ℓ → Metalean.Level 0) {n₀ n : Nat} (τ : Subst ζ 0 n₀ n) (t : Metalean.Expr ζ ℓ n₀) :
    Metalean.Expr ζ 0 n := (t{us}).subst τ

/-- **The state of a walk.** `R`: the recursive definition below which the walk is. -/
structure Node (E : Env ζ) (B : Binds ζ) (R : Option (Rc ζ)) {lps : List Name} (us : Fin lps.length → Metalean.Level 0) {m n₀ n : Nat}
    (Γ₀ : Ctx ζ lps.length 0 n₀) (Δ₀ : MLCtx ζ lps.length n₀) (τ : Subst ζ 0 n₀ n) (C : Cx ζ (Lab ζ) m n)
    (ls : List Local) (xs : List Slot) (k : Nat) : Prop where
  ok₀ : E[Γ₀] ⊢ ok
  loc : LocalsOK E B lps Γ₀ Δ₀ ls
  nobv : ∀ i, Δ₀.findB i = none
  fresh : ∀ j, k ≤ j → Δ₀.findF (fv j) = none
  wfC : E[C.Γ] ⊢ ok
  sub: SubstWF E Γ₀{us} C.Γ τ
  len : xs.length = m
  /-- A free variable in the scope and the variable of the scope have one value, and it has the tag of the variable. -/
  scope : ∀ (i : Nat) (x : FVarId) (g : SlotTag), xs[i]? = some (some (x, g)) → ∃ (v : Fin m)
    (t : Metalean.Expr ζ lps.length n₀), v.val + i + 1 = m ∧ Δ₀.findF x = some t ∧ C.s v = tm us τ t ∧ C.mk v = none ∧
      TagOK E B R C g (tm us τ t)
  cover : C.Cover
  self : SelfOK E R C

theorem fv_inj {j k : Nat} (h : fv j = fv k) : j = k := by cases h; rfl

theorem fv_beq {j k : Nat} (h : j ≠ k) : (fv j == fv k) = false := by
  rcases Bool.eq_false_or_eq_true (fv j == fv k) with h' | h'
  · exact absurd (fv_inj ((fvarId_beq_iff _ _).mp h')) h
  · exact h'

variable {us : Fin lps.length → Metalean.Level 0} {m n₀ n : Nat} {Γ₀ : Ctx ζ lps.length 0 n₀}
  {Δ₀ : MLCtx ζ lps.length n₀} {τ : Subst ζ 0 n₀ n} {C : Cx ζ (Lab ζ) m n} {ls : List Local}
  {xs : List Slot} {k : Nat}

theorem Node.defeq (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {a b T : Metalean.Expr ζ lps.length n₀}
    (ha : E[Γ₀] ⊢ a ≡ b : T) : E[C.Γ] ⊢ tm us τ a ≡ tm us τ b : tm us τ T := (ha.instLevel us).substitution h.sub

/-- Under a `λ`. -/
theorem Node.push (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {x : Name} {A : Expr} {A' : Metalean.Expr ζ lps.length n₀}
    (hA : TrM E B lps Γ₀ Δ₀ A A') (hA' : E[Γ₀] ⊢ A' typ) :
    Node E B R us (Γ₀.snoc A') (Δ₀.pushLam (some (fv k))) τ.lift (C.ext (tm us τ A')) (⟨fv k, x, A, none⟩ :: ls)
      (some (fv k, ⟨.no, none⟩) :: xs) (k + 1) := by
  have hx := h.fresh k (Nat.le_refl k)
  obtain ⟨u, hu⟩ := hA'
  refine ⟨.snoc h.ok₀ ⟨u, hu⟩, h.loc.pushFVar hx hA ⟨u, hu⟩ h.ok₀, fun i => ?_, fun j hj => ?_,
    .snoc h.wfC ⟨_, h.defeq hu⟩, SubstWF.lift ⟨_, hu.instLevel us⟩ h.sub, by simp [h.len], fun i y g hy => ?_,
    h.cover.ext _, h.self.ext h.wfC _⟩
  · simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, h.nobv i]
  · simp [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, fv_beq (show k ≠ j by omega), h.fresh j (by omega)]
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      refine ⟨Fin.last m, .var (Fin.last n₀), by simp, ?_, ?_, ?_, .base (.inl rfl)⟩
      · simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]
      · show C.s.lift (Fin.last m) = τ.lift (Fin.last n₀)
        rw [Subst.lift_last, Subst.lift_last]
      · simp [Cx.ext]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hy
      obtain ⟨v, t, hv, ht, hs, hm, hg⟩ := h.scope i y g hy
      have e : tm us τ.lift t.wk = (tm us τ t).wk := by
        simp only [tm]
        rw [← Metalean.Expr.wk_subst_lift]
        simp [Metalean.Expr.wk]
      refine ⟨v.castSucc, t.wk, by simp; omega, ?_, ?_, ?_, e ▸ hg.ext h.wfC _⟩
      · simp [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, MLCtx.findF_ne hx ht, ht]
      · show C.s.lift v.castSucc = _
        rw [Subst.lift_castSucc, hs, e]
      · simp [Cx.ext, hm]

/-- Under a `let`. -/
theorem Node.pushLet (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {x : Name} {T v : Expr}
    {T' v' : Metalean.Expr ζ lps.length n₀} (hT : TrM E B lps Γ₀ Δ₀ T T') (hv : TrM E B lps Γ₀ Δ₀ v v')
    (hvT : E[Γ₀] ⊢ v' : T') {g : Tag} (hg : BaseOK E R C g (tm us τ v')) :
    Node E B R us Γ₀ ((some (fv k), .vlet v') :: Δ₀) τ (C.letv (tm us τ v')) (⟨fv k, x, T, some v⟩ :: ls)
      (some (fv k, ⟨g, none⟩) :: xs) (k + 1) := by
  have hx := h.fresh k (Nat.le_refl k)
  refine ⟨h.ok₀, h.loc.pushLet hx hT hv hvT, fun i => ?_, fun j hj => ?_, h.wfC, h.sub, by simp [h.len],
    fun i y g' hy => ?_, h.cover.letv _, h.self.letv _⟩
  · simpa [MLCtx.findB] using h.nobv i
  · simp [MLCtx.findF, fv_beq (show k ≠ j by omega), h.fresh j (by omega)]
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      refine ⟨Fin.last m, v', by simp, ?_, ?_, ?_, .base (hg.letv _)⟩
      · simp [MLCtx.findF, MLDecl.denote]
      · exact Subst.extend_last ..
      · exact Fin.snoc_last (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _
    | succ i =>
      simp only [List.getElem?_cons_succ] at hy
      obtain ⟨w, t, hw, ht, hs, hm, hg'⟩ := h.scope i y g' hy
      refine ⟨w.castSucc, t, by simp; omega, ?_, ?_, ?_, hg'.letv _⟩
      · simp [MLCtx.findF, MLCtx.findF_ne hx ht, ht]
      · exact (Subst.extend_castSucc ..).trans hs
      · exact (Fin.snoc_castSucc (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _ _).trans hm

end node

end NaturalModel.E4.Gen
