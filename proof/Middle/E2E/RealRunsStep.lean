import EraseProof.Relation.Inst
import Middle.E2E.RealRunsRec

/-!
# Runs of the source in steps

The evaluator `evalRC` runs a term with a free number in a literal, as long as no recursion is on this number. Here are rules to use it up to such a
recursion and to go on with an induction.

* `tail j e`: the term after `j` applications at the head of `e`, computed by `evalRC`. `Runs.of_tail`: `e` has the values of `tail j e`.
* `Runs.step`, `Runs.proj`, `Runs.ctor₄`: one application, a projection, a constructor with four arguments.
* `Closed`: a term that no substitution changes. `Runs.stepAt`: one application to an argument with a closed value, which can be a variable for the kernel.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Erasure EraseProof LcnfProof.Keq EraseProof.Nest EraseProof.ProgModel.Gen

variable {P : List ConstantInfo}

/-- The evaluator without conversions. -/
def ev (P : List ConstantInfo) (n : ℕ) : Lean.Expr → Option Lean.Expr := evalRC (srcEnv P) (fun _ _ _ => false) n

/-- One application. -/
theorem Runs.step {f a a' v A b : Lean.Expr} {x : Name} {bi : BinderInfo} (hs : shortB (srcEnv P) (.app f a) = false)
    (hf : Runs P f (.lam x A b bi)) (ha : Runs P a a') (hb : Runs P (b.instantiate1' a') v) : Runs P (.app f a) v :=
  fun C => .beta (not_short_of hs) (hf C) (ha C) (hb C)

/-- The term after `j` applications at the head, with fuel `n` for the function and the argument. -/
def tail (P : List ConstantInfo) (n : ℕ) : ℕ → Lean.Expr → Option Lean.Expr
  | 0, e => some e
  | j + 1, .app f a => if shortB (srcEnv P) (.app f a) then none else match ev P n f, ev P n a with
    | some (.lam _ _ b _), some a' => tail P n j (b.instantiate1' a')
    | _, _ => none
  | _ + 1, _ => none

theorem Runs.of_tail {n : ℕ} : ∀ {j : ℕ} {e e' v : Lean.Expr}, tail P n j e = some e' → Runs P e' v → Runs P e v
  | 0, _, _, _, h, hv => by cases h; exact hv
  | j + 1, .app f a, e', v, h, hv => by
    unfold tail at h
    split at h
    · cases h
    · rename_i hs
      split at h
      · rename_i x A b bi a' hf ha
        exact .step (by simpa using hs) (.of_eval hf) (.of_eval ha) (.of_tail h hv)
      · cases h
  | _ + 1, .bvar _, _, _, h, _ | _ + 1, .fvar _, _, _, h, _ | _ + 1, .mvar _, _, _, h, _ | _ + 1, .sort _, _, _, h, _
  | _ + 1, .const .., _, _, h, _ | _ + 1, .lam .., _, _, h, _ | _ + 1, .forallE .., _, _, h, _ | _ + 1, .letE .., _, _, h, _
  | _ + 1, .lit _, _, _, h, _ | _ + 1, .mdata .., _, _, h, _ | _ + 1, .proj .., _, _, h, _ => by cases h

/-- A projection of a constructor value. -/
theorem Runs.proj {S : Name} {i : ℕ} {e m a : Lean.Expr} {fs : List Lean.Expr} (he : Runs P e m) (hm : ctorView (srcEnv P) S m = some (0, fs))
    (hf : fs[i]? = some a) : Runs P (.proj S i e) a := fun C => .proj (he C) (ctorView_sound hm) hf

/-- A constructor with four arguments. -/
theorem Runs.ctor₄ {c : Name} {us : List Level}
    (hc : (match findDecl P c with | some (.ctorInfo cv) => 4 == cv.numParams + cv.numFields | _ => false) = true)
    {a₁ a₂ a₃ a₄ v₁ v₂ v₃ v₄ : Lean.Expr} (h₁ : Runs P a₁ v₁) (h₂ : Runs P a₂ v₂) (h₃ : Runs P a₃ v₃) (h₄ : Runs P a₄ v₄) :
    Runs P (.app (.app (.app (.app (.const c us) a₁) a₂) a₃) a₄) (.app (.app (.app (.app (.const c us) v₁) v₂) v₃) v₄) := fun C => by
  split at hc
  case h_2 => cases hc
  rename_i cv hc'
  have hn : 4 = cv.numParams + cv.numFields := by simpa using hc
  replace hc := hc'
  refine SrcEval.ctor (as := a₁ :: a₂ :: a₃ :: a₄ :: .nil) (vs := v₁ :: v₂ :: v₃ :: v₄ :: .nil) hc hn rfl (fun i a v h h' => ?_)
  rcases i with _ | _ | _ | _ | i <;> simp at h h' <;> subst h h'
  exacts [h₁ C, h₂ C, h₃ C, h₄ C]

/-! ## Closed terms -/

/-- No substitution and no lifting changes `e`. -/
structure Closed (e : Lean.Expr) : Prop where
  inst : ∀ a k, e.instantiate1' a k = e
  lift : ∀ s d, e.liftLooseBVars' s d = e

theorem Closed.of_lbv {e : Lean.Expr} (h : AbsFV.LBV 0 e) : Closed e :=
  ⟨fun a k => RelInst.inst_closed a (h.mono (Nat.zero_le k)), fun s _ => RelInst.lift_closed (h.mono (Nat.zero_le s))⟩

/-- `instantiate1'` for a closed argument, which is not lifted. The kernel evaluates it for an argument that is a variable. -/
def put (B : Lean.Expr) : Lean.Expr → ℕ → Lean.Expr
  | .bvar i, k => if i < k then .bvar i else if i = k then B else .bvar (i - 1)
  | .app f a, k => .app (put B f k) (put B a k)
  | .lam n t b bi, k => .lam n (put B t k) (put B b (k + 1)) bi
  | .forallE n t b bi, k => .forallE n (put B t k) (put B b (k + 1)) bi
  | .letE n t v b nd, k => .letE n (put B t k) (put B v k) (put B b (k + 1)) nd
  | .mdata d e, k => .mdata d (put B e k)
  | .proj S i e, k => .proj S i (put B e k)
  | e@(.sort _), _ | e@(.const ..), _ | e@(.lit _), _ | e@(.mvar _), _ | e@(.fvar _), _ => e

theorem Closed.put {B : Lean.Expr} (hB : Closed B) : ∀ (e : Lean.Expr) (k : ℕ), e.instantiate1' B k = put B e k
  | .bvar i, k => by simp only [Lean.Expr.instantiate1', KleeneReal.put, hB.lift]
  | .app f a, k => by simp only [Lean.Expr.instantiate1', KleeneReal.put, hB.put f k, hB.put a k]
  | .lam _ t b _, k | .forallE _ t b _, k => by simp only [Lean.Expr.instantiate1', KleeneReal.put, hB.put t k, hB.put b (k + 1)]
  | .letE _ t v b _, k => by simp only [Lean.Expr.instantiate1', KleeneReal.put, hB.put t k, hB.put v k, hB.put b (k + 1)]
  | .mdata _ e, k | .proj _ _ e, k => by simp only [Lean.Expr.instantiate1', KleeneReal.put, hB.put e k]
  | .sort _, _ | .const .., _ | .lit _, _ | .mvar _, _ | .fvar _, _ => rfl

/-- The body of the function `f` at the closed argument `B`. -/
def bodyAt (P : List ConstantInfo) (n : ℕ) (f B : Lean.Expr) : Option Lean.Expr := match ev P n f with
  | some (.lam _ _ b _) => some (put B b 0)
  | _ => none

/-- One application to an argument with a closed value. -/
theorem Runs.stepAt {n : ℕ} {f a B e v : Lean.Expr} (hs : shortB (srcEnv P) (.app f a) = false) (hB : Closed B) (hf : bodyAt P n f B = some e)
    (ha : Runs P a B) (he : Runs P e v) : Runs P (.app f a) v := by
  unfold bodyAt at hf
  split at hf
  · rename_i x A b bi h
    cases hf
    exact .step hs (.of_eval h) ha (by rw [hB.put]; exact he)
  · cases hf

end KleeneReal
