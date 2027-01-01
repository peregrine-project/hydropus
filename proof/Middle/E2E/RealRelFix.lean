import Middle.E2E.RealRelRules

/-!
# Recursion on a measure in ℕ, as Lean compiles it

Lean compiles `termination_by` with a measure in ℕ to `WellFounded.Nat.fix h F x := go h F (eager (h x + 1)) x _`, and `go` is `Nat.rec` on the fuel, with functions of `x` and of
a proof of `h x < fuel` as values. **`Ev.natFixGo`**: if the functional takes a representation of `x` and of the function at the smaller arguments to one of the value at
`x`, then the source of `go` at any fuel `n` represents `WellFounded.Nat.fix h F` at all `x` with `h x < n`. The proofs in the program are any values.

`compiled_decide` does not use this rule: it replaces the recursion by one on fuel before (`Trans.addFuel`), since the check of the class refuses `WellFounded.Nat.fix`.
-/

set_option autoImplicit false
set_option linter.auxLemma false -- the source of `go` has the name `WellFounded.Nat.fix._proof_1`

namespace KleeneReal
open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq
open LcnfProof.Init.HOpInv (lbvB)

universe u v
variable {P : List ConstantInfo} {α : Sort u} {C : α → Sort v}

open Meta Elab Term in
/-- The body of `WellFounded.Nat.fix.go` below its five abstractions, at two levels: the term that Lean has. -/
def fixGoE : Level → Level → Lean.Expr := by_elab do
  let d ← getConstInfoDefn ``WellFounded.Nat.fix.go
  let [a, b] := d.levelParams | throwError "two levels expected"
  let level := Lean.mkConst ``Level
  withLocalDeclsDND #[(`a, level), (`b, level)] fun xs => do
    let e := toExpr (d.value.getNumHeadLambdas.fold (fun _ _ (e : Lean.Expr) => e.bindingBody!) d.value)
    mkLambdaFVars xs (e.replace fun t => if t == toExpr (Level.param a) then some xs[0]! else if t == toExpr (Level.param b) then some xs[1]! else none)

/-- In the step of `go`, the function that the functional gets for the smaller arguments: `fun y hy => ih y _`. -/
def fixGoG (l k : Level) : Lean.Expr := (fixGoE l k).appFn!.appArg!.bindingBody!.bindingBody!.bindingBody!.bindingBody!.appArg!

/-- What `Ev.natFixGo` computes on the declarations. -/
structure FixDecls (P : List ConstantInfo) : Prop extends NatDecls P where
  fixGo : ∀ l k, DefIs P ``WellFounded.Nat.fix.go (l :: k :: .nil) 4 (fixGoE l k)
  fixAr : specialArity (srcEnv P) ``WellFounded.Nat.fix.go = none ∧ specialArity (srcEnv P) ``WellFounded.Nat.fix._proof_1 = none
  less : ∀ l, congHeadB (srcEnv P) (.const ``WellFounded.Nat.fix._proof_1 (l :: .nil)) = true

/-- `w` is the function `go` at the fuel `n`: it gives `f x` at each `x` with `h x < n` and any proof. -/
def GoR (E : Rep P α) (A : ∀ x, Rep P (C x)) (h : α → ℕ) (f : ∀ x, C x) (n : ℕ) (w : Lean.Expr) : Prop :=
  Val P w ∧ ∀ a a' x, Runs P a a' → E.R a' x → h x < n → ∀ p p', Runs P p p' → Val P p' → Ev (.app (.app w a) p) (A x) (f x)

/-- The functional with the code `vF` is `F`. Its second argument `g` is any value that represents the function at the smaller arguments. -/
def FixOK (E : Rep P α) (A : ∀ x, Rep P (C x)) (h : α → ℕ) (F : ∀ x, (∀ y, InvImage (· < ·) h y x → C y) → C x) (vF : Lean.Expr) : Prop :=
  Val P vF ∧ ∀ a x, E.R a x → ∀ g d, Val P g →
    (∀ b b' y, Runs P b b' → E.R b' y → ∀ (hy : h y < h x) q q', Runs P q q' → Val P q' → Ev (.app (.app g b) q) (A y) (d y hy)) →
    Ev (.app (.app vF a) g) (A x) (F x d)

/-- **The source of `go` represents the recursion.** -/
theorem Ev.natFixGo (D : FixDecls P) (E : Rep P α) (A : ∀ x, Rep P (C x)) {h : α → ℕ} {F : ∀ x, (∀ y, InvImage (· < ·) h y x → C y) → C x}
    (l k : Level) {T M H G m vT vM vH vF w : Lean.Expr} {n : ℕ} (hT : Runs P T vT) (vT' : Val P vT) (hM : Runs P M vM) (vM' : Val P vM)
    (hH : Runs P H vH) (vH' : Val P vH) (hG : Runs P G vF) (hF : FixOK E A h F vF) (hm : Runs P m w) (hw : IsNum w n) :
    ∃ v, Runs P (.app (.app (.app (.app (.app (.const ``WellFounded.Nat.fix.go (l :: k :: .nil)) T) M) H) G) m) v ∧ GoR E A h (WellFounded.Nat.fix h F) n v := by
  have hw' := hw.val D.ctors
  have hws : EnvOK P (vT :: vM :: vH :: vF :: w :: .nil) := ((((EnvOK.nil.cons hw').cons hF.1).cons vH').cons vM').cons vT'
  have hρ : EnvOK P (w :: vF :: vH :: vM :: vT :: .nil) := ((((EnvOK.nil.cons vT').cons vM').cons vH').cons hF.1).cons hw'
  suffices key : ∃ v, Runs P (sub (w :: vF :: vH :: vM :: vT :: .nil) 0 (fixGoE l k)) v ∧ GoR E A h (WellFounded.Nat.fix h F) n v by
    obtain ⟨v, hv, r⟩ := key
    exact ⟨v, .defAt (as := M :: H :: G :: m :: .nil) (ws := vM :: vH :: vF :: w :: .nil) D.fixAr.1 (D.fixGo l k)
      (.cons hT (.cons hM (.cons hH (.cons hG (.cons hm .nil))))) hws hv, r⟩
  refine Runs.natRecR D.recB (.imax l k :: .nil) _ (.lam _ _ _ _) (.lam _ _ _ _) (.lam _ _ _ _) (.lam _ _ _ _)
    (fun n v => GoR E A h (WellFounded.Nat.fix h F) n v)
    ⟨_, .lam _ _ _ _, .clo hρ rfl, fun _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩ (fun j c r hc hr => ?_) hw hw'.run
  have hc' := hc.val D.ctors
  have hρ₂ := (hρ.cons hc').cons hr.1
  refine ⟨_, .appClo (hρ.cons hc') Free.lam₂ (.appClo hρ Free.lam (.lam _ _ _ _) hc'.run hc' (.lam _ _ _ _)) hr.1.run hr.1 (.lam _ _ _ _), .clo hρ₂ rfl,
    fun a a' x ha hx hlt p p' hp hp' => ?_⟩
  have ha' := E.val hx
  have hρ₄ := (hρ₂.cons ha').cons hp'
  obtain ⟨v, hv, rep⟩ := hF.2 a' x hx (sub (p' :: a' :: r :: c :: w :: vF :: vH :: vM :: vT :: .nil) 0 (fixGoG l k)) (fun y _ => WellFounded.Nat.fix h F y) (.clo hρ₄ rfl) fun b b' y hb hy hlt' q q' hq hq' => by
    have hb' := E.val hy
    have less := Runs.atomAt (D.less l) D.fixAr.2 (as := vT :: vH :: c :: a' :: p' :: b' :: q' :: .nil)
      (.cons vT'.run (.cons vH'.run (.cons hc'.run (.cons ha'.run (.cons hp'.run (.cons hb'.run (.cons hq'.run .nil)))))))
      ((((((EnvOK.nil.cons hq').cons hb').cons hp').cons ha').cons hc').cons vH' |>.cons vT')
    obtain ⟨v, hv, rep⟩ := hr.2 b' b' y hb'.run hy (by omega) _ _ less.1 less.2
    exact ⟨v, .appClo (hρ₄.cons hb') Free.lam₂ (.appClo hρ₄ Free.lam (.lam _ _ _ _) hb hb' (.lam _ _ _ _)) hq hq' hv, rep⟩
  exact ⟨v, .appClo (hρ₂.cons ha') Free.lam₂ (.appClo hρ₂ Free.lam (.lam _ _ _ _) ha ha' (.lam _ _ _ _)) hp hp' hv,
    by rw [WellFounded.Nat.fix_eq]; exact rep⟩

end KleeneReal
