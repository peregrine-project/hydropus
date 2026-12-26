import Pipeline.Spec.RiskInv

/-!
# Every erasure of a literal evaluates to its encoding

`erasesM_case_lit`: from an arbitrary `ErasesM` derivation of a literal `k`, the λ□ term evaluates
to `enc k`. `ErasesM.lit_inv` and `erasesM_app2_inv` (an erasure of a binary application of a plain
constant is the axiom applied to erasures of the arguments) reduce the derivation to the erasures
the eraser emits, and the lemmas of `Pipeline/Spec/Risk.lean` evaluate them.

Its hypotheses on the environment:
* `TablePlain σ`: the constants of `kernelOps` are plain in `σ` (`PlainC`);
* `NatNotErasable E B lps`: no term built from literals and table constants is erasable;
* `Nat.add` and `Nat.shiftLeft` are axioms of the λ□ environment.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N

namespace Pipeline.Spec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- Terms built from literals and constants of the kernel table by application. -/
inductive NatExpr : Lean.Expr → Prop
  | lit (k : Nat) : NatExpr (.lit (.natVal k))
  | const {c : Name} {op : NatOp} (us : List Level) : kernelOp? c = some op → NatExpr (.const c us)
  | app {f a : Lean.Expr} : NatExpr f → NatExpr a → NatExpr (.app f a)

/-- No term built from literals and table constants is erasable. -/
def NatNotErasable (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) : Prop :=
  ∀ e, NatExpr e → ¬ ErasableS E B lps .nil List.nil e

/-- The constants of the kernel table are plain in `σ`. -/
def TablePlain (σ : EvalEnv) : Prop := ∀ c op, kernelOp? c = some op → PlainC σ c

theorem findFix_nil (y : FVarId) :
    MLCtx.findFix (List.nil : MLCtx ζ lps.length 0) y = none := rfl

/-- **The erasure of a binary application of a plain constant** that is not erasable at any of its
three heads: the axiom applied to erasures of the arguments. -/
theorem erasesM_app2_inv {c : Name} {us : List Level} {a b : Lean.Expr} {tb : LBTerm}
    (hP : PlainC σ c) (hne : ¬ ErasableS E B lps .nil List.nil (mkApp2 (.const c us) a b))
    (hne1 : ¬ ErasableS E B lps .nil List.nil (.app (.const c us) a))
    (hne0 : ¬ ErasableS E B lps .nil List.nil (.const c us))
    (h : ErasesM E B lps σ .nil List.nil (mkApp2 (.const c us) a b) tb) :
    ∃ a' b', tb = app2K c a' b' ∧ ErasesM E B lps σ .nil List.nil a a' ∧
      ErasesM E B lps σ .nil List.nil b b' := by
  rcases ErasesM.plain_inv hP rfl findFix_nil h with ⟨-, hb⟩ | ⟨f, x, f', x', he, rfl, hf, hx⟩ |
    ⟨_, he, -⟩
  · exact absurd hb hne
  · cases he
    rcases ErasesM.plain_inv hP rfl findFix_nil hf with ⟨-, hb⟩ | ⟨g, y, g', y', he', rfl, hg, hy⟩ |
      ⟨_, he', -⟩
    · exact absurd hb hne1
    · cases he'
      rcases ErasesM.plain_inv hP rfl findFix_nil hg with ⟨-, hb⟩ | ⟨_, _, _, _, he'', -⟩ |
        ⟨_, _, rfl⟩
      · exact absurd hb hne0
      · cases he''
      · exact ⟨y', x', rfl, hy, hx⟩
    · cases he'
  · cases he

/-- The unary counterpart of `erasesM_app2_inv`. -/
theorem erasesM_app1_inv {c : Name} {us : List Level} {a : Lean.Expr} {tb : LBTerm}
    (hP : PlainC σ c) (hne1 : ¬ ErasableS E B lps .nil List.nil (.app (.const c us) a))
    (hne0 : ¬ ErasableS E B lps .nil List.nil (.const c us))
    (h : ErasesM E B lps σ .nil List.nil (.app (.const c us) a) tb) :
    ∃ a', tb = .app (.const (toKername c)) a' ∧ ErasesM E B lps σ .nil List.nil a a' := by
  rcases ErasesM.plain_inv hP rfl findFix_nil h with ⟨-, hb⟩ | ⟨g, y, g', y', he', rfl, hg, hy⟩ |
    ⟨_, he', -⟩
  · exact absurd hb hne1
  · cases he'
    rcases ErasesM.plain_inv hP rfl findFix_nil hg with ⟨-, hb⟩ | ⟨_, _, _, _, he'', -⟩ |
      ⟨_, _, rfl⟩
    · exact absurd hb hne0
    · cases he''
    · exact ⟨y', rfl, hy⟩
  · cases he'

theorem kernelOp_add : kernelOp? ``Nat.add = some opAdd := rfl
theorem kernelOp_shiftLeft : kernelOp? ``Nat.shiftLeft = some opShiftLeft := rfl

/-- **The literal case** (`SrcEvalM.lit`): every erasure of a literal evaluates to its encoding;
above `machineMaxLiteral` through the realised `Nat.shiftLeft` and `Nat.add` of the limb split,
by strong induction on the literal. -/
theorem erasesM_case_lit (hT : TablePlain σ) (hN : NatNotErasable E B lps)
    (hadd : lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩)
    (hshl : lookupConst lenv (toKername ``Nat.shiftLeft) = some ⟨none⟩) :
    ∀ (k : Nat) (tb : LBTerm), ErasesM E B lps σ .nil List.nil (.lit (.natVal k)) tb →
      LBEvalS RNatS defaultFlags lenv tb (enc k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro tb h
  rcases ErasesM.lit_inv h with ⟨-, hb⟩ | ⟨hk, rfl⟩ | ⟨hk, hs⟩ | rfl
  · exact absurd hb (hN _ (.lit k))
  · exact evalS_lit_small hk
  · unfold natLimbSplit at hs
    have nAdd : NatExpr (.const ``Nat.add List.nil) := .const List.nil kernelOp_add
    have nShl : NatExpr (.const ``Nat.shiftLeft List.nil) := .const List.nil kernelOp_shiftLeft
    have nX := NatExpr.app (.app nShl (.lit (k >>> natLimbBits))) (.lit natLimbBits)
    obtain ⟨t1, tlo, rfl, h1, hlo⟩ := erasesM_app2_inv (hT _ _ kernelOp_add)
      (hN _ (.app (.app nAdd nX) (.lit _))) (hN _ (.app nAdd nX)) (hN _ nAdd) hs
    obtain ⟨thi, t62, rfl, hhi, h62⟩ := erasesM_app2_inv (hT _ _ kernelOp_shiftLeft)
      (hN _ nX) (hN _ (.app nShl (.lit _))) (hN _ nShl) h1
    have hk' : 2 ^ 62 ≤ k := by unfold machineMaxLiteral at hk; omega
    refine evalS_limbSplit hadd hshl (ih _ ?_ _ hhi) (ih _ ?_ _ h62) (ih _ ?_ _ hlo)
    · rw [Nat.shiftRight_eq_div_pow, natLimbBits]
      exact Nat.div_lt_self (by omega) (by decide)
    · rw [natLimbBits]; omega
    · have := Nat.mod_lt k (show 0 < 2 ^ natLimbBits by decide)
      rw [natLimbBits] at this ⊢; omega
  · exact Middle.LBoxNat.enc_self k

/-- **The binary kernel operation** (`SrcEvalM.kernelOp`, arity 2): from the number form of the
induction hypotheses on the arguments, the erasure of the application evaluates to the
operation's λ□ result. -/
theorem erasesM_case_kernelOp2 (hT : TablePlain σ) (hN : NatNotErasable E B lps) {c : Name}
    {us : List Level} {op : NatOp} {a b : Lean.Expr} {x y : Nat} {tb : LBTerm}
    (hk : kernelOp? c = some op) (har : op.ar = 2)
    (hax : lookupConst lenv (toKername c) = some ⟨none⟩) (hna : NatExpr a) (hnb : NatExpr b)
    (h : ErasesM E B lps σ .nil List.nil (mkApp2 (.const c us) a b) tb)
    (iha : ∀ ta, ErasesM E B lps σ .nil List.nil a ta → LBEvalS RNatS defaultFlags lenv ta (enc x))
    (ihb : ∀ tb', ErasesM E B lps σ .nil List.nil b tb' →
      LBEvalS RNatS defaultFlags lenv tb' (enc y)) :
    LBEvalS RNatS defaultFlags lenv tb (op.f ([x, y])).toLB := by
  have n0 : NatExpr (.const c us) := .const us hk
  obtain ⟨a', b', rfl, ha, hb⟩ := erasesM_app2_inv (hT _ _ hk) (hN _ (.app (.app n0 hna) hnb))
    (hN _ (.app n0 hna)) (hN _ n0) h
  exact evalS_kernelOp2 hk har hax (iha _ ha) (ihb _ hb)

/-- **The unary kernel operation** (`Nat.log2`). -/
theorem erasesM_case_kernelOp1 (hT : TablePlain σ) (hN : NatNotErasable E B lps) {c : Name}
    {us : List Level} {op : NatOp} {a : Lean.Expr} {x : Nat} {tb : LBTerm}
    (hk : kernelOp? c = some op) (har : op.ar = 1)
    (hax : lookupConst lenv (toKername c) = some ⟨none⟩) (hna : NatExpr a)
    (h : ErasesM E B lps σ .nil List.nil (.app (.const c us) a) tb)
    (iha : ∀ ta, ErasesM E B lps σ .nil List.nil a ta → LBEvalS RNatS defaultFlags lenv ta (enc x)) :
    LBEvalS RNatS defaultFlags lenv tb (op.f ([x])).toLB := by
  have n0 : NatExpr (.const c us) := .const us hk
  obtain ⟨a', rfl, ha⟩ := erasesM_app1_inv (hT _ _ hk) (hN _ (.app n0 hna)) (hN _ n0) h
  exact evalS_kernelOp1 hk har hax (iha _ ha)

/-- The source value of a number result erases to its λ□ result. -/
theorem erasesM_res_nat {m : Nat} {v : Lean.Expr} (hv : resExpr (.nat m) = some v) :
    ErasesM E B lps σ .nil List.nil v (NatRes.nat m).toLB := by
  cases hv
  exact .litVal

end Pipeline.Spec
