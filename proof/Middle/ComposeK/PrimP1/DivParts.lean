import EraseProof.MachineEnv.DivM0
import EraseProof.MachineEnv.DivRepl
import EraseProof.MachineEnv.DivGo

/-!
# The equations of `Nat.div` in two parts, and theorems as axioms of a program

From `EraseProof/MachineEnv/DivM0.lean`, with the names of that file; the programs `gcd` and
`log2` use them. Counterpart: none.
-/

open Lean Elab Command
open Erasure EraseProof Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.ProgModel.Gen
open Metalean (EnvWF Env Expr Sigs)

namespace EraseProof.MachineEnv.DivM

/-! ## The equations of `Nat.div` in two parts -/

open DivGo in
/-- `divEqB` with the check `chk` of the judgements. -/
def divEqOn {ζ : Sigs} (chk : Atoms ζ → Bool) (B : Binds ζ) : Bool :=
  match B ``Nat.div, B ``Nat.sub, B ``Nat.ble, B ``Nat, B ``Bool, restOf B with
  | none, _, _, _, _, _ => true
  | some (.const (kind := k1) (nl := n1) ηD), some (.const (kind := k2) (nl := n2) ηS),
      some (.const (kind := k3) (nl := n3) ηL), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂), some R =>
    if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨hN⟩, some ⟨hB⟩ => s.val == 0 && s₂.val == 0 &&
          chk (atomsG ηN hN ηB hB
            (R.consts ⟨k1, n1, ηD, fun _ => .zero⟩ ⟨k2, n2, ηS, fun _ => .zero⟩
              ⟨k3, n3, ηL, fun _ => .zero⟩))
      | _, _ => false
    else false
  | _, _, _, _, _, _ => false

theorem divEqOn_and {ζ : Sigs} {c₁ c₂ c : DivGo.Atoms ζ → Bool} {B : Binds ζ}
    (hc : ∀ A, c₁ A = true → c₂ A = true → c A = true)
    (h₁ : divEqOn c₁ B = true) (h₂ : divEqOn c₂ B = true) : divEqOn c B = true := by
  unfold divEqOn at h₁ h₂ ⊢
  generalize B ``Nat.div = b1, B ``Nat.sub = b2, B ``Nat.ble = b3, B ``Nat = b4, B ``Bool = b5,
    DivGo.restOf B = b6 at h₁ h₂ ⊢
  split at h₁
  · rfl
  · rename_i ι ηN s ι₂ ηB s₂ R
    split at h₁
    · rename_i hn
      simp only [hn, and_self, ite_true] at h₂ ⊢
      generalize natSig? ι = x, boolSig? ι₂ = y at h₁ h₂ ⊢
      split at h₁
      · simp only [Bool.and_eq_true] at h₁ h₂ ⊢
        exact ⟨h₁.1, hc _ h₁.2 h₂.2⟩
      · cases h₁
    · cases h₁
  · cases h₁

section Parts
open DivGo

variable {ζ : Sigs} {E : Env ζ}

/-- The first four judgements of `divSchemasG`. -/
def divPart1 (k : Nat) (hE : EnvWF E) (A : Atoms ζ) : Bool :=
  defeqIn k hE (ctx5E k hE A) A.nat (jUL A) (jUR A) &&
  tyIn k hE (ctx7E k hE A) (jCT A) A.nat &&
  defeqIn k hE (ctx6E k hE A true) A.nat (jTL A) (jTR A) &&
  defeqIn k hE (ctx6E k hE A false) A.nat (jFL A) A.zero

/-- The other judgements of `divSchemasG`. -/
def divPart2 (k : Nat) (hE : EnvWF E) (A : Atoms ζ) : Bool :=
  tyIn k hE (ctx5gE k hE A) (jGo A) A.nat &&
  tyIn k hE (ctx6E k hE A true) (jFl A) (jFlT A) &&
  tyIn k hE (ctx2E k hE A) (jLt A) Expr.prop &&
  tyIn k hE (ctx3bE k hE A) (jRefl A) Expr.prop &&
  tyIn k hE (ctx2E k hE A) (jPr A) (jPrT A) &&
  defeqIn k hE (ctx1E k hE A) A.nat (jD0 A) A.zero &&
  defeqIn k hE (ctxDE k hE A) A.nat (jD1L A) (jD1R A) &&
  tyIn k hE (ctx1E k hE A) (jPz A) (jPzT A) &&
  tyIn k hE (ctx1E k hE A) (jLs A) (jLsT A)

/-- **`divEqB` from two runs.** -/
theorem divEqB_of_parts {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h₁ : divEqOn (divPart1 k hE) B = true) (h₂ : divEqOn (divPart2 k hE) B = true) :
    divEqB k E hE B = true := by
  refine divEqOn_and (c := divSchemasG k hE) (fun A a b => ?_) h₁ h₂
  simp only [divPart1, divPart2, divSchemasG, Bool.and_eq_true] at a b ⊢
  simp only [a, b, and_self]

end Parts

/-! ## Theorems as axioms of a program -/

/-- `#ax_drop x := c`: the names of the closure of `c` that only the proofs of theorems reach. Computed
at elaboration and not trusted: the environment check covers the program that results. -/
elab "#ax_drop " x:ident " := " c:ident : command => do
  let env ← getEnv
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  -- the view of `#fh_prog`: the bodies of the recursive definitions are those of the rule of `EqDef.lean`
  let view ← liftTermElabM <| visitView cn
  let ((), (_, o0)) := (visit view cn).run ({}, #[])
  let thms := o0.toList.filter fun n => match env.find? n with
    | some (.thmInfo _) => true
    | _ => false
  let ((), (_, o1)) :=
    (DivRepl.visitR view (thms.map fun n => (n, Lean.Expr.sort .zero)) cn).run ({}, #[])
  let ns ← getCurrNamespace
  liftCoreM <| addAndCompile <| .defnDecl
    { name := ns ++ x.getId, levelParams := List.nil, type := toTypeExpr (List Name),
      value := toExpr (o0.toList.filter fun n => !o1.contains n), hints := .abbrev, safety := .safe }

/-- A theorem as an axiom with its statement; every other declaration unchanged. -/
def axOf : ConstantInfo → ConstantInfo
  | .thmInfo v => .axiomInfo { v.toConstantVal with isUnsafe := false }
  | ci => ci

end EraseProof.MachineEnv.DivM
