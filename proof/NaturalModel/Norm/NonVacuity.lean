import NaturalModel.Norm.Statements

/-!
# Non-vacuity of the normal forms

Over any environment whose head `ηN` is the `Nat` block of `CaseTrees.Indexed.NatBlock`: the
numerals `zero` and `succ zero` are normal at `Nat` (`nf_zero`, `nf_one`); a variable of type
`Nat` is neutral and normal (`ne_var_nat`, `nf_var_nat`: the instance of `reify` at a base type
for a variable that `reflect` produces).
-/

namespace NaturalModel.Norm

open Metalean CaseTrees.Indexed.NatBlock

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive natSig)}

theorem natBlock_level_ne (hb : (E.get ηN).block = natBlock) (ls : Fin 0 → Level 0) :
    (E.get ηN).block.level{ls} ≠ .zero := by
  rw [hb]
  simp

theorem natBlock_not_structure (_hb : (E.get ηN).block = natBlock) (c : Fin 2) :
    ¬ (E.get ηN).block.IsStructure 0 c := by
  intro h
  have h0 := h.ctor_unique 0
  have h1 := h.ctor_unique 1
  exact absurd (h0.trans h1.symm) (by decide)

/-- `zero` is normal at `Nat`. -/
theorem nf_zero (hb : (E.get ηN).block = natBlock) {n : Nat} (Γ : Ctx ζ 0 0 n) :
    Nf E Γ (zeroT ηN) (natT ηN) := by
  have h := Nf.ctor (E := E) (Γ := Γ) (η := ηN) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps := Fin.elim0) (fds := fun f => absurd f.isLt (by simp)) (recFds := fun f => absurd f.isLt (by simp))
    (natBlock_level_ne hb _) (fun p => p.elim0) (fun f => absurd f.isLt (by simp))
    (fun f => absurd f.isLt (by simp))
  convert h using 1
  · show Expr.ctor ηN 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 = _
    congr 1
  · show Expr.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0 = _
    congr 1; funext i; exact i.elim0

/-- `succ zero` is normal at `Nat`. -/
theorem nf_one (hb : (E.get ηN).block = natBlock) {n : Nat} (Γ : Ctx ζ 0 0 n) :
    Nf E Γ (succT ηN (zeroT ηN)) (natT ηN) := by
  have h := Nf.ctor (E := E) (Γ := Γ) (η := ηN) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps := Fin.elim0) (fds := fun f => absurd f.isLt (by simp)) (recFds := ![zeroT ηN])
    (natBlock_level_ne hb _) (fun p => p.elim0) (fun f => absurd f.isLt (by simp))
    (fun f => by
      rw [hb, recField_natT]
      obtain ⟨_ | _, hf⟩ := f; exacts [nf_zero hb Γ, absurd hf (by simp)])
  convert h using 1
  · show Expr.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0 ![zeroT ηN] = _
    congr 1
  · show Expr.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0 = _
    congr 1; funext i; exact i.elim0

/-- A variable of type `Nat` is neutral. -/
theorem ne_var_nat {n : Nat} (Γ : Ctx ζ 0 0 n) : Ne E (Γ.snoc (natT ηN)) (.var (Fin.last n)) (natT ηN) := by
  have h := Ne.var (E := E) (Γ := Γ.snoc (natT ηN)) (Fin.last n)
  convert h using 1
  simp [Ctx.get]
  show Expr.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0 = Expr.wk (Expr.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0)
  simp only [Expr.wk, Expr.wkFrom]
  simp only [Expr.rename]; congr 1 <;> funext i <;> exact i.elim0

/-- A variable of type `Nat` is normal. -/
theorem nf_var_nat (hb : (E.get ηN).block = natBlock) {n : Nat} (Γ : Ctx ζ 0 0 n) :
    Nf E (Γ.snoc (natT ηN)) (.var (Fin.last n)) (natT ηN) :=
  Nf.neInd (natBlock_not_structure hb) (natBlock_level_ne hb _) (ne_var_nat Γ)

end NaturalModel.Norm
