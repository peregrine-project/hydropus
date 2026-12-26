import NaturalModel.CanEnvEN
import NaturalModel.CanEnvP
import CaseTrees.Indexed.NatBlock

open Metalean.OldSet

/-!
# Closed natural numbers are numerals

For the block `natBlock` of `CaseTrees.Indexed.NatBlock` (`inductive Nat | zero | succ (n : Nat)`)
in an environment of class `DEQEN`: every closed `t : Nat` is `≡ succ (… (succ zero))`
(`can_nat_numeral`). The proof is an induction on the glued relation `GRel` of the sort, whose
recursive field is again related (`grel_natNum`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem
open CaseTrees.Indexed.NatBlock

universe u

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive natSig)}

variable (ηN) in
/-- The numeral `succ^k zero`. -/
def natNum : Nat → Expr ζ 0 0
  | 0 => zeroT ηN
  | k + 1 => succT ηN (natNum k)

/-- `natBlock` is a `NatBlock`. -/
theorem natBlock_natBlock : NatBlock (natBlock : Inductive ζ natSig) where
  noIdx _ := rfl
  noFields _ c := by
    rcases c with ⟨_ | _ | _, hc⟩
    · rfl
    · rfl
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)
  arity0 _ c := by
    rcases c with ⟨_ | _ | _, hc⟩
    · intro f; rfl
    · intro f; rfl
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)
  large _ := by simp

theorem natSig_ne_eq : natSig ≠ Eq.sig := fun h => absurd (congrArg IndSig.nparams h) (by decide)

theorem succT_congr (hb : (E.get ηN).block = natBlock) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {a b : Expr ζ 0 n} (hab : E[Γ] ⊢ a ≡ b : natT ηN) : E[Γ] ⊢ succT ηN a ≡ succT ηN b : natT ηN := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηN) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := ![a]) (recFds₂ := ![b])
    (fieldLevels := Fin.elim0) (recFieldLevels := fun _ => .succ .zero)
    (fun p => p.elim0) (fun f => f.elim0) ?_ (fun f => f.elim0) ?_
    (Defeq.indDF (fun p => p.elim0) (fun i => i.elim0))
  · unfold succT natT
    convert h using 2
  · intro f
    rw [hb, Ctor.recursiveFieldExpr, recField_natT]
    fin_cases f
    exact hab
  · intro f
    rw [hb]
    unfold Ctor.recursiveFieldExpr
    rw [recField_natT]
    exact natT_typed hb

/-- **A realizer of the glued relation of `Nat` is a numeral** (up to `≡`). -/
theorem grel_natNum (hb : (E.get ηN).block = natBlock) {ε : Atom ζ 0 → ZFSet.{u}}
    {ls : Fin natSig.nlevels → Level 0} {vps : Fin natSig.nparams → ZFSet.{u}} {s : Fin natSig.nsorts}
    {z : ZFSet.{u}} {r : CR ζ} (h : GRel E ε ηN ls vps s z r) :
    ∃ k, E[.nil] ⊢ r.2 ≡ natNum ηN k : r.1 := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht _ _ _ _ ih =>
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have eL : ls = Fin.elim0 := funext fun i => i.elim0
    have eP : ps₀ = Fin.elim0 := funext fun i => i.elim0
    subst eL eP
    have hTN : E[.nil] ⊢ T ≡ natT ηN typ := by
      refine hT.trans ?_
      unfold natT
      have e : ((E.get ηN).block.ctors 0 c).targetIndex Fin.elim0 Fin.elim0 fds₀ =
          (Fin.elim0 : Fin 0 → Expr ζ 0 0) := funext fun i => i.elim0
      rw [e]
      exact TypeEq.ofDefEq (natT_typed hb)
    rcases c with ⟨_ | _ | _, hc⟩
    · refine ⟨0, ?_⟩
      have e : (Expr.ctor ηN 0 ⟨0, hc⟩ Fin.elim0 Fin.elim0 fds₀ rfds₀ : Expr ζ 0 0) = zeroT ηN := by
        unfold zeroT
        congr 1 <;> funext i <;> exact i.elim0
      rw [e] at ht
      exact ht
    · let f0 : Fin (natSig.ctors 0 ⟨0 + 1, hc⟩).nrecFields := ⟨0, Nat.zero_lt_one⟩
      obtain ⟨k, hk⟩ := ih f0
      refine ⟨k + 1, ?_⟩
      have e : (Expr.ctor ηN 0 ⟨0 + 1, hc⟩ Fin.elim0 Fin.elim0 fds₀ rfds₀ : Expr ζ 0 0) =
          succT ηN (rfds₀ f0) := by
        unfold succT
        congr 1
        · funext i; exact i.elim0
        · funext i; fin_cases i; rfl
      rw [e] at ht
      have hk' : E[.nil] ⊢ rfds₀ f0 ≡ natNum ηN k : natT ηN := by
        have hty' : ((E.get ηN).block.ctors 0 ⟨0 + 1, hc⟩).recursiveFieldExpr ηN Fin.elim0 Fin.elim0 fds₀ f0 =
            natT ηN := by
          rw [hb]
          unfold Ctor.recursiveFieldExpr
          exact recField_natT _ _ _ _
        rw [hty'] at hk
        exact hk
      exact ht.trans (TypeEq.conv hTN.symm (succT_congr hb hk'))
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)

/-- Closed natural numbers are numerals, for any glued model whose non-`Eq` blocks denote glued
codes and in which closed terms are realized. -/
theorem can_nat_numeral_of {ε : Atom ζ 0 → ZFSet.{u}} (hb : (E.get ηN).block = natBlock)
    (hG : GlueBlocksNE E ε)
    (hcl : ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t))
    {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : natT ηN) : ∃ k, E[.nil] ⊢ t ≡ natNum ηN k : natT ηN := by
  have r := hcl ht
  change RelC (ε (.ind ηN 0 _ _ _)) _ _ at r
  rw [hG.atoms ηN natSig_ne_eq, relC_gcode] at r
  exact grel_natNum hb r.2

/-- **Closed natural numbers are numerals**: over a `DEQEN` environment containing `natBlock`, a
closed `t : Nat` is `≡ succ (… (succ zero))`. No hypothesis beyond `DEQEN E` and `EnvWF E`. -/
theorem can_nat_numeral (hD : DEQEN E) (hE : EnvWF E) (hb : (E.get ηN).block = natBlock)
    {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : natT ηN) : ∃ k, E[.nil] ⊢ t ≡ natNum ηN k : natT ηN := by
  obtain ⟨ε, -, -, hG, hcl⟩ := can_closed_deqen.{0} hD hE
  exact can_nat_numeral_of hb hG hcl ht

/-- **Closed natural numbers are numerals** over `DEQP` environments (with records, lists,
`And`, `Or`, `Exists`, …). -/
theorem can_nat_numeral_deqp (hD : DEQP E) (hE : EnvWF E) (hb : (E.get ηN).block = natBlock)
    {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : natT ηN) : ∃ k, E[.nil] ⊢ t ≡ natNum ηN k : natT ηN := by
  obtain ⟨ε, -, -, hG, hcl⟩ := can_closed_deqp.{0} hD hE
  exact can_nat_numeral_of hb hG hcl ht

end NaturalModel.Can
