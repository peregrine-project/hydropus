import Middle.Prim.Eq.BitStop
import Middle.ComposeK.PrimP1.StopLit

/-!
# The equation of `Nat.gcd` from one run per judgement, with opaque constants

`GcdFix.gcdEqB` checks 18 judgements in one kernel evaluation with a checker that unfolds every constant. On the
environment of a program with `Nat.gcd` it exceeds 12 GB; judgement 9 alone (`Nat.gcd` in
terms of `WellFounded.Nat.fix.go`) exceeds it too. Here each judgement is a run of its own, with the
checker that keeps some constants opaque (`Middle/Prim/Eq/Stop.lean`), as `bitJ` for `Nat.bitwise`: `Nat.mod`
and `Nat.beq` always, and `fix.go` and `eager` in the judgements 9 and 10. A result of the checker carries its derivation, so
the equation holds for every choice of the lists: the premise asks for some list per judgement.

* `gcdJ`: judgement `i` with a list of opaque constants; `gcdStops`: lists that work; `gcdSchemas_of_J`: the 18 judgements;
* `opEqAt_gcd_of_J`: **the equation of `Nat.gcd`** from the runs. It does not give `gcdEqB`, and does not need it.

Counterpart: `Middle.Prim.Eq.opEqAt_bit_of_J`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head EnvWF Defeq Ctx Sigs Env Expr)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (fin0_levels boolOpEq_of_opEqAt)
open EraseProof.MachineEnv.GcdFix
open Middle.Prim.Eq (defeqS tyS defeqS0 stopOf ok_of_defeqS ok_of_tyS)

namespace Middle.Prim

variable {ζ : Sigs} {E : Env ζ}

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- Judgement `i` of `GcdSchemas`, with the constants at `st` opaque. -/
def gcdJ (st : List Nat) (k : Nat) (hE : EnvWF E) (i : Nat) (A : GAtoms ζ) : Bool :=
  match i with
  | 0 => defeqS st k hE (cS k hE A) A.nat (goT A (A.succ (v 0)) (A.pmk (v 1) (v 2)) (v 3))
      (stepCase A (beqT A (v 1) A.zero) (prET A (v 1) A.zero))
  | 1 => tyS st k hE (cSc k hE A) (stepCase A (v 4) (v 5)) A.nat
  | 2 => defeqS st k hE (cSb k hE A true) A.nat (stepCase A (A.lit true) (v 4)) (v 2)
  | 3 => defeqS st k hE (cSb k hE A false) A.nat (stepCase A (A.lit false) (v 4))
      (goT A (v 0) (A.pmk (modT A (v 2) (v 1)) (v 1))
        (fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3) (A.pmk (modT A (v 2) (v 1)) (v 1))
          (gp1T A (v 1) (v 2) (v 4))))
  | 4 => tyS st k hE (cSb k hE A false) (fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3)
        (A.pmk (modT A (v 2) (v 1)) (v 1)) (gp1T A (v 1) (v 2) (v 4)))
      (ltT A (modT A (v 2) (v 1)) (v 0))
  | 5 => tyS st k hE (cG k hE A) (goT A (v 0) (A.pmk (v 1) (v 2)) (v 3)) A.nat
  | 6 => tyS st k hE (c2 k hE A) (ltT A (v 0) (v 1)) Expr.prop
  | 7 => tyS st k hE (cMc k hE A) (reflT A (v 1) (A.eqN (v 0) A.zero)) Expr.prop
  | 8 => tyS st k hE (c1 k hE A) (prET A (v 0) A.zero)
      (reflT A (beqT A (v 0) A.zero) (A.eqN (v 0) A.zero))
  | 9 => defeqS st k hE (cE k hE A) A.nat (gcdT A (v 0) (v 1))
      (goT A (eagerT A (A.succ (v 0))) (A.pmk (v 0) (v 1)) (v 2))
  | 10 => tyS st k hE (c2 k hE A) (fp2T A (A.pmk (v 0) (v 1))) (ltT A (v 0) (eagerT A (A.succ (v 0))))
  | 11 => defeqS st k hE (c1 k hE A) A.nat (eagerT A (v 0))
      (eagerCase A (decT A (beqT A (v 0) (v 0))) (rdecT A (beqT A (v 0) (v 0))))
  | 12 => tyS st k hE (cKc k hE A) (eagerCase A (v 1) (v 2)) A.nat
  | 13 => defeqS st k hE (cKt k hE A) A.nat (eagerCase A (A.lit true) (v 1)) (v 0)
  | 14 => tyS st k hE (c1 k hE A) (rdecT A (beqT A (v 0) (v 0)))
      (reflT A (decT A (beqT A (v 0) (v 0))) (A.eqB (beqT A (v 0) (v 0)) (A.lit true)))
  | 15 => tyS st k hE (cMc k hE A) (reflT A (v 1) (A.eqB (beqT A (v 0) (v 0)) (A.lit true))) Expr.prop
  | 16 => tyS st k hE (cB k hE A) (decT A (v 0)) A.bool
  | 17 => defeqS0 st k hE A.bool (decT A (A.lit true)) (A.lit true)
  | _ + 18 => true

/-- Opaque in every judgement: the operations and the proofs. -/
def gcdBaseStops : List Name :=
  [``Nat.mod, ``Nat.beq, .str ``Nat.decEq "_proof_1", .str ``WellFounded.Nat.fix "_proof_1",
    .str ``WellFounded.Nat.fix "_proof_2", gp1Name]

/-- The constants that stay opaque in judgement `i`. `fix.go` is unfolded in judgement 0 only, and `eager` in judgement 11. -/
def gcdStops (i : Nat) : List Name :=
  if i = 0 then ``LT.lt :: ``WellFounded.Nat.eager :: gcdBaseStops
  else if i ≤ 5 then ``LT.lt :: ``WellFounded.Nat.fix.go :: ``WellFounded.Nat.eager :: gcdBaseStops
  else if i = 9 ∨ i = 10 then ``WellFounded.Nat.fix.go :: ``WellFounded.Nat.eager :: gcdBaseStops
  else [``Nat.mod, ``Nat.beq]

theorem gcdSchemas_of_J {st : Nat → List Nat} {k : Nat} {hE : EnvWF E} {A : GAtoms ζ}
    (h : ∀ i < 18, gcdJ (st i) k hE i A = true) : GcdSchemas A E := by
  obtain ⟨oS, j1⟩ := ok_of_defeqS (h 0 (by decide))
  obtain ⟨oSc, j2⟩ := ok_of_tyS (h 1 (by decide))
  obtain ⟨oSt, j3⟩ := ok_of_defeqS (h 2 (by decide))
  obtain ⟨oSf, j4⟩ := ok_of_defeqS (h 3 (by decide))
  obtain ⟨-, j5⟩ := ok_of_tyS (h 4 (by decide))
  obtain ⟨oG, j6⟩ := ok_of_tyS (h 5 (by decide))
  obtain ⟨o2, j7⟩ := ok_of_tyS (h 6 (by decide))
  obtain ⟨oMc, j8⟩ := ok_of_tyS (h 7 (by decide))
  obtain ⟨o1, j9⟩ := ok_of_tyS (h 8 (by decide))
  obtain ⟨oE, j10⟩ := ok_of_defeqS (h 9 (by decide))
  obtain ⟨-, j11⟩ := ok_of_tyS (h 10 (by decide))
  obtain ⟨-, j12⟩ := ok_of_defeqS (h 11 (by decide))
  obtain ⟨oKc, j13⟩ := ok_of_tyS (h 12 (by decide))
  obtain ⟨oKt, j14⟩ := ok_of_defeqS (h 13 (by decide))
  obtain ⟨-, j15⟩ := ok_of_tyS (h 14 (by decide))
  obtain ⟨-, j16⟩ := ok_of_tyS (h 15 (by decide))
  obtain ⟨oB, j17⟩ := ok_of_tyS (h 16 (by decide))
  have j18 := holds_of_toBool (h 17 (by decide))
  exact ⟨oS, oSc, oSt, oSf, oG, o2, oMc, o1, oE, oKc, oKt, oB, j1, j2, j3, j4, j5, j6, j7, j8, j9,
    j10, j11, j12, j13, j14, j15, j16, j17, j18⟩

/-- `gcdEqB` with the check `chk` of the judgements. -/
def gcdEqOn (chk : GAtoms ζ → Bool) (E : Env ζ) (B : Binds ζ) : Bool :=
  match B ``Nat.gcd, B ``Nat.mod, B ``Nat.beq, B ``Nat, B ``Bool with
  | none, _, _, _, _ => true
  | some (.const (kind := k1) (nl := n1) ηG), some (.const (kind := k2) (nl := n2) ηM),
      some (.const (kind := k3) (nl := n3) ηQ), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂) =>
    if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 then
      match natSig? ι, boolSig? ι₂, partsOf E B with
      | some ⟨hN⟩, some ⟨hB⟩, some Q => s.val == 0 && s₂.val == 0 &&
          chk (gG ηN hN ηB hB
            { Q with
              gcd := ⟨k1, n1, ηG, fun _ => .zero⟩
              mod := ⟨k2, n2, ηM, fun _ => .zero⟩
              beq := ⟨k3, n3, ηQ, fun _ => .zero⟩ })
      | _, _, _ => false
    else false
  | _, _, _, _, _ => false

/-- **The equation of `Nat.gcd` from one run per judgement.** -/
theorem opEqAt_gcd_of_J {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ i < 18, ∃ st, gcdEqOn (gcdJ st k hE i) E B = true)
    (hmod : OpEqAt E B ``Nat.mod opMod) (hbeq : OpEqAt E B ``Nat.beq opBeq) :
    OpEqAt E B ``Nat.gcd opGcd := by
  obtain ⟨st, h⟩ := exists_stops h
  unfold gcdEqOn at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k1 n1 ηG k2 n2 ηM k3 n3 ηQ ι ηN s ι₂ ηB s₂ hG hM hQ hNb hBb
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB Q _ _ hQs
        subst hN hB
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hs, hs₂⟩ := (h 0 (by decide)).1
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := gcdSchemas_of_J fun i hi => (h i hi).2
        rw [gG_eq] at hsch
        have hmodN := natOpEq_of_opEqAt hmod hM hNb (f := fun a b => a % b) rfl (fun _ _ => rfl)
        have hbeqN := boolOpEq_of_opEqAt hbeq hQ hNb hBb (f := fun a b => a == b) rfl (fun _ _ => rfl)
        have hg := gcdEval hsch (fun a b => by
            show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηM (fun _ => .zero)) (Expr.natLit ηN a))
              (Expr.natLit ηN b) ≡ _ : _
            rw [fin0_levels]
            exact hmodN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηQ (fun _ => .zero)) (Expr.natLit ηN a))
              (Expr.natLit ηN b) ≡ _ : _
            rw [fin0_levels]
            exact hbeqN .nil a b)
        refine opEqAt_nat hG hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b => ?_)
        have hd := hg a b
        change E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηG (fun _ => .zero)) (Expr.natLit ηN a))
          (Expr.natLit ηN b) ≡ _ : _ at hd
        rw [fin0_levels] at hd
        exact hd
      · exact absurd (h 0 (by decide)) (by simp)
    · exact absurd (h 0 (by decide)) (by simp)
  · exact absurd (h 0 (by decide)) (by simp)

end Middle.Prim
