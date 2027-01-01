import Middle.Prim.Eq.Stop
import EraseProof.MachineEnv.BitFix

/-!
# The equation of `Nat.xor` with opaque operations

`BitFix.bitEqB` checks the 35 judgements of `Nat.bitwise f` with the checker that unfolds every
constant. Its run does not end in three minutes on the closure of the word operations. Here the same
judgements are checked with a list `st` of opaque constants (`Stop.lean`), at `Nat.div`, `Nat.mod`,
`Nat.add`, `Nat.beq`, whose equations are premises of `bitEval` in any case.

`bitJ st k hE A X f i` is judgement `i`; `bitSchemas_of_J` collects them, so that they can be run in
several modules. `opEqAt_bit_of_J` is `opEqAt_bit_of_B` for these checks.

Counterpart: Metalean `NatFix`, `Bitwise.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env Expr Subst)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (CH CH.e CH.subst_e s0 ext_mk_last ext_mk_lt snocOk chOf fin0_levels
  boolOpEq_of_opEqAt)
open EraseProof.MachineEnv.GcdFix EraseProof.MachineEnv.BitFix

namespace Middle.Prim.Eq

variable {ζ : Sigs} {E : Env ζ}

/-- `DivGo.defeqIn` with opaque constants. -/
def defeqS (st : List Nat) (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))) (T a b : Expr ζ 0 n) : Bool :=
  match c with
  | .ok ⟨o⟩ => (convCheck st k hE o T a b).toBool
  | .error _ => false

/-- `DivGo.tyIn` with opaque constants. -/
def tyS (st : List Nat) (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))) (e T : Expr ζ 0 n) : Bool :=
  match c with
  | .ok ⟨o⟩ => (typCheck st k hE o e T).toBool
  | .error _ => false

theorem ok_of_defeqS {st : List Nat} {k : Nat} {hE : EnvWF E} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))} {T a b : Expr ζ 0 n}
    (h : defeqS st k hE c T a b = true) : (E[Γ] ⊢ ok) ∧ E[Γ] ⊢ a ≡ b : T := by
  rcases c with e | ⟨o⟩
  · simp [defeqS] at h
  · exact ⟨o.down, holds_of_toBool h⟩

theorem ok_of_tyS {st : List Nat} {k : Nat} {hE : EnvWF E} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))} {e T : Expr ζ 0 n}
    (h : tyS st k hE c e T = true) : (E[Γ] ⊢ ok) ∧ E[Γ] ⊢ e : T := by
  rcases c with e | ⟨o⟩
  · simp [tyS] at h
  · exact ⟨o.down, holds_of_toBool h⟩

section Check
variable (st : List Nat) (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) (X : BExtra ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- A closed definitional equality. -/
def defeqS0 (T a b : Expr ζ 0 0) : Bool := (convCheck st k hE ctxWF_nil T a b).toBool

/-- `caseC` with `r + r + 1` in place of `succ (r + r)`, as Lean's definition has it. -/
def caseC' {k : Nat} (iA : Nat) (hA : iA < k + 6) (c r : Expr ζ 0 (k + 6)) : Expr ζ 0 (k + 6) :=
  caseT A (A.eqB (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (A.lit true))
    (A.eqB (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (A.lit true))
    (A.eqB (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (A.lit true))
    (addT X (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩))
      (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩)))
    (addT X (addT X (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩))
      (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩))) (oneT A))
    c r

variable (f : Bool → Bool → Bool)

/-- `caseB` over `caseC'`. -/
def caseB' {k : Nat} (iA : Nat) (hA : iA < k + 5) (c r : Expr ζ 0 (k + 5)) : Expr ζ 0 (k + 5) :=
  caseT A (A.eqN (.var ⟨2, by omega⟩) A.zero) (A.eqN (.var ⟨2, by omega⟩) A.zero)
    (A.eqN (.var ⟨2, by omega⟩) A.zero)
    (caseC' A X (k := k) iA (by omega) (decT A (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)))
      (rdecT A (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))))
    (cond (f true false) (.var ⟨1, by omega⟩) A.zero) c r

/-- `caseA` over `caseB'`. -/
def caseA' {k : Nat} (c r : Expr ζ 0 (k + 4)) : Expr ζ 0 (k + 4) :=
  caseT A (A.eqN (.var ⟨1, by omega⟩) A.zero) (A.eqN (.var ⟨1, by omega⟩) A.zero)
    (A.eqN (.var ⟨1, by omega⟩) A.zero)
    (caseB' A X f (k := k) (k + 4) (by omega) (beqT A (.var ⟨2, by omega⟩) A.zero)
      (prET A (.var ⟨2, by omega⟩) A.zero))
    (cond (f false true) (.var ⟨2, by omega⟩) A.zero) c r

/-- The constants that stay opaque in judgement `i`: `Nat.add` (the first position of `st`) is
transparent where `n + 1` meets `succ n`. -/
def stAt (st : List Nat) (i : Nat) : List Nat :=
  if i = 28 ∨ i = 29 ∨ i = 35 then st.tail else st

/-- **Judgement `i` of `BitSchemas`** with `st` opaque. Judgement 0 is the composite of 0 and 35 here:
the unfolding of the step, and `r + r + 1 ≡ succ (r + r)` in it. -/
def bitJ₀ (i : Nat) : Bool :=
  match i with
  | 0 => defeqS st k hE (cS k hE A) A.nat (goT A (A.succ (v 0)) (A.pmk (v 1) (v 2)) (v 3))
      (caseA' A X f (beqT A (v 1) A.zero) (prET A (v 1) A.zero))
  | 35 => defeqS st k hE (cS k hE A) A.nat (caseA' A X f (beqT A (v 1) A.zero) (prET A (v 1) A.zero))
      (caseA A X f (beqT A (v 1) A.zero) (prET A (v 1) A.zero))
  | 1 => tyS st k hE (cSc k hE A) (caseA A X f (v 4) (v 5)) A.nat
  | 2 => defeqS st k hE (cSb k hE A true) A.nat (caseA A X f (A.lit true) (v 4))
      (cond (f false true) (v 2) A.zero)
  | 3 => defeqS st k hE (cSb k hE A false) A.nat (caseA A X f (A.lit false) (v 4))
      (caseB A X f 4 (by decide) (beqT A (v 2) A.zero) (prET A (v 2) A.zero))
  | 4 => tyS st k hE (cBc k hE A) (caseB A X f 4 (by decide) (v 5) (v 6)) A.nat
  | 5 => defeqS st k hE (cBb k hE A true) A.nat (caseB A X f 4 (by decide) (A.lit true) (v 5))
      (cond (f true false) (v 1) A.zero)
  | 6 => defeqS st k hE (cBb k hE A false) A.nat (caseB A X f 4 (by decide) (A.lit false) (v 5))
      (caseC A X 4 (by decide) (decT A (condT A X (v 1) (v 2))) (rdecT A (condT A X (v 1) (v 2))))
  | 7 => tyS st k hE (cCc k hE A X) (caseC A X 4 (by decide) (v 6) (v 7)) A.nat
  | 8 => defeqS st k hE (cCb k hE A X true) A.nat (caseC A X 4 (by decide) (A.lit true) (v 6))
      (A.succ (addT X (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)) (recT A X (v 0) (v 1) (v 2) (v 3) (v 4))))
  | 9 => defeqS st k hE (cCb k hE A X false) A.nat (caseC A X 4 (by decide) (A.lit false) (v 6))
      (addT X (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)) (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)))
  | 10 => tyS st k hE (cMc k hE A) (reflT A (v 1) (A.eqN (v 0) A.zero)) Expr.prop
  | 11 => tyS st k hE (c1 k hE A) (prET A (v 0) A.zero) (reflT A (beqT A (v 0) A.zero) (A.eqN (v 0) A.zero))
  | 12 => tyS st k hE (c2b k hE A) (reflT A (v 2) (A.eqB (condT A X (v 0) (v 1)) (A.lit true))) Expr.prop
  | 13 => tyS st k hE (c2 k hE A) (rdecT A (condT A X (v 0) (v 1)))
      (reflT A (decT A (condT A X (v 0) (v 1))) (A.eqB (condT A X (v 0) (v 1)) (A.lit true)))
  | 14 => tyS st k hE (c1 k hE A) (decNT A X (v 0)) A.bool
  | 15 => defeqS st k hE (c1 k hE A) A.bool (decNT A X (v 0)) (beqT A (v 0) (oneT A))
  | 16 => tyS st k hE (cBB k hE A) (fapp X (v 0) (v 1)) A.bool
  | 17 => defeqS0 st k hE A.bool (fapp X (A.lit false) (A.lit false)) (A.lit (f false false))
  | 18 => defeqS0 st k hE A.bool (fapp X (A.lit false) (A.lit true)) (A.lit (f false true))
  | 19 => defeqS0 st k hE A.bool (fapp X (A.lit true) (A.lit false)) (A.lit (f true false))
  | 20 => defeqS0 st k hE A.bool (fapp X (A.lit true) (A.lit true)) (A.lit (f true true))
  | 21 => tyS st k hE (cB k hE A) (decT A (v 0)) A.bool
  | 22 => defeqS0 st k hE A.bool (decT A (A.lit false)) (A.lit false)
  | 23 => defeqS0 st k hE A.bool (decT A (A.lit true)) (A.lit true)
  | 24 => tyS st k hE (cBb k hE A false) (fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3)
        (A.pmk (divT X (v 1) (twoT A)) (divT X (v 2) (twoT A))) (bgp1T A (v 1) (v 2) (v 4)))
      (ltT A (divT X (v 1) (twoT A)) (v 0))
  | 25 => tyS st k hE (cG k hE A) (goT A (v 0) (A.pmk (v 1) (v 2)) (v 3)) A.nat
  | 26 => tyS st k hE (c2 k hE A) (ltT A (v 0) (v 1)) Expr.prop
  | 27 => tyS st k hE (c2 k hE A) (addT X (v 0) (v 1)) A.nat
  | 28 => defeqS st k hE (cE k hE A) A.nat (gcdT A (v 0) (v 1))
      (goT A (eagerT A (A.succ (v 0))) (A.pmk (v 0) (v 1)) (v 2))
  | 29 => tyS st k hE (c2 k hE A) (fp2T A (A.pmk (v 0) (v 1))) (ltT A (v 0) (eagerT A (A.succ (v 0))))
  | 30 => defeqS st k hE (c1 k hE A) A.nat (eagerT A (v 0))
      (eagerCase A (decT A (beqT A (v 0) (v 0))) (rdecT A (beqT A (v 0) (v 0))))
  | 31 => tyS st k hE (cKc k hE A) (eagerCase A (v 1) (v 2)) A.nat
  | 32 => defeqS st k hE (cKt k hE A) A.nat (eagerCase A (A.lit true) (v 1)) (v 0)
  | 33 => tyS st k hE (c1 k hE A) (rdecT A (beqT A (v 0) (v 0)))
      (reflT A (decT A (beqT A (v 0) (v 0))) (A.eqB (beqT A (v 0) (v 0)) (A.lit true)))
  | 34 => tyS st k hE (cMc k hE A) (reflT A (v 1) (A.eqB (beqT A (v 0) (v 0)) (A.lit true))) Expr.prop
  | _ => true

/-- Judgement `i` with its opaque constants. -/
def bitJ (i : Nat) : Bool := bitJ₀ (stAt st i) k hE A X f i

theorem bitSchemas_of_J {st : List Nat} {k : Nat} {hE : EnvWF E} {A : GAtoms ζ} {X : BExtra ζ}
    {f : Bool → Bool → Bool} (h : ∀ i, bitJ st k hE A X f i = true) : BitSchemas A X f E := by
  obtain ⟨oS, j1a⟩ := ok_of_defeqS (h 0)
  have j1 := j1a.trans (ok_of_defeqS (h 35)).2
  obtain ⟨oSc, j2⟩ := ok_of_tyS (h 1)
  obtain ⟨oSt, j3⟩ := ok_of_defeqS (h 2)
  obtain ⟨oSf, j4⟩ := ok_of_defeqS (h 3)
  obtain ⟨oBc, j5⟩ := ok_of_tyS (h 4)
  obtain ⟨oBt, j6⟩ := ok_of_defeqS (h 5)
  obtain ⟨oBf, j7⟩ := ok_of_defeqS (h 6)
  obtain ⟨oCc, j8⟩ := ok_of_tyS (h 7)
  obtain ⟨oCt, j9⟩ := ok_of_defeqS (h 8)
  obtain ⟨oCf, j10⟩ := ok_of_defeqS (h 9)
  obtain ⟨oMc, j11⟩ := ok_of_tyS (h 10)
  obtain ⟨o1, j12⟩ := ok_of_tyS (h 11)
  obtain ⟨o2b, j13⟩ := ok_of_tyS (h 12)
  obtain ⟨-, j14⟩ := ok_of_tyS (h 13)
  obtain ⟨-, j15⟩ := ok_of_tyS (h 14)
  obtain ⟨-, j16⟩ := ok_of_defeqS (h 15)
  obtain ⟨oBB, j17⟩ := ok_of_tyS (h 16)
  have j18 := holds_of_toBool (h 17)
  have j19 := holds_of_toBool (h 18)
  have j20 := holds_of_toBool (h 19)
  have j21 := holds_of_toBool (h 20)
  obtain ⟨oB, j22⟩ := ok_of_tyS (h 21)
  have j23 := holds_of_toBool (h 22)
  have j24 := holds_of_toBool (h 23)
  obtain ⟨-, j25⟩ := ok_of_tyS (h 24)
  obtain ⟨oG, j26⟩ := ok_of_tyS (h 25)
  obtain ⟨o2, j27⟩ := ok_of_tyS (h 26)
  obtain ⟨-, j28⟩ := ok_of_tyS (h 27)
  obtain ⟨oE, j29⟩ := ok_of_defeqS (h 28)
  obtain ⟨-, j30⟩ := ok_of_tyS (h 29)
  obtain ⟨-, j31⟩ := ok_of_defeqS (h 30)
  obtain ⟨oKc, j32⟩ := ok_of_tyS (h 31)
  obtain ⟨oKt, j33⟩ := ok_of_defeqS (h 32)
  obtain ⟨-, j34⟩ := ok_of_tyS (h 33)
  obtain ⟨-, j35⟩ := ok_of_tyS (h 34)
  have fl : ∀ b₁ b₂ : Bool, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ fapp X (A.lit b₁) (A.lit b₂) ≡ A.lit (f b₁ b₂) :
      A.bool := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    exacts [j18, j19, j20, j21]
  have dl : ∀ b : Bool, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ decT A (A.lit b) ≡ A.lit b : A.bool := by
    intro b
    cases b
    exacts [j23, j24]
  exact ⟨oS, oSc, oSt, oSf, oBc, oBt, oBf, oCc, oCt, oCf, oG, o2, o2b, oMc, o1, oE, oKc, oKt, oB, oBB,
    j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, j15, j16, j17, fl, j22, dl, j25, j26,
    j27, j28, j29, j30, j31, j32, j33, j34, j35⟩

end Check

section B
variable {B : Binds ζ}

/-- The constants that stay opaque in the judgements of `Nat.bitwise`; `Nat.add` first (`stAt`). -/
def bitStops : List Name := [``Nat.add, ``Nat.div, ``Nat.mod, ``Nat.beq]

/-- `bitEqB` with a test `chk` of the judgements. -/
def bitEqOn (chk : GAtoms ζ → BExtra ζ → Bool) (E : Env ζ) (B : Binds ζ) (c : Name) : Bool :=
  match B c, B ``Nat.mod, B ``Nat.beq, B ``Nat.div, B ``Nat.add, B ``Nat, B ``Bool with
  | some (.const (kind := k0) (nl := n0) ηO), some (.const (kind := k1) (nl := n1) ηM),
      some (.const (kind := k2) (nl := n2) ηQ), some (.const (kind := k3) (nl := n3) ηD),
      some (.const (kind := k4) (nl := n4) ηA), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂) =>
    if n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then
      match natSig? ι, boolSig? ι₂, bitParts E B c with
      | some ⟨hN⟩, some ⟨hB⟩, some (Q, P) => s.val == 0 && s₂.val == 0 &&
          chk (gG ηN hN ηB hB
              { Q with
                gcd := ⟨k0, n0, ηO, fun _ => .zero⟩
                mod := ⟨k1, n1, ηM, fun _ => .zero⟩
                beq := ⟨k2, n2, ηQ, fun _ => .zero⟩ })
            (bxM
              { P with
                div := ⟨k3, n3, ηD, fun _ => .zero⟩
                add := ⟨k4, n4, ηA, fun _ => .zero⟩ })
      | _, _, _ => false
    else false
  | _, _, _, _, _, _, _ => false

/-- **The equation of a bitwise operation from the judgements with opaque constants.** -/
theorem opEqAt_bit_of_J {st : List Nat} {k : Nat} {hE : EnvWF E} {c : Name} {op : NatOp}
    {f : Bool → Bool → Bool} (h : ∀ i, bitEqOn (fun A X => bitJ st k hE A X f i) E B c = true)
    (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b))
    (hmod : OpEqAt E B ``Nat.mod opMod) (hbeq : OpEqAt E B ``Nat.beq opBeq)
    (hdiv : OpEqAt E B ``Nat.div opDiv) (hadd : OpEqAt E B ``Nat.add opAdd) :
    OpEqAt E B c op := by
  unfold bitEqOn at h
  split at h
  · rename_i k0 n0 ηO k1 n1 ηM k2 n2 ηQ k3 n3 ηD k4 n4 ηA ι ηN s ι₂ ηB s₂ hO hM hQ hD hA hNb hBb
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB Q P _ _ hQs
        subst hN hB
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hs, hs₂⟩ := (h 0).1
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := bitSchemas_of_J fun i => (h i).2
        rw [gG_eq] at hsch
        have hmodN := natOpEq_of_opEqAt hmod hM hNb (f := fun a b => a % b) rfl (fun _ _ => rfl)
        have hdivN := natOpEq_of_opEqAt hdiv hD hNb (f := fun a b => a / b) rfl (fun _ _ => rfl)
        have haddN := natOpEq_of_opEqAt hadd hA hNb (f := fun a b => a + b) rfl (fun _ _ => rfl)
        have hbeqN := boolOpEq_of_opEqAt hbeq hQ hNb hBb (f := fun a b => a == b) rfl (fun _ _ => rfl)
        have hg := bitEval hsch
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηM (fun _ => .zero)) (Expr.natLit ηN a))
              (Expr.natLit ηN b) ≡ _ : _
            rw [fin0_levels]
            exact hmodN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηD (fun _ => .zero)) (Expr.natLit ηN a))
              (Expr.natLit ηN b) ≡ _ : _
            rw [fin0_levels]
            exact hdivN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηA (fun _ => .zero)) (Expr.natLit ηN a))
              (Expr.natLit ηN b) ≡ _ : _
            rw [fin0_levels]
            exact haddN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηQ (fun _ => .zero)) (Expr.natLit ηN a))
              (Expr.natLit ηN b) ≡ _ : _
            rw [fin0_levels]
            exact hbeqN .nil a b)
        refine opEqAt_nat hO hNb har hop (NatOpEq.ofClosed fun a b => ?_)
        have hd := hg a b
        change E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηO (fun _ => .zero)) (Expr.natLit ηN a))
          (Expr.natLit ηN b) ≡ _ : _ at hd
        rw [fin0_levels] at hd
        exact hd
      · exact absurd (h 0) (by simp)
    · exact absurd (h 0) (by simp)
  · exact absurd (h 0) (by simp)

end B

end Middle.Prim.Eq
