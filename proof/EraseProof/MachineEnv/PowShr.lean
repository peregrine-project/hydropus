import EraseProof.MachineEnv.SubShl

/-!
# `NatOpEq` for `Nat.pow`; `Nat.shiftRight` relative to `Nat.div`

As `SubShl.lean`: the equations of Metalean's `Pow.Spec` and `ShiftRight.Spec`
(`Checker/Fast/Acceleration/Pow.lean`, `ShiftRight.lean`) as open equations of Metalean terms,
the induction on literals (Metalean's `LiteralRec`), and the checks by `SlowF`.

* `Nat.pow` steps through `Nat.mul` (`x ^ (y+1) ≡ mul (x ^ y) x`); its induction uses
  `NatOpEq` of the bound `Nat.mul` and the typing of `Nat.mul` (Metalean's `Pow.Spec.mulCongr`).
* `Nat.shiftRight` steps through `Nat.div` (`x >>> (y+1) ≡ div (x >>> y) 2`);
  `natOpEq_shr` takes `NatOpEq` of the bound `Nat.div` as a hypothesis (`DivGo.lean` provides
  `OpEqAt` at `Nat.div`).

Counterpart: Metalean's `Pow.Spec.eval`, `ShiftRight.Spec.eval`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)

namespace EraseProof.MachineEnv

variable {ζ : Sigs} {E : Env ζ} {kind kind' : ConstKind}

/-- **The equations of `Nat.pow`** (`Pow.base`, `Pow.step`, `Pow.mulCongr` of Metalean) at the
`Nat.mul` constant `ηMul`. -/
structure PowSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηMul : Head ζ (.const kind' 0)) (ηOp : Head ζ (.const kind 0)) : Prop where
  base : E[ctxN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηNat) ≡
    Metalean.Expr.natLit ηNat 1 : Metalean.Expr.nat ηNat
  step : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.op₂ ηMul (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) (.var 0) :
    Metalean.Expr.nat ηNat
  mulTy : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηMul (.var 0) (.var 1) : Metalean.Expr.nat ηNat

/-- **The equations of `Nat.shiftRight`** (`ShiftRight.base`, `ShiftRight.step`,
`ShiftRight.divCongr` of Metalean) at the `Nat.div` constant `ηDiv`. -/
structure ShrSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηDiv : Head ζ (.const kind' 0)) (ηOp : Head ζ (.const kind 0)) : Prop where
  base : E[ctxN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηNat) ≡ .var 0 :
    Metalean.Expr.nat ηNat
  step : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.op₂ ηDiv (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) (Metalean.Expr.natLit ηNat 2) :
    Metalean.Expr.nat ηNat
  divTy : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηDiv (.var 0) (.var 1) : Metalean.Expr.nat ηNat

/-! ## Instantiation -/

section Inst
variable {ℓ n : Nat} (ηNat : Head ζ (.inductive Metalean.Nat.sig)) (ηOp : Head ζ (.const kind 0))
  (ηQ : Head ζ (.const kind' 0))

theorem inst_natLit (c : Nat) (v : Metalean.Expr ζ ℓ n) :
    (Metalean.Expr.natLit ηNat c : Metalean.Expr ζ ℓ (n + 1)).inst v =
      Metalean.Expr.natLit ηNat c := by
  induction c with
  | zero => exact inst_zero ηNat v
  | succ c ih =>
    simp only [Metalean.Expr.natLit] at ih ⊢
    simp [Metalean.Expr.inst, Fin.fun_vecEmpty] at ih ⊢
    simp [fun1_eq]

theorem inst_div_op (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) (Metalean.Expr.natLit ηNat 2) :
      Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp (.var 0) v) (Metalean.Expr.natLit ηNat 2) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext1_2, ext0_2, fun1_eq]

theorem inst_div_oplit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.natLit ηNat c))
      (Metalean.Expr.natLit ηNat 2) : Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp v (Metalean.Expr.natLit ηNat c))
        (Metalean.Expr.natLit ηNat 2) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

end Inst

section Ind
variable {ηNat : Head ζ (.inductive Metalean.Nat.sig)}

/-- **`NatOpEq` for `Nat.pow`** from its equations and `NatOpEq` of the `Nat.mul` it steps
through. -/
theorem natOpEq_pow {ηMul : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : PowSchemas E ηNat ηMul ηOp) (hmul : NatOpEq E ηNat ηMul (fun a b => a * b)) :
    NatOpEq E ηNat ηOp (fun a b => a ^ b) := by
  refine NatOpEq.ofClosed fun a c => ?_
  induction c with
  | zero =>
    have h0 := Defeq.inst_congr h.base (lit_typed a)
    rw [inst_var_zero, inst_natLit, inst_nat] at h0
    exact h0
  | succ c ih =>
    have h1 := Defeq.inst_congr h.step (lit_typed1 c)
    rw [inst_var_succ, inst_add_op, inst_nat] at h1
    have h2 := Defeq.inst_congr h1 (lit_typed a)
    rw [inst_var_succlit, inst_add_oplit, inst_nat] at h2
    rw [Nat.pow_succ]
    exact h2.trans ((op2_congr_left h.mulTy ih a).trans (hmul _ _ _))

/-- **`NatOpEq` for `Nat.shiftRight`** from its equations and `NatOpEq` of the `Nat.div` it
steps through. -/
theorem natOpEq_shr {ηDiv : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : ShrSchemas E ηNat ηDiv ηOp) (hdiv : NatOpEq E ηNat ηDiv (fun a b => a / b)) :
    NatOpEq E ηNat ηOp (fun a b => a >>> b) := by
  refine NatOpEq.ofClosed fun a c => ?_
  induction c with
  | zero =>
    have h0 := Defeq.inst_congr h.base (lit_typed a)
    rw [inst_var_zero, inst_var0, inst_nat] at h0
    exact h0
  | succ c ih =>
    have h1 := Defeq.inst_congr h.step (lit_typed1 c)
    rw [inst_var_succ, inst_div_op, inst_nat] at h1
    have h2 := Defeq.inst_congr h1 (lit_typed a)
    rw [inst_var_succlit, inst_div_oplit, inst_nat] at h2
    rw [Nat.shiftRight_succ]
    exact h2.trans ((op2_congr_left h.divTy ih 2).trans (hdiv _ _ _))

end Ind

/-! ## The checks -/

section G
variable {ℓ n : Nat}

/-- The literal `1` built from the head at its own signature. -/
def oneG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Nat.sig) :
    Metalean.Expr ζ ℓ n :=
  succG η h (zeroG η h)

theorem oneG_eq (η : Head ζ (.inductive Metalean.Nat.sig)) :
    (oneG η rfl : Metalean.Expr ζ ℓ n) = Metalean.Expr.natLit η 1 := by
  simp only [oneG, succG_eq, zeroG_eq, Metalean.Expr.natLit]

end G

/-- **The check of `PowSchemas`.** -/
def powSchemasG (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl nl' : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηM : Head ζ (.const kind' nl'))
    (hM : nl' = 0) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (oneG ηN hN)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηM hM (opG ηOp hO (.var 0) (.var 1)) (.var 0))).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηM hM (.var 0) (.var 1)) (opG ηM hM (.var 0) (.var 1))).toBool

theorem powSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηM : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : powSchemasG k hE ηN rfl ηM rfl ηOp rfl = true) : PowSchemas E ηN ηM ηOp := by
  simp only [powSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  have d2 := holds_of_toBool h2
  simp only [natG_eq, zeroG_eq, succG_eq, opG_eq, oneG_eq] at d0 d1 d2
  exact ⟨d0, d1, d2⟩

/-- **The check of `ShrSchemas`.** -/
def shrSchemasG (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl nl' : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηD : Head ζ (.const kind' nl'))
    (hD : nl' = 0) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (.var 0)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηD hD (opG ηOp hO (.var 0) (.var 1)) (twoG ηN hN))).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηD hD (.var 0) (.var 1)) (opG ηD hD (.var 0) (.var 1))).toBool

theorem shrSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηD : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : shrSchemasG k hE ηN rfl ηD rfl ηOp rfl = true) : ShrSchemas E ηN ηD ηOp := by
  simp only [shrSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  have d2 := holds_of_toBool h2
  simp only [natG_eq, zeroG_eq, succG_eq, opG_eq, twoG_eq] at d0 d1 d2
  exact ⟨d0, d1, d2⟩

/-! ## The checks on `B` -/

section B
variable {B : Binds ζ}

/-- The check of `Nat.pow`'s equations, when `B` binds it (at the `Nat.mul` that `B` binds). -/
def powEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.pow, B ``Nat, B ``Nat.mul with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.const (nl := nl₂) ηM) =>
    if h : nl = 0 then
      if h₂ : nl₂ = 0 then
        match natSig? ι with
        | some ⟨h1⟩ => s.val == 0 && powSchemasG k hE ηN h1 ηM h₂ ηOp h
        | none => false
      else false
    else false
  | _, _, _ => false

theorem opEqAt_pow_of_B {k : Nat} {hE : EnvWF E} (h : powEqB k E hE B = true)
    (hmul : OpEqAt E B ``Nat.mul opMul) : OpEqAt E B ``Nat.pow opPow := by
  unfold powEqB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s kind₂ nl₂ ηM hb hN hM
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i hnl₂
        subst hnl₂
        split at h
        · rename_i h1 _
          subst h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hs, hc⟩ := h
          have e : s = 0 := Fin.ext hs
          subst e
          exact opEqAt_nat hb hN rfl (fun _ _ => rfl) (natOpEq_pow (powSchemas_of_G hc)
            (natOpEq_of_opEqAt hmul hM hN rfl (fun _ _ => rfl)))
        · cases h
      · cases h
    · cases h
  · cases h

/-- The check of `Nat.shiftRight`'s equations, when `B` binds it (at the `Nat.div` that `B`
binds). -/
def shrEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.shiftRight, B ``Nat, B ``Nat.div with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.const (nl := nl₂) ηD) =>
    if h : nl = 0 then
      if h₂ : nl₂ = 0 then
        match natSig? ι with
        | some ⟨h1⟩ => s.val == 0 && shrSchemasG k hE ηN h1 ηD h₂ ηOp h
        | none => false
      else false
    else false
  | _, _, _ => false

/-- `OpEqAt` at `Nat.shiftRight`, relative to `OpEqAt` at `Nat.div`. -/
theorem opEqAt_shr_of_B {k : Nat} {hE : EnvWF E} (h : shrEqB k E hE B = true)
    (hdiv : OpEqAt E B ``Nat.div opDiv) : OpEqAt E B ``Nat.shiftRight opShiftRight := by
  unfold shrEqB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s kind₂ nl₂ ηD hb hN hD
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i hnl₂
        subst hnl₂
        split at h
        · rename_i h1 _
          subst h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hs, hc⟩ := h
          have e : s = 0 := Fin.ext hs
          subst e
          exact opEqAt_nat hb hN rfl (fun _ _ => rfl) (natOpEq_shr (shrSchemas_of_G hc)
            (natOpEq_of_opEqAt hdiv hD hN rfl (fun _ _ => rfl)))
        · cases h
      · cases h
    · cases h
  · cases h

end B

end EraseProof.MachineEnv
