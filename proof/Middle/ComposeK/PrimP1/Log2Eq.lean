import Middle.Prim.Eq.BitStop

/-!
# The equation of `Nat.log2`

Lean v4.36 defines `Nat.log2 n` as `Nat.rec (fun _ => 0) (fun _ ih n => Bool.rec 0 (ih (n / 2) + 1) (Nat.ble 2 n)) n n`: a
recursion on a fuel, here `F fuel n`, that starts at the fuel `n`. No proof occurs in it, so seven judgements in contexts
of `Nat` and `Bool` are enough (`Log2Schemas`).

* The closed terms `F` and `K` are read from the Metalean value of `Nat.log2` (`log2Parts`); `K fuel ih n b` is the step with
  a variable in place of the test. Nothing is proved about how they are read: the judgements are checked for them.
* `log2Go`: the induction on the fuel, with `NatOpEq` of `Nat.div` and `BoolOpEq` of `Nat.ble`; `log2Eval`: the entry.
* `log2J i`: judgement `i` as a run of its own, `Nat.div` and `Nat.ble` opaque; `opEqAt_log2_of_J`: **the equation**. It is
  the first unary one (`NatOp1Eq`).

Counterpart: Metalean `Checker/Fast/Acceleration` (its `Fuel` scheme; it has no `Nat.log2`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq Ctx Sigs Env Expr Subst)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (CH CH.e CH.subst_e s0 ext_mk_last ext_mk_lt snocOk fin0_levels
  boolOpEq_of_opEqAt subst_nat subst_zero subst_succ subst_bool subst_boolLit)
open EraseProof.MachineEnv.GcdFix (lift0 lift0_subst defValueOf)
open Middle.Prim.Eq (defeqS tyS stopOf ok_of_defeqS ok_of_tyS)

namespace Middle.Prim.Log2

variable {ζ : Sigs} {E : Env ζ}

/-- The equations of a unary operation in every context from the closed ones, as `NatOpEq.ofClosed`. -/
theorem natOp1Eq_ofClosed {ηNat : Head ζ (.inductive Metalean.Nat.sig)} {kind : ConstKind}
    {ηOp : Head ζ (.const kind 0)} {f : Nat → Nat}
    (h : ∀ a : Nat, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Expr.op₁ ηOp (Expr.natLit ηNat a) ≡
      Expr.natLit ηNat (f a) : Expr.nat ηNat) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Nat) :
    E[Γ] ⊢ Expr.op₁ ηOp (Expr.natLit ηNat a) ≡ Expr.natLit ηNat (f a) : Expr.nat ηNat := by
  simpa using ((h a).instLevel (fun p : Metalean.Param 0 => (p.elim0 : Metalean.Level ℓ))).wkClosed (Γ := Γ)

/-! ## The terms -/

/-- The atoms of the judgements. -/
structure Atoms (ζ : Sigs) where
  nat : ∀ {n : Nat}, Expr ζ 0 n
  zero : ∀ {n : Nat}, Expr ζ 0 n
  succ : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n
  bool : ∀ {n : Nat}, Expr ζ 0 n
  lit : ∀ {n : Nat}, Bool → Expr ζ 0 n
  log : ∀ {n : Nat}, Expr ζ 0 n
  div : ∀ {n : Nat}, Expr ζ 0 n
  ble : ∀ {n : Nat}, Expr ζ 0 n
  F : ∀ {n : Nat}, Expr ζ 0 n
  K : ∀ {n : Nat}, Expr ζ 0 n

/-- The constants and the closed parts. -/
structure Parts (ζ : Sigs) where
  log : CH ζ
  div : CH ζ
  ble : CH ζ
  F : Expr ζ 0 0
  K : Expr ζ 0 0

def mkAtoms (nat : ∀ {n : Nat}, Expr ζ 0 n) (zero : ∀ {n : Nat}, Expr ζ 0 n)
    (succ : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n) (bool : ∀ {n : Nat}, Expr ζ 0 n)
    (lit : ∀ {n : Nat}, Bool → Expr ζ 0 n) (Q : Parts ζ) : Atoms ζ where
  nat := nat
  zero := zero
  succ := succ
  bool := bool
  lit := lit
  log := Q.log.e
  div := Q.div.e
  ble := Q.ble.e
  F := lift0 Q.F
  K := lift0 Q.K

/-- The atoms at Metalean's `Nat` and `Bool`. -/
abbrev lM (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (Q : Parts ζ) : Atoms ζ :=
  mkAtoms (Expr.nat ηN) (Expr.zero ηN) (Expr.succ ηN) (Expr.bool ηB) (Expr.boolLit ηB) Q

section Terms
variable (A : Atoms ζ) {n : Nat}

def two : Expr ζ 0 n := A.succ (A.succ A.zero)
def logT (a : Expr ζ 0 n) : Expr ζ 0 n := .app A.log a
def halfT (a : Expr ζ 0 n) : Expr ζ 0 n := .app (.app A.div a) (two A)
def testT (a : Expr ζ 0 n) : Expr ζ 0 n := .app (.app A.ble (two A)) a
/-- `F fuel a` -/
def goT (f a : Expr ζ 0 n) : Expr ζ 0 n := .app (.app A.F f) a
/-- `K fuel (F fuel) a b` -/
def stT (f a b : Expr ζ 0 n) : Expr ζ 0 n := .app (.app (.app (.app A.K f) (.app A.F f)) a) b

end Terms

/-! ## The judgements -/

section J
variable (A : Atoms ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- `(n : Nat)` -/
def Γ1 : Ctx ζ 0 0 1 := Ctx.nil.snoc A.nat
/-- `(fuel n : Nat)` -/
def Γ2 : Ctx ζ 0 0 2 := (Γ1 A).snoc A.nat
/-- `(fuel n : Nat) (b : Bool)` -/
def Γ3 : Ctx ζ 0 0 3 := (Γ2 A).snoc A.bool

/-- **The judgements of `Nat.log2`.** -/
structure Log2Schemas (E : Env ζ) : Prop where
  ok1 : E[Γ1 A] ⊢ ok
  ok2 : E[Γ2 A] ⊢ ok
  ok3 : E[Γ3 A] ⊢ ok
  entry : E[Γ1 A] ⊢ logT A (v 0) ≡ goT A (v 0) (v 0) : A.nat
  base : E[Γ1 A] ⊢ goT A A.zero (v 0) ≡ A.zero : A.nat
  step : E[Γ2 A] ⊢ goT A (A.succ (v 0)) (v 1) ≡ stT A (v 0) (v 1) (testT A (v 1)) : A.nat
  stTy : E[Γ3 A] ⊢ stT A (v 0) (v 1) (v 2) : A.nat
  caseT : E[Γ2 A] ⊢ stT A (v 0) (v 1) (A.lit true) ≡ A.succ (goT A (v 0) (halfT A (v 1))) : A.nat
  caseF : E[Γ2 A] ⊢ stT A (v 0) (v 1) (A.lit false) ≡ A.zero : A.nat
  goTy : E[Γ2 A] ⊢ goT A (v 0) (v 1) : A.nat

end J

section Sub
variable {m n : Nat} (σ : Subst ζ 0 m n) (ηN : Head ζ (.inductive Metalean.Nat.sig))
  (ηB : Head ζ (.inductive Metalean.Bool.sig)) (Q : Parts ζ)

theorem lM_nat : ((lM ηN ηB Q).nat : Expr ζ 0 m).subst σ = (lM ηN ηB Q).nat := subst_nat σ ηN
theorem lM_zero : ((lM ηN ηB Q).zero : Expr ζ 0 m).subst σ = (lM ηN ηB Q).zero := subst_zero σ ηN
theorem lM_succ (e : Expr ζ 0 m) :
    ((lM ηN ηB Q).succ e).subst σ = (lM ηN ηB Q).succ (e.subst σ) := subst_succ σ ηN e
theorem lM_bool : ((lM ηN ηB Q).bool : Expr ζ 0 m).subst σ = (lM ηN ηB Q).bool := subst_bool σ ηB
theorem lM_lit (b : Bool) :
    ((lM ηN ηB Q).lit b : Expr ζ 0 m).subst σ = (lM ηN ηB Q).lit b := subst_boolLit σ ηB b
theorem lM_log : ((lM ηN ηB Q).log : Expr ζ 0 m).subst σ = (lM ηN ηB Q).log := rfl
theorem lM_div : ((lM ηN ηB Q).div : Expr ζ 0 m).subst σ = (lM ηN ηB Q).div := rfl
theorem lM_ble : ((lM ηN ηB Q).ble : Expr ζ 0 m).subst σ = (lM ηN ηB Q).ble := rfl
theorem lM_F : ((lM ηN ηB Q).F : Expr ζ 0 m).subst σ = (lM ηN ηB Q).F := lift0_subst Q.F σ
theorem lM_K : ((lM ηN ηB Q).K : Expr ζ 0 m).subst σ = (lM ηN ηB Q).K := lift0_subst Q.K σ

end Sub

/-- The simp set that pushes a substitution through the judgements. -/
syntax "subst_normL" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| subst_normL $[$loc]?) => `(tactic| simp (disch := decide) only [two, logT, halfT, testT,
    goT, stT, Expr.subst, lM_nat, lM_zero, lM_succ, lM_bool, lM_lit, lM_log, lM_div, lM_ble, lM_F, lM_K,
    ext_mk_last, ext_mk_lt] $[$loc]?)

/-! ## The induction on the fuel -/

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
  {Q : Parts ζ}

local notation "Lₘ" => lM ηN ηB Q
local notation "nl" => Expr.natLit ηN

theorem hσ1 (a : Nat) : E[Ctx.nil] ⊢ s0.extend (nl a) ≡ s0.extend (nl a) ⊣ Γ1 (Lₘ) := by
  refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
  subst_normL
  exact Metalean.Expr.natLit_typed ηN a

theorem hσ2 (k : Nat) {u u' : Expr ζ 0 0} (hu : E[Ctx.nil] ⊢ u ≡ u' : (Lₘ).nat) :
    E[Ctx.nil] ⊢ (s0.extend (nl k)).extend u ≡ (s0.extend (nl k)).extend u' ⊣ Γ2 (Lₘ) := by
  refine Metalean.SubstEq.extend ?_ (hσ1 k)
  subst_normL
  exact hu

/-- **`F k a` is `Nat.log2 a` for every fuel `k ≥ a`.** -/
theorem log2Go (h : Log2Schemas (Lₘ) E)
    (hdiv : ∀ a, E[Ctx.nil] ⊢ halfT (Lₘ) (nl a) ≡ nl (a / 2) : (Lₘ).nat)
    (hble : ∀ a, E[Ctx.nil] ⊢ testT (Lₘ) (nl a) ≡ (Lₘ).lit (Nat.ble 2 a) : (Lₘ).bool) (k : Nat) :
    ∀ a, a ≤ k → E[Ctx.nil] ⊢ goT (Lₘ) (nl k) (nl a) ≡ nl (Nat.log2 a) : (Lₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Lₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  induction k with
  | zero =>
    intro a ha
    obtain rfl : a = 0 := Nat.le_zero.1 ha
    have c := Defeq.substitution_congr h.ok1 (hσ1 0) h.base
    subst_normL at c
    rw [show Nat.log2 0 = 0 from rfl]
    exact c
  | succ k ih =>
    intro a ha
    have c1 := Defeq.substitution_congr h.ok2 (hσ2 k (hl a)) h.step
    subst_normL at c1
    have hσ3 : E[Ctx.nil] ⊢ ((s0.extend (nl k)).extend (nl a)).extend (testT (Lₘ) (nl a)) ≡
        ((s0.extend (nl k)).extend (nl a)).extend ((Lₘ).lit (Nat.ble 2 a)) ⊣ Γ3 (Lₘ) := by
      refine Metalean.SubstEq.extend ?_ (hσ2 k (hl a))
      rw [lM_bool]
      exact hble a
    have c2 := Defeq.substitution_congr h.ok3 hσ3 h.stTy
    subst_normL at c2
    cases hba : Nat.ble 2 a with
    | false =>
      rw [hba] at c2
      have c3 := Defeq.substitution_congr h.ok2 (hσ2 k (hl a)) h.caseF
      subst_normL at c3
      have hn : ¬ 2 ≤ a := by
        rw [← @Nat.ble_eq 2 a, hba]
        simp
      rw [Nat.log2_def, ite_eq_right hn]
      exact c1.trans (c2.trans c3)
    | true =>
      rw [hba] at c2
      have c3 := Defeq.substitution_congr h.ok2 (hσ2 k (hl a)) h.caseT
      subst_normL at c3
      have hn : 2 ≤ a := by rw [← @Nat.ble_eq 2 a, hba]
      have c4 := Defeq.substitution_congr h.ok2 (hσ2 k (hdiv a)) h.goTy
      subst_normL at c4
      have c5 := ih (a / 2) (by omega)
      rw [Nat.log2_def, ite_eq_left hn]
      exact c1.trans (c2.trans (c3.trans (Metalean.Expr.succ_congr (c4.trans c5))))

/-- **`Nat.log2` on literals.** -/
theorem log2Eval (h : Log2Schemas (Lₘ) E)
    (hdiv : ∀ a, E[Ctx.nil] ⊢ halfT (Lₘ) (nl a) ≡ nl (a / 2) : (Lₘ).nat)
    (hble : ∀ a, E[Ctx.nil] ⊢ testT (Lₘ) (nl a) ≡ (Lₘ).lit (Nat.ble 2 a) : (Lₘ).bool) (a : Nat) :
    E[Ctx.nil] ⊢ logT (Lₘ) (nl a) ≡ nl (Nat.log2 a) : (Lₘ).nat := by
  have c := Defeq.substitution_congr h.ok1 (hσ1 a) h.entry
  subst_normL at c
  exact c.trans (log2Go h hdiv hble a a (Nat.le_refl a))

end Eval

/-! ## The check -/

section Check

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- The atoms at the heads at their own signatures. -/
def lG {ιN ιB : Metalean.IndSig} (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig)
    (ηB : Head ζ (.inductive ιB)) (hB : ιB = Metalean.Bool.sig) (Q : Parts ζ) : Atoms ζ :=
  mkAtoms (natG ηN hN) (zeroG ηN hN) (succG ηN hN) (boolG ηB hB) (boolLitG ηB hB) Q

theorem lG_eq (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (Q : Parts ζ) : lG ηN rfl ηB rfl Q = lM ηN ηB Q := by
  simp only [lG, lM, natG_eq, zeroG_eq, boolG_eq]
  congr 1
  · funext n e
    exact succG_eq ηN e
  · funext n b
    exact boolLitG_eq ηB b

def c1 (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ1 A] ⊢ ok)) := snocOk k hE ctxWF_nil A.nat

def c2 (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ2 A] ⊢ ok)) := do
  let ⟨o⟩ ← c1 k hE A
  snocOk k hE o A.nat

def c3 (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ3 A] ⊢ ok)) := do
  let ⟨o⟩ ← c2 k hE A
  snocOk k hE o A.bool

/-- Judgement `i`, with the constants at `st` opaque. -/
def log2J₀ (st : List Nat) (k : Nat) (hE : EnvWF E) (i : Nat) (A : Atoms ζ) : Bool :=
  match i with
  | 0 => defeqS st k hE (c1 k hE A) A.nat (logT A (v 0)) (goT A (v 0) (v 0))
  | 1 => defeqS st k hE (c1 k hE A) A.nat (goT A A.zero (v 0)) A.zero
  | 2 => defeqS st k hE (c2 k hE A) A.nat (goT A (A.succ (v 0)) (v 1)) (stT A (v 0) (v 1) (testT A (v 1)))
  | 3 => tyS st k hE (c3 k hE A) (stT A (v 0) (v 1) (v 2)) A.nat
  | 4 => defeqS st k hE (c2 k hE A) A.nat (stT A (v 0) (v 1) (A.lit true))
      (A.succ (goT A (v 0) (halfT A (v 1))))
  | 5 => defeqS st k hE (c2 k hE A) A.nat (stT A (v 0) (v 1) (A.lit false)) A.zero
  | 6 => tyS st k hE (c2 k hE A) (goT A (v 0) (v 1)) A.nat
  | _ + 7 => true

/-- The constants that stay opaque. -/
def log2Stops : List Name := [``Nat.div, ``Nat.ble]

/-- **Judgement `i`**, with its opaque constants. -/
def log2J (k : Nat) (hE : EnvWF E) (B : Binds ζ) (i : Nat) (A : Atoms ζ) : Bool :=
  log2J₀ (stopOf B log2Stops) k hE i A

theorem log2Schemas_of_J {st : List Nat} {k : Nat} {hE : EnvWF E} {A : Atoms ζ}
    (h : ∀ i < 7, log2J₀ st k hE i A = true) : Log2Schemas A E := by
  obtain ⟨o1, j1⟩ := ok_of_defeqS (h 0 (by decide))
  obtain ⟨-, j2⟩ := ok_of_defeqS (h 1 (by decide))
  obtain ⟨o2, j3⟩ := ok_of_defeqS (h 2 (by decide))
  obtain ⟨o3, j4⟩ := ok_of_tyS (h 3 (by decide))
  obtain ⟨-, j5⟩ := ok_of_defeqS (h 4 (by decide))
  obtain ⟨-, j6⟩ := ok_of_defeqS (h 5 (by decide))
  obtain ⟨-, j7⟩ := ok_of_tyS (h 6 (by decide))
  exact ⟨o1, o2, o3, j1, j2, j3, j4, j5, j6, j7⟩

end Check

/-! ## The check on `B` and the equation -/

/-- A `Bool.rec` with a variable in place of its argument, as a function of it. -/
def absMajor (bool : Expr ζ 0 3) : Expr ζ 0 3 → Option (Expr ζ 0 3)
  | .recr η s ls l ps ms mins is _ =>
    let w : Expr ζ 0 3 → Expr ζ 0 4 := fun e => e.subst fun i => .var i.castSucc
    some (.lam bool (.recr η s ls l (fun i => w (ps i)) (fun i => w (ms i)) (fun s c => w (mins s c))
      (fun i => w (is i)) (.var (Fin.last 3))))
  | _ => none

/-- `F` and `K` of a value `fun n => Nat.rec z (fun fuel ih n => Bool.rec e t (Nat.ble 2 n)) n n`. -/
def log2Parts (bool : Expr ζ 0 3) : Expr ζ 0 0 → Option (Expr ζ 0 0 × Expr ζ 0 0)
  | .lam T (.app (.recr (ι := ι) η s ls l ps ms mins is maj) _) =>
    if h : 1 < ι.nctors s then
      match (mins s ⟨1, h⟩).subst (fun _ => T) with
      | .lam T1 (.lam T2 (.lam T3 b)) => (absMajor bool b).map fun b' =>
          (.lam T (.recr η s ls l ps ms mins is maj), .lam T1 (.lam T2 (.lam T3 b')))
      | _ => none
    else none
  | _ => none

/-- `Nat.log2`'s judgements with the check `chk`, when `B` binds it. -/
def log2EqOn (chk : Atoms ζ → Bool) (E : Env ζ) (B : Binds ζ) : Bool :=
  match B ``Nat.log2, B ``Nat.div, B ``Nat.ble, B ``Nat, B ``Bool with
  | none, _, _, _, _ => true
  | some (.const (kind := k1) (nl := n1) ηG), some (.const (kind := k2) (nl := n2) ηD),
      some (.const (kind := k3) (nl := n3) ηL), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂) =>
    if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨hN⟩, some ⟨hB⟩ =>
        match (defValueOf E B ``Nat.log2).bind (log2Parts (boolG ηB hB)) with
        | some (F, K) => s.val == 0 && s₂.val == 0 &&
            chk (lG ηN hN ηB hB ⟨⟨k1, n1, ηG, fun _ => .zero⟩, ⟨k2, n2, ηD, fun _ => .zero⟩,
              ⟨k3, n3, ηL, fun _ => .zero⟩, F, K⟩)
        | none => false
      | _, _ => false
    else false
  | _, _, _, _, _ => false

/-- **The equation of `Nat.log2` from one run per judgement.** -/
theorem opEqAt_log2_of_J {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ i < 7, log2EqOn (log2J k hE B i) E B = true)
    (hdiv : OpEqAt E B ``Nat.div opDiv) (hble : OpEqAt E B ``Nat.ble opBle) :
    OpEqAt E B ``Nat.log2 opLog2 := by
  unfold log2EqOn at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k1 n1 ηG k2 n2 ηD k3 n3 ηL ι ηN s ι₂ ηB s₂ hG hD hL hNb hBb
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB _ _
        subst hN hB
        split at h
        · rename_i F K _
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hs, hs₂⟩ := (h 0 (by decide)).1
          have e : s = 0 := Fin.ext hs
          have e₂ : s₂ = 0 := Fin.ext hs₂
          subst e e₂
          have hsch := log2Schemas_of_J (st := stopOf B log2Stops) (k := k) (hE := hE)
            fun i hi => (h i hi).2
          rw [lG_eq] at hsch
          have hdivN := natOpEq_of_opEqAt hdiv hD hNb (f := fun a b => a / b) rfl (fun _ _ => rfl)
          have hbleN := boolOpEq_of_opEqAt hble hL hNb hBb (f := Nat.ble) rfl (fun _ _ => rfl)
          have hlog := log2Eval hsch
            (fun a => by
              show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηD (fun _ => .zero)) (Expr.natLit ηN a))
                (Expr.natLit ηN 2) ≡ _ : _
              rw [fin0_levels]
              exact hdivN .nil a 2)
            (fun a => by
              show E[Ctx.nil] ⊢ Expr.app (Expr.app (.const ηL (fun _ => .zero)) (Expr.natLit ηN 2))
                (Expr.natLit ηN a) ≡ _ : _
              rw [fin0_levels]
              exact hbleN .nil 2 a)
          refine opEqAt_of hG hNb fun ℓ n Γ xs hl => ?_
          obtain ⟨a₀, rfl⟩ := List.length_eq_one_iff.mp hl
          refine natOp1Eq_ofClosed (f := Nat.log2) (fun a => ?_) Γ a₀
          have hd := hlog a
          change E[Ctx.nil] ⊢ Expr.app (.const ηG (fun _ => .zero)) (Expr.natLit ηN a) ≡ _ : _ at hd
          rw [fin0_levels] at hd
          exact hd
        · exact absurd (h 0 (by decide)) (by simp)
      · exact absurd (h 0 (by decide)) (by simp)
    · exact absurd (h 0 (by decide)) (by simp)
  · exact absurd (h 0 (by decide)) (by simp)

end Middle.Prim.Log2
