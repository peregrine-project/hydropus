import EraseProof.MachineEnv.ModGo

/-!
# `NatOpEq` for `Nat.gcd` through `WellFounded.Nat.fix`

Lean's `Nat.gcd m n` is `Nat.gcd._unary ⟨m, n⟩`, and `Nat.gcd._unary` is
`WellFounded.Nat.fix α μ h F` with the measure `h ⟨m, n⟩ = m`: the fuel recursion
`WellFounded.Nat.fix.go α μ h F (eager (m + 1)) ⟨m, n⟩ p`, whose step at fuel `k + 1` is
`F ⟨m, n⟩ (fun y hy => go k y …)`, i.e. `dite (m = 0) (fun _ => n)
(fun h' => go k ⟨n % m, m⟩ …)`. Metalean proves the per-operation equality of such operations by
its `NatFix` scheme on the fast checker's environments (`Checker/Fast/Acceleration/NatFix.lean`,
`Gcd.lean`). Here, as in `DivGo.lean`:

* the closed terms `α`, `μ`, `h`, `F` are read from the Metalean value of `Nat.gcd._unary`
  (`fixParts`); `Eq` and `PSigma.mk` are built from their heads without casts;
* `GcdSchemas`: the open judgements (contexts bind proofs), checked by `SlowF`;
* `goEvalG`: the induction on the fuel; the branch `Nat.beq m 0` is decided through `BoolOpEq` of
  `Nat.beq`, `n % m` through `NatOpEq` of `Nat.mod`; `eagerEval`: `WellFounded.Nat.eager k ≡ k`
  on literals; `gcdEval`: the entry.

Counterpart: Metalean's `NatFix` scheme and its `Gcd.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env Expr Subst)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)
open EraseProof.MachineEnv.DivGo (CH CH.e CH.subst_e s0 ext_mk_last ext_mk_lt snocOk tyCheck
  defeqIn tyIn ok_of_defeqIn ok_of_tyIn chOf fin0_levels boolOpEq_of_opEqAt subst_nat subst_zero
  subst_succ subst_bool subst_boolLit)

namespace EraseProof.MachineEnv.GcdFix

variable {ζ : Sigs} {E : Env ζ}

/-- A closed term at every context size. -/
def lift0 (e : Expr ζ 0 0) {n : Nat} : Expr ζ 0 n := e.subst (fun i => i.elim0)

@[simp] theorem lift0_subst (e : Expr ζ 0 0) {m n : Nat} (σ : Subst ζ 0 m n) :
    (lift0 e : Expr ζ 0 m).subst σ = lift0 e := by
  simp only [lift0, Expr.subst_subst]
  congr 1
  funext i
  exact i.elim0

/-- The atoms of the judgements of `Nat.gcd`. -/
structure GAtoms (ζ : Sigs) where
  nat : ∀ {n : Nat}, Expr ζ 0 n
  zero : ∀ {n : Nat}, Expr ζ 0 n
  succ : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n
  bool : ∀ {n : Nat}, Expr ζ 0 n
  lit : ∀ {n : Nat}, Bool → Expr ζ 0 n
  /-- `@Eq Nat a b` -/
  eqN : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n
  /-- `@Eq Bool a b` -/
  eqB : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n
  /-- `@PSigma.mk Nat (fun _ => Nat) a b` -/
  pmk : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n
  /-- `@LT.lt Nat instLTNat` -/
  lt : ∀ {n : Nat}, Expr ζ 0 n
  gcd : ∀ {n : Nat}, Expr ζ 0 n
  /-- `@WellFounded.Nat.fix.go α μ h F` -/
  go : ∀ {n : Nat}, Expr ζ 0 n
  eager : ∀ {n : Nat}, Expr ζ 0 n
  beq : ∀ {n : Nat}, Expr ζ 0 n
  mod : ∀ {n : Nat}, Expr ζ 0 n
  refl : ∀ {n : Nat}, Expr ζ 0 n
  /-- `Nat.decEq._proof_1` -/
  prE : ∀ {n : Nat}, Expr ζ 0 n
  /-- `@WellFounded.Nat.fix._proof_1 α h` -/
  fp1 : ∀ {n : Nat}, Expr ζ 0 n
  /-- `@WellFounded.Nat.fix._proof_2 α h` -/
  fp2 : ∀ {n : Nat}, Expr ζ 0 n
  /-- `Nat.gcd._unary._proof_1` -/
  gp1 : ∀ {n : Nat}, Expr ζ 0 n
  /-- `Bool.casesOn.{1}` -/
  cases : ∀ {n : Nat}, Expr ζ 0 n
  /-- `Decidable.decide` -/
  dec : ∀ {n : Nat}, Expr ζ 0 n
  /-- `Decidable.reflects_decide` -/
  rdec : ∀ {n : Nat}, Expr ζ 0 n
  /-- `instDecidableEqBool` -/
  deqB : ∀ {n : Nat}, Expr ζ 0 n

section Terms
variable (A : GAtoms ζ) {n : Nat}

def ap2 (f a b : Expr ζ 0 n) : Expr ζ 0 n := Expr.app (Expr.app f a) b

def ltT (a b : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.lt a b
def beqT (a b : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.beq a b
def modT (a b : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.mod a b
def gcdT (a b : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.gcd a b
def reflT (c p : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.refl c p
def prET (a b : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.prE a b
def eagerT (a : Expr ζ 0 n) : Expr ζ 0 n := Expr.app A.eager a
/-- `go fuel x h` -/
def goT (f x h : Expr ζ 0 n) : Expr ζ 0 n := Expr.app (Expr.app (Expr.app A.go f) x) h
/-- `WellFounded.Nat.fix._proof_1 α h fuel x hfuel y hy` -/
def fp1T (f x h y hy : Expr ζ 0 n) : Expr ζ 0 n :=
  Expr.app (Expr.app (Expr.app (Expr.app (Expr.app A.fp1 f) x) h) y) hy
def fp2T (x : Expr ζ 0 n) : Expr ζ 0 n := Expr.app A.fp2 x
def gp1T (m k h : Expr ζ 0 n) : Expr ζ 0 n := Expr.app (ap2 A.gp1 m k) h
/-- `Decidable.decide (x = true) (instDecidableEqBool x true)` -/
def decT (x : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.dec (A.eqB x (A.lit true)) (ap2 A.deqB x (A.lit true))
/-- `Decidable.reflects_decide (x = true) (instDecidableEqBool x true)` -/
def rdecT (x : Expr ζ 0 n) : Expr ζ 0 n :=
  ap2 A.rdec (A.eqB x (A.lit true)) (ap2 A.deqB x (A.lit true))

/-- `Bool.casesOn (motive := fun c => Bool.Reflects c P → Nat) c e t r`, with `P`, `e`, `t` given
under one more binder (`P` and the branch bodies at size `n + 1`, the branch binder types at
`n`). -/
def caseT (P : Expr ζ 0 (n + 1)) (Pe Pt : Expr ζ 0 n) (be bt : Expr ζ 0 (n + 1)) (c r : Expr ζ 0 n) :
    Expr ζ 0 n :=
  Expr.app (Expr.app (Expr.app (Expr.app (Expr.app A.cases
    (.lam A.bool (.forallE (reflT A (.var (Fin.last n)) P) A.nat))) c)
    (.lam (reflT A (A.lit false) Pe) be)) (.lam (reflT A (A.lit true) Pt) bt)) r

end Terms

/-! ## The judgements -/

section J
variable (A : GAtoms ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- The `dite (m = 0)` of the step, in a context `(fuel m n : Nat) (h : m < fuel + 1) …` of size
`k + 4`: the condition `m = 0` (at size `k + 5` for the motive), the branches `n` and
`go fuel ⟨n % m, m⟩ (fix._proof_1 … (gcd._unary._proof_1 m n h'))`. -/
def stepCase {k : Nat} (c r : Expr ζ 0 (k + 4)) : Expr ζ 0 (k + 4) :=
  caseT A (A.eqN (.var ⟨1, by omega⟩) A.zero) (A.eqN (.var ⟨1, by omega⟩) A.zero)
    (A.eqN (.var ⟨1, by omega⟩) A.zero)
    (goT A (.var ⟨0, by omega⟩) (A.pmk (modT A (.var ⟨2, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩))
      (fp1T A (.var ⟨0, by omega⟩) (A.pmk (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (.var ⟨3, by omega⟩)
        (A.pmk (modT A (.var ⟨2, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨1, by omega⟩))
        (gp1T A (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.var ⟨k + 4, by omega⟩))))
    (.var ⟨2, by omega⟩)
    c r

/-- The `ite` of `WellFounded.Nat.eager k`, in a context `(k : Nat) …` of size `j + 1`. -/
def eagerCase {j : Nat} (c r : Expr ζ 0 (j + 1)) : Expr ζ 0 (j + 1) :=
  caseT A (A.eqB (beqT A (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩)) (A.lit true))
    (A.eqB (beqT A (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩)) (A.lit true))
    (A.eqB (beqT A (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩)) (A.lit true))
    (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩) c r

/-- `(fuel m n : Nat) (h : m < fuel + 1)` -/
def Γs : Ctx ζ 0 0 4 :=
  (((Ctx.nil.snoc A.nat).snoc A.nat).snoc A.nat).snoc (ltT A (v 1) (A.succ (v 0)))
/-- `Γs, (c : Bool) (r : Bool.Reflects c (m = 0))` -/
def Γsc : Ctx ζ 0 0 6 := ((Γs A).snoc A.bool).snoc (reflT A (v 4) (A.eqN (v 1) A.zero))
/-- `Γs, (r : Bool.Reflects b (m = 0))` -/
def Γsb (b : Bool) : Ctx ζ 0 0 5 := (Γs A).snoc (reflT A (A.lit b) (A.eqN (v 1) A.zero))
/-- `(fuel m n : Nat) (h : m < fuel)` -/
def Γg : Ctx ζ 0 0 4 := (((Ctx.nil.snoc A.nat).snoc A.nat).snoc A.nat).snoc (ltT A (v 1) (v 0))
/-- `(a b : Nat)` -/
def Γ2 : Ctx ζ 0 0 2 := (Ctx.nil.snoc A.nat).snoc A.nat
/-- `(m : Nat) (c : Bool)` -/
def Γmc : Ctx ζ 0 0 2 := (Ctx.nil.snoc A.nat).snoc A.bool
/-- `(m : Nat)` -/
def Γ1 : Ctx ζ 0 0 1 := Ctx.nil.snoc A.nat
/-- `(m n : Nat) (p : m < eager (m + 1))` -/
def Γe : Ctx ζ 0 0 3 := (Γ2 A).snoc (ltT A (v 0) (eagerT A (A.succ (v 0))))
/-- `(k : Nat) (c : Bool) (r : Bool.Reflects c ((k == k) = true))` -/
def Γkc : Ctx ζ 0 0 3 :=
  (Γmc A).snoc (reflT A (v 1) (A.eqB (beqT A (v 0) (v 0)) (A.lit true)))
/-- `(k : Nat) (r : Bool.Reflects true ((k == k) = true))` -/
def Γkt : Ctx ζ 0 0 2 := (Γ1 A).snoc (reflT A (A.lit true) (A.eqB (beqT A (v 0) (v 0)) (A.lit true)))
/-- `(x : Bool)` -/
def Γb : Ctx ζ 0 0 1 := Ctx.nil.snoc A.bool

/-- **The judgements of `Nat.gcd`** (Metalean's `NatFix` schemas, with the branches through
`Bool.casesOn`). -/
structure GcdSchemas (E : Env ζ) : Prop where
  okS : E[Γs A] ⊢ ok
  okSc : E[Γsc A] ⊢ ok
  okSt : E[Γsb A true] ⊢ ok
  okSf : E[Γsb A false] ⊢ ok
  okG : E[Γg A] ⊢ ok
  ok2 : E[Γ2 A] ⊢ ok
  okMc : E[Γmc A] ⊢ ok
  ok1 : E[Γ1 A] ⊢ ok
  okE : E[Γe A] ⊢ ok
  okKc : E[Γkc A] ⊢ ok
  okKt : E[Γkt A] ⊢ ok
  okB : E[Γb A] ⊢ ok
  /-- `go (fuel+1) ⟨m, n⟩ h ≡ Bool.casesOn (m == 0) … (Nat.decEq._proof_1 m 0)` -/
  unf : E[Γs A] ⊢ goT A (A.succ (v 0)) (A.pmk (v 1) (v 2)) (v 3) ≡
    stepCase A (beqT A (v 1) A.zero) (prET A (v 1) A.zero) : A.nat
  caseTy : E[Γsc A] ⊢ stepCase A (v 4) (v 5) : A.nat
  caseT : E[Γsb A true] ⊢ stepCase A (A.lit true) (v 4) ≡ v 2 : A.nat
  caseF : E[Γsb A false] ⊢ stepCase A (A.lit false) (v 4) ≡
    goT A (v 0) (A.pmk (modT A (v 2) (v 1)) (v 1))
      (fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3) (A.pmk (modT A (v 2) (v 1)) (v 1))
        (gp1T A (v 1) (v 2) (v 4))) : A.nat
  fpTy : E[Γsb A false] ⊢ fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3) (A.pmk (modT A (v 2) (v 1)) (v 1))
      (gp1T A (v 1) (v 2) (v 4)) : ltT A (modT A (v 2) (v 1)) (v 0)
  goTy : E[Γg A] ⊢ goT A (v 0) (A.pmk (v 1) (v 2)) (v 3) : A.nat
  ltTy : E[Γ2 A] ⊢ ltT A (v 0) (v 1) : Expr.prop
  reflTy : E[Γmc A] ⊢ reflT A (v 1) (A.eqN (v 0) A.zero) : Expr.prop
  prTy : E[Γ1 A] ⊢ prET A (v 0) A.zero : reflT A (beqT A (v 0) A.zero) (A.eqN (v 0) A.zero)
  entry : E[Γe A] ⊢ gcdT A (v 0) (v 1) ≡ goT A (eagerT A (A.succ (v 0))) (A.pmk (v 0) (v 1)) (v 2) :
    A.nat
  fp2Ty : E[Γ2 A] ⊢ fp2T A (A.pmk (v 0) (v 1)) : ltT A (v 0) (eagerT A (A.succ (v 0)))
  eagerUnf : E[Γ1 A] ⊢ eagerT A (v 0) ≡ eagerCase A (decT A (beqT A (v 0) (v 0)))
    (rdecT A (beqT A (v 0) (v 0))) : A.nat
  eagerTy : E[Γkc A] ⊢ eagerCase A (v 1) (v 2) : A.nat
  eagerT' : E[Γkt A] ⊢ eagerCase A (A.lit true) (v 1) ≡ v 0 : A.nat
  rdecTy : E[Γ1 A] ⊢ rdecT A (beqT A (v 0) (v 0)) :
    reflT A (decT A (beqT A (v 0) (v 0))) (A.eqB (beqT A (v 0) (v 0)) (A.lit true))
  reflTyK : E[Γmc A] ⊢ reflT A (v 1) (A.eqB (beqT A (v 0) (v 0)) (A.lit true)) : Expr.prop
  decTy : E[Γb A] ⊢ decT A (v 0) : A.bool
  decLit : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ decT A (A.lit true) ≡ A.lit true : A.bool

end J

/-! ## The atoms at the heads -/

/-- The heads, constants and closed parts of the judgements of `Nat.gcd`. -/
structure GParts (ζ : Sigs) where
  {ιE : Metalean.IndSig}
  ηE : Head ζ (.inductive ιE)
  sE : Fin ιE.nsorts
  {ιP : Metalean.IndSig}
  ηP : Head ζ (.inductive ιP)
  sP : Fin ιP.nsorts
  cP : Fin (ιP.nctors sP)
  lt : CH ζ
  instLT : CH ζ
  gcd : CH ζ
  go : CH ζ
  eager : CH ζ
  beq : CH ζ
  mod : CH ζ
  refl : CH ζ
  prE : CH ζ
  fp1 : CH ζ
  fp2 : CH ζ
  gp1 : CH ζ
  cases : CH ζ
  dec : CH ζ
  rdec : CH ζ
  deqB : CH ζ
  /-- `α`, `μ`, `h`, `F` of `WellFounded.Nat.fix α μ h F` (the value of `Nat.gcd._unary`) -/
  α : Expr ζ 0 0
  μ : Expr ζ 0 0
  hf : Expr ζ 0 0
  F : Expr ζ 0 0

/-- The atoms over `Nat` and `Bool` terms given by `nat`, …, `lit`. -/
def mkAtoms (nat : ∀ {n : Nat}, Expr ζ 0 n) (zero : ∀ {n : Nat}, Expr ζ 0 n)
    (succ : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n) (bool : ∀ {n : Nat}, Expr ζ 0 n)
    (lit : ∀ {n : Nat}, Bool → Expr ζ 0 n) (Q : GParts ζ) : GAtoms ζ where
  nat := nat
  zero := zero
  succ := succ
  bool := bool
  lit := lit
  eqN a b := .ind Q.ηE Q.sE (fun _ => .succ .zero) (fun i => if i.val = 0 then nat else a) (fun _ => b)
  eqB a b := .ind Q.ηE Q.sE (fun _ => .succ .zero) (fun i => if i.val = 0 then bool else a) (fun _ => b)
  pmk a b := .ctor Q.ηP Q.sP Q.cP (fun _ => .succ .zero)
    (fun i => if i.val = 0 then nat else .lam nat nat) (fun i => if i.val = 0 then a else b)
    (fun _ => nat)
  lt := ap2 Q.lt.e nat Q.instLT.e
  gcd := Q.gcd.e
  go := Expr.app (Expr.app (Expr.app (Expr.app Q.go.e (lift0 Q.α)) (lift0 Q.μ)) (lift0 Q.hf))
    (lift0 Q.F)
  eager := Q.eager.e
  beq := Q.beq.e
  mod := Q.mod.e
  refl := Q.refl.e
  prE := Q.prE.e
  fp1 := Expr.app (Expr.app Q.fp1.e (lift0 Q.α)) (lift0 Q.hf)
  fp2 := Expr.app (Expr.app Q.fp2.e (lift0 Q.α)) (lift0 Q.hf)
  gp1 := Q.gp1.e
  cases := Q.cases.e
  dec := Q.dec.e
  rdec := Q.rdec.e
  deqB := Q.deqB.e

/-- The atoms at Metalean's `Nat` and `Bool`. -/
abbrev gM (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (Q : GParts ζ) : GAtoms ζ :=
  mkAtoms (Expr.nat ηN) (Expr.zero ηN) (Expr.succ ηN) (Expr.bool ηB) (Expr.boolLit ηB) Q

section GSubst
variable {m n : Nat} (σ : Subst ζ 0 m n) (ηN : Head ζ (.inductive Metalean.Nat.sig))
  (ηB : Head ζ (.inductive Metalean.Bool.sig)) (Q : GParts ζ)

@[simp] theorem gM_nat : ((gM ηN ηB Q).nat : Expr ζ 0 m).subst σ = (gM ηN ηB Q).nat :=
  subst_nat σ ηN
@[simp] theorem gM_zero : ((gM ηN ηB Q).zero : Expr ζ 0 m).subst σ = (gM ηN ηB Q).zero :=
  subst_zero σ ηN
@[simp] theorem gM_succ (e : Expr ζ 0 m) :
    ((gM ηN ηB Q).succ e).subst σ = (gM ηN ηB Q).succ (e.subst σ) := subst_succ σ ηN e
@[simp] theorem gM_bool : ((gM ηN ηB Q).bool : Expr ζ 0 m).subst σ = (gM ηN ηB Q).bool :=
  subst_bool σ ηB
@[simp] theorem gM_lit (b : Bool) :
    ((gM ηN ηB Q).lit b : Expr ζ 0 m).subst σ = (gM ηN ηB Q).lit b := subst_boolLit σ ηB b
@[simp] theorem gM_eqN (a b : Expr ζ 0 m) :
    ((gM ηN ηB Q).eqN a b).subst σ = (gM ηN ηB Q).eqN (a.subst σ) (b.subst σ) := by
  simp only [gM, mkAtoms, Expr.subst]
  congr 1
  funext i
  split <;> simp [Expr.nat, Fin.fun_vecEmpty]
@[simp] theorem gM_eqB (a b : Expr ζ 0 m) :
    ((gM ηN ηB Q).eqB a b).subst σ = (gM ηN ηB Q).eqB (a.subst σ) (b.subst σ) := by
  simp only [gM, mkAtoms, Expr.subst]
  congr 1
  funext i
  split <;> simp [Expr.bool, Fin.fun_vecEmpty]
@[simp] theorem gM_pmk (a b : Expr ζ 0 m) :
    ((gM ηN ηB Q).pmk a b).subst σ = (gM ηN ηB Q).pmk (a.subst σ) (b.subst σ) := by
  simp only [gM, mkAtoms, Expr.subst]
  congr 1
  · funext i
    split <;> simp [Expr.nat, Fin.fun_vecEmpty]
  · funext i
    split <;> simp
  · funext i
    simp [Expr.nat, Fin.fun_vecEmpty]
@[simp] theorem gM_lt : ((gM ηN ηB Q).lt : Expr ζ 0 m).subst σ = (gM ηN ηB Q).lt := by
  simp [gM, mkAtoms, ap2, Expr.nat, Fin.fun_vecEmpty]
@[simp] theorem gM_go : ((gM ηN ηB Q).go : Expr ζ 0 m).subst σ = (gM ηN ηB Q).go := by
  simp only [gM, mkAtoms, Expr.subst, CH.subst_e, lift0_subst]
@[simp] theorem gM_fp1 : ((gM ηN ηB Q).fp1 : Expr ζ 0 m).subst σ = (gM ηN ηB Q).fp1 := by
  simp only [gM, mkAtoms, Expr.subst, CH.subst_e, lift0_subst]
@[simp] theorem gM_fp2 : ((gM ηN ηB Q).fp2 : Expr ζ 0 m).subst σ = (gM ηN ηB Q).fp2 := by
  simp only [gM, mkAtoms, Expr.subst, CH.subst_e, lift0_subst]
@[simp] theorem gM_gcd : ((gM ηN ηB Q).gcd : Expr ζ 0 m).subst σ = (gM ηN ηB Q).gcd := rfl
@[simp] theorem gM_eager : ((gM ηN ηB Q).eager : Expr ζ 0 m).subst σ = (gM ηN ηB Q).eager := rfl
@[simp] theorem gM_beq : ((gM ηN ηB Q).beq : Expr ζ 0 m).subst σ = (gM ηN ηB Q).beq := rfl
@[simp] theorem gM_mod : ((gM ηN ηB Q).mod : Expr ζ 0 m).subst σ = (gM ηN ηB Q).mod := rfl
@[simp] theorem gM_refl : ((gM ηN ηB Q).refl : Expr ζ 0 m).subst σ = (gM ηN ηB Q).refl := rfl
@[simp] theorem gM_prE : ((gM ηN ηB Q).prE : Expr ζ 0 m).subst σ = (gM ηN ηB Q).prE := rfl
@[simp] theorem gM_gp1 : ((gM ηN ηB Q).gp1 : Expr ζ 0 m).subst σ = (gM ηN ηB Q).gp1 := rfl
@[simp] theorem gM_cases : ((gM ηN ηB Q).cases : Expr ζ 0 m).subst σ = (gM ηN ηB Q).cases := rfl
@[simp] theorem gM_dec : ((gM ηN ηB Q).dec : Expr ζ 0 m).subst σ = (gM ηN ηB Q).dec := rfl
@[simp] theorem gM_rdec : ((gM ηN ηB Q).rdec : Expr ζ 0 m).subst σ = (gM ηN ηB Q).rdec := rfl
@[simp] theorem gM_deqB : ((gM ηN ηB Q).deqB : Expr ζ 0 m).subst σ = (gM ηN ηB Q).deqB := rfl

end GSubst

/-- The simp set that pushes a substitution through the judgements of this file. -/
syntax "subst_normG" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| subst_normG $[$loc]?) => `(tactic| simp (disch := decide) only [ap2, ltT, beqT, modT,
    gcdT, reflT, prET, eagerT, goT, fp1T, fp2T, gp1T, decT, rdecT, caseT, stepCase, eagerCase,
    Expr.subst, gM_nat, gM_zero, gM_succ, gM_bool, gM_lit, gM_eqN, gM_eqB, gM_pmk, gM_lt, gM_go,
    gM_fp1, gM_fp2, gM_gcd, gM_eager, gM_beq, gM_mod, gM_refl, gM_prE, gM_gp1, gM_cases, gM_dec,
    gM_rdec, gM_deqB, Subst.lift, ext_mk_last, ext_mk_lt, Fin.castSucc_mk, Fin.last, Nat.reduceLT,
    Nat.lt_irrefl, dite_true, dite_false, Nat.lt_add_one] $[$loc]?)

/-! ## The inductions -/

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
  {Q : GParts ζ}

local notation "Gₘ" => gM ηN ηB Q
local notation "nl" => Expr.natLit ηN

/-- **The fuel induction of `WellFounded.Nat.fix.go` at `Nat.gcd._unary`** (Metalean `NatFix`). -/
theorem goEvalG (h : GcdSchemas (Gₘ) E)
    (hmod : ∀ a b, E[Ctx.nil] ⊢ modT (Gₘ) (nl a) (nl b) ≡ nl (a % b) : (Gₘ).nat)
    (hbeq : ∀ a b, E[Ctx.nil] ⊢ beqT (Gₘ) (nl a) (nl b) ≡ (Gₘ).lit (a == b) : (Gₘ).bool)
    (k : Nat) : ∀ a b, a < k → ∀ hf : Expr ζ 0 0, E[Ctx.nil] ⊢ hf : ltT (Gₘ) (nl a) (nl k) →
      E[Ctx.nil] ⊢ goT (Gₘ) (nl k) ((Gₘ).pmk (nl a) (nl b)) hf ≡ nl (Nat.gcd a b) : (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  induction k with
  | zero => intro a b ha; omega
  | succ k ih =>
    intro a b ha hf hhf
    have hσs : E[Ctx.nil] ⊢ (((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf ≡
        (((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf ⊣ Γs (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
      all_goals subst_normG
      all_goals first | exact hl _ | exact hhf
    have c1 := Defeq.substitution_congr h.okS hσs h.unf
    subst_normG at c1
    have hσ1 : E[Ctx.nil] ⊢ s0.extend (nl a) ≡ s0.extend (nl a) ⊣ Γ1 (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
      subst_normG
      exact hl a
    have hpr := Defeq.substitution_congr h.ok1 hσ1 h.prTy
    subst_normG at hpr
    have hσsc : E[Ctx.nil] ⊢
        ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
          (beqT (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl a) (Gₘ).zero)) ≡
        ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
          ((Gₘ).lit (a == 0))).extend (prET (Gₘ) (nl a) (Gₘ).zero)) ⊣ Γsc (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσs)
      · subst_normG
        exact hpr
      · subst_normG
        exact hbeq a 0
    have c2 := Defeq.substitution_congr h.okSc hσsc h.caseTy
    subst_normG at c2
    have hσmc : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (beqT (Gₘ) (nl a) (Gₘ).zero) ≡
        (s0.extend (nl a)).extend ((Gₘ).lit (a == 0)) ⊣ Γmc (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ hσ1
      subst_normG
      exact hbeq a 0
    have hrt := Defeq.substitution_congr h.okMc hσmc h.reflTy
    subst_normG at hrt
    have hpr' := Defeq.defeqDF hrt hpr
    cases hab : (a == 0) with
    | true =>
      rw [hab] at c2 hpr'
      have ha0 : a = 0 := by simpa using hab
      subst ha0
      have hσt : E[Ctx.nil] ⊢ ((((s0.extend (nl k)).extend (nl 0)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl 0) (Gₘ).zero) ≡
          ((((s0.extend (nl k)).extend (nl 0)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl 0) (Gₘ).zero) ⊣ Γsb (Gₘ) true := by
        refine Metalean.SubstEq.extend ?_ hσs
        subst_normG
        exact hpr'
      have c3 := Defeq.substitution_congr h.okSt hσt h.caseT
      subst_normG at c3
      rw [Nat.gcd_zero_left]
      exact c1.trans (c2.trans c3)
    | false =>
      rw [hab] at c2 hpr'
      have ha0 : a ≠ 0 := by simpa using hab
      have hσf : E[Ctx.nil] ⊢ ((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl a) (Gₘ).zero) ≡
          ((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl a) (Gₘ).zero) ⊣ Γsb (Gₘ) false := by
        refine Metalean.SubstEq.extend ?_ hσs
        subst_normG
        exact hpr'
      have c3 := Defeq.substitution_congr h.okSf hσf h.caseF
      subst_normG at c3
      have hfp := Defeq.substitution_congr h.okSf hσf h.fpTy
      subst_normG at hfp
      have hσlt : E[Ctx.nil] ⊢ (s0.extend (modT (Gₘ) (nl b) (nl a))).extend (nl k) ≡
          (s0.extend (nl (b % a))).extend (nl k) ⊣ Γ2 (Gₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
        all_goals subst_normG
        all_goals first | exact hl _ | exact hmod b a
      have hlt := Defeq.substitution_congr h.ok2 hσlt h.ltTy
      subst_normG at hlt
      have hfp' := Defeq.defeqDF hlt hfp
      have hσg : E[Ctx.nil] ⊢
          (((s0.extend (nl k)).extend (modT (Gₘ) (nl b) (nl a))).extend (nl a)).extend
            (fp1T (Gₘ) (nl k) ((Gₘ).pmk (nl a) (nl b)) hf ((Gₘ).pmk (modT (Gₘ) (nl b) (nl a)) (nl a))
              (gp1T (Gₘ) (nl a) (nl b) (prET (Gₘ) (nl a) (Gₘ).zero))) ≡
          (((s0.extend (nl k)).extend (nl (b % a))).extend (nl a)).extend
            (fp1T (Gₘ) (nl k) ((Gₘ).pmk (nl a) (nl b)) hf ((Gₘ).pmk (modT (Gₘ) (nl b) (nl a)) (nl a))
              (gp1T (Gₘ) (nl a) (nl b) (prET (Gₘ) (nl a) (Gₘ).zero))) ⊣ Γg (Gₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
          (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
        all_goals subst_normG
        all_goals first | exact hl _ | exact hmod b a | exact hfp
      have c4 := Defeq.substitution_congr h.okG hσg h.goTy
      subst_normG at c4
      have hlt2 : b % a < k := by
        have := Nat.mod_lt b (Nat.pos_of_ne_zero ha0)
        omega
      have c5 := ih (b % a) a hlt2 _ hfp'
      rw [Nat.gcd_rec]
      exact c1.trans (c2.trans (c3.trans (c4.trans c5)))

/-- **`WellFounded.Nat.eager k ≡ k` on literals**: its `ite` decided by `Nat.beq k k`. -/
theorem eagerEval (h : GcdSchemas (Gₘ) E)
    (hbeq : ∀ a b, E[Ctx.nil] ⊢ beqT (Gₘ) (nl a) (nl b) ≡ (Gₘ).lit (a == b) : (Gₘ).bool)
    (c : Nat) : E[Ctx.nil] ⊢ eagerT (Gₘ) (nl c) ≡ nl c : (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  have hσ1 : E[Ctx.nil] ⊢ s0.extend (nl c) ≡ s0.extend (nl c) ⊣ Γ1 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normG
    exact hl c
  have c1 := Defeq.substitution_congr h.ok1 hσ1 h.eagerUnf
  subst_normG at c1
  have hrd := Defeq.substitution_congr h.ok1 hσ1 h.rdecTy
  subst_normG at hrd
  have hcc : (c == c) = true := beq_self_eq_true c
  have hσb : E[Ctx.nil] ⊢ s0.extend (beqT (Gₘ) (nl c) (nl c)) ≡ s0.extend ((Gₘ).lit true) ⊣
      Γb (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normG
    have := hbeq c c
    rw [hcc] at this
    exact this
  have hd := Defeq.substitution_congr h.okB hσb h.decTy
  subst_normG at hd
  have hdec := hd.trans h.decLit
  have hσkc : E[Ctx.nil] ⊢ ((s0.extend (nl c)).extend (decT (Gₘ) (beqT (Gₘ) (nl c) (nl c)))).extend
        (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      ((s0.extend (nl c)).extend ((Gₘ).lit true)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ⊣
      Γkc (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσ1)
    · subst_normG
      exact hrd
    · subst_normG
      exact hdec
  have c2 := Defeq.substitution_congr h.okKc hσkc h.eagerTy
  subst_normG at c2
  have hσmc : E[Ctx.nil] ⊢ (s0.extend (nl c)).extend (decT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      (s0.extend (nl c)).extend ((Gₘ).lit true) ⊣ Γmc (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ hσ1
    subst_normG
    exact hdec
  have hrt := Defeq.substitution_congr h.okMc hσmc h.reflTyK
  subst_normG at hrt
  have hrd' := Defeq.defeqDF hrt hrd
  have hσkt : E[Ctx.nil] ⊢ (s0.extend (nl c)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      (s0.extend (nl c)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ⊣ Γkt (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ hσ1
    subst_normG
    exact hrd'
  have c3 := Defeq.substitution_congr h.okKt hσkt h.eagerT'
  subst_normG at c3
  exact c1.trans (c2.trans c3)

/-- **`Nat.gcd` on literals.** -/
theorem gcdEval (h : GcdSchemas (Gₘ) E)
    (hmod : ∀ a b, E[Ctx.nil] ⊢ modT (Gₘ) (nl a) (nl b) ≡ nl (a % b) : (Gₘ).nat)
    (hbeq : ∀ a b, E[Ctx.nil] ⊢ beqT (Gₘ) (nl a) (nl b) ≡ (Gₘ).lit (a == b) : (Gₘ).bool)
    (a b : Nat) : E[Ctx.nil] ⊢ gcdT (Gₘ) (nl a) (nl b) ≡ nl (Nat.gcd a b) : (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  have hσ2 : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (nl b) ≡ (s0.extend (nl a)).extend (nl b) ⊣
      Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normG
    all_goals exact hl _
  have hfp2 := Defeq.substitution_congr h.ok2 hσ2 h.fp2Ty
  subst_normG at hfp2
  have hσe : E[Ctx.nil] ⊢ ((s0.extend (nl a)).extend (nl b)).extend (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ≡
      ((s0.extend (nl a)).extend (nl b)).extend (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ⊣ Γe (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ hσ2
    subst_normG
    exact hfp2
  have c1 := Defeq.substitution_congr h.okE hσe h.entry
  subst_normG at c1
  have hE := eagerEval h hbeq (a + 1)
  have hσg : E[Ctx.nil] ⊢
      (((s0.extend (eagerT (Gₘ) ((Gₘ).succ (nl a)))).extend (nl a)).extend (nl b)).extend
        (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ≡
      (((s0.extend (nl (a + 1))).extend (nl a)).extend (nl b)).extend
        (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ⊣ Γg (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
      (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
    all_goals subst_normG
    all_goals first | exact hl _ | exact hE | exact hfp2
  have c2 := Defeq.substitution_congr h.okG hσg h.goTy
  subst_normG at c2
  have hσlt : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (eagerT (Gₘ) ((Gₘ).succ (nl a))) ≡
      (s0.extend (nl a)).extend (nl (a + 1)) ⊣ Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normG
    all_goals first | exact hl _ | exact hE
  have hlt := Defeq.substitution_congr h.ok2 hσlt h.ltTy
  subst_normG at hlt
  have hfp2' := Defeq.defeqDF hlt hfp2
  have c3 := goEvalG h hmod hbeq (a + 1) a b (Nat.lt_succ_self a) _ hfp2'
  exact c1.trans (c2.trans c3)

end Eval

/-! ## The check by `SlowF` -/

section Check

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- The atoms at the heads at their own signatures. -/
def gG {ιN ιB : Metalean.IndSig} (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig)
    (ηB : Head ζ (.inductive ιB)) (hB : ιB = Metalean.Bool.sig) (Q : GParts ζ) : GAtoms ζ :=
  mkAtoms (natG ηN hN) (zeroG ηN hN) (succG ηN hN) (boolG ηB hB) (boolLitG ηB hB) Q

theorem gG_eq (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (Q : GParts ζ) : gG ηN rfl ηB rfl Q = gM ηN ηB Q := by
  simp only [gG, gM, natG_eq, zeroG_eq, boolG_eq]
  congr 1
  · funext n e
    exact succG_eq ηN e
  · funext n b
    exact boolLitG_eq ηB b

def cS (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γs A] ⊢ ok)) := do
  let ⟨o⟩ ← snocOk k hE ctxWF_nil A.nat
  let ⟨o⟩ ← snocOk k hE o A.nat
  let ⟨o⟩ ← snocOk k hE o A.nat
  snocOk k hE o (ltT A (v 1) (A.succ (v 0)))

def cSc (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γsc A] ⊢ ok)) := do
  let ⟨o⟩ ← cS k hE A
  let ⟨o⟩ ← snocOk k hE o A.bool
  snocOk k hE o (reflT A (v 4) (A.eqN (v 1) A.zero))

def cSb (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) (b : Bool) :
    Except Metalean.Frontend.Failure (PLift (E[Γsb A b] ⊢ ok)) := do
  let ⟨o⟩ ← cS k hE A
  snocOk k hE o (reflT A (A.lit b) (A.eqN (v 1) A.zero))

def cG (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γg A] ⊢ ok)) := do
  let ⟨o⟩ ← snocOk k hE ctxWF_nil A.nat
  let ⟨o⟩ ← snocOk k hE o A.nat
  let ⟨o⟩ ← snocOk k hE o A.nat
  snocOk k hE o (ltT A (v 1) (v 0))

def c1 (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ1 A] ⊢ ok)) :=
  snocOk k hE ctxWF_nil A.nat

def c2 (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ2 A] ⊢ ok)) := do
  let ⟨o⟩ ← c1 k hE A
  snocOk k hE o A.nat

def cMc (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γmc A] ⊢ ok)) := do
  let ⟨o⟩ ← c1 k hE A
  snocOk k hE o A.bool

def cE (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γe A] ⊢ ok)) := do
  let ⟨o⟩ ← c2 k hE A
  snocOk k hE o (ltT A (v 0) (eagerT A (A.succ (v 0))))

def cKc (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γkc A] ⊢ ok)) := do
  let ⟨o⟩ ← cMc k hE A
  snocOk k hE o (reflT A (v 1) (A.eqB (beqT A (v 0) (v 0)) (A.lit true)))

def cKt (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γkt A] ⊢ ok)) := do
  let ⟨o⟩ ← c1 k hE A
  snocOk k hE o (reflT A (A.lit true) (A.eqB (beqT A (v 0) (v 0)) (A.lit true)))

def cB (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γb A] ⊢ ok)) :=
  snocOk k hE ctxWF_nil A.bool

/-- **The check of `GcdSchemas`.** -/
def gcdSchemasG (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) : Bool :=
  defeqIn k hE (cS k hE A) A.nat (goT A (A.succ (v 0)) (A.pmk (v 1) (v 2)) (v 3))
    (stepCase A (beqT A (v 1) A.zero) (prET A (v 1) A.zero)) &&
  tyIn k hE (cSc k hE A) (stepCase A (v 4) (v 5)) A.nat &&
  defeqIn k hE (cSb k hE A true) A.nat (stepCase A (A.lit true) (v 4)) (v 2) &&
  defeqIn k hE (cSb k hE A false) A.nat (stepCase A (A.lit false) (v 4))
    (goT A (v 0) (A.pmk (modT A (v 2) (v 1)) (v 1))
      (fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3) (A.pmk (modT A (v 2) (v 1)) (v 1))
        (gp1T A (v 1) (v 2) (v 4)))) &&
  tyIn k hE (cSb k hE A false) (fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3)
      (A.pmk (modT A (v 2) (v 1)) (v 1)) (gp1T A (v 1) (v 2) (v 4)))
    (ltT A (modT A (v 2) (v 1)) (v 0)) &&
  tyIn k hE (cG k hE A) (goT A (v 0) (A.pmk (v 1) (v 2)) (v 3)) A.nat &&
  tyIn k hE (c2 k hE A) (ltT A (v 0) (v 1)) Expr.prop &&
  tyIn k hE (cMc k hE A) (reflT A (v 1) (A.eqN (v 0) A.zero)) Expr.prop &&
  tyIn k hE (c1 k hE A) (prET A (v 0) A.zero) (reflT A (beqT A (v 0) A.zero) (A.eqN (v 0) A.zero)) &&
  defeqIn k hE (cE k hE A) A.nat (gcdT A (v 0) (v 1))
    (goT A (eagerT A (A.succ (v 0))) (A.pmk (v 0) (v 1)) (v 2)) &&
  tyIn k hE (c2 k hE A) (fp2T A (A.pmk (v 0) (v 1))) (ltT A (v 0) (eagerT A (A.succ (v 0)))) &&
  defeqIn k hE (c1 k hE A) A.nat (eagerT A (v 0))
    (eagerCase A (decT A (beqT A (v 0) (v 0))) (rdecT A (beqT A (v 0) (v 0)))) &&
  tyIn k hE (cKc k hE A) (eagerCase A (v 1) (v 2)) A.nat &&
  defeqIn k hE (cKt k hE A) A.nat (eagerCase A (A.lit true) (v 1)) (v 0) &&
  tyIn k hE (c1 k hE A) (rdecT A (beqT A (v 0) (v 0)))
    (reflT A (decT A (beqT A (v 0) (v 0))) (A.eqB (beqT A (v 0) (v 0)) (A.lit true))) &&
  tyIn k hE (cMc k hE A) (reflT A (v 1) (A.eqB (beqT A (v 0) (v 0)) (A.lit true))) Expr.prop &&
  tyIn k hE (cB k hE A) (decT A (v 0)) A.bool &&
  (defeqCheck k hE ctxWF_nil A.bool (decT A (A.lit true)) (A.lit true)).toBool

theorem gcdSchemas_of_G {k : Nat} {hE : EnvWF E} {A : GAtoms ζ} (h : gcdSchemasG k hE A = true) :
    GcdSchemas A E := by
  simp only [gcdSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := h
  obtain ⟨oS, j1⟩ := ok_of_defeqIn h1
  obtain ⟨oSc, j2⟩ := ok_of_tyIn h2
  obtain ⟨oSt, j3⟩ := ok_of_defeqIn h3
  obtain ⟨oSf, j4⟩ := ok_of_defeqIn h4
  obtain ⟨-, j5⟩ := ok_of_tyIn h5
  obtain ⟨oG, j6⟩ := ok_of_tyIn h6
  obtain ⟨o2, j7⟩ := ok_of_tyIn h7
  obtain ⟨oMc, j8⟩ := ok_of_tyIn h8
  obtain ⟨o1, j9⟩ := ok_of_tyIn h9
  obtain ⟨oE, j10⟩ := ok_of_defeqIn h10
  obtain ⟨-, j11⟩ := ok_of_tyIn h11
  obtain ⟨-, j12⟩ := ok_of_defeqIn h12
  obtain ⟨oKc, j13⟩ := ok_of_tyIn h13
  obtain ⟨oKt, j14⟩ := ok_of_defeqIn h14
  obtain ⟨-, j15⟩ := ok_of_tyIn h15
  obtain ⟨-, j16⟩ := ok_of_tyIn h16
  obtain ⟨oB, j17⟩ := ok_of_tyIn h17
  have j18 := holds_of_toBool h18
  exact ⟨oS, oSc, oSt, oSf, oG, o2, oMc, o1, oE, oKc, oKt, oB, j1, j2, j3, j4, j5, j6, j7, j8, j9,
    j10, j11, j12, j13, j14, j15, j16, j17, j18⟩

end Check

/-! ## The check on `B` and `OpEqAt` at `Nat.gcd` -/

section B
variable {B : Binds ζ}

/-- `α`, `μ`, `h`, `F` of a value `WellFounded.Nat.fix α μ h F`. -/
def fixParts : Expr ζ 0 0 → Option (Expr ζ 0 0 × Expr ζ 0 0 × Expr ζ 0 0 × Expr ζ 0 0)
  | .app (.app (.app (.app _ α) μ) hf) F => some (α, μ, hf, F)
  | _ => none

/-- The Metalean value of the definition that `B` binds `n` to (without universe parameters). -/
def defValueOf (E : Env ζ) (B : Binds ζ) (n : Name) : Option (Expr ζ 0 0) :=
  match B n with
  | some (.const (kind := .def) (nl := 0) η) => some (E.get η).defValue
  | _ => none

/-- The (private) name of `Nat.gcd._unary._proof_1` in this toolchain. -/
def gp1Name : Name :=
  .str (.str (.str (.str (.num `_private.Init.Data.Nat.Gcd 0) "Nat") "gcd") "_unary") "_proof_1"

/-- The parts of the judgements, from `B` and the value of `Nat.gcd._unary`; `gcd`, `mod` and
`beq` are set by `gcdEqB` (here `LT.lt` stands in). -/
def partsOf (E : Env ζ) (B : Binds ζ) : Option (GParts ζ) :=
  match B ``Eq, B ``PSigma, defValueOf E B (.str ``Nat.gcd "_unary") with
  | some (.ind (ι := ιE) ηE _), some (.ind (ι := ιP) ηP _), some val =>
    if hE : 0 < ιE.nsorts then
      if hP : 0 < ιP.nsorts then
        if hc : 0 < ιP.nctors ⟨0, hP⟩ then do
          let (α, μ, hf, F) ← fixParts val
          let ltc ← chOf B ``LT.lt .zero
          pure
            { ηE, sE := ⟨0, hE⟩, ηP, sP := ⟨0, hP⟩, cP := ⟨0, hc⟩,
              lt := ltc, instLT := ← chOf B ``instLTNat .zero, gcd := ltc,
              go := ← chOf B ``WellFounded.Nat.fix.go (.succ .zero),
              eager := ← chOf B ``WellFounded.Nat.eager .zero, beq := ltc, mod := ltc,
              refl := ← chOf B ``Bool.Reflects .zero,
              prE := ← chOf B (.str ``Nat.decEq "_proof_1") .zero,
              fp1 := ← chOf B (.str ``WellFounded.Nat.fix "_proof_1") (.succ .zero),
              fp2 := ← chOf B (.str ``WellFounded.Nat.fix "_proof_2") (.succ .zero),
              gp1 := ← chOf B gp1Name .zero,
              cases := ← chOf B ``Bool.casesOn (.succ .zero),
              dec := ← chOf B ``Decidable.decide .zero,
              rdec := ← chOf B ``Decidable.reflects_decide .zero,
              deqB := ← chOf B ``instDecidableEqBool .zero,
              α, μ, hf, F }
        else none
      else none
    else none
  | _, _, _ => none

/-- The check of `Nat.gcd`'s judgements, when `B` binds it. -/
def gcdEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.gcd, B ``Nat.mod, B ``Nat.beq, B ``Nat, B ``Bool with
  | none, _, _, _, _ => true
  | some (.const (kind := k1) (nl := n1) ηG), some (.const (kind := k2) (nl := n2) ηM),
      some (.const (kind := k3) (nl := n3) ηQ), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂) =>
    if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 then
      match natSig? ι, boolSig? ι₂, partsOf E B with
      | some ⟨hN⟩, some ⟨hB⟩, some Q => s.val == 0 && s₂.val == 0 &&
          gcdSchemasG k hE (gG ηN hN ηB hB
            { Q with
              gcd := ⟨k1, n1, ηG, fun _ => .zero⟩
              mod := ⟨k2, n2, ηM, fun _ => .zero⟩
              beq := ⟨k3, n3, ηQ, fun _ => .zero⟩ })
      | _, _, _ => false
    else false
  | _, _, _, _, _ => false

theorem opEqAt_gcd_of_B {k : Nat} {hE : EnvWF E} (h : gcdEqB k E hE B = true)
    (hmod : OpEqAt E B ``Nat.mod opMod) (hbeq : OpEqAt E B ``Nat.beq opBeq) :
    OpEqAt E B ``Nat.gcd opGcd := by
  unfold gcdEqB at h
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
        obtain ⟨⟨hs, hs₂⟩, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := gcdSchemas_of_G hc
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
      · cases h
    · cases h
  · cases h

end B

end EraseProof.MachineEnv.GcdFix
