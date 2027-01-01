import EraseProof.MachineEnv.GcdFix

/-!
# `NatOpEq` for `Nat.bitwise f` (`Nat.land`, `Nat.lor`, `Nat.xor`)

`Nat.land`, `Nat.lor`, `Nat.xor` are `Nat.bitwise f` for `f = and`, `or`, `bne`, and
`Nat.bitwise f n m` is `Nat.bitwise._unary f ⟨n, m⟩`, a `WellFounded.Nat.fix` with the measure
`n` (as `Nat.gcd`, `GcdFix.lean`). Its step at fuel `k + 1` is three nested `dite`s:
`n = 0` (then `if f false true then m else 0`), `m = 0` (then `if f true false then n else 0`),
and `f (decide (n % 2 = 1)) (decide (m % 2 = 1)) = true` (then `r + r + 1`, else `r + r`, with
`r = go k ⟨n / 2, m / 2⟩ …`). The judgements (`BitSchemas`) reuse the atoms, builders and contexts
of `GcdFix.lean` (the atom `gcd` is the operation, `gp1` is the constant `bp1Name`) and add
`Nat.div`, `Nat.add`, `f` and `instDecidableEqNat` (`BExtra`). The branches are decided by
`BoolOpEq` of `Nat.beq` (`n = 0`, `m = 0`, the parities) and closed judgements of `f` on literals;
`n / 2`, `n % 2`, `r + r` go through `NatOpEq` of `Nat.div`, `Nat.mod`, `Nat.add`.

Counterpart: Metalean's `NatFix` scheme and its `Bitwise.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env Expr Subst)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)
open EraseProof.MachineEnv.DivGo (CH CH.e CH.subst_e s0 ext_mk_last ext_mk_lt snocOk tyCheck
  defeqIn tyIn ok_of_defeqIn ok_of_tyIn chOf fin0_levels boolOpEq_of_opEqAt)
open EraseProof.MachineEnv.GcdFix

namespace EraseProof.MachineEnv.BitFix

variable {ζ : Sigs} {E : Env ζ}

/-- The atoms of the bitwise step beyond those of `Nat.gcd`. -/
structure BExtra (ζ : Sigs) where
  div : ∀ {n : Nat}, Expr ζ 0 n
  add : ∀ {n : Nat}, Expr ζ 0 n
  /-- the Boolean operation `f` -/
  fT : ∀ {n : Nat}, Expr ζ 0 n
  /-- `instDecidableEqNat` -/
  deqN : ∀ {n : Nat}, Expr ζ 0 n

section Terms
variable (A : GAtoms ζ) (X : BExtra ζ) {n : Nat}

def oneT : Expr ζ 0 n := A.succ A.zero
def twoT : Expr ζ 0 n := A.succ (A.succ A.zero)
def divT (a b : Expr ζ 0 n) : Expr ζ 0 n := ap2 X.div a b
def addT (a b : Expr ζ 0 n) : Expr ζ 0 n := ap2 X.add a b
def fapp (p q : Expr ζ 0 n) : Expr ζ 0 n := ap2 X.fT p q
/-- `decide (x = 1)` at `instDecidableEqNat` -/
def decNT (x : Expr ζ 0 n) : Expr ζ 0 n :=
  ap2 A.dec (A.eqN x (oneT A)) (ap2 X.deqN x (oneT A))
/-- `f (decide (a % 2 = 1)) (decide (b % 2 = 1))` -/
def condT (a b : Expr ζ 0 n) : Expr ζ 0 n :=
  fapp X (decNT A X (modT A a (twoT A))) (decNT A X (modT A b (twoT A)))
/-- The proof of `a / 2 < a` at the recursive call, from `h`: since Lean 4.37 `Nat.bitwise_rec_lemma h`, without `b`. This
definition and `bp1Name` are all that depends on the version of Lean here. -/
def bgp1T (a _b h : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.gp1 a h
/-- `r = go fuel ⟨n / 2, m / 2⟩ (fix._proof_1 … (bgp1T n m rA))` -/
def recT (fu a b h rA : Expr ζ 0 n) : Expr ζ 0 n :=
  goT A fu (A.pmk (divT X a (twoT A)) (divT X b (twoT A)))
    (fp1T A fu (A.pmk a b) h (A.pmk (divT X a (twoT A)) (divT X b (twoT A))) (bgp1T A a b rA))

end Terms

section Cases
variable (A : GAtoms ζ) (X : BExtra ζ) (f : Bool → Bool → Bool)

/-- The third `dite`, in a context `(fuel n m : Nat) (h : n < fuel + 1) …` of size `k + 6` in which
the proof `rA : ¬ n = 0` is the variable `iA`. -/
def caseC {k : Nat} (iA : Nat) (hA : iA < k + 6) (c r : Expr ζ 0 (k + 6)) : Expr ζ 0 (k + 6) :=
  caseT A (A.eqB (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (A.lit true))
    (A.eqB (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (A.lit true))
    (A.eqB (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (A.lit true))
    (addT X (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩))
      (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩)))
    (A.succ (addT X (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩))
      (recT A X (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)
        (.var ⟨3, by omega⟩) (.var ⟨iA, by omega⟩))))
    c r

/-- The second `dite` (`m = 0`), in a context `(fuel n m : Nat) (h) …` of size `k + 5` in which
`rA` is the variable `iA`. -/
def caseB {k : Nat} (iA : Nat) (hA : iA < k + 5) (c r : Expr ζ 0 (k + 5)) : Expr ζ 0 (k + 5) :=
  caseT A (A.eqN (.var ⟨2, by omega⟩) A.zero) (A.eqN (.var ⟨2, by omega⟩) A.zero)
    (A.eqN (.var ⟨2, by omega⟩) A.zero)
    (caseC A X (k := k) iA (by omega) (decT A (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)))
      (rdecT A (condT A X (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))))
    (cond (f true false) (.var ⟨1, by omega⟩) A.zero) c r

/-- The first `dite` (`n = 0`), in a context `(fuel n m : Nat) (h) …`. -/
def caseA {k : Nat} (c r : Expr ζ 0 (k + 4)) : Expr ζ 0 (k + 4) :=
  caseT A (A.eqN (.var ⟨1, by omega⟩) A.zero) (A.eqN (.var ⟨1, by omega⟩) A.zero)
    (A.eqN (.var ⟨1, by omega⟩) A.zero)
    (caseB A X f (k := k) (k + 4) (by omega) (beqT A (.var ⟨2, by omega⟩) A.zero)
      (prET A (.var ⟨2, by omega⟩) A.zero))
    (cond (f false true) (.var ⟨2, by omega⟩) A.zero) c r

end Cases

/-! ## Contexts and judgements -/

section J
variable (A : GAtoms ζ) (X : BExtra ζ) (f : Bool → Bool → Bool)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- `Γs, (rA : ¬ n = 0), (rB : Bool.Reflects b (m = 0))` -/
def ΓB (b : Bool) : Ctx ζ 0 0 6 := (Γsb A false).snoc (reflT A (A.lit b) (A.eqN (v 2) A.zero))
/-- `Γs, (rA), (c : Bool) (r : Bool.Reflects c (m = 0))` -/
def ΓBc : Ctx ζ 0 0 7 := ((Γsb A false).snoc A.bool).snoc (reflT A (v 5) (A.eqN (v 2) A.zero))
/-- `Γs, (rA), (rB : ¬ m = 0), (rC : Bool.Reflects b (cond = true))` -/
def ΓC (b : Bool) : Ctx ζ 0 0 7 :=
  (ΓB A false).snoc (reflT A (A.lit b) (A.eqB (condT A X (v 1) (v 2)) (A.lit true)))
/-- `Γs, (rA), (rB), (c : Bool) (r : Bool.Reflects c (cond = true))` -/
def ΓCc : Ctx ζ 0 0 8 :=
  ((ΓB A false).snoc A.bool).snoc (reflT A (v 6) (A.eqB (condT A X (v 1) (v 2)) (A.lit true)))
/-- `(n m : Nat) (c : Bool)` -/
def Γ2b : Ctx ζ 0 0 3 := (Γ2 A).snoc A.bool
/-- `(p q : Bool)` -/
def Γbb : Ctx ζ 0 0 2 := (Γb A).snoc A.bool

/-- **The judgements of `Nat.bitwise f`.** -/
structure BitSchemas (E : Env ζ) : Prop where
  okS : E[Γs A] ⊢ ok
  okSc : E[Γsc A] ⊢ ok
  okSt : E[Γsb A true] ⊢ ok
  okSf : E[Γsb A false] ⊢ ok
  okBc : E[ΓBc A] ⊢ ok
  okBt : E[ΓB A true] ⊢ ok
  okBf : E[ΓB A false] ⊢ ok
  okCc : E[ΓCc A X] ⊢ ok
  okCt : E[ΓC A X true] ⊢ ok
  okCf : E[ΓC A X false] ⊢ ok
  okG : E[Γg A] ⊢ ok
  ok2 : E[Γ2 A] ⊢ ok
  ok2b : E[Γ2b A] ⊢ ok
  okMc : E[Γmc A] ⊢ ok
  ok1 : E[Γ1 A] ⊢ ok
  okE : E[Γe A] ⊢ ok
  okKc : E[Γkc A] ⊢ ok
  okKt : E[Γkt A] ⊢ ok
  okB : E[Γb A] ⊢ ok
  okBB : E[Γbb A] ⊢ ok
  unf : E[Γs A] ⊢ goT A (A.succ (v 0)) (A.pmk (v 1) (v 2)) (v 3) ≡
    caseA A X f (beqT A (v 1) A.zero) (prET A (v 1) A.zero) : A.nat
  caTy : E[Γsc A] ⊢ caseA A X f (v 4) (v 5) : A.nat
  caT : E[Γsb A true] ⊢ caseA A X f (A.lit true) (v 4) ≡ cond (f false true) (v 2) A.zero : A.nat
  caF : E[Γsb A false] ⊢ caseA A X f (A.lit false) (v 4) ≡
    caseB A X f 4 (by decide) (beqT A (v 2) A.zero) (prET A (v 2) A.zero) : A.nat
  cbTy : E[ΓBc A] ⊢ caseB A X f 4 (by decide) (v 5) (v 6) : A.nat
  cbT : E[ΓB A true] ⊢ caseB A X f 4 (by decide) (A.lit true) (v 5) ≡ cond (f true false) (v 1) A.zero : A.nat
  cbF : E[ΓB A false] ⊢ caseB A X f 4 (by decide) (A.lit false) (v 5) ≡
    caseC A X 4 (by decide) (decT A (condT A X (v 1) (v 2))) (rdecT A (condT A X (v 1) (v 2))) : A.nat
  ccTy : E[ΓCc A X] ⊢ caseC A X 4 (by decide) (v 6) (v 7) : A.nat
  ccT : E[ΓC A X true] ⊢ caseC A X 4 (by decide) (A.lit true) (v 6) ≡
    A.succ (addT X (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)) (recT A X (v 0) (v 1) (v 2) (v 3) (v 4))) :
    A.nat
  ccF : E[ΓC A X false] ⊢ caseC A X 4 (by decide) (A.lit false) (v 6) ≡
    addT X (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)) (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)) : A.nat
  reflTy : E[Γmc A] ⊢ reflT A (v 1) (A.eqN (v 0) A.zero) : Expr.prop
  prTy : E[Γ1 A] ⊢ prET A (v 0) A.zero : reflT A (beqT A (v 0) A.zero) (A.eqN (v 0) A.zero)
  reflTyC : E[Γ2b A] ⊢ reflT A (v 2) (A.eqB (condT A X (v 0) (v 1)) (A.lit true)) : Expr.prop
  rdecTyC : E[Γ2 A] ⊢ rdecT A (condT A X (v 0) (v 1)) :
    reflT A (decT A (condT A X (v 0) (v 1))) (A.eqB (condT A X (v 0) (v 1)) (A.lit true))
  decNTy : E[Γ1 A] ⊢ decNT A X (v 0) : A.bool
  decNEq : E[Γ1 A] ⊢ decNT A X (v 0) ≡ beqT A (v 0) (oneT A) : A.bool
  fTy : E[Γbb A] ⊢ fapp X (v 0) (v 1) : A.bool
  fLit : ∀ b₁ b₂ : Bool, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ fapp X (A.lit b₁) (A.lit b₂) ≡ A.lit (f b₁ b₂) :
    A.bool
  decTy : E[Γb A] ⊢ decT A (v 0) : A.bool
  decLit : ∀ b : Bool, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ decT A (A.lit b) ≡ A.lit b : A.bool
  fpTy : E[ΓB A false] ⊢ fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3)
      (A.pmk (divT X (v 1) (twoT A)) (divT X (v 2) (twoT A))) (bgp1T A (v 1) (v 2) (v 4)) :
    ltT A (divT X (v 1) (twoT A)) (v 0)
  goTy : E[Γg A] ⊢ goT A (v 0) (A.pmk (v 1) (v 2)) (v 3) : A.nat
  ltTy : E[Γ2 A] ⊢ ltT A (v 0) (v 1) : Expr.prop
  addTy : E[Γ2 A] ⊢ addT X (v 0) (v 1) : A.nat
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

end J

/-! ## The extra atoms at the heads -/

/-- The constants of `BExtra` and the closed term `f`. -/
structure BParts (ζ : Sigs) where
  div : CH ζ
  add : CH ζ
  deqN : CH ζ
  fT : Expr ζ 0 0

def bxM (P : BParts ζ) : BExtra ζ where
  div := P.div.e
  add := P.add.e
  fT := lift0 P.fT
  deqN := P.deqN.e

section XSubst
variable {m n : Nat} (σ : Subst ζ 0 m n) (P : BParts ζ)

@[simp] theorem bx_div : ((bxM P).div : Expr ζ 0 m).subst σ = (bxM P).div := rfl
@[simp] theorem bx_add : ((bxM P).add : Expr ζ 0 m).subst σ = (bxM P).add := rfl
@[simp] theorem bx_deqN : ((bxM P).deqN : Expr ζ 0 m).subst σ = (bxM P).deqN := rfl
@[simp] theorem bx_fT : ((bxM P).fT : Expr ζ 0 m).subst σ = (bxM P).fT := by
  simp only [bxM, lift0_subst]

@[simp] theorem subst_cond (b : Bool) (x y : Expr ζ 0 m) :
    (cond b x y).subst σ = cond b (x.subst σ) (y.subst σ) := by
  cases b <;> rfl

end XSubst

/-- The simp set that pushes a substitution through the judgements of this file. -/
syntax "subst_normB" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| subst_normB $[$loc]?) => `(tactic| simp (disch := decide) only [ap2, ltT, beqT, modT,
    gcdT, reflT, prET, eagerT, goT, fp1T, fp2T, bgp1T, gp1T, GcdFix.decT, rdecT, caseT, eagerCase, oneT, twoT,
    divT, addT, fapp, decNT, condT, recT, caseA, caseB, caseC, subst_cond,
    Expr.subst, gM_nat, gM_zero, gM_succ, gM_bool, gM_lit, gM_eqN, gM_eqB, gM_pmk, gM_lt, gM_go,
    gM_fp1, gM_fp2, gM_gcd, gM_eager, gM_beq, gM_mod, gM_refl, gM_prE, gM_gp1, gM_cases, gM_dec,
    gM_rdec, gM_deqB, bx_div, bx_add, bx_deqN, bx_fT, Subst.lift, ext_mk_last, ext_mk_lt,
    Fin.castSucc_mk, Fin.last, Nat.reduceLT, Nat.reduceAdd, Nat.zero_add, Nat.lt_irrefl, dite_true,
    dite_false, Nat.lt_add_one] $[$loc]?)

/-! ## The induction on the fuel -/

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
  {Q : GParts ζ} {P : BParts ζ} {f : Bool → Bool → Bool}

local notation "Gₘ" => gM ηN ηB Q
local notation "Xₘ" => bxM P
local notation "nl" => Expr.natLit ηN

/-- **The fuel induction of `WellFounded.Nat.fix.go` at `Nat.bitwise._unary f`.** -/
theorem goEvalB (h : BitSchemas (Gₘ) (Xₘ) f E)
    (hmod : ∀ a b, E[Ctx.nil] ⊢ modT (Gₘ) (nl a) (nl b) ≡ nl (a % b) : (Gₘ).nat)
    (hdiv : ∀ a b, E[Ctx.nil] ⊢ divT (Xₘ) (nl a) (nl b) ≡ nl (a / b) : (Gₘ).nat)
    (hadd : ∀ a b, E[Ctx.nil] ⊢ addT (Xₘ) (nl a) (nl b) ≡ nl (a + b) : (Gₘ).nat)
    (hbeq : ∀ a b, E[Ctx.nil] ⊢ beqT (Gₘ) (nl a) (nl b) ≡ (Gₘ).lit (a == b) : (Gₘ).bool)
    (k : Nat) : ∀ a b, a < k → ∀ hf : Expr ζ 0 0, E[Ctx.nil] ⊢ hf : ltT (Gₘ) (nl a) (nl k) →
      E[Ctx.nil] ⊢ goT (Gₘ) (nl k) ((Gₘ).pmk (nl a) (nl b)) hf ≡ nl (Nat.bitwise f a b) :
        (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  induction k with
  | zero => intro a b ha; omega
  | succ k ih =>
    intro a b ha hf hhf
    have hσs : E[Ctx.nil] ⊢ (((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf ≡
        (((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf ⊣ Γs (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
      all_goals subst_normB
      all_goals first | exact hl _ | exact hhf
    have c1 := Defeq.substitution_congr h.okS hσs h.unf
    subst_normB at c1
    have hσ1 : ∀ c, E[Ctx.nil] ⊢ s0.extend (nl c) ≡ s0.extend (nl c) ⊣ Γ1 (Gₘ) := by
      intro c
      refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
      subst_normB
      exact hl c
    -- the first `dite` (`a = 0`)
    have hpa := Defeq.substitution_congr h.ok1 (hσ1 a) h.prTy
    subst_normB at hpa
    have hσsc : E[Ctx.nil] ⊢
        ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
          (beqT (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl a) (Gₘ).zero)) ≡
        ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
          ((Gₘ).lit (a == 0))).extend (prET (Gₘ) (nl a) (Gₘ).zero)) ⊣ Γsc (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσs)
      · subst_normB
        exact hpa
      · subst_normB
        exact hbeq a 0
    have c2 := Defeq.substitution_congr h.okSc hσsc h.caTy
    subst_normB at c2
    have hσma : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (beqT (Gₘ) (nl a) (Gₘ).zero) ≡
        (s0.extend (nl a)).extend ((Gₘ).lit (a == 0)) ⊣ Γmc (Gₘ) := by
      refine Metalean.SubstEq.extend ?_ (hσ1 a)
      subst_normB
      exact hbeq a 0
    have hrtA := Defeq.substitution_congr h.okMc hσma h.reflTy
    subst_normB at hrtA
    have hpa' := Defeq.defeqDF hrtA hpa
    cases hab : (a == 0) with
    | true =>
      rw [hab] at c2 hpa'
      have ha0 : a = 0 := by simpa using hab
      subst ha0
      have hσt : E[Ctx.nil] ⊢ ((((s0.extend (nl k)).extend (nl 0)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl 0) (Gₘ).zero) ≡
          ((((s0.extend (nl k)).extend (nl 0)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl 0) (Gₘ).zero) ⊣ Γsb (Gₘ) true := by
        refine Metalean.SubstEq.extend ?_ hσs
        subst_normB
        exact hpa'
      have c3 := Defeq.substitution_congr h.okSt hσt h.caT
      subst_normB at c3
      have e : Nat.bitwise f 0 b = cond (f false true) b 0 := by
        rw [Nat.bitwise.eq_1]
        cases f false true <;> simp
      rw [e]
      have e2 : (cond (f false true) (nl b) (Gₘ).zero : Expr ζ 0 0) = nl (cond (f false true) b 0) := by
        cases f false true <;> rfl
      rw [e2] at c3
      exact c1.trans (c2.trans c3)
    | false =>
      rw [hab] at c2 hpa'
      have ha0 : a ≠ 0 := by simpa using hab
      have hσA : E[Ctx.nil] ⊢ ((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl a) (Gₘ).zero) ≡
          ((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl a) (Gₘ).zero) ⊣ Γsb (Gₘ) false := by
        refine Metalean.SubstEq.extend ?_ hσs
        subst_normB
        exact hpa'
      have c3 := Defeq.substitution_congr h.okSf hσA h.caF
      subst_normB at c3
      -- the second `dite` (`b = 0`)
      have hpb := Defeq.substitution_congr h.ok1 (hσ1 b) h.prTy
      subst_normB at hpb
      have hσBc : E[Ctx.nil] ⊢
          (((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl a) (Gₘ).zero)).extend (beqT (Gₘ) (nl b) (Gₘ).zero)).extend
            (prET (Gₘ) (nl b) (Gₘ).zero)) ≡
          (((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
            (prET (Gₘ) (nl a) (Gₘ).zero)).extend ((Gₘ).lit (b == 0))).extend
            (prET (Gₘ) (nl b) (Gₘ).zero)) ⊣ ΓBc (Gₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσA)
        · subst_normB
          exact hpb
        · subst_normB
          exact hbeq b 0
      have c4 := Defeq.substitution_congr h.okBc hσBc h.cbTy
      subst_normB at c4
      have hσmb : E[Ctx.nil] ⊢ (s0.extend (nl b)).extend (beqT (Gₘ) (nl b) (Gₘ).zero) ≡
          (s0.extend (nl b)).extend ((Gₘ).lit (b == 0)) ⊣ Γmc (Gₘ) := by
        refine Metalean.SubstEq.extend ?_ (hσ1 b)
        subst_normB
        exact hbeq b 0
      have hrtB := Defeq.substitution_congr h.okMc hσmb h.reflTy
      subst_normB at hrtB
      have hpb' := Defeq.defeqDF hrtB hpb
      cases hbb : (b == 0) with
      | true =>
        rw [hbb] at c4 hpb'
        have hb0 : b = 0 := by simpa using hbb
        subst hb0
        have hσBt : E[Ctx.nil] ⊢
            (((((s0.extend (nl k)).extend (nl a)).extend (nl 0)).extend hf).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl 0) (Gₘ).zero) ≡
            (((((s0.extend (nl k)).extend (nl a)).extend (nl 0)).extend hf).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl 0) (Gₘ).zero) ⊣ ΓB (Gₘ) true := by
          refine Metalean.SubstEq.extend ?_ hσA
          subst_normB
          exact hpb'
        have c5 := Defeq.substitution_congr h.okBt hσBt h.cbT
        subst_normB at c5
        have e : Nat.bitwise f a 0 = cond (f true false) a 0 := by
          rw [Nat.bitwise.eq_1]
          cases f true false <;> simp [ha0]
        rw [e]
        have e2 : (cond (f true false) (nl a) (Gₘ).zero : Expr ζ 0 0) = nl (cond (f true false) a 0) := by
          cases f true false <;> rfl
        rw [e2] at c5
        exact c1.trans (c2.trans (c3.trans (c4.trans c5)))
      | false =>
        rw [hbb] at c4 hpb'
        have hb0 : b ≠ 0 := by simpa using hbb
        have hσB : E[Ctx.nil] ⊢
            (((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero) ≡
            (((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero) ⊣ ΓB (Gₘ) false := by
          refine Metalean.SubstEq.extend ?_ hσA
          subst_normB
          exact hpb'
        have c5 := Defeq.substitution_congr h.okBf hσB h.cbF
        subst_normB at c5
        -- the parities
        have hpar : ∀ c, E[Ctx.nil] ⊢ decNT (Gₘ) (Xₘ) (modT (Gₘ) (nl c) (twoT (Gₘ))) ≡
            (Gₘ).lit (c % 2 == 1) : (Gₘ).bool := by
          intro c
          have hσx : E[Ctx.nil] ⊢ s0.extend (modT (Gₘ) (nl c) (twoT (Gₘ))) ≡ s0.extend (nl (c % 2)) ⊣
              Γ1 (Gₘ) := by
            refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
            subst_normB
            exact hmod c 2
          have d1 := Defeq.substitution_congr h.ok1 hσx h.decNTy
          subst_normB at d1
          have d2 := Defeq.substitution_congr h.ok1 (hσ1 (c % 2)) h.decNEq
          subst_normB at d2
          exact d1.trans (d2.trans (hbeq (c % 2) 1))
        have hσbb : E[Ctx.nil] ⊢
            (s0.extend (decNT (Gₘ) (Xₘ) (modT (Gₘ) (nl a) (twoT (Gₘ))))).extend
              (decNT (Gₘ) (Xₘ) (modT (Gₘ) (nl b) (twoT (Gₘ)))) ≡
            (s0.extend ((Gₘ).lit (a % 2 == 1))).extend ((Gₘ).lit (b % 2 == 1)) ⊣ Γbb (Gₘ) := by
          refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
          all_goals subst_normB
          all_goals first | exact hpar a | exact hpar b
        have hc1 := Defeq.substitution_congr h.okBB hσbb h.fTy
        subst_normB at hc1
        have hC := hc1.trans (h.fLit (a % 2 == 1) (b % 2 == 1))
        have hσd : E[Ctx.nil] ⊢ s0.extend (condT (Gₘ) (Xₘ) (nl a) (nl b)) ≡
            s0.extend ((Gₘ).lit (f (a % 2 == 1) (b % 2 == 1))) ⊣ Γb (Gₘ) := by
          refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
          subst_normB
          exact hC
        have hd1 := Defeq.substitution_congr h.okB hσd h.decTy
        subst_normB at hd1
        have hD := hd1.trans (h.decLit (f (a % 2 == 1) (b % 2 == 1)))
        have hσ2 : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (nl b) ≡ (s0.extend (nl a)).extend (nl b) ⊣
            Γ2 (Gₘ) := by
          refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
          all_goals subst_normB
          all_goals exact hl _
        have hrdC := Defeq.substitution_congr h.ok2 hσ2 h.rdecTyC
        subst_normB at hrdC
        have hσCc : E[Ctx.nil] ⊢
            ((((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
              (GcdFix.decT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b)))).extend
              (rdecT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b)))) ≡
            ((((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
              (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
              ((Gₘ).lit (f (a % 2 == 1) (b % 2 == 1)))).extend
              (rdecT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b)))) ⊣ ΓCc (Gₘ) (Xₘ) := by
          refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσB)
          · subst_normB
            exact hrdC
          · subst_normB
            exact hD
        have c6 := Defeq.substitution_congr h.okCc hσCc h.ccTy
        subst_normB at c6
        have hσ2b : E[Ctx.nil] ⊢ ((s0.extend (nl a)).extend (nl b)).extend
              (GcdFix.decT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b))) ≡
            ((s0.extend (nl a)).extend (nl b)).extend ((Gₘ).lit (f (a % 2 == 1) (b % 2 == 1))) ⊣
            Γ2b (Gₘ) := by
          refine Metalean.SubstEq.extend ?_ hσ2
          subst_normB
          exact hD
        have hrtC := Defeq.substitution_congr h.ok2b hσ2b h.reflTyC
        subst_normB at hrtC
        have hrdC' := Defeq.defeqDF hrtC hrdC
        -- the recursive call
        have hfp := Defeq.substitution_congr h.okBf hσB h.fpTy
        subst_normB at hfp
        have hσlt : E[Ctx.nil] ⊢ (s0.extend (divT (Xₘ) (nl a) (twoT (Gₘ)))).extend (nl k) ≡
            (s0.extend (nl (a / 2))).extend (nl k) ⊣ Γ2 (Gₘ) := by
          refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
          all_goals subst_normB
          all_goals first | exact hl _ | exact hdiv a 2
        have hlt := Defeq.substitution_congr h.ok2 hσlt h.ltTy
        subst_normB at hlt
        have hfp' := Defeq.defeqDF hlt hfp
        have hσg : E[Ctx.nil] ⊢
            (((s0.extend (nl k)).extend (divT (Xₘ) (nl a) (twoT (Gₘ)))).extend
              (divT (Xₘ) (nl b) (twoT (Gₘ)))).extend
              (fp1T (Gₘ) (nl k) ((Gₘ).pmk (nl a) (nl b)) hf
                ((Gₘ).pmk (divT (Xₘ) (nl a) (twoT (Gₘ))) (divT (Xₘ) (nl b) (twoT (Gₘ))))
                (bgp1T (Gₘ) (nl a) (nl b) (prET (Gₘ) (nl a) (Gₘ).zero))) ≡
            (((s0.extend (nl k)).extend (nl (a / 2))).extend (nl (b / 2))).extend
              (fp1T (Gₘ) (nl k) ((Gₘ).pmk (nl a) (nl b)) hf
                ((Gₘ).pmk (divT (Xₘ) (nl a) (twoT (Gₘ))) (divT (Xₘ) (nl b) (twoT (Gₘ))))
                (bgp1T (Gₘ) (nl a) (nl b) (prET (Gₘ) (nl a) (Gₘ).zero))) ⊣ Γg (Gₘ) := by
          refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
            (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
          all_goals subst_normB
          all_goals first | exact hl _ | exact hdiv a 2 | exact hdiv b 2 | exact hfp
        have c7 := Defeq.substitution_congr h.okG hσg h.goTy
        subst_normB at c7
        have ha2 : a / 2 < k := by omega
        have c8 := ih (a / 2) (b / 2) ha2 _ hfp'
        have hR := c7.trans c8
        have hσrr : E[Ctx.nil] ⊢
            (s0.extend (recT (Gₘ) (Xₘ) (nl k) (nl a) (nl b) hf (prET (Gₘ) (nl a) (Gₘ).zero))).extend
              (recT (Gₘ) (Xₘ) (nl k) (nl a) (nl b) hf (prET (Gₘ) (nl a) (Gₘ).zero)) ≡
            (s0.extend (nl (Nat.bitwise f (a / 2) (b / 2)))).extend
              (nl (Nat.bitwise f (a / 2) (b / 2))) ⊣ Γ2 (Gₘ) := by
          refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
          all_goals subst_normB
          all_goals exact hR
        have hrr := Defeq.substitution_congr h.ok2 hσrr h.addTy
        subst_normB at hrr
        have hRR := hrr.trans (hadd (Nat.bitwise f (a / 2) (b / 2)) (Nat.bitwise f (a / 2) (b / 2)))
        have e : Nat.bitwise f a b = cond (f (a % 2 == 1) (b % 2 == 1))
            (Nat.bitwise f (a / 2) (b / 2) + Nat.bitwise f (a / 2) (b / 2) + 1)
            (Nat.bitwise f (a / 2) (b / 2) + Nat.bitwise f (a / 2) (b / 2)) := by
          rw [Nat.bitwise.eq_1]
          simp only [ha0, hb0, ite_false]
          have e1 : decide (a % 2 = 1) = (a % 2 == 1) := by
            cases h1 : a % 2 == 1 <;> simp_all
          have e2 : decide (b % 2 = 1) = (b % 2 == 1) := by
            cases h1 : b % 2 == 1 <;> simp_all
          rw [e1, e2]
          cases f (a % 2 == 1) (b % 2 == 1) <;> simp
        rw [e]
        cases hfb : f (a % 2 == 1) (b % 2 == 1) with
        | true =>
          rw [hfb] at c6 hrdC'
          have hσC : E[Ctx.nil] ⊢
              ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
                (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
                (rdecT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b))) ≡
              ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
                (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
                (rdecT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b))) ⊣ ΓC (Gₘ) (Xₘ) true := by
            refine Metalean.SubstEq.extend ?_ hσB
            subst_normB
            exact hrdC'
          have c9 := Defeq.substitution_congr h.okCt hσC h.ccT
          subst_normB at c9
          exact c1.trans (c2.trans (c3.trans (c4.trans (c5.trans (c6.trans (c9.trans
            (Metalean.Expr.succ_congr hRR)))))))
        | false =>
          rw [hfb] at c6 hrdC'
          have hσC : E[Ctx.nil] ⊢
              ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
                (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
                (rdecT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b))) ≡
              ((((((s0.extend (nl k)).extend (nl a)).extend (nl b)).extend hf).extend
                (prET (Gₘ) (nl a) (Gₘ).zero)).extend (prET (Gₘ) (nl b) (Gₘ).zero)).extend
                (rdecT (Gₘ) (condT (Gₘ) (Xₘ) (nl a) (nl b))) ⊣ ΓC (Gₘ) (Xₘ) false := by
            refine Metalean.SubstEq.extend ?_ hσB
            subst_normB
            exact hrdC'
          have c9 := Defeq.substitution_congr h.okCf hσC h.ccF
          subst_normB at c9
          exact c1.trans (c2.trans (c3.trans (c4.trans (c5.trans (c6.trans (c9.trans hRR))))))

/-- **`WellFounded.Nat.eager k ≡ k` on literals** (as `GcdFix.eagerEval`). -/
theorem eagerEvalB (h : BitSchemas (Gₘ) (Xₘ) f E)
    (hbeq : ∀ a b, E[Ctx.nil] ⊢ beqT (Gₘ) (nl a) (nl b) ≡ (Gₘ).lit (a == b) : (Gₘ).bool)
    (c : Nat) : E[Ctx.nil] ⊢ eagerT (Gₘ) (nl c) ≡ nl c : (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  have hσ1 : E[Ctx.nil] ⊢ s0.extend (nl c) ≡ s0.extend (nl c) ⊣ Γ1 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normB
    exact hl c
  have c1 := Defeq.substitution_congr h.ok1 hσ1 h.eagerUnf
  subst_normB at c1
  have hrd := Defeq.substitution_congr h.ok1 hσ1 h.rdecTy
  subst_normB at hrd
  have hcc : (c == c) = true := beq_self_eq_true c
  have hσb : E[Ctx.nil] ⊢ s0.extend (beqT (Gₘ) (nl c) (nl c)) ≡ s0.extend ((Gₘ).lit true) ⊣
      Γb (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normB
    have := hbeq c c
    rw [hcc] at this
    exact this
  have hd := Defeq.substitution_congr h.okB hσb h.decTy
  subst_normB at hd
  have hdec := hd.trans (h.decLit true)
  have hσkc : E[Ctx.nil] ⊢ ((s0.extend (nl c)).extend (GcdFix.decT (Gₘ) (beqT (Gₘ) (nl c) (nl c)))).extend
        (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      ((s0.extend (nl c)).extend ((Gₘ).lit true)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ⊣
      Γkc (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσ1)
    · subst_normB
      exact hrd
    · subst_normB
      exact hdec
  have c2 := Defeq.substitution_congr h.okKc hσkc h.eagerTy
  subst_normB at c2
  have hσmc : E[Ctx.nil] ⊢ (s0.extend (nl c)).extend (GcdFix.decT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      (s0.extend (nl c)).extend ((Gₘ).lit true) ⊣ Γmc (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ hσ1
    subst_normB
    exact hdec
  have hrt := Defeq.substitution_congr h.okMc hσmc h.reflTyK
  subst_normB at hrt
  have hrd' := Defeq.defeqDF hrt hrd
  have hσkt : E[Ctx.nil] ⊢ (s0.extend (nl c)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ≡
      (s0.extend (nl c)).extend (rdecT (Gₘ) (beqT (Gₘ) (nl c) (nl c))) ⊣ Γkt (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ hσ1
    subst_normB
    exact hrd'
  have c3 := Defeq.substitution_congr h.okKt hσkt h.eagerT'
  subst_normB at c3
  exact c1.trans (c2.trans c3)

/-- **`Nat.bitwise f` on literals.** -/
theorem bitEval (h : BitSchemas (Gₘ) (Xₘ) f E)
    (hmod : ∀ a b, E[Ctx.nil] ⊢ modT (Gₘ) (nl a) (nl b) ≡ nl (a % b) : (Gₘ).nat)
    (hdiv : ∀ a b, E[Ctx.nil] ⊢ divT (Xₘ) (nl a) (nl b) ≡ nl (a / b) : (Gₘ).nat)
    (hadd : ∀ a b, E[Ctx.nil] ⊢ addT (Xₘ) (nl a) (nl b) ≡ nl (a + b) : (Gₘ).nat)
    (hbeq : ∀ a b, E[Ctx.nil] ⊢ beqT (Gₘ) (nl a) (nl b) ≡ (Gₘ).lit (a == b) : (Gₘ).bool)
    (a b : Nat) : E[Ctx.nil] ⊢ gcdT (Gₘ) (nl a) (nl b) ≡ nl (Nat.bitwise f a b) : (Gₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Gₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  have hσ2 : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (nl b) ≡ (s0.extend (nl a)).extend (nl b) ⊣
      Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normB
    all_goals exact hl _
  have hfp2 := Defeq.substitution_congr h.ok2 hσ2 h.fp2Ty
  subst_normB at hfp2
  have hσe : E[Ctx.nil] ⊢ ((s0.extend (nl a)).extend (nl b)).extend (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ≡
      ((s0.extend (nl a)).extend (nl b)).extend (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ⊣ Γe (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ hσ2
    subst_normB
    exact hfp2
  have c1 := Defeq.substitution_congr h.okE hσe h.entry
  subst_normB at c1
  have hE := eagerEvalB h hbeq (a + 1)
  have hσg : E[Ctx.nil] ⊢
      (((s0.extend (eagerT (Gₘ) ((Gₘ).succ (nl a)))).extend (nl a)).extend (nl b)).extend
        (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ≡
      (((s0.extend (nl (a + 1))).extend (nl a)).extend (nl b)).extend
        (fp2T (Gₘ) ((Gₘ).pmk (nl a) (nl b))) ⊣ Γg (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
      (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
    all_goals subst_normB
    all_goals first | exact hl _ | exact hE | exact hfp2
  have c2 := Defeq.substitution_congr h.okG hσg h.goTy
  subst_normB at c2
  have hσlt : E[Ctx.nil] ⊢ (s0.extend (nl a)).extend (eagerT (Gₘ) ((Gₘ).succ (nl a))) ≡
      (s0.extend (nl a)).extend (nl (a + 1)) ⊣ Γ2 (Gₘ) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normB
    all_goals first | exact hl _ | exact hE
  have hlt := Defeq.substitution_congr h.ok2 hσlt h.ltTy
  subst_normB at hlt
  have hfp2' := Defeq.defeqDF hlt hfp2
  have c3 := goEvalB h hmod hdiv hadd hbeq (a + 1) a b (Nat.lt_succ_self a) _ hfp2'
  exact c1.trans (c2.trans c3)

end Eval

/-! ## The check by `SlowF` -/

section Check
variable (k : Nat) (hE : EnvWF E) (A : GAtoms ζ) (X : BExtra ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

def cBc : Except Metalean.Frontend.Failure (PLift (E[ΓBc A] ⊢ ok)) := do
  let ⟨o⟩ ← cSb k hE A false
  let ⟨o⟩ ← snocOk k hE o A.bool
  snocOk k hE o (reflT A (v 5) (A.eqN (v 2) A.zero))

def cBb (b : Bool) : Except Metalean.Frontend.Failure (PLift (E[ΓB A b] ⊢ ok)) := do
  let ⟨o⟩ ← cSb k hE A false
  snocOk k hE o (reflT A (A.lit b) (A.eqN (v 2) A.zero))

def cCc : Except Metalean.Frontend.Failure (PLift (E[ΓCc A X] ⊢ ok)) := do
  let ⟨o⟩ ← cBb k hE A false
  let ⟨o⟩ ← snocOk k hE o A.bool
  snocOk k hE o (reflT A (v 6) (A.eqB (condT A X (v 1) (v 2)) (A.lit true)))

def cCb (b : Bool) : Except Metalean.Frontend.Failure (PLift (E[ΓC A X b] ⊢ ok)) := do
  let ⟨o⟩ ← cBb k hE A false
  snocOk k hE o (reflT A (A.lit b) (A.eqB (condT A X (v 1) (v 2)) (A.lit true)))

def c2b : Except Metalean.Frontend.Failure (PLift (E[Γ2b A] ⊢ ok)) := do
  let ⟨o⟩ ← c2 k hE A
  snocOk k hE o A.bool

def cBB : Except Metalean.Frontend.Failure (PLift (E[Γbb A] ⊢ ok)) := do
  let ⟨o⟩ ← cB k hE A
  snocOk k hE o A.bool

/-- A closed definitional equality. -/
def defeq0 (T a b : Expr ζ 0 0) : Bool := (defeqCheck k hE ctxWF_nil T a b).toBool

variable (f : Bool → Bool → Bool)

/-- **The check of `BitSchemas`.** -/
def bitSchemasG : Bool :=
  defeqIn k hE (cS k hE A) A.nat (goT A (A.succ (v 0)) (A.pmk (v 1) (v 2)) (v 3))
    (caseA A X f (beqT A (v 1) A.zero) (prET A (v 1) A.zero)) &&
  tyIn k hE (cSc k hE A) (caseA A X f (v 4) (v 5)) A.nat &&
  defeqIn k hE (cSb k hE A true) A.nat (caseA A X f (A.lit true) (v 4)) (cond (f false true) (v 2) A.zero) &&
  defeqIn k hE (cSb k hE A false) A.nat (caseA A X f (A.lit false) (v 4))
    (caseB A X f 4 (by decide) (beqT A (v 2) A.zero) (prET A (v 2) A.zero)) &&
  tyIn k hE (cBc k hE A) (caseB A X f 4 (by decide) (v 5) (v 6)) A.nat &&
  defeqIn k hE (cBb k hE A true) A.nat (caseB A X f 4 (by decide) (A.lit true) (v 5))
    (cond (f true false) (v 1) A.zero) &&
  defeqIn k hE (cBb k hE A false) A.nat (caseB A X f 4 (by decide) (A.lit false) (v 5))
    (caseC A X 4 (by decide) (decT A (condT A X (v 1) (v 2))) (rdecT A (condT A X (v 1) (v 2)))) &&
  tyIn k hE (cCc k hE A X) (caseC A X 4 (by decide) (v 6) (v 7)) A.nat &&
  defeqIn k hE (cCb k hE A X true) A.nat (caseC A X 4 (by decide) (A.lit true) (v 6))
    (A.succ (addT X (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)) (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)))) &&
  defeqIn k hE (cCb k hE A X false) A.nat (caseC A X 4 (by decide) (A.lit false) (v 6))
    (addT X (recT A X (v 0) (v 1) (v 2) (v 3) (v 4)) (recT A X (v 0) (v 1) (v 2) (v 3) (v 4))) &&
  tyIn k hE (cMc k hE A) (reflT A (v 1) (A.eqN (v 0) A.zero)) Expr.prop &&
  tyIn k hE (c1 k hE A) (prET A (v 0) A.zero) (reflT A (beqT A (v 0) A.zero) (A.eqN (v 0) A.zero)) &&
  tyIn k hE (c2b k hE A) (reflT A (v 2) (A.eqB (condT A X (v 0) (v 1)) (A.lit true))) Expr.prop &&
  tyIn k hE (c2 k hE A) (rdecT A (condT A X (v 0) (v 1)))
    (reflT A (decT A (condT A X (v 0) (v 1))) (A.eqB (condT A X (v 0) (v 1)) (A.lit true))) &&
  tyIn k hE (c1 k hE A) (decNT A X (v 0)) A.bool &&
  defeqIn k hE (c1 k hE A) A.bool (decNT A X (v 0)) (beqT A (v 0) (oneT A)) &&
  tyIn k hE (cBB k hE A) (fapp X (v 0) (v 1)) A.bool &&
  defeq0 k hE A.bool (fapp X (A.lit false) (A.lit false)) (A.lit (f false false)) &&
  defeq0 k hE A.bool (fapp X (A.lit false) (A.lit true)) (A.lit (f false true)) &&
  defeq0 k hE A.bool (fapp X (A.lit true) (A.lit false)) (A.lit (f true false)) &&
  defeq0 k hE A.bool (fapp X (A.lit true) (A.lit true)) (A.lit (f true true)) &&
  tyIn k hE (cB k hE A) (decT A (v 0)) A.bool &&
  defeq0 k hE A.bool (decT A (A.lit false)) (A.lit false) &&
  defeq0 k hE A.bool (decT A (A.lit true)) (A.lit true) &&
  tyIn k hE (cBb k hE A false) (fp1T A (v 0) (A.pmk (v 1) (v 2)) (v 3)
      (A.pmk (divT X (v 1) (twoT A)) (divT X (v 2) (twoT A))) (bgp1T A (v 1) (v 2) (v 4)))
    (ltT A (divT X (v 1) (twoT A)) (v 0)) &&
  tyIn k hE (cG k hE A) (goT A (v 0) (A.pmk (v 1) (v 2)) (v 3)) A.nat &&
  tyIn k hE (c2 k hE A) (ltT A (v 0) (v 1)) Expr.prop &&
  tyIn k hE (c2 k hE A) (addT X (v 0) (v 1)) A.nat &&
  defeqIn k hE (cE k hE A) A.nat (gcdT A (v 0) (v 1))
    (goT A (eagerT A (A.succ (v 0))) (A.pmk (v 0) (v 1)) (v 2)) &&
  tyIn k hE (c2 k hE A) (fp2T A (A.pmk (v 0) (v 1))) (ltT A (v 0) (eagerT A (A.succ (v 0)))) &&
  defeqIn k hE (c1 k hE A) A.nat (eagerT A (v 0))
    (eagerCase A (decT A (beqT A (v 0) (v 0))) (rdecT A (beqT A (v 0) (v 0)))) &&
  tyIn k hE (cKc k hE A) (eagerCase A (v 1) (v 2)) A.nat &&
  defeqIn k hE (cKt k hE A) A.nat (eagerCase A (A.lit true) (v 1)) (v 0) &&
  tyIn k hE (c1 k hE A) (rdecT A (beqT A (v 0) (v 0)))
    (reflT A (decT A (beqT A (v 0) (v 0))) (A.eqB (beqT A (v 0) (v 0)) (A.lit true))) &&
  tyIn k hE (cMc k hE A) (reflT A (v 1) (A.eqB (beqT A (v 0) (v 0)) (A.lit true))) Expr.prop

theorem bitSchemas_of_G {k : Nat} {hE : EnvWF E} {A : GAtoms ζ} {X : BExtra ζ} {f : Bool → Bool → Bool}
    (h : bitSchemasG k hE A X f = true) : BitSchemas A X f E := by
  simp only [bitSchemasG, defeq0, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩, h35⟩ := h
  obtain ⟨oS, j1⟩ := ok_of_defeqIn h1
  obtain ⟨oSc, j2⟩ := ok_of_tyIn h2
  obtain ⟨oSt, j3⟩ := ok_of_defeqIn h3
  obtain ⟨oSf, j4⟩ := ok_of_defeqIn h4
  obtain ⟨oBc, j5⟩ := ok_of_tyIn h5
  obtain ⟨oBt, j6⟩ := ok_of_defeqIn h6
  obtain ⟨oBf, j7⟩ := ok_of_defeqIn h7
  obtain ⟨oCc, j8⟩ := ok_of_tyIn h8
  obtain ⟨oCt, j9⟩ := ok_of_defeqIn h9
  obtain ⟨oCf, j10⟩ := ok_of_defeqIn h10
  obtain ⟨oMc, j11⟩ := ok_of_tyIn h11
  obtain ⟨o1, j12⟩ := ok_of_tyIn h12
  obtain ⟨o2b, j13⟩ := ok_of_tyIn h13
  obtain ⟨-, j14⟩ := ok_of_tyIn h14
  obtain ⟨-, j15⟩ := ok_of_tyIn h15
  obtain ⟨-, j16⟩ := ok_of_defeqIn h16
  obtain ⟨oBB, j17⟩ := ok_of_tyIn h17
  have j18 := holds_of_toBool h18
  have j19 := holds_of_toBool h19
  have j20 := holds_of_toBool h20
  have j21 := holds_of_toBool h21
  obtain ⟨oB, j22⟩ := ok_of_tyIn h22
  have j23 := holds_of_toBool h23
  have j24 := holds_of_toBool h24
  obtain ⟨-, j25⟩ := ok_of_tyIn h25
  obtain ⟨oG, j26⟩ := ok_of_tyIn h26
  obtain ⟨o2, j27⟩ := ok_of_tyIn h27
  obtain ⟨-, j28⟩ := ok_of_tyIn h28
  obtain ⟨oE, j29⟩ := ok_of_defeqIn h29
  obtain ⟨-, j30⟩ := ok_of_tyIn h30
  obtain ⟨-, j31⟩ := ok_of_defeqIn h31
  obtain ⟨oKc, j32⟩ := ok_of_tyIn h32
  obtain ⟨oKt, j33⟩ := ok_of_defeqIn h33
  obtain ⟨-, j34⟩ := ok_of_tyIn h34
  obtain ⟨-, j35⟩ := ok_of_tyIn h35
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

/-! ## The check on `B` and `OpEqAt` at a bitwise operation -/

section B
variable {B : Binds ζ}

/-- The proof that the recursive call of `Nat.bitwise` decreases. Lean v4.36 had the auxiliary theorem
`Nat.bitwise._unary._proof_1 n m h` here; Lean v4.37 applies the lemma. -/
def bp1Name : Name := ``Nat.bitwise_rec_lemma

/-- The parts of the judgements of the operation `opName = Nat.bitwise f`: `f` from the value of
`opName`, the fix parts from the value of `Nat.bitwise._unary` at `f`; `gcd`, `mod`, `beq`, `div`
and `add` are set by `bitEqB` (here `LT.lt` stands in). -/
def bitParts (E : Env ζ) (B : Binds ζ) (opName : Name) : Option (GParts ζ × BParts ζ) :=
  match B ``Eq, B ``PSigma, defValueOf E B opName, defValueOf E B (.str ``Nat.bitwise "_unary") with
  | some (.ind (ι := ιE) ηE _), some (.ind (ι := ιP) ηP _), some (.app _ fT), some (.lam _ body) =>
    if hE : 0 < ιE.nsorts then
      if hP : 0 < ιP.nsorts then
        if hc : 0 < ιP.nctors ⟨0, hP⟩ then do
          let (α, μ, hf, F) ← fixParts (body.inst fT)
          let ltc ← chOf B ``LT.lt .zero
          let Q : GParts ζ :=
            { ηE, sE := ⟨0, hE⟩, ηP, sP := ⟨0, hP⟩, cP := ⟨0, hc⟩,
              lt := ltc, instLT := ← chOf B ``instLTNat .zero, gcd := ltc,
              go := ← chOf B ``WellFounded.Nat.fix.go (.succ .zero),
              eager := ← chOf B ``WellFounded.Nat.eager .zero, beq := ltc, mod := ltc,
              refl := ← chOf B ``Bool.Reflects .zero,
              prE := ← chOf B (.str ``Nat.decEq "_proof_1") .zero,
              fp1 := ← chOf B (.str ``WellFounded.Nat.fix "_proof_1") (.succ .zero),
              fp2 := ← chOf B (.str ``WellFounded.Nat.fix "_proof_2") (.succ .zero),
              gp1 := ← chOf B bp1Name .zero,
              cases := ← chOf B ``Bool.casesOn (.succ .zero),
              dec := ← chOf B ``Decidable.decide .zero,
              rdec := ← chOf B ``Decidable.reflects_decide .zero,
              deqB := ← chOf B ``instDecidableEqBool .zero,
              α, μ, hf, F }
          pure (Q, { div := ltc, add := ltc, deqN := ← chOf B ``instDecidableEqNat .zero, fT })
        else none
      else none
    else none
  | _, _, _, _ => none

/-- The check of the judgements of `c = Nat.bitwise f`, when `B` binds `c`. -/
def bitEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (c : Name) (f : Bool → Bool → Bool) :
    Bool :=
  match B c, B ``Nat.mod, B ``Nat.beq, B ``Nat.div, B ``Nat.add, B ``Nat, B ``Bool with
  | none, _, _, _, _, _, _ => true
  | some (.const (kind := k0) (nl := n0) ηO), some (.const (kind := k1) (nl := n1) ηM),
      some (.const (kind := k2) (nl := n2) ηQ), some (.const (kind := k3) (nl := n3) ηD),
      some (.const (kind := k4) (nl := n4) ηA), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂) =>
    if n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then
      match natSig? ι, boolSig? ι₂, bitParts E B c with
      | some ⟨hN⟩, some ⟨hB⟩, some (Q, P) => s.val == 0 && s₂.val == 0 &&
          bitSchemasG k hE
            (gG ηN hN ηB hB
              { Q with
                gcd := ⟨k0, n0, ηO, fun _ => .zero⟩
                mod := ⟨k1, n1, ηM, fun _ => .zero⟩
                beq := ⟨k2, n2, ηQ, fun _ => .zero⟩ })
            (bxM
              { P with
                div := ⟨k3, n3, ηD, fun _ => .zero⟩
                add := ⟨k4, n4, ηA, fun _ => .zero⟩ })
            f
      | _, _, _ => false
    else false
  | _, _, _, _, _, _, _ => false

theorem opEqAt_bit_of_B {k : Nat} {hE : EnvWF E} {c : Name} {op : NatOp} {f : Bool → Bool → Bool}
    (h : bitEqB k E hE B c f = true) (har : op.ar = 2)
    (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b))
    (hmod : OpEqAt E B ``Nat.mod opMod) (hbeq : OpEqAt E B ``Nat.beq opBeq)
    (hdiv : OpEqAt E B ``Nat.div opDiv) (hadd : OpEqAt E B ``Nat.add opAdd) :
    OpEqAt E B c op := by
  unfold bitEqB at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k0 n0 ηO k1 n1 ηM k2 n2 ηQ k3 n3 ηD k4 n4 ηA ι ηN s ι₂ ηB s₂ hO hM hQ hD hA hNb hBb
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB Q P _ _ hQs
        subst hN hB
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hs, hs₂⟩, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := bitSchemas_of_G hc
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
      · cases h
    · cases h
  · cases h

end B

end EraseProof.MachineEnv.BitFix
