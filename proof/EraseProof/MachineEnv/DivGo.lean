import EraseProof.MachineEnv.PowShr

/-!
# `NatOpEq` for `Nat.div` through its fuel recursion

Lean's `Nat.div x y` is `dite (0 < y) (fun hy => Nat.div.go y hy (x+1) x (Nat.lt_succ_self x))
(fun _ => 0)`, and `Nat.div.go y hy (fuel+1) x h` is `dite (y ≤ x) (fun h' => go y hy fuel (x - y)
(Nat.div_rec_fuel_lemma … h' h) + 1) (fun _ => 0)`. In this toolchain `dite c d t e` is
`Bool.casesOn (decide c d) e t (reflects_decide c d)` and `Nat.decLe y x` decides by `Nat.ble y x`.
Metalean's route (`Checker/Fast/Acceleration/Fuel.lean`, `Div.lean`) checks open equations of
the fuel recursion (Metalean's `Fuel.RecSpec`) and decides the branch by Metalean's `Decide.DecLe`; it is stated on the
fast checker's environments. The same induction is done here on Metalean terms:

* `DivSchemas E A`: thirteen open judgements over the atoms `A` (`Nat`, `Bool`, the constants
  `LT.lt Nat`, `LE.le Nat`, `Nat.div`, `Nat.div.go`, `Nat.sub`, `Nat.ble`, `Bool.Reflects`,
  `Nat.decLe._proof_1`, `Nat.div_rec_fuel_lemma`, `Nat.lt_succ_self`, `Bool.casesOn`), in contexts
  that bind proofs (`hy : 0 < y`, `h : x < fuel + 1`, `r : Bool.Reflects c (y ≤ x)`);
* they are instantiated at closed terms by `Defeq.substitution_congr`; the branch `Nat.ble y x`
  is replaced by its literal through `BoolOpEq` of `Nat.ble` (Metalean's `DecLe` is not needed:
  `dite`'s `Bool.casesOn` is applied to that literal), `x - y` by its literal through `NatOpEq`
  of `Nat.sub`;
* `goEval`: the induction on the fuel; `divEval`: `Nat.div` on literals; `opEqAt_div_of_B`:
  `OpEqAt` at `Nat.div`, when the check `divEqB` succeeds and `OpEqAt` holds at `Nat.sub` and
  `Nat.ble`.

Counterpart: Metalean's `Fuel.RecSpec.goEval`, `Fuel.RecSpec.eval`, `Div.verify`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env Expr Subst)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)

namespace EraseProof.MachineEnv.DivGo

variable {ζ : Sigs} {E : Env ζ}

/-- The atoms of the schemas: `Nat` and its constructors, `Bool` and its literals, and the
constants, each as a closed term at every context size. -/
structure Atoms (ζ : Sigs) where
  nat : ∀ {n : Nat}, Expr ζ 0 n
  zero : ∀ {n : Nat}, Expr ζ 0 n
  succ : ∀ {n : Nat}, Expr ζ 0 n → Expr ζ 0 n
  bool : ∀ {n : Nat}, Expr ζ 0 n
  lit : ∀ {n : Nat}, Bool → Expr ζ 0 n
  /-- `@LT.lt.{0} Nat instLTNat` -/
  lt : ∀ {n : Nat}, Expr ζ 0 n
  /-- `@LE.le.{0} Nat instLENat` -/
  le : ∀ {n : Nat}, Expr ζ 0 n
  div : ∀ {n : Nat}, Expr ζ 0 n
  go : ∀ {n : Nat}, Expr ζ 0 n
  sub : ∀ {n : Nat}, Expr ζ 0 n
  ble : ∀ {n : Nat}, Expr ζ 0 n
  refl : ∀ {n : Nat}, Expr ζ 0 n
  pr : ∀ {n : Nat}, Expr ζ 0 n
  fl : ∀ {n : Nat}, Expr ζ 0 n
  lss : ∀ {n : Nat}, Expr ζ 0 n
  /-- `Bool.casesOn.{1}` -/
  cases : ∀ {n : Nat}, Expr ζ 0 n

section Terms
variable (A : Atoms ζ) {n : Nat}

def ltT (a b : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.lt (List.cons (a) (List.cons (b) List.nil))
def leT (a b : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.le (List.cons (a) (List.cons (b) List.nil))
def goT (y hy f x h : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.go (List.cons (y) (List.cons (hy) (List.cons (f) (List.cons (x) (List.cons (h) List.nil)))))
def subT (a b : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.sub (List.cons (a) (List.cons (b) List.nil))
def bleT (a b : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.ble (List.cons (a) (List.cons (b) List.nil))
def divT (a b : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.div (List.cons (a) (List.cons (b) List.nil))
def reflT (c p : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.refl (List.cons (c) (List.cons (p) List.nil))
def prT (y x : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.pr (List.cons (y) (List.cons (x) List.nil))
def flT (x y f hy hle h : Expr ζ 0 n) : Expr ζ 0 n := Expr.appList A.fl (List.cons (x) (List.cons (y) (List.cons (f) (List.cons (hy) (List.cons (hle) (List.cons (h) List.nil))))))
def lssT (x : Expr ζ 0 n) : Expr ζ 0 n := Expr.app A.lss x

/-- The motive `fun c => Bool.Reflects c (y ≤ x) → Nat` of `dite`'s `Bool.casesOn`. -/
def vM (iy ix : Fin n) : Expr ζ 0 n :=
  .lam A.bool (.forallE (reflT A (.var (Fin.last n)) (leT A (.var iy.castSucc) (.var ix.castSucc)))
    A.nat)

/-- The `else` branch `fun _ => 0`. -/
def vEf (iy ix : Fin n) : Expr ζ 0 n :=
  .lam (reflT A (A.lit false) (leT A (.var iy) (.var ix))) A.zero

/-- The `then` branch `fun h' => go y hy fuel (x - y) (Nat.div_rec_fuel_lemma … h' h) + 1`. -/
def vTf (iy ihy ifu ix ih : Fin n) : Expr ζ 0 n :=
  .lam (reflT A (A.lit true) (leT A (.var iy) (.var ix)))
    (A.succ (goT A (.var iy.castSucc) (.var ihy.castSucc) (.var ifu.castSucc)
      (subT A (.var ix.castSucc) (.var iy.castSucc))
      (flT A (.var ix.castSucc) (.var iy.castSucc) (.var ifu.castSucc) (.var ihy.castSucc)
        (.var (Fin.last n)) (.var ih.castSucc))))

/-- `Bool.casesOn (motive := vM) c vEf vTf r`. -/
def vCase (iy ihy ifu ix ih : Fin n) (c r : Expr ζ 0 n) : Expr ζ 0 n :=
  Expr.appList A.cases (List.cons (vM A iy ix) (List.cons (c) (List.cons (vEf A iy ix) (List.cons (vTf A iy ihy ifu ix ih) (List.cons (r) List.nil)))))

end Terms


/-! ## The terms of the judgements -/

section J
variable (A : Atoms ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)
local macro "f" i:num : term => `((⟨$i, by decide⟩ : Fin _))

def jUL : Expr ζ 0 5 := goT A (v 0) (v 1) (A.succ (v 2)) (v 3) (v 4)
def jUR : Expr ζ 0 5 := vCase A (f 0) (f 1) (f 2) (f 3) (f 4) (bleT A (v 0) (v 3)) (prT A (v 0) (v 3))
def jCT : Expr ζ 0 7 := vCase A (f 0) (f 1) (f 2) (f 3) (f 4) (v 5) (v 6)
def jTL : Expr ζ 0 6 := vCase A (f 0) (f 1) (f 2) (f 3) (f 4) (A.lit true) (v 5)
def jTR : Expr ζ 0 6 :=
  A.succ (goT A (v 0) (v 1) (v 2) (subT A (v 3) (v 0)) (flT A (v 3) (v 0) (v 2) (v 1) (v 5) (v 4)))
def jFL : Expr ζ 0 6 := vCase A (f 0) (f 1) (f 2) (f 3) (f 4) (A.lit false) (v 5)
def jGo : Expr ζ 0 5 := goT A (v 0) (v 1) (v 2) (v 3) (v 4)
def jFl : Expr ζ 0 6 := flT A (v 3) (v 0) (v 2) (v 1) (v 5) (v 4)
def jFlT : Expr ζ 0 6 := ltT A (subT A (v 3) (v 0)) (v 2)
def jLt : Expr ζ 0 2 := ltT A (v 0) (v 1)
def jRefl : Expr ζ 0 3 := reflT A (v 2) (leT A (v 0) (v 1))
def jPr : Expr ζ 0 2 := prT A (v 0) (v 1)
def jPrT : Expr ζ 0 2 := reflT A (bleT A (v 0) (v 1)) (leT A (v 0) (v 1))
def jD0 : Expr ζ 0 1 := divT A (v 0) A.zero
def jD1L : Expr ζ 0 4 := divT A (v 0) (A.succ (v 1))
def jD1R : Expr ζ 0 4 := goT A (A.succ (v 1)) (v 2) (A.succ (v 0)) (v 0) (v 3)
def jPz : Expr ζ 0 1 := prT A (A.succ A.zero) (A.succ (v 0))
def jPzT : Expr ζ 0 1 := ltT A A.zero (A.succ (v 0))
def jLs : Expr ζ 0 1 := lssT A (v 0)
def jLsT : Expr ζ 0 1 := ltT A (v 0) (A.succ (v 0))

end J

/-! ## Contexts -/

section Ctxs
variable (A : Atoms ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)
local macro "f" i:num : term => `((⟨$i, by decide⟩ : Fin _))

/-- `(x : Nat)` -/
def Γ1 : Ctx ζ 0 0 1 := Ctx.nil.snoc A.nat
/-- `(a b : Nat)` -/
def Γ2 : Ctx ζ 0 0 2 := (Γ1 A).snoc A.nat
/-- `(a b : Nat) (c : Bool)` -/
def Γ3b : Ctx ζ 0 0 3 := (Γ2 A).snoc A.bool
/-- `(y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel + 1)` -/
def Γ5 : Ctx ζ 0 0 5 :=
  ((((Ctx.nil.snoc A.nat).snoc (ltT A A.zero (v 0))).snoc A.nat).snoc A.nat).snoc
    (ltT A (v 3) (A.succ (v 2)))
/-- `Γ5, (c : Bool) (r : Bool.Reflects c (y ≤ x))` -/
def Γ7 : Ctx ζ 0 0 7 := ((Γ5 A).snoc A.bool).snoc (reflT A (v 5) (leT A (v 0) (v 3)))
/-- `Γ5, (r : Bool.Reflects b (y ≤ x))` -/
def Γ6 (b : Bool) : Ctx ζ 0 0 6 := (Γ5 A).snoc (reflT A (A.lit b) (leT A (v 0) (v 3)))
/-- `(y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel)` -/
def Γ5g : Ctx ζ 0 0 5 :=
  ((((Ctx.nil.snoc A.nat).snoc (ltT A A.zero (v 0))).snoc A.nat).snoc A.nat).snoc (ltT A (v 3) (v 2))
/-- `(x y' : Nat) (p : 0 < y' + 1) (q : x < x + 1)` -/
def ΓD : Ctx ζ 0 0 4 :=
  ((Γ2 A).snoc (ltT A A.zero (A.succ (v 1)))).snoc (ltT A (v 0) (A.succ (v 0)))

/-- **The judgements of `Nat.div` and `Nat.div.go`** (Metalean's `Fuel.Spec`, `Fuel.RecSpec` and
`Div` with the branch through `Bool.casesOn`). -/
structure DivSchemas (E : Env ζ) : Prop where
  ok5 : E[Γ5 A] ⊢ ok
  ok7 : E[Γ7 A] ⊢ ok
  ok6t : E[Γ6 A true] ⊢ ok
  ok6f : E[Γ6 A false] ⊢ ok
  ok5g : E[Γ5g A] ⊢ ok
  okD : E[ΓD A] ⊢ ok
  ok2 : E[Γ2 A] ⊢ ok
  ok3b : E[Γ3b A] ⊢ ok
  /-- `go y hy (fuel+1) x h ≡ Bool.casesOn (ble y x) … (Nat.decLe._proof_1 y x)` -/
  unf : E[Γ5 A] ⊢ jUL A ≡ jUR A : A.nat
  caseTy : E[Γ7 A] ⊢ jCT A : A.nat
  caseT : E[Γ6 A true] ⊢ jTL A ≡ jTR A : A.nat
  caseF : E[Γ6 A false] ⊢ jFL A ≡ A.zero : A.nat
  goTy : E[Γ5g A] ⊢ jGo A : A.nat
  flTy : E[Γ6 A true] ⊢ jFl A : jFlT A
  ltTy : E[Γ2 A] ⊢ jLt A : Expr.prop
  reflTy : E[Γ3b A] ⊢ jRefl A : Expr.prop
  prTy : E[Γ2 A] ⊢ jPr A : jPrT A
  div0 : E[Γ1 A] ⊢ jD0 A ≡ A.zero : A.nat
  div1 : E[ΓD A] ⊢ jD1L A ≡ jD1R A : A.nat
  pzTy : E[Γ1 A] ⊢ jPz A : jPzT A
  lsTy : E[Γ1 A] ⊢ jLs A : jLsT A

end Ctxs

/-! ## The atoms at Metalean's heads -/

/-- A constant with its universe arguments. -/
structure CH (ζ : Sigs) where
  kind : ConstKind
  nl : Nat
  η : Head ζ (.const kind nl)
  ls : Fin nl → Metalean.Level 0

/-- The constant as a term. -/
def CH.e (c : CH ζ) {n : Nat} : Expr ζ 0 n := .const c.η c.ls

@[simp] theorem CH.subst_e (c : CH ζ) {m n : Nat} (σ : Subst ζ 0 m n) :
    (c.e : Expr ζ 0 m).subst σ = c.e := rfl

/-- The constants of the schemas. -/
structure Consts (ζ : Sigs) where
  lt : CH ζ
  instLT : CH ζ
  le : CH ζ
  instLE : CH ζ
  div : CH ζ
  go : CH ζ
  sub : CH ζ
  ble : CH ζ
  refl : CH ζ
  pr : CH ζ
  fl : CH ζ
  lss : CH ζ
  cases : CH ζ

/-- The atoms at the heads `ηN`, `ηB` and the constants `K`. -/
def atomsM (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (K : Consts ζ) : Atoms ζ where
  nat := Expr.nat ηN
  zero := Expr.zero ηN
  succ := Expr.succ ηN
  bool := Expr.bool ηB
  lit := Expr.boolLit ηB
  lt := Expr.appList K.lt.e (List.cons (Expr.nat ηN) (List.cons K.instLT.e List.nil))
  le := Expr.appList K.le.e (List.cons (Expr.nat ηN) (List.cons K.instLE.e List.nil))
  div := K.div.e
  go := K.go.e
  sub := K.sub.e
  ble := K.ble.e
  refl := K.refl.e
  pr := K.pr.e
  fl := K.fl.e
  lss := K.lss.e
  cases := K.cases.e

/-! ## Substitution of the atoms -/

section Subst
variable {m n : Nat} (σ : Subst ζ 0 m n) (ηN : Head ζ (.inductive Metalean.Nat.sig))
  (ηB : Head ζ (.inductive Metalean.Bool.sig))

@[simp] theorem subst_nat : (Expr.nat ηN : Expr ζ 0 m).subst σ = Expr.nat ηN := by
  simp [Expr.subst, Expr.nat, Fin.fun_vecEmpty]

@[simp] theorem subst_zero : (Expr.zero ηN : Expr ζ 0 m).subst σ = Expr.zero ηN := by
  simp [Expr.subst, Expr.zero, Fin.fun_vecEmpty]

@[simp] theorem subst_succ (e : Expr ζ 0 m) :
    (Expr.succ ηN e).subst σ = Expr.succ ηN (e.subst σ) := by
  simp [Expr.subst, Expr.succ, Fin.fun_vecEmpty, fun1_eq]

@[simp] theorem subst_natLit (c : Nat) :
    (Expr.natLit ηN c : Expr ζ 0 m).subst σ = Expr.natLit ηN c := by
  induction c with
  | zero => exact subst_zero σ ηN
  | succ c ih => simp only [Expr.natLit, subst_succ, ih]

@[simp] theorem subst_bool : (Expr.bool ηB : Expr ζ 0 m).subst σ = Expr.bool ηB := by
  simp [Expr.subst, Expr.bool, Fin.fun_vecEmpty]

@[simp] theorem subst_boolLit (b : Bool) :
    (Expr.boolLit ηB b : Expr ζ 0 m).subst σ = Expr.boolLit ηB b := by
  cases b <;> simp [Expr.subst, Expr.boolLit, Fin.fun_vecEmpty]

end Subst

section AtomsSubst
variable {m n : Nat} (σ : Subst ζ 0 m n) (ηN : Head ζ (.inductive Metalean.Nat.sig))
  (ηB : Head ζ (.inductive Metalean.Bool.sig)) (K : Consts ζ)

@[simp] theorem aM_nat : ((atomsM ηN ηB K).nat : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).nat :=
  subst_nat σ ηN
@[simp] theorem aM_zero : ((atomsM ηN ηB K).zero : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).zero :=
  subst_zero σ ηN
@[simp] theorem aM_succ (e : Expr ζ 0 m) :
    ((atomsM ηN ηB K).succ e).subst σ = (atomsM ηN ηB K).succ (e.subst σ) :=
  subst_succ σ ηN e
@[simp] theorem aM_bool : ((atomsM ηN ηB K).bool : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).bool :=
  subst_bool σ ηB
@[simp] theorem aM_lit (b : Bool) :
    ((atomsM ηN ηB K).lit b : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).lit b :=
  subst_boolLit σ ηB b
@[simp] theorem aM_lt : ((atomsM ηN ηB K).lt : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).lt := by
  simp [atomsM, Expr.nat, Fin.fun_vecEmpty]
@[simp] theorem aM_le : ((atomsM ηN ηB K).le : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).le := by
  simp [atomsM, Expr.nat, Fin.fun_vecEmpty]
@[simp] theorem aM_div : ((atomsM ηN ηB K).div : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).div := rfl
@[simp] theorem aM_go : ((atomsM ηN ηB K).go : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).go := rfl
@[simp] theorem aM_sub : ((atomsM ηN ηB K).sub : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).sub := rfl
@[simp] theorem aM_ble : ((atomsM ηN ηB K).ble : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).ble := rfl
@[simp] theorem aM_refl : ((atomsM ηN ηB K).refl : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).refl := rfl
@[simp] theorem aM_pr : ((atomsM ηN ηB K).pr : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).pr := rfl
@[simp] theorem aM_fl : ((atomsM ηN ηB K).fl : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).fl := rfl
@[simp] theorem aM_lss : ((atomsM ηN ηB K).lss : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).lss := rfl
@[simp] theorem aM_cases : ((atomsM ηN ηB K).cases : Expr ζ 0 m).subst σ = (atomsM ηN ηB K).cases :=
  rfl

end AtomsSubst

@[simp] theorem vc_zero {α : Type} {k : Nat} (a : α) (w : Fin k → α) (h : 0 < k + 1) :
    Matrix.vecCons a w ⟨0, h⟩ = a := rfl

@[simp] theorem vc_succ {α : Type} {k i : Nat} (a : α) (w : Fin k → α) (h : i + 1 < k + 1) :
    Matrix.vecCons a w ⟨i + 1, h⟩ = w ⟨i, by omega⟩ := rfl

theorem ext_mk_last {m n : Nat} (σ : Subst ζ 0 m n) (x : Expr ζ 0 n) (h : m < m + 1) :
    σ.extend x ⟨m, h⟩ = x := Subst.extend_last σ x

theorem ext_mk_lt {m n i : Nat} (σ : Subst ζ 0 m n) (x : Expr ζ 0 n) (h : i < m + 1) (h' : i < m) :
    σ.extend x ⟨i, h⟩ = σ ⟨i, h'⟩ := Subst.extend_castSucc σ x ⟨i, h'⟩

/-- The empty closed substitution. -/
def s0 : Subst ζ 0 0 0 := fun i => i.elim0

/-- The simp set that pushes a substitution through the schema terms. -/
syntax "subst_norm" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| subst_norm $[$loc]?) => `(tactic| simp (disch := decide) only [jUL, jUR, jCT, jTL, jTR, jFL, jGo, jFl, jFlT,
    jLt, jRefl, jPr, jPrT, jD0, jD1L, jD1R, jPz, jPzT, jLs, jLsT, ltT, leT, goT, subT, bleT, divT, reflT,
    prT, flT, lssT, vCase, vM, vEf, vTf, Expr.appList_cons, Expr.appList_nil, Expr.subst, aM_nat,
    aM_zero, aM_succ, aM_bool, aM_lit, aM_lt, aM_le, aM_div, aM_go, aM_sub, aM_ble, aM_refl, aM_pr,
    aM_fl, aM_lss, aM_cases, Subst.lift, ext_mk_last, ext_mk_lt, Fin.castSucc_mk, Fin.last,
    Nat.reduceLT, Nat.lt_irrefl, dite_true, dite_false, Nat.lt_add_one] $[$loc]?)

/-! ## The induction on the fuel -/

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
  {K : Consts ζ}

local notation "Aₘ" => atomsM ηN ηB K
local notation "nl" => Expr.natLit ηN

theorem natLit_succ' (c : Nat) : ((Aₘ).succ (nl c) : Expr ζ 0 0) = nl (c + 1) := rfl
theorem zero_natLit : ((Aₘ).zero : Expr ζ 0 0) = nl 0 := rfl

/-- **The fuel induction** (Metalean `Fuel.RecSpec.goEval`): for `b > 0` and `a < k`,
`Nat.div.go b hy k a hf ≡ a / b` for every closed proof `hy` of `0 < b` and `hf` of `a < k`. -/
theorem goEval (h : DivSchemas Aₘ E)
    (hsub : ∀ a b, E[Ctx.nil] ⊢ subT Aₘ (nl a) (nl b) ≡ nl (a - b) : (Aₘ).nat)
    (hble : ∀ a b, E[Ctx.nil] ⊢ bleT Aₘ (nl a) (nl b) ≡ (Aₘ).lit (Nat.ble a b) : (Aₘ).bool)
    {b : Nat} (hb : 0 < b) (k : Nat) :
    ∀ a, a < k → ∀ hy hf : Expr ζ 0 0, E[Ctx.nil] ⊢ hy : ltT Aₘ (Aₘ).zero (nl b) →
      E[Ctx.nil] ⊢ hf : ltT Aₘ (nl a) (nl k) →
      E[Ctx.nil] ⊢ goT Aₘ (nl b) hy (nl k) (nl a) hf ≡ nl (a / b) : (Aₘ).nat := by
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha hy hf hhy hhf
    have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Aₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
    -- the instance of `unfold`
    have hσ5 : E[Ctx.nil] ⊢ ((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf ≡
        ((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf ⊣ Γ5 (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil))))
      all_goals subst_norm
      all_goals first | exact hl _ | exact hhy | exact hhf
    have c1 := Defeq.substitution_congr h.ok5 hσ5 h.unf
    subst_norm at c1
    -- the type of `Nat.decLe._proof_1 b a`
    have hσ2 : E[Ctx.nil] ⊢ (s0.extend (nl b)).extend (nl a) ≡ (s0.extend (nl b)).extend (nl a) ⊣
        Γ2 (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
      all_goals subst_norm
      all_goals exact hl _
    have hpr := Defeq.substitution_congr h.ok2 hσ2 h.prTy
    subst_norm at hpr
    -- `Bool.casesOn (ble b a) …` to `Bool.casesOn (lit) …`
    have hσ7 : E[Ctx.nil] ⊢
        ((((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
          (bleT (Aₘ) (nl b) (nl a))).extend (prT (Aₘ) (nl b) (nl a)) ≡
        ((((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
          ((Aₘ).lit (Nat.ble b a))).extend (prT (Aₘ) (nl b) (nl a)) ⊣ Γ7 (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσ5)
      · subst_norm
        exact hpr
      · subst_norm
        exact hble b a
    have c2 := Defeq.substitution_congr h.ok7 hσ7 h.caseTy
    subst_norm at c2
    -- the type of the proof, at the literal
    have hσ3 : E[Ctx.nil] ⊢ ((s0.extend (nl b)).extend (nl a)).extend (bleT (Aₘ) (nl b) (nl a)) ≡
        ((s0.extend (nl b)).extend (nl a)).extend ((Aₘ).lit (Nat.ble b a)) ⊣ Γ3b (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        Metalean.SubstEq.nil))
      all_goals subst_norm
      all_goals first | exact hl _ | exact hble b a
    have hrt := Defeq.substitution_congr h.ok3b hσ3 h.reflTy
    subst_norm at hrt
    have hpr' := Defeq.defeqDF hrt hpr
    cases hba : Nat.ble b a with
    | false =>
      rw [hba] at c2 hpr'
      have hσ6 : E[Ctx.nil] ⊢
          (((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
            (prT (Aₘ) (nl b) (nl a)) ≡
          (((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
            (prT (Aₘ) (nl b) (nl a)) ⊣ Γ6 (Aₘ) false := by
        refine Metalean.SubstEq.extend ?_ hσ5
        subst_norm
        exact hpr'
      have c3 := Defeq.substitution_congr h.ok6f hσ6 h.caseF
      subst_norm at c3
      have hlt : a < b := by
        have hn : ¬ b ≤ a := by
          rw [← @Nat.ble_eq b a, hba]
          simp
        omega
      rw [Nat.div_eq_of_lt hlt]
      exact c1.trans (c2.trans c3)
    | true =>
      rw [hba] at c2 hpr'
      have hle : b ≤ a := by
        rw [← @Nat.ble_eq b a, hba]
      have hσ6 : E[Ctx.nil] ⊢
          (((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
            (prT (Aₘ) (nl b) (nl a)) ≡
          (((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
            (prT (Aₘ) (nl b) (nl a)) ⊣ Γ6 (Aₘ) true := by
        refine Metalean.SubstEq.extend ?_ hσ5
        subst_norm
        exact hpr'
      have c3 := Defeq.substitution_congr h.ok6t hσ6 h.caseT
      subst_norm at c3
      have hfl := Defeq.substitution_congr h.ok6t hσ6 h.flTy
      subst_norm at hfl
      -- `x - y` to its literal in the type of the fuel proof
      have hσlt : E[Ctx.nil] ⊢ (s0.extend (subT (Aₘ) (nl a) (nl b))).extend (nl k) ≡
          (s0.extend (nl (a - b))).extend (nl k) ⊣ Γ2 (Aₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
        all_goals subst_norm
        all_goals first | exact hl _ | exact hsub a b
      have hlt := Defeq.substitution_congr h.ok2 hσlt h.ltTy
      subst_norm at hlt
      have hfl' := Defeq.defeqDF hlt hfl
      -- `go` congruence in `x`
      have hσg : E[Ctx.nil] ⊢
          ((((s0.extend (nl b)).extend hy).extend (nl k)).extend (subT (Aₘ) (nl a) (nl b))).extend
            (flT (Aₘ) (nl a) (nl b) (nl k) hy (prT (Aₘ) (nl b) (nl a)) hf) ≡
          ((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl (a - b))).extend
            (flT (Aₘ) (nl a) (nl b) (nl k) hy (prT (Aₘ) (nl b) (nl a)) hf) ⊣ Γ5g (Aₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
          (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil))))
        all_goals subst_norm
        all_goals first | exact hl _ | exact hhy | exact hsub a b | exact hfl
      have c4 := Defeq.substitution_congr h.ok5g hσg h.goTy
      subst_norm at c4
      have c5 := ih (a - b) (by omega) hy _ hhy hfl'
      rw [Nat.div_eq_sub_div hb hle]
      exact c1.trans (c2.trans (c3.trans (Metalean.Expr.succ_congr (c4.trans c5))))

/-- **`Nat.div` on literals** (Metalean `Fuel.RecSpec.eval`). -/
theorem divEval (h : DivSchemas (Aₘ) E)
    (hsub : ∀ a b, E[Ctx.nil] ⊢ subT (Aₘ) (nl a) (nl b) ≡ nl (a - b) : (Aₘ).nat)
    (hble : ∀ a b, E[Ctx.nil] ⊢ bleT (Aₘ) (nl a) (nl b) ≡ (Aₘ).lit (Nat.ble a b) : (Aₘ).bool)
    (a b : Nat) : E[Ctx.nil] ⊢ divT (Aₘ) (nl a) (nl b) ≡ nl (a / b) : (Aₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Aₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  have hσ1 : ∀ c, E[Ctx.nil] ⊢ s0.extend (nl c) ≡ s0.extend (nl c) ⊣ Γ1 (Aₘ) := by
    intro c
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_norm
    exact hl c
  have ok1 : E[Γ1 (Aₘ)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, Metalean.Expr.nat_typed⟩
  cases b with
  | zero =>
    have c := Defeq.substitution_congr ok1 (hσ1 a) h.div0
    subst_norm at c
    rw [Nat.div_zero]
    exact c
  | succ b =>
    have hpz := Defeq.substitution_congr ok1 (hσ1 b) h.pzTy
    subst_norm at hpz
    have hls := Defeq.substitution_congr ok1 (hσ1 a) h.lsTy
    subst_norm at hls
    have hσD : E[Ctx.nil] ⊢
        (((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) ((Aₘ).succ (Aₘ).zero) ((Aₘ).succ (nl b)))).extend
          (lssT (Aₘ) (nl a)) ≡
        (((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) ((Aₘ).succ (Aₘ).zero) ((Aₘ).succ (nl b)))).extend
          (lssT (Aₘ) (nl a)) ⊣ ΓD (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
      all_goals subst_norm
      all_goals first | exact hl _ | exact hpz | exact hls
    have c1 := Defeq.substitution_congr h.okD hσD h.div1
    subst_norm at c1
    have c2 := goEval h hsub hble (b := b + 1) (by omega) (a + 1) a (by omega) _ _ hpz hls
    exact c1.trans c2

end Eval

/-! ## The check by `SlowF` -/

section Check
variable {kind : ConstKind}

/-- The atoms built from the heads at their own signatures (no casts of heads, as `natG`). -/
def atomsG {ιN ιB : Metalean.IndSig} (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig)
    (ηB : Head ζ (.inductive ιB)) (hB : ιB = Metalean.Bool.sig) (K : Consts ζ) : Atoms ζ where
  nat := natG ηN hN
  zero := zeroG ηN hN
  succ := succG ηN hN
  bool := boolG ηB hB
  lit := boolLitG ηB hB
  lt := Expr.appList K.lt.e (List.cons (natG ηN hN) (List.cons K.instLT.e List.nil))
  le := Expr.appList K.le.e (List.cons (natG ηN hN) (List.cons K.instLE.e List.nil))
  div := K.div.e
  go := K.go.e
  sub := K.sub.e
  ble := K.ble.e
  refl := K.refl.e
  pr := K.pr.e
  fl := K.fl.e
  lss := K.lss.e
  cases := K.cases.e

theorem atomsG_eq (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (K : Consts ζ) : atomsG ηN rfl ηB rfl K = atomsM ηN ηB K := by
  simp only [atomsG, atomsM, natG_eq, zeroG_eq, boolG_eq]
  congr 1
  · funext n e
    exact succG_eq ηN e
  · funext n b
    exact boolLitG_eq ηB b

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)
local macro "f" i:num : term => `((⟨$i, by decide⟩ : Fin _))

/-- A context extended by a binder whose type `SlowF` checks to be a type. -/
def snocOk (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    (T : Expr ζ 0 n) : Except Metalean.Frontend.Failure (PLift (E[Γ.snoc T] ⊢ ok)) := do
  let ⟨l, ht⟩ ← (EraseProof.ProgModel.SlowW.recSel k).checkIsType hE hΓ T
  pure ⟨Tele.Forall.snoc hΓ ⟨l, ht⟩⟩

/-- A typing judgement decided by `SlowF` at fuel `k`. -/
def tyCheck (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    (e T : Expr ζ 0 n) : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ e : T)) :=
  EraseProof.ProgModel.SlowF.checkTypedP (EraseProof.ProgModel.SlowW.recSel k) hE hΓ e T

/-- The contexts, checked by `SlowF`. -/
def ctx1E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ1 A] ⊢ ok)) :=
  snocOk k hE ctxWF_nil A.nat

def ctx2E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ2 A] ⊢ ok)) := do
  let ⟨o⟩ ← ctx1E k hE A
  snocOk k hE o A.nat

def ctx3bE (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ3b A] ⊢ ok)) := do
  let ⟨o⟩ ← ctx2E k hE A
  snocOk k hE o A.bool

def ctx4E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure
      (PLift (E[(((Ctx.nil.snoc A.nat).snoc (ltT A A.zero (v 0))).snoc A.nat).snoc A.nat] ⊢ ok)) := do
  let ⟨o⟩ ← ctx1E k hE A
  let ⟨o⟩ ← snocOk k hE o (ltT A A.zero (v 0))
  let ⟨o⟩ ← snocOk k hE o A.nat
  snocOk k hE o A.nat

def ctx5E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ5 A] ⊢ ok)) := do
  let ⟨o⟩ ← ctx4E k hE A
  snocOk k hE o (ltT A (v 3) (A.succ (v 2)))

def ctx5gE (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ5g A] ⊢ ok)) := do
  let ⟨o⟩ ← ctx4E k hE A
  snocOk k hE o (ltT A (v 3) (v 2))

def ctx7E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ7 A] ⊢ ok)) := do
  let ⟨o⟩ ← ctx5E k hE A
  let ⟨o⟩ ← snocOk k hE o A.bool
  snocOk k hE o (reflT A (v 5) (leT A (v 0) (v 3)))

def ctx6E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) (b : Bool) :
    Except Metalean.Frontend.Failure (PLift (E[Γ6 A b] ⊢ ok)) := do
  let ⟨o⟩ ← ctx5E k hE A
  snocOk k hE o (reflT A (A.lit b) (leT A (v 0) (v 3)))

def ctxDE (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[ΓD A] ⊢ ok)) := do
  let ⟨o⟩ ← ctx2E k hE A
  let ⟨o⟩ ← snocOk k hE o (ltT A A.zero (A.succ (v 1)))
  snocOk k hE o (ltT A (v 0) (A.succ (v 0)))

/-- A definitional equality in a checked context. -/
def defeqIn (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))) (T a b : Expr ζ 0 n) : Bool :=
  match c with
  | .ok ⟨o⟩ => (defeqCheck k hE o T a b).toBool
  | .error _ => false

/-- A typing in a checked context. -/
def tyIn (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))) (e T : Expr ζ 0 n) : Bool :=
  match c with
  | .ok ⟨o⟩ => (tyCheck k hE o e T).toBool
  | .error _ => false

theorem ok_of_defeqIn {k : Nat} {hE : EnvWF E} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))} {T a b : Expr ζ 0 n}
    (h : defeqIn k hE c T a b = true) : (E[Γ] ⊢ ok) ∧ E[Γ] ⊢ a ≡ b : T := by
  rcases c with e | ⟨o⟩
  · simp [defeqIn] at h
  · exact ⟨o.down, holds_of_toBool h⟩

theorem ok_of_tyIn {k : Nat} {hE : EnvWF E} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {c : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ ok))} {e T : Expr ζ 0 n}
    (h : tyIn k hE c e T = true) : (E[Γ] ⊢ ok) ∧ E[Γ] ⊢ e : T := by
  rcases c with e | ⟨o⟩
  · simp [tyIn] at h
  · exact ⟨o.down, holds_of_toBool h⟩

/-- **The check of `DivSchemas`**: every context and judgement by `SlowF` at fuel `k`. -/
def divSchemasG (k : Nat) (hE : EnvWF E) (A : Atoms ζ) : Bool :=
  defeqIn k hE (ctx5E k hE A) A.nat (jUL A) (jUR A) &&
  tyIn k hE (ctx7E k hE A) (jCT A) A.nat &&
  defeqIn k hE (ctx6E k hE A true) A.nat (jTL A) (jTR A) &&
  defeqIn k hE (ctx6E k hE A false) A.nat (jFL A) A.zero &&
  tyIn k hE (ctx5gE k hE A) (jGo A) A.nat &&
  tyIn k hE (ctx6E k hE A true) (jFl A) (jFlT A) &&
  tyIn k hE (ctx2E k hE A) (jLt A) Expr.prop &&
  tyIn k hE (ctx3bE k hE A) (jRefl A) Expr.prop &&
  tyIn k hE (ctx2E k hE A) (jPr A) (jPrT A) &&
  defeqIn k hE (ctx1E k hE A) A.nat (jD0 A) A.zero &&
  defeqIn k hE (ctxDE k hE A) A.nat (jD1L A) (jD1R A) &&
  tyIn k hE (ctx1E k hE A) (jPz A) (jPzT A) &&
  tyIn k hE (ctx1E k hE A) (jLs A) (jLsT A)

theorem divSchemas_of_G {k : Nat} {hE : EnvWF E} {A : Atoms ζ} (h : divSchemasG k hE A = true) :
    DivSchemas A E := by
  simp only [divSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  obtain ⟨o5, j1⟩ := ok_of_defeqIn h1
  obtain ⟨o7, j2⟩ := ok_of_tyIn h2
  obtain ⟨o6t, j3⟩ := ok_of_defeqIn h3
  obtain ⟨o6f, j4⟩ := ok_of_defeqIn h4
  obtain ⟨o5g, j5⟩ := ok_of_tyIn h5
  obtain ⟨-, j6⟩ := ok_of_tyIn h6
  obtain ⟨o2, j7⟩ := ok_of_tyIn h7
  obtain ⟨o3b, j8⟩ := ok_of_tyIn h8
  obtain ⟨-, j9⟩ := ok_of_tyIn h9
  obtain ⟨-, j10⟩ := ok_of_defeqIn h10
  obtain ⟨oD, j11⟩ := ok_of_defeqIn h11
  obtain ⟨-, j12⟩ := ok_of_tyIn h12
  obtain ⟨-, j13⟩ := ok_of_tyIn h13
  exact ⟨o5, o7, o6t, o6f, o5g, oD, o2, o3b, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13⟩

end Check

/-! ## The check on `B` and `OpEqAt` at `Nat.div` -/

section B
variable {B : Binds ζ}

/-- The constant that `B` binds `n` to, with every universe argument `l`. -/
def chOf (B : Binds ζ) (n : Name) (l : Metalean.Level 0) : Option (CH ζ) :=
  match B n with
  | some (.const (kind := k) (nl := nl) η) => some ⟨k, nl, η, fun _ => l⟩
  | _ => none

/-- The constants of the schemas other than `Nat.div`, `Nat.sub` and `Nat.ble`. -/
structure Rest (ζ : Sigs) where
  lt : CH ζ
  instLT : CH ζ
  le : CH ζ
  instLE : CH ζ
  go : CH ζ
  refl : CH ζ
  pr : CH ζ
  fl : CH ζ
  lss : CH ζ
  cases : CH ζ

def restOf (B : Binds ζ) : Option (Rest ζ) := do
  pure ⟨← chOf B ``LT.lt .zero, ← chOf B ``instLTNat .zero, ← chOf B ``LE.le .zero,
    ← chOf B ``instLENat .zero, ← chOf B ``Nat.div.go .zero, ← chOf B ``Bool.Reflects .zero,
    ← chOf B (.str ``Nat.decLe "_proof_1") .zero, ← chOf B ``Nat.div_rec_fuel_lemma .zero,
    ← chOf B ``Nat.lt_succ_self .zero, ← chOf B ``Bool.casesOn (.succ .zero)⟩

/-- The constants from the rest and the three operations. -/
def Rest.consts (R : Rest ζ) (div sub ble : CH ζ) : Consts ζ :=
  ⟨R.lt, R.instLT, R.le, R.instLE, div, R.go, sub, ble, R.refl, R.pr, R.fl, R.lss, R.cases⟩

/-- `BoolOpEq` from `OpEqAt` at a binary operation with a `Bool` result. -/
theorem boolOpEq_of_opEqAt {kind : ConstKind} {c : Name} {op : NatOp} {ηOp : Head ζ (.const kind 0)}
    {ηN : Head ζ (.inductive natSig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
    (hA : OpEqAt E B c op) (hb : B c = some (.const ηOp))
    (hN : B ``Nat = some (.ind ηN 0)) (hBo : B ``Bool = some (.ind ηB 0)) (har : op.ar = 2)
    {f : Nat → Nat → Bool} (hf : ∀ a b, op.f [a, b] = .bool (f a b)) :
    BoolOpEq E ηN ηB ηOp f := by
  obtain ⟨kind', ηOp', he, hall⟩ := hA _ hb
  cases he
  rcases hall ηN hN with ⟨_, ⟨g, hg, _⟩ | ⟨g, hg, hbool⟩⟩ | ⟨har', _⟩
  · have e := (hg 0 0).symm.trans (hf 0 0)
    cases e
  · have hgf : g = f := by
      funext a b
      have e := (hg a b).symm.trans (hf a b)
      injection e
    subst hgf
    exact hbool ηB hBo
  · omega

theorem fin0_levels : (fun _ : Fin 0 => (Metalean.Level.zero : Metalean.Level 0)) = ![] := by
  funext i
  exact i.elim0

/-- The check of `Nat.div`'s judgements, when `B` binds it. -/
def divEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.div, B ``Nat.sub, B ``Nat.ble, B ``Nat, B ``Bool, restOf B with
  | none, _, _, _, _, _ => true
  | some (.const (kind := k1) (nl := n1) ηD), some (.const (kind := k2) (nl := n2) ηS),
      some (.const (kind := k3) (nl := n3) ηL), some (.ind (ι := ι) ηN s),
      some (.ind (ι := ι₂) ηB s₂), some R =>
    if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨hN⟩, some ⟨hB⟩ => s.val == 0 && s₂.val == 0 &&
          divSchemasG k hE (atomsG ηN hN ηB hB
            (R.consts ⟨k1, n1, ηD, fun _ => .zero⟩ ⟨k2, n2, ηS, fun _ => .zero⟩
              ⟨k3, n3, ηL, fun _ => .zero⟩))
      | _, _ => false
    else false
  | _, _, _, _, _, _ => false

theorem opEqAt_div_of_B {k : Nat} {hE : EnvWF E} (h : divEqB k E hE B = true)
    (hsub : OpEqAt E B ``Nat.sub opSub) (hble : OpEqAt E B ``Nat.ble opBle) :
    OpEqAt E B ``Nat.div opDiv := by
  unfold divEqB at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k1 n1 ηD k2 n2 ηS k3 n3 ηL ι ηN s ι₂ ηB s₂ R hD hS hL hNb hBb hR
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB _ _
        subst hN hB
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hs, hs₂⟩, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := divSchemas_of_G hc
        rw [atomsG_eq] at hsch
        have hsubN := natOpEq_of_opEqAt hsub hS hNb (f := fun a b => a - b) rfl (fun _ _ => rfl)
        have hbleN := boolOpEq_of_opEqAt hble hL hNb hBb (f := Nat.ble) rfl (fun _ _ => rfl)
        have hdiv := divEval hsch (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηS (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hsubN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηL (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hbleN .nil a b)
        refine opEqAt_nat hD hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b => ?_)
        have hd := hdiv a b
        change E[Ctx.nil] ⊢ Expr.appList (.const ηD (fun _ => .zero))
          (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _ at hd
        rw [fin0_levels] at hd
        exact hd
      · cases h
    · cases h
  · cases h

end B

end EraseProof.MachineEnv.DivGo
