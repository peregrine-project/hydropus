import EraseProof.MachineEnv.DivGo

/-!
# `NatOpEq` for `Nat.mod` through `Nat.modCore`

Lean's `Nat.mod x y` is `0` at `x = 0` and `ite (y ≤ x) (Nat.modCore x y) x` otherwise;
`Nat.modCore` and `Nat.modCore.go` have the shape of `Nat.div` and `Nat.div.go` (`DivGo.lean`)
with the step `x - y` in place of `(x - y) + 1` and the base `x` in place of `0`. The judgements
reuse the atoms, contexts, substitution lemmas and checks of `DivGo.lean` (the atom `div` is
`Nat.modCore`, `go` is `Nat.modCore.go`); `ModSchemas` adds the branches of `Nat.modCore.go` and
the `ite` of `Nat.mod` (again `Bool.casesOn (Nat.ble y x) …`). `goEvalM` is the fuel induction,
`modCoreEval` and `modEval` the entries, `opEqAt_mod_of_B` the check on `B`.

Counterpart: Metalean `Mod.lean` (`Fuel` scheme for `Nat.modCore.go`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env Expr Subst)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)
open EraseProof.MachineEnv.DivGo

namespace EraseProof.MachineEnv.ModGo

variable {ζ : Sigs} {E : Env ζ}

section Terms
variable (A : Atoms ζ) {n : Nat}

/-- The `else` branch `fun _ => x` of `Nat.modCore.go`. -/
def vEfM (iy ix : Fin n) : Expr ζ 0 n :=
  .lam (reflT A (A.lit false) (leT A (.var iy) (.var ix))) (.var ix.castSucc)

/-- The `then` branch `fun h' => go y hy fuel (x - y) (Nat.div_rec_fuel_lemma … h' h)`. -/
def vTfM (iy ihy ifu ix ih : Fin n) : Expr ζ 0 n :=
  .lam (reflT A (A.lit true) (leT A (.var iy) (.var ix)))
    (goT A (.var iy.castSucc) (.var ihy.castSucc) (.var ifu.castSucc)
      (subT A (.var ix.castSucc) (.var iy.castSucc))
      (flT A (.var ix.castSucc) (.var iy.castSucc) (.var ifu.castSucc) (.var ihy.castSucc)
        (.var (Fin.last n)) (.var ih.castSucc)))

/-- `Bool.casesOn (motive := vM) c vEfM vTfM r`. -/
def vCaseM (iy ihy ifu ix ih : Fin n) (c r : Expr ζ 0 n) : Expr ζ 0 n :=
  Expr.appList A.cases (List.cons (vM A iy ix) (List.cons c (List.cons (vEfM A iy ix)
    (List.cons (vTfM A iy ihy ifu ix ih) (List.cons r List.nil)))))

/-- The motive `fun c => Bool.Reflects c (y ≤ x + 1) → Nat` of `Nat.mod`'s `ite`. -/
def vM2 (ix iy : Fin n) : Expr ζ 0 n :=
  .lam A.bool (.forallE (reflT A (.var (Fin.last n))
    (leT A (.var iy.castSucc) (A.succ (.var ix.castSucc)))) A.nat)

/-- The `else` branch `fun _ => x + 1`. -/
def vE2 (ix iy : Fin n) : Expr ζ 0 n :=
  .lam (reflT A (A.lit false) (leT A (.var iy) (A.succ (.var ix)))) (A.succ (.var ix.castSucc))

/-- The `then` branch `fun _ => Nat.modCore (x + 1) y` (the atom `div` is `Nat.modCore`). -/
def vT2 (ix iy : Fin n) : Expr ζ 0 n :=
  .lam (reflT A (A.lit true) (leT A (.var iy) (A.succ (.var ix))))
    (divT A (A.succ (.var ix.castSucc)) (.var iy.castSucc))

def vCase2 (ix iy : Fin n) (c r : Expr ζ 0 n) : Expr ζ 0 n :=
  Expr.appList A.cases (List.cons (vM2 A ix iy) (List.cons c (List.cons (vE2 A ix iy)
    (List.cons (vT2 A ix iy) (List.cons r List.nil)))))

/-- `Nat.mod a b` at the constant `mc`. -/
def modT (mc : CH ζ) (a b : Expr ζ 0 n) : Expr ζ 0 n :=
  Expr.appList mc.e (List.cons a (List.cons b List.nil))

end Terms

section J
variable (A : Atoms ζ) (mc : CH ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)
local macro "f" i:num : term => `((⟨$i, by decide⟩ : Fin _))

def mUR : Expr ζ 0 5 := vCaseM A (f 0) (f 1) (f 2) (f 3) (f 4) (bleT A (v 0) (v 3)) (prT A (v 0) (v 3))
def mCT : Expr ζ 0 7 := vCaseM A (f 0) (f 1) (f 2) (f 3) (f 4) (v 5) (v 6)
def mTL : Expr ζ 0 6 := vCaseM A (f 0) (f 1) (f 2) (f 3) (f 4) (A.lit true) (v 5)
def mTR : Expr ζ 0 6 := goT A (v 0) (v 1) (v 2) (subT A (v 3) (v 0)) (flT A (v 3) (v 0) (v 2) (v 1) (v 5) (v 4))
def mFL : Expr ζ 0 6 := vCaseM A (f 0) (f 1) (f 2) (f 3) (f 4) (A.lit false) (v 5)
def eUL : Expr ζ 0 2 := modT mc (A.succ (v 0)) (v 1)
def eUR : Expr ζ 0 2 := vCase2 A (f 0) (f 1) (bleT A (v 1) (A.succ (v 0))) (prT A (v 1) (A.succ (v 0)))
def eCT : Expr ζ 0 4 := vCase2 A (f 0) (f 1) (v 2) (v 3)
def eTL : Expr ζ 0 3 := vCase2 A (f 0) (f 1) (A.lit true) (v 2)
def eTR : Expr ζ 0 3 := divT A (A.succ (v 0)) (v 1)
def eFL : Expr ζ 0 3 := vCase2 A (f 0) (f 1) (A.lit false) (v 2)
def e0L : Expr ζ 0 1 := modT mc A.zero (v 0)

end J

section Ctxs
variable (A : Atoms ζ)

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- `(x' y : Nat) (c : Bool) (r : Bool.Reflects c (y ≤ x' + 1))` -/
def ΓM4 : Ctx ζ 0 0 4 := ((Γ2 A).snoc A.bool).snoc (reflT A (v 2) (leT A (v 1) (A.succ (v 0))))
/-- `(x' y : Nat) (r : Bool.Reflects b (y ≤ x' + 1))` -/
def ΓM3 (b : Bool) : Ctx ζ 0 0 3 := (Γ2 A).snoc (reflT A (A.lit b) (leT A (v 1) (A.succ (v 0))))

local macro "f" i:num : term => `((⟨$i, by decide⟩ : Fin _))

/-- **The judgements of `Nat.mod`, `Nat.modCore` and `Nat.modCore.go`** (as `DivSchemas`, with
the atom `div` at `Nat.modCore`, `go` at `Nat.modCore.go`, and the entry of `Nat.mod` at `mc`). -/
structure ModSchemas (mc : CH ζ) (E : Env ζ) : Prop where
  ok5 : E[Γ5 A] ⊢ ok
  ok7 : E[Γ7 A] ⊢ ok
  ok6t : E[Γ6 A true] ⊢ ok
  ok6f : E[Γ6 A false] ⊢ ok
  ok5g : E[Γ5g A] ⊢ ok
  okD : E[ΓD A] ⊢ ok
  ok2 : E[Γ2 A] ⊢ ok
  ok3b : E[Γ3b A] ⊢ ok
  okM4 : E[ΓM4 A] ⊢ ok
  okM3t : E[ΓM3 A true] ⊢ ok
  okM3f : E[ΓM3 A false] ⊢ ok
  unf : E[Γ5 A] ⊢ jUL A ≡ mUR A : A.nat
  caseTy : E[Γ7 A] ⊢ mCT A : A.nat
  caseT : E[Γ6 A true] ⊢ mTL A ≡ mTR A : A.nat
  caseF : E[Γ6 A false] ⊢ mFL A ≡ Expr.var ⟨3, by decide⟩ : A.nat
  goTy : E[Γ5g A] ⊢ jGo A : A.nat
  flTy : E[Γ6 A true] ⊢ jFl A : jFlT A
  ltTy : E[Γ2 A] ⊢ jLt A : Expr.prop
  reflTy : E[Γ3b A] ⊢ jRefl A : Expr.prop
  prTy : E[Γ2 A] ⊢ jPr A : jPrT A
  div0 : E[Γ1 A] ⊢ jD0 A ≡ Expr.var ⟨0, by decide⟩ : A.nat
  div1 : E[ΓD A] ⊢ jD1L A ≡ jD1R A : A.nat
  pzTy : E[Γ1 A] ⊢ jPz A : jPzT A
  lsTy : E[Γ1 A] ⊢ jLs A : jLsT A
  eUnf : E[Γ2 A] ⊢ eUL A mc ≡ eUR A : A.nat
  eCaseTy : E[ΓM4 A] ⊢ eCT A : A.nat
  eCaseT : E[ΓM3 A true] ⊢ eTL A ≡ eTR A : A.nat
  eCaseF : E[ΓM3 A false] ⊢ eFL A ≡ A.succ (Expr.var ⟨0, by decide⟩) : A.nat
  e0 : E[Γ1 A] ⊢ e0L A mc ≡ A.zero : A.nat

end Ctxs

/-- The simp set of `subst_norm` with the terms of this file. -/
syntax "subst_normM" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| subst_normM $[$loc]?) => `(tactic| simp (disch := decide) only [jUL, mUR, mCT, mTL,
    mTR, mFL, eUL, eUR, eCT, eTL, eTR, eFL, e0L, modT, jGo, jFl, jFlT, jLt, jRefl, jPr, jPrT, jD0,
    jD1L, jD1R, jPz, jPzT, jLs, jLsT, ltT, leT, goT, subT, bleT, divT, reflT, prT, flT, lssT, vCaseM,
    vM, vEfM, vTfM, vCase2, vM2, vE2, vT2, Expr.appList_cons, Expr.appList_nil, Expr.subst, aM_nat,
    aM_zero, aM_succ, aM_bool, aM_lit, aM_lt, aM_le, aM_div, aM_go, aM_sub, aM_ble, aM_refl, aM_pr,
    aM_fl, aM_lss, aM_cases, CH.subst_e, Subst.lift, ext_mk_last, ext_mk_lt, Fin.castSucc_mk,
    Fin.last, Nat.reduceLT, Nat.lt_irrefl, dite_true, dite_false, Nat.lt_add_one] $[$loc]?)

/-! ## The induction on the fuel and the entries -/

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
  {K : Consts ζ} {mc : CH ζ}

local notation "Aₘ" => atomsM ηN ηB K
local notation "nl" => Expr.natLit ηN

/-- **The fuel induction of `Nat.modCore.go`** (as `DivGo.goEval`). -/
theorem goEvalM (h : ModSchemas Aₘ mc E)
    (hsub : ∀ a b, E[Ctx.nil] ⊢ subT Aₘ (nl a) (nl b) ≡ nl (a - b) : (Aₘ).nat)
    (hble : ∀ a b, E[Ctx.nil] ⊢ bleT Aₘ (nl a) (nl b) ≡ (Aₘ).lit (Nat.ble a b) : (Aₘ).bool)
    {b : Nat} (hb : 0 < b) (k : Nat) :
    ∀ a, a < k → ∀ hy hf : Expr ζ 0 0, E[Ctx.nil] ⊢ hy : ltT Aₘ (Aₘ).zero (nl b) →
      E[Ctx.nil] ⊢ hf : ltT Aₘ (nl a) (nl k) →
      E[Ctx.nil] ⊢ goT Aₘ (nl b) hy (nl k) (nl a) hf ≡ nl (a % b) : (Aₘ).nat := by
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
      all_goals subst_normM
      all_goals first | exact hl _ | exact hhy | exact hhf
    have c1 := Defeq.substitution_congr h.ok5 hσ5 h.unf
    subst_normM at c1
    -- the type of `Nat.decLe._proof_1 b a`
    have hσ2 : E[Ctx.nil] ⊢ (s0.extend (nl b)).extend (nl a) ≡ (s0.extend (nl b)).extend (nl a) ⊣
        Γ2 (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
      all_goals subst_normM
      all_goals exact hl _
    have hpr := Defeq.substitution_congr h.ok2 hσ2 h.prTy
    subst_normM at hpr
    -- `Bool.casesOn (ble b a) …` to `Bool.casesOn (lit) …`
    have hσ7 : E[Ctx.nil] ⊢
        ((((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
          (bleT (Aₘ) (nl b) (nl a))).extend (prT (Aₘ) (nl b) (nl a)) ≡
        ((((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl a)).extend hf).extend
          ((Aₘ).lit (Nat.ble b a))).extend (prT (Aₘ) (nl b) (nl a)) ⊣ Γ7 (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ hσ5)
      · subst_normM
        exact hpr
      · subst_normM
        exact hble b a
    have c2 := Defeq.substitution_congr h.ok7 hσ7 h.caseTy
    subst_normM at c2
    -- the type of the proof, at the literal
    have hσ3 : E[Ctx.nil] ⊢ ((s0.extend (nl b)).extend (nl a)).extend (bleT (Aₘ) (nl b) (nl a)) ≡
        ((s0.extend (nl b)).extend (nl a)).extend ((Aₘ).lit (Nat.ble b a)) ⊣ Γ3b (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        Metalean.SubstEq.nil))
      all_goals subst_normM
      all_goals first | exact hl _ | exact hble b a
    have hrt := Defeq.substitution_congr h.ok3b hσ3 h.reflTy
    subst_normM at hrt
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
        subst_normM
        exact hpr'
      have c3 := Defeq.substitution_congr h.ok6f hσ6 h.caseF
      subst_normM at c3
      have hlt : a < b := by
        have hn : ¬ b ≤ a := by
          rw [← @Nat.ble_eq b a, hba]
          simp
        omega
      rw [Nat.mod_eq_of_lt hlt]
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
        subst_normM
        exact hpr'
      have c3 := Defeq.substitution_congr h.ok6t hσ6 h.caseT
      subst_normM at c3
      have hfl := Defeq.substitution_congr h.ok6t hσ6 h.flTy
      subst_normM at hfl
      -- `x - y` to its literal in the type of the fuel proof
      have hσlt : E[Ctx.nil] ⊢ (s0.extend (subT (Aₘ) (nl a) (nl b))).extend (nl k) ≡
          (s0.extend (nl (a - b))).extend (nl k) ⊣ Γ2 (Aₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
        all_goals subst_normM
        all_goals first | exact hl _ | exact hsub a b
      have hlt := Defeq.substitution_congr h.ok2 hσlt h.ltTy
      subst_normM at hlt
      have hfl' := Defeq.defeqDF hlt hfl
      -- `go` congruence in `x`
      have hσg : E[Ctx.nil] ⊢
          ((((s0.extend (nl b)).extend hy).extend (nl k)).extend (subT (Aₘ) (nl a) (nl b))).extend
            (flT (Aₘ) (nl a) (nl b) (nl k) hy (prT (Aₘ) (nl b) (nl a)) hf) ≡
          ((((s0.extend (nl b)).extend hy).extend (nl k)).extend (nl (a - b))).extend
            (flT (Aₘ) (nl a) (nl b) (nl k) hy (prT (Aₘ) (nl b) (nl a)) hf) ⊣ Γ5g (Aₘ) := by
        refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
          (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil))))
        all_goals subst_normM
        all_goals first | exact hl _ | exact hhy | exact hsub a b | exact hfl
      have c4 := Defeq.substitution_congr h.ok5g hσg h.goTy
      subst_normM at c4
      have c5 := ih (a - b) (by omega) hy _ hhy hfl'
      rw [Nat.mod_eq_sub_mod hle]
      exact c1.trans (c2.trans (c3.trans (c4.trans c5)))

/-- **`Nat.modCore` on literals.** -/
theorem modCoreEval (h : ModSchemas (Aₘ) mc E)
    (hsub : ∀ a b, E[Ctx.nil] ⊢ subT (Aₘ) (nl a) (nl b) ≡ nl (a - b) : (Aₘ).nat)
    (hble : ∀ a b, E[Ctx.nil] ⊢ bleT (Aₘ) (nl a) (nl b) ≡ (Aₘ).lit (Nat.ble a b) : (Aₘ).bool)
    (a b : Nat) : E[Ctx.nil] ⊢ divT (Aₘ) (nl a) (nl b) ≡ nl (a % b) : (Aₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Aₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  have hσ1 : ∀ c, E[Ctx.nil] ⊢ s0.extend (nl c) ≡ s0.extend (nl c) ⊣ Γ1 (Aₘ) := by
    intro c
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    subst_normM
    exact hl c
  have ok1 : E[Γ1 (Aₘ)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, Metalean.Expr.nat_typed⟩
  cases b with
  | zero =>
    have c := Defeq.substitution_congr ok1 (hσ1 a) h.div0
    subst_normM at c
    rw [Nat.mod_zero]
    exact c
  | succ b =>
    have hpz := Defeq.substitution_congr ok1 (hσ1 b) h.pzTy
    subst_normM at hpz
    have hls := Defeq.substitution_congr ok1 (hσ1 a) h.lsTy
    subst_normM at hls
    have hσD : E[Ctx.nil] ⊢
        (((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) ((Aₘ).succ (Aₘ).zero) ((Aₘ).succ (nl b)))).extend
          (lssT (Aₘ) (nl a)) ≡
        (((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) ((Aₘ).succ (Aₘ).zero) ((Aₘ).succ (nl b)))).extend
          (lssT (Aₘ) (nl a)) ⊣ ΓD (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_
        (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)))
      all_goals subst_normM
      all_goals first | exact hl _ | exact hpz | exact hls
    have c1 := Defeq.substitution_congr h.okD hσD h.div1
    subst_normM at c1
    have c2 := goEvalM h hsub hble (b := b + 1) (by omega) (a + 1) a (by omega) _ _ hpz hls
    exact c1.trans c2

/-- **`Nat.mod` on literals**: the `ite` of `Nat.mod`, decided by `Nat.ble`, then `modCoreEval`. -/
theorem modEval (h : ModSchemas (Aₘ) mc E)
    (hsub : ∀ a b, E[Ctx.nil] ⊢ subT (Aₘ) (nl a) (nl b) ≡ nl (a - b) : (Aₘ).nat)
    (hble : ∀ a b, E[Ctx.nil] ⊢ bleT (Aₘ) (nl a) (nl b) ≡ (Aₘ).lit (Nat.ble a b) : (Aₘ).bool)
    (a b : Nat) : E[Ctx.nil] ⊢ modT mc (nl a) (nl b) ≡ nl (a % b) : (Aₘ).nat := by
  have hl : ∀ c, E[Ctx.nil] ⊢ (nl c : Expr ζ 0 0) : (Aₘ).nat := fun c => Metalean.Expr.natLit_typed ηN c
  have ok1 : E[Γ1 (Aₘ)] ⊢ ok := Tele.Forall.snoc .nil ⟨_, Metalean.Expr.nat_typed⟩
  have hσ2 : ∀ c d, E[Ctx.nil] ⊢ (s0.extend (nl c)).extend (nl d) ≡ (s0.extend (nl c)).extend (nl d) ⊣
      Γ2 (Aₘ) := by
    intro c d
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normM
    all_goals exact hl _
  cases a with
  | zero =>
    have hσ1 : E[Ctx.nil] ⊢ s0.extend (nl b) ≡ s0.extend (nl b) ⊣ Γ1 (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
      subst_normM
      exact hl b
    have c := Defeq.substitution_congr ok1 hσ1 h.e0
    subst_normM at c
    rw [Nat.zero_mod]
    exact c
  | succ a =>
    have c1 := Defeq.substitution_congr h.ok2 (hσ2 a b) h.eUnf
    subst_normM at c1
    have hpr := Defeq.substitution_congr h.ok2 (hσ2 b (a + 1)) h.prTy
    subst_normM at hpr
    have hσ4 : E[Ctx.nil] ⊢
        (((s0.extend (nl a)).extend (nl b)).extend (bleT (Aₘ) (nl b) (nl (a + 1)))).extend
          (prT (Aₘ) (nl b) (nl (a + 1))) ≡
        (((s0.extend (nl a)).extend (nl b)).extend ((Aₘ).lit (Nat.ble b (a + 1)))).extend
          (prT (Aₘ) (nl b) (nl (a + 1))) ⊣ ΓM4 (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ (hσ2 a b))
      · subst_normM
        exact hpr
      · subst_normM
        exact hble b (a + 1)
    have c2 := Defeq.substitution_congr h.okM4 hσ4 h.eCaseTy
    subst_normM at c2
    have hσ3 : E[Ctx.nil] ⊢ ((s0.extend (nl b)).extend (nl (a + 1))).extend
          (bleT (Aₘ) (nl b) (nl (a + 1))) ≡
        ((s0.extend (nl b)).extend (nl (a + 1))).extend ((Aₘ).lit (Nat.ble b (a + 1))) ⊣ Γ3b (Aₘ) := by
      refine Metalean.SubstEq.extend ?_ (hσ2 b (a + 1))
      subst_normM
      exact hble b (a + 1)
    have hrt := Defeq.substitution_congr h.ok3b hσ3 h.reflTy
    subst_normM at hrt
    have hpr' := Defeq.defeqDF hrt hpr
    cases hba : Nat.ble b (a + 1) with
    | false =>
      rw [hba] at c2 hpr'
      have hσ3f : E[Ctx.nil] ⊢ ((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) (nl b) (nl (a + 1))) ≡
          ((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) (nl b) (nl (a + 1))) ⊣ ΓM3 (Aₘ) false := by
        refine Metalean.SubstEq.extend ?_ (hσ2 a b)
        subst_normM
        exact hpr'
      have c3 := Defeq.substitution_congr h.okM3f hσ3f h.eCaseF
      subst_normM at c3
      have hlt : a + 1 < b := by
        have hn : ¬ b ≤ a + 1 := by
          rw [← @Nat.ble_eq b (a + 1), hba]
          simp
        omega
      rw [Nat.mod_eq_of_lt hlt]
      exact c1.trans (c2.trans c3)
    | true =>
      rw [hba] at c2 hpr'
      have hσ3t : E[Ctx.nil] ⊢ ((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) (nl b) (nl (a + 1))) ≡
          ((s0.extend (nl a)).extend (nl b)).extend (prT (Aₘ) (nl b) (nl (a + 1))) ⊣ ΓM3 (Aₘ) true := by
        refine Metalean.SubstEq.extend ?_ (hσ2 a b)
        subst_normM
        exact hpr'
      have c3 := Defeq.substitution_congr h.okM3t hσ3t h.eCaseT
      subst_normM at c3
      exact c1.trans (c2.trans (c3.trans (modCoreEval h hsub hble (a + 1) b)))

end Eval

/-! ## The check by `SlowF` and on `B` -/

section Check

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

def ctxM4E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) :
    Except Metalean.Frontend.Failure (PLift (E[ΓM4 A] ⊢ ok)) := do
  let ⟨o⟩ ← ctx2E k hE A
  let ⟨o⟩ ← snocOk k hE o A.bool
  snocOk k hE o (reflT A (v 2) (leT A (v 1) (A.succ (v 0))))

def ctxM3E (k : Nat) (hE : EnvWF E) (A : Atoms ζ) (b : Bool) :
    Except Metalean.Frontend.Failure (PLift (E[ΓM3 A b] ⊢ ok)) := do
  let ⟨o⟩ ← ctx2E k hE A
  snocOk k hE o (reflT A (A.lit b) (leT A (v 1) (A.succ (v 0))))

/-- **The check of `ModSchemas`.** -/
def modSchemasG (k : Nat) (hE : EnvWF E) (A : Atoms ζ) (mc : CH ζ) : Bool :=
  defeqIn k hE (ctx5E k hE A) A.nat (jUL A) (mUR A) &&
  tyIn k hE (ctx7E k hE A) (mCT A) A.nat &&
  defeqIn k hE (ctx6E k hE A true) A.nat (mTL A) (mTR A) &&
  defeqIn k hE (ctx6E k hE A false) A.nat (mFL A) (v 3) &&
  tyIn k hE (ctx5gE k hE A) (jGo A) A.nat &&
  tyIn k hE (ctx6E k hE A true) (jFl A) (jFlT A) &&
  tyIn k hE (ctx2E k hE A) (jLt A) Expr.prop &&
  tyIn k hE (ctx3bE k hE A) (jRefl A) Expr.prop &&
  tyIn k hE (ctx2E k hE A) (jPr A) (jPrT A) &&
  defeqIn k hE (ctx1E k hE A) A.nat (jD0 A) (v 0) &&
  defeqIn k hE (ctxDE k hE A) A.nat (jD1L A) (jD1R A) &&
  tyIn k hE (ctx1E k hE A) (jPz A) (jPzT A) &&
  tyIn k hE (ctx1E k hE A) (jLs A) (jLsT A) &&
  defeqIn k hE (ctx2E k hE A) A.nat (eUL A mc) (eUR A) &&
  tyIn k hE (ctxM4E k hE A) (eCT A) A.nat &&
  defeqIn k hE (ctxM3E k hE A true) A.nat (eTL A) (eTR A) &&
  defeqIn k hE (ctxM3E k hE A false) A.nat (eFL A) (A.succ (v 0)) &&
  defeqIn k hE (ctx1E k hE A) A.nat (e0L A mc) A.zero

theorem modSchemas_of_G {k : Nat} {hE : EnvWF E} {A : Atoms ζ} {mc : CH ζ}
    (h : modSchemasG k hE A mc = true) : ModSchemas A mc E := by
  simp only [modSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := h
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
  obtain ⟨-, j14⟩ := ok_of_defeqIn h14
  obtain ⟨oM4, j15⟩ := ok_of_tyIn h15
  obtain ⟨oM3t, j16⟩ := ok_of_defeqIn h16
  obtain ⟨oM3f, j17⟩ := ok_of_defeqIn h17
  obtain ⟨-, j18⟩ := ok_of_defeqIn h18
  exact ⟨o5, o7, o6t, o6f, o5g, oD, o2, o3b, oM4, oM3t, oM3f, j1, j2, j3, j4, j5, j6, j7, j8, j9,
    j10, j11, j12, j13, j14, j15, j16, j17, j18⟩

end Check

section B
variable {B : Binds ζ}

/-- The constants of the judgements other than `Nat.modCore`, `Nat.sub`, `Nat.ble`, at
`Nat.modCore.go`. -/
def restOfM (B : Binds ζ) : Option (Rest ζ) := do
  pure ⟨← chOf B ``LT.lt .zero, ← chOf B ``instLTNat .zero, ← chOf B ``LE.le .zero,
    ← chOf B ``instLENat .zero, ← chOf B ``Nat.modCore.go .zero, ← chOf B ``Bool.Reflects .zero,
    ← chOf B (.str ``Nat.decLe "_proof_1") .zero, ← chOf B ``Nat.div_rec_fuel_lemma .zero,
    ← chOf B ``Nat.lt_succ_self .zero, ← chOf B ``Bool.casesOn (.succ .zero)⟩

/-- The check of `Nat.mod`'s judgements, when `B` binds it. -/
def modEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.mod, B ``Nat.modCore, B ``Nat.sub, B ``Nat.ble, B ``Nat, B ``Bool, restOfM B with
  | none, _, _, _, _, _, _ => true
  | some (.const (kind := k0) (nl := n0) ηM), some (.const (kind := k1) (nl := n1) ηC),
      some (.const (kind := k2) (nl := n2) ηS), some (.const (kind := k3) (nl := n3) ηL),
      some (.ind (ι := ι) ηN s), some (.ind (ι := ι₂) ηB s₂), some R =>
    if n0 = 0 ∧ n2 = 0 ∧ n3 = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨hN⟩, some ⟨hB⟩ => s.val == 0 && s₂.val == 0 &&
          modSchemasG k hE (atomsG ηN hN ηB hB
            (R.consts ⟨k1, n1, ηC, fun _ => .zero⟩ ⟨k2, n2, ηS, fun _ => .zero⟩
              ⟨k3, n3, ηL, fun _ => .zero⟩)) ⟨k0, n0, ηM, fun _ => .zero⟩
      | _, _ => false
    else false
  | _, _, _, _, _, _, _ => false

theorem opEqAt_mod_of_B {k : Nat} {hE : EnvWF E} (h : modEqB k E hE B = true)
    (hsub : OpEqAt E B ``Nat.sub opSub) (hble : OpEqAt E B ``Nat.ble opBle) :
    OpEqAt E B ``Nat.mod opMod := by
  unfold modEqB at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k0 n0 ηM k1 n1 ηC k2 n2 ηS k3 n3 ηL ι ηN s ι₂ ηB s₂ R hM hC hS hL hNb hBb hR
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
        have hsch := modSchemas_of_G hc
        rw [atomsG_eq] at hsch
        have hsubN := natOpEq_of_opEqAt hsub hS hNb (f := fun a b => a - b) rfl (fun _ _ => rfl)
        have hbleN := boolOpEq_of_opEqAt hble hL hNb hBb (f := Nat.ble) rfl (fun _ _ => rfl)
        have hmod := modEval hsch (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηS (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hsubN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηL (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hbleN .nil a b)
        refine opEqAt_nat hM hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b => ?_)
        have hd := hmod a b
        change E[Ctx.nil] ⊢ Expr.appList (.const ηM (fun _ => .zero))
          (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _ at hd
        rw [fin0_levels] at hd
        exact hd
      · cases h
    · cases h
  · cases h

end B

end EraseProof.MachineEnv.ModGo
