import Asm.Nat.BigLit
import Asm.Nat.RecRun
import Asm.Nat.Bridge

/-!
# The specification and the main theorem under `nat := .machine`

**Source rules.** `SrcNatM ρ e v`: the call-by-value evaluation of a closed Lean expression `e`
over `Nat` to the number `v`, under an environment `ρ` of values for its loose bound variables
(innermost first). Its rules are those of Lean's kernel on the `.machine` fragment:

* a literal is a value (`lit`), of any size, and so are `Nat.zero` and `Nat.succ a` (`zero`,
  `succ`);
* the operations the kernel reduces on literals by its arbitrary-precision arithmetic
  (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`,
  `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.pow`: `KOp`) evaluate their arguments and
  return the value of the Lean function (`op`), and the comparisons `Nat.beq`, `Nat.ble` return a
  `Bool` (`KCmp`, `SrcCmpM`);
* `Nat.casesOn (motive := fun _ => Nat) d z (fun m => b)` and `Nat.rec (motive := fun _ => Nat) z
  (fun n ih => s) d` evaluate the major premise and reduce as the kernel does on a literal major
  (`Nat.zero`, or `Nat.succ` of the literal below: `casesZ`, `casesS`, `recZ`, `recS`).

`SrcNatM` is the source relation of the `.machine` fragment.

**The fragment.** `KExp`: literals of any size, values, bound variables, `Nat.zero`, `Nat.succ`,
`KOp` applications, `Nat.casesOn` and `Nat.rec` with the motive `fun _ => Nat` whose zero premise
is closed and whose successor premise refers to its own binders only (`Sc`). `toExpr` is the Lean
expression; `toLB` the λ□ term the eraser emits for it under `nat := .machine`; `den ρ` its value.

**Main theorem** (`erase_realizes_machine`), through the realizability route: if the fragment test
`collectDepsMachine` accepts the program and the pure eraser emits `toLB` over its closure (the one
open step, the field `run` of `MachineHyp`), then the source evaluates to `v = den [] k`
(`SrcNatM`), the emitted program evaluates under `LBEvalP RNat` to `enc v`, and it realises `v` at
`anat` in `asmModelR ρ RNat` and at Metalean's `Nat` (`natZ`, `Bridge.lean`). The evaluation is
that with the realizer `RNat`: under `LBEval`, which has no realizer, an application of the axiom
`Nat.add` is stuck, so a statement about `LBEval` cannot hold for `.machine` programs that compute.
-/

open Lean Erasure EraseProof LcnfProof.Sim
open NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem
open NaturalModel.SetModel.Real (RParams)
open EraseProof.Test.NVL (tN)

namespace AsmNat.Machine

/-! ## The kernel-accelerated operations -/

/-- The binary operations with a `Nat` result that Lean's kernel reduces on literals. -/
inductive KOp
  | add | sub | mul | div | mod | gcd | land | lor | xor | shiftLeft | shiftRight | pow
  deriving DecidableEq

/-- The name of the operation. -/
def KOp.name : KOp → Name
  | .add => ``Nat.add | .sub => ``Nat.sub | .mul => ``Nat.mul | .div => ``Nat.div
  | .mod => ``Nat.mod | .gcd => ``Nat.gcd | .land => ``Nat.land | .lor => ``Nat.lor
  | .xor => ``Nat.xor | .shiftLeft => ``Nat.shiftLeft | .shiftRight => ``Nat.shiftRight
  | .pow => ``Nat.pow

/-- The Lean function. -/
def KOp.f : KOp → Nat → Nat → Nat
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·) | .mod => (· % ·)
  | .gcd => Nat.gcd | .land => (· &&& ·) | .lor => (· ||| ·) | .xor => (· ^^^ ·)
  | .shiftLeft => (· <<< ·) | .shiftRight => (· >>> ·) | .pow => (· ^ ·)

/-- The realizer `RNat` implements each operation by its Lean function. -/
theorem KOp.rnat (o : KOp) :
    RNat (toKername o.name) = some (2, (op2 o.name fun x y => .nat (o.f x y)).g) := by
  cases o <;> rfl

/-- The comparisons with a `Bool` result that Lean's kernel reduces on literals. -/
inductive KCmp
  | beq | ble

def KCmp.name : KCmp → Name
  | .beq => ``Nat.beq | .ble => ``Nat.ble

def KCmp.f : KCmp → Nat → Nat → Bool
  | .beq => fun a b => a == b | .ble => Nat.ble

/-! ## The source rules -/

/-- `c (motive := fun _ => Nat) d z s` for `c = Nat.casesOn`. -/
def casesXc (c : Name) (d z s : Expr) : Expr :=
  .app (.app (.app (.app (.const c (List.cons (.succ .zero) List.nil)) motN) d) z) s

/-- `Nat.casesOn (motive := fun _ => Nat) d z s`. -/
abbrev casesX (d z s : Expr) : Expr := casesXc ``Nat.casesOn d z s

/-- `c (motive := fun _ => Nat) z s d` for `c = Nat.rec`. -/
def recXc (c : Name) (z s d : Expr) : Expr :=
  .app (.app (.app (.app (.const c (List.cons (.succ .zero) List.nil)) motN) z) s) d

/-- `Nat.rec (motive := fun _ => Nat) z s d`. -/
abbrev recX (z s d : Expr) : Expr := recXc ``Nat.rec z s d

/-- `fun m : Nat => b`. -/
def lam1 (b : Expr) : Expr := .lam `m tN b .default

/-- `fun (n ih : Nat) => s`. -/
def lam2 (s : Expr) : Expr := .lam `n tN (.lam `ih tN s .default) .default

/-- **The source evaluation of the `.machine` fragment** (the rules of Lean's kernel on literals
and on the kernel-accelerated operations), under the values `ρ` of the loose bound variables. -/
inductive SrcNatM : List Nat → Expr → Nat → Prop
  | lit (ρ : List Nat) (n : Nat) : SrcNatM ρ (.lit (.natVal n)) n
  | bvar {ρ : List Nat} {i v : Nat} : ρ[i]? = some v → SrcNatM ρ (.bvar i) v
  | zero (ρ : List Nat) : SrcNatM ρ (.const ``Nat.zero List.nil) 0
  | succ {ρ : List Nat} {a : Expr} {n : Nat} :
      SrcNatM ρ a n → SrcNatM ρ (.app (.const ``Nat.succ List.nil) a) (n + 1)
  | op {ρ : List Nat} (o : KOp) {n : Name} {a b : Expr} {x y : Nat} : o.name = n →
      SrcNatM ρ a x → SrcNatM ρ b y → SrcNatM ρ (.app (.app (.const n List.nil) a) b) (o.f x y)
  | casesZ {ρ : List Nat} {c : Name} {d z b : Expr} {v : Nat} : c = ``Nat.casesOn →
      SrcNatM ρ d 0 → SrcNatM ρ z v → SrcNatM ρ (casesXc c d z (lam1 b)) v
  | casesS {ρ : List Nat} {c : Name} {d z b : Expr} {m v : Nat} : c = ``Nat.casesOn →
      SrcNatM ρ d (m + 1) → SrcNatM (m :: ρ) b v → SrcNatM ρ (casesXc c d z (lam1 b)) v
  | recZ {ρ : List Nat} {c : Name} {z s d : Expr} {v : Nat} : c = ``Nat.rec →
      SrcNatM ρ d 0 → SrcNatM ρ z v → SrcNatM ρ (recXc c z (lam2 s) d) v
  | recS {ρ : List Nat} {c : Name} {z s d : Expr} {m c' v : Nat} : c = ``Nat.rec →
      SrcNatM ρ d (m + 1) → SrcNatM ρ (recXc c z (lam2 s) (.lit (.natVal m))) c' →
      SrcNatM (c' :: m :: ρ) s v → SrcNatM ρ (recXc c z (lam2 s) d) v

/-- The comparisons at the top. -/
inductive SrcCmpM : Expr → Bool → Prop
  | cmp (c : KCmp) {a b : Expr} {x y : Nat} : SrcNatM List.nil a x → SrcNatM List.nil b y →
      SrcCmpM (.app (.app (.const c.name List.nil) a) b) (c.f x y)

theorem KOp.name_inj : ∀ {o o' : KOp}, o.name = o'.name → o = o' := by
  intro o o' h
  cases o <;> cases o' <;> first | rfl | (exfalso; revert h; decide)

/-- **The source evaluation is deterministic.** -/
theorem SrcNatM.det : ∀ {ρ : List Nat} {e : Expr} {v₁ : Nat}, SrcNatM ρ e v₁ →
    ∀ {v₂ : Nat}, SrcNatM ρ e v₂ → v₁ = v₂ := by
  intro ρ e v₁ h₁
  induction h₁ with
  | lit => intro v₂ h₂; cases h₂; rfl
  | bvar h => intro v₂ h₂; cases h₂ with | bvar h' => rw [h] at h'; cases h'; rfl
  | zero => intro v₂ h₂; cases h₂; rfl
  | succ _ ih => intro v₂ h₂; cases h₂ with | succ h => rw [ih h]
  | op o hn _ _ iha ihb =>
    intro v₂ h₂
    cases h₂ with
    | op o' hn' ha hb =>
      have := KOp.name_inj (hn.trans hn'.symm); subst this
      rw [iha ha, ihb hb]
  | casesZ hc _ _ ihd ihz =>
    intro v₂ h₂
    cases h₂ with
    | casesZ _ _ hz => exact ihz hz
    | casesS _ hd _ => exact absurd (ihd hd) (by omega)
    | recZ hc' => exact absurd (hc.symm.trans hc') (by decide)
    | recS hc' => exact absurd (hc.symm.trans hc') (by decide)
  | casesS hc _ _ ihd ihb =>
    intro v₂ h₂
    cases h₂ with
    | casesZ _ hd _ => exact absurd (ihd hd) (by omega)
    | casesS _ hd hb =>
      obtain rfl : _ = _ := Nat.succ.inj (ihd hd)
      exact ihb hb
    | recZ hc' => exact absurd (hc.symm.trans hc') (by decide)
    | recS hc' => exact absurd (hc.symm.trans hc') (by decide)
  | recZ hc _ _ ihd ihz =>
    intro v₂ h₂
    cases h₂ with
    | recZ _ _ hz => exact ihz hz
    | recS _ hd _ _ => exact absurd (ihd hd) (by omega)
    | casesZ hc' => exact absurd (hc.symm.trans hc') (by decide)
    | casesS hc' => exact absurd (hc.symm.trans hc') (by decide)
  | recS hc _ _ _ ihd ihr ihs =>
    intro v₂ h₂
    cases h₂ with
    | recZ _ hd _ => exact absurd (ihd hd) (by omega)
    | recS _ hd hr hs =>
      obtain rfl : _ = _ := Nat.succ.inj (ihd hd)
      obtain rfl := ihr hr
      exact ihs hs
    | casesZ hc' => exact absurd (hc.symm.trans hc') (by decide)
    | casesS hc' => exact absurd (hc.symm.trans hc') (by decide)

/-! ## What `casesOn` and `Nat.rec` need of the environment -/

/-- `NatEnv` without `Nat.add`: what the emitted `casesOn` and `Nat.rec` read of the λ□
environment (`Nat.beq`, `Nat.sub` axioms, `Bool` as `register_inductive` emits it) and the flags. -/
structure CaseEnv (ρ : RParams) : Prop where
  block : ρ.fl.with_constructor_as_block = false
  guarded : ρ.fl.with_guarded_fix = true
  sub : IsAx ρ.lenv ``Nat.sub
  beq : IsAx ρ.lenv ``Nat.beq
  bool : ∀ b : Bool, ∃ cdecl, ctorIsPropParsDecl ρ.lenv boolInd (if b then 1 else 0) =
    some (false, 0, cdecl) ∧ cdecl.nargs = 0

theorem NatEnv.caseEnv {ρ : RParams} (H : NatEnv ρ) : CaseEnv ρ :=
  ⟨H.block, H.guarded, H.sub, H.beq, H.bool⟩

namespace CaseEnv

variable {ρ : RParams} (H : CaseEnv ρ)
include H

theorem ev_beq0 (n : Nat) {d : LBTerm} (hd : EvR ρ RNat d (enc n)) :
    EvR ρ RNat (app2 ``Nat.beq d (primN 0)) (boolT (n == 0)) := by
  have h0 : primN 0 = enc 0 := (enc_small (by decide)).symm
  rw [h0]
  exact LBEvalD.ax2 H.beq RNat_beq hd (enc_evalD 0) (opBeq_enc n 0)

theorem ev_sub1 (n : Nat) {d : LBTerm} (hd : EvR ρ RNat d (enc n)) :
    EvR ρ RNat (app2 ``Nat.sub d (primN 1)) (enc (n - 1)) := by
  have h1 : primN 1 = enc 1 := (enc_small (by decide)).symm
  rw [h1]
  exact LBEvalD.ax2 H.sub RNat_sub hd (enc_evalD 1) (opSub_enc n 1)

theorem case_bool {d : LBTerm} {b : Bool} (hd : EvR ρ RNat d (boolT b))
    {brs : List (List BinderName × LBTerm)} {body r : LBTerm}
    (hbr : brs[if b then 1 else 0]? = some ([], body)) (hr : EvR ρ RNat body r) :
    EvR ρ RNat (.case (boolInd, 0) d brs) r := by
  obtain ⟨cdecl, hc, hn⟩ := H.bool b
  exact LBEvalD.caseBool H.block hd hc hn hbr hr

/-- `recT_step` (`Block.lean`) under `CaseEnv`. -/
theorem recT_step {zv sv r : LBTerm} (hzv : EvR ρ RNat zv zv) (hsv : EvR ρ RNat sv sv)
    (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true) (n : Nat)
    (h : EvR ρ RNat (recInst zv sv (enc n)) r) :
    EvR ρ RNat (mkApps recT ([.box, zv, sv, enc n])) r := by
  have h0 : EvR ρ RNat recT (mkApps recT List.nil) := .atom (by simp [recT, lbAtom])
  have h1 : EvR ρ RNat (.app recT .box) (.app (mkApps recT List.nil) .box) :=
    .fixValue (argsv := List.nil) H.guarded h0 (.atom rfl) recT_unfold (by simp)
  have h2 : EvR ρ RNat (.app (.app recT .box) zv) (.app (mkApps recT ([.box])) zv) :=
    .fixValue (argsv := [.box]) H.guarded h1 hzv recT_unfold (by simp)
  have h3 : EvR ρ RNat (.app (.app (.app recT .box) zv) sv) (.app (mkApps recT ([.box, zv])) sv) :=
    .fixValue (argsv := [.box, zv]) H.guarded h2 hsv recT_unfold (by simp)
  refine .fix (argsv := [.box, zv, sv]) H.guarded h3 (enc_evalD n) recT_unfold ?_
  have b1 : EvR ρ RNat (.app recFn .box) (.lambda (.named "z") (.lambda (.named "s")
      (.lambda (.named "n") (csubst .box 3 (csubst recT 4 recInner))))) :=
    .beta (.atom rfl) (.atom rfl) (.atom rfl)
  have b2 : EvR ρ RNat (.app (.app recFn .box) zv) (.lambda (.named "s")
      (.lambda (.named "n") (csubst zv 2 (csubst .box 3 (csubst recT 4 recInner))))) :=
    .beta b1 hzv (.atom rfl)
  have b3 : EvR ρ RNat (.app (.app (.app recFn .box) zv) sv)
      (.lambda (.named "n") (csubst sv 1 (csubst zv 2 (csubst .box 3 (csubst recT 4 recInner))))) :=
    .beta b2 hsv (.atom rfl)
  refine .beta b3 (enc_evalD n) ?_
  rw [recInner_inst hzc hsc n]
  exact h

/-- `recT_realises` (`Block.lean`) under `CaseEnv`. -/
theorem recT_realises {ℓ : Nat} {C : Nat → AU.{u} ℓ} {z : AEl (C 0)}
    {s : (m : Nat) → AEl (C m) → AEl (C (m + 1))} {zv sv : LBTerm}
    (hzv : EvR ρ RNat zv zv) (hzc : closedn 0 zv = true) (hz : (C 0).rel z zv)
    (hsv : EvR ρ RNat sv sv) (hsc : closedn 0 sv = true)
    (hs : ∀ m c vc, (C m).rel c vc → EvR ρ RNat vc vc → closedn 0 vc = true →
      CompR ρ RNat (C (m + 1)) (s m c) (.app (.app sv (enc m)) vc)) (n : Nat) :
    CompR ρ RNat (C n) (Nat.rec (motive := fun n => AEl (C n)) z s n)
      (mkApps recT ([.box, zv, sv, enc n])) := by
  suffices ∀ n, ∃ w, EvR ρ RNat (mkApps recT ([.box, zv, sv, enc n])) w ∧ EvR ρ RNat w w ∧
      closedn 0 w = true ∧ (C n).rel (Nat.rec (motive := fun n => AEl (C n)) z s n) w by
    obtain ⟨w, h1, h2, h3, h4⟩ := this n
    exact compR_of h1 h2 h3 h4
  intro n
  induction n with
  | zero =>
    refine ⟨zv, H.recT_step hzv hsv hzc hsc 0 ?_, hzv, hzc, hz⟩
    exact H.case_bool (b := true) (H.ev_beq0 0 (enc_evalD 0)) rfl hzv
  | succ m ih =>
    obtain ⟨wm, hm, hwm, hcm, hrm⟩ := ih
    obtain ⟨w, hw, hww, hcl, hr⟩ := (hs m _ wm hrm hwm hcm).get
    refine ⟨w, H.recT_step hzv hsv hzc hsc (m + 1) ?_, hww, hcl, hr⟩
    refine H.case_bool (b := false) (H.ev_beq0 (m + 1) (enc_evalD _)) rfl ?_
    have hsub := H.ev_sub1 (m + 1) (enc_evalD _)
    rw [Nat.add_sub_cancel] at hsub
    refine .zeta hsub ?_
    have : csubst (enc m) 0 (.app (.app sv (.bvar 0)) (mkApps recT ([.box, zv, sv, .bvar 0]))) =
        .app (.app sv (enc m)) (mkApps recT ([.box, zv, sv, enc m])) := by
      simp [csubst, mkApps, csubst_of_closed hzc, csubst_of_closed hsc,
        csubst_of_closed recT_closed]
    rw [this]
    exact LBEvalD.app_arg hm hwm hw

end CaseEnv

/-! ## The fragment -/

/-- Expressions of the `.machine` fragment. `val n` is a value put for a bound variable; its
Lean form is the literal. -/
inductive KExp
  | lit (n : Nat)
  | val (n : Nat)
  | var (i : Nat)
  | zero
  | succ (a : KExp)
  | op (o : KOp) (a b : KExp)
  | cases (d z b : KExp)
  | recN (z s d : KExp)

namespace KExp

/-- The Lean expression. -/
def toExpr : KExp → Expr
  | lit n | val n => .lit (.natVal n)
  | var i => .bvar i
  | zero => .const ``Nat.zero List.nil
  | succ a => .app (.const ``Nat.succ List.nil) a.toExpr
  | op o a b => .app (.app (.const o.name List.nil) a.toExpr) b.toExpr
  | cases d z b => casesX d.toExpr z.toExpr (lam1 b.toExpr)
  | recN z s d => recX z.toExpr (lam2 s.toExpr) d.toExpr

/-- The λ□ term the eraser emits under `nat := .machine`. -/
def toLB : KExp → LBTerm
  | lit n => (litN n).toLB
  | val n => enc n
  | var i => .bvar i
  | zero => primN 0
  | succ a => app2 ``Nat.add a.toLB (primN 1)
  | op o a b => app2 o.name a.toLB b.toLB
  | cases d z b => casesT' d.toLB z.toLB b.toLB
  | recN z s d => mkApps (.const (kNat ``Nat.rec))
      ([.box, z.toLB, .lambda (.named "n") (.lambda (.named "ih") s.toLB), d.toLB])

/-- The value under the values `ρ` of the bound variables. -/
def den (ρ : List Nat) : KExp → Nat
  | lit n | val n => n
  | var i => ρ.getD i 0
  | zero => 0
  | succ a => den ρ a + 1
  | op o a b => o.f (den ρ a) (den ρ b)
  | cases d z b => Nat.casesOn (motive := fun _ => Nat) (den ρ d) (den ρ z) (fun m => den (m :: ρ) b)
  | recN z s d => Nat.rec (motive := fun _ => Nat) (den ρ z) (fun n ih => den (ih :: n :: ρ) s) (den ρ d)

/-- In scope: the bound variables are below `k`; the zero premise of a `casesOn` or `rec` is
closed, and the successor premise refers to its own binders only. -/
def Sc : Nat → KExp → Prop
  | _, lit _ | _, val _ | _, zero => True
  | k, var i => i < k
  | k, succ a => Sc k a
  | k, op _ a b => Sc k a ∧ Sc k b
  | k, cases d z b => Sc k d ∧ Sc 0 z ∧ Sc 1 b
  | k, recN z s d => Sc 0 z ∧ Sc 2 s ∧ Sc k d

/-- The value `v` put for the bound variable `j`. -/
def inst (j v : Nat) : KExp → KExp
  | lit n => lit n
  | val n => val n
  | var i => if i = j then val v else if j < i then var (i - 1) else var i
  | zero => zero
  | succ a => succ (inst j v a)
  | op o a b => op o (inst j v a) (inst j v b)
  | cases d z b => cases (inst j v d) z b
  | recN z s d => recN z s (inst j v d)

/-- The size. -/
def size : KExp → Nat
  | lit _ | val _ | var _ | zero => 1
  | succ a => a.size + 1
  | op _ a b => a.size + b.size + 1
  | cases d z b => d.size + z.size + b.size + 1
  | recN z s d => z.size + s.size + d.size + 1

theorem size_inst (j v : Nat) : ∀ e : KExp, (inst j v e).size = e.size
  | lit _ | val _ | zero => rfl
  | var i => by simp only [inst]; split <;> (try split) <;> rfl
  | succ a => by simp only [inst, size, size_inst j v a]
  | op _ a b => by simp only [inst, size, size_inst j v a, size_inst j v b]
  | cases d z b => by simp only [inst, size, size_inst j v d]
  | recN z s d => by simp only [inst, size, size_inst j v d]

theorem Sc.mono {k k' : Nat} (h : k ≤ k') : ∀ {e : KExp}, Sc k e → Sc k' e
  | lit _, _ | val _, _ | zero, _ => trivial
  | var _, hi => by simp only [Sc] at hi ⊢; omega
  | succ a, ha => Sc.mono h (e := a) ha
  | op _ a b, ⟨ha, hb⟩ => ⟨Sc.mono h ha, Sc.mono h hb⟩
  | cases d _ _, ⟨hd, hz, hb⟩ => ⟨Sc.mono h hd, hz, hb⟩
  | recN _ _ d, ⟨hz, hs, hd⟩ => ⟨hz, hs, Sc.mono h hd⟩

theorem Sc.inst {k j v : Nat} (hj : j < k + 1) :
    ∀ {e : KExp}, Sc (k + 1) e → Sc k (inst j v e)
  | lit _, _ | val _, _ | zero, _ => trivial
  | var i, hi => by
    simp only [KExp.inst]
    simp only [Sc] at hi
    split
    · trivial
    · split
      · simp only [Sc]; omega
      · simp only [Sc]; omega
  | succ a, ha => Sc.inst hj (e := a) ha
  | op _ a b, ⟨ha, hb⟩ => ⟨Sc.inst hj ha, Sc.inst hj hb⟩
  | cases d _ _, ⟨hd, hz, hb⟩ => ⟨Sc.inst hj hd, hz, hb⟩
  | recN _ _ d, ⟨hz, hs, hd⟩ => ⟨hz, hs, Sc.inst hj hd⟩

/-- The value depends only on the values of the variables in scope. -/
theorem den_env : ∀ {k : Nat} (e : KExp) (ρ ρ' : List Nat), Sc k e →
    (∀ i, i < k → ρ.getD i 0 = ρ'.getD i 0) → den ρ e = den ρ' e
  | _, lit _, _, _, _, _ | _, val _, _, _, _, _ | _, zero, _, _, _, _ => rfl
  | _, var i, _, _, hi, h => h i hi
  | _, succ a, ρ, ρ', ha, h => by simp only [den, den_env a ρ ρ' ha h]
  | _, op _ a b, ρ, ρ', ⟨ha, hb⟩, h => by simp only [den, den_env a ρ ρ' ha h, den_env b ρ ρ' hb h]
  | _, cases d z b, ρ, ρ', ⟨hd, hz, hb⟩, h => by
    simp only [den, den_env d ρ ρ' hd h, den_env z ρ ρ' hz (fun _ hi => absurd hi (Nat.not_lt_zero _))]
    congr 1
    funext m _
    exact den_env b _ _ hb fun i hi => by
      obtain rfl : i = 0 := by omega
      rfl
  | _, recN z s d, ρ, ρ', ⟨hz, hs, hd⟩, h => by
    simp only [den, den_env d ρ ρ' hd h, den_env z ρ ρ' hz (fun _ hi => absurd hi (Nat.not_lt_zero _))]
    congr 1
    funext n ih
    exact den_env s _ _ hs fun i hi => by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · omega

/-- A closed expression's value does not depend on the environment. -/
theorem den_closed {e : KExp} (h : Sc 0 e) (ρ : List Nat) : den ρ e = den List.nil e :=
  den_env e ρ List.nil h fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- **Substitution**: the value `v` put for the bound variable `0`. -/
theorem den_inst0 (v : Nat) : ∀ {k : Nat} (e : KExp) (ρ : List Nat), Sc (k + 1) e →
    den ρ (inst 0 v e) = den (v :: ρ) e
  | _, lit _, _, _ | _, val _, _, _ | _, zero, _, _ => rfl
  | _, var i, ρ, _ => by
    simp only [inst]
    rcases i with _ | i
    · rfl
    · simp [den]
  | _, succ a, ρ, ha => by simp only [inst, den, den_inst0 v a ρ ha]
  | _, op _ a b, ρ, ⟨ha, hb⟩ => by simp only [inst, den, den_inst0 v a ρ ha, den_inst0 v b ρ hb]
  | _, cases d z b, ρ, ⟨hd, hz, hb⟩ => by
    simp only [inst, den, den_inst0 v d ρ hd, den_closed hz ρ, den_closed hz (v :: ρ)]
    congr 1
    funext m _
    exact den_env b _ _ hb fun i hi => by
      obtain rfl : i = 0 := by omega
      rfl
  | _, recN z s d, ρ, ⟨hz, hs, hd⟩ => by
    simp only [inst, den, den_inst0 v d ρ hd, den_closed hz ρ, den_closed hz (v :: ρ)]
    congr 1
    funext n ih
    exact den_env s _ _ hs fun i hi => by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · omega

/-- **Substitution at the variable `j`** (the general form of `den_inst0`). -/
theorem den_inst (v : Nat) : ∀ (e : KExp) (ρ : List Nat) (j : Nat), j ≤ ρ.length →
    Sc (ρ.length + 1) e → den ρ (inst j v e) = den (ρ.take j ++ v :: ρ.drop j) e
  | lit _, _, _, _, _ | val _, _, _, _, _ | zero, _, _, _, _ => rfl
  | var i, ρ, j, hj, hi => by
    simp only [Sc] at hi
    simp only [inst]
    by_cases h1 : i = j
    · subst h1
      simp [den, List.getD_eq_getElem?_getD, hj]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j < i
      · simp only [h2, ↓reduceIte, den, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_take, Nat.min_eq_left hj]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [show i' + 1 - j = (i' - j) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
        congr 3
        omega
      · simp only [h2, ↓reduceIte, den, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
        simp [show i < j by omega]
  | succ a, ρ, j, hj, ha => by simp only [inst, den, den_inst v a ρ j hj ha]
  | op o a b, ρ, j, hj, ⟨ha, hb⟩ => by
    simp only [inst, den, den_inst v a ρ j hj ha, den_inst v b ρ j hj hb]
  | cases d z b, ρ, j, hj, ⟨hd, hz, hb⟩ => by
    simp only [inst, den, den_inst v d ρ j hj hd, den_closed hz ρ, den_closed hz (_ ++ _)]
    congr 1
    funext m _
    exact den_env b _ _ hb fun i hi => by
      obtain rfl : i = 0 := by omega
      rfl
  | recN z s d, ρ, j, hj, ⟨hz, hs, hd⟩ => by
    simp only [inst, den, den_inst v d ρ j hj hd, den_closed hz ρ, den_closed hz (_ ++ _)]
    congr 1
    funext n ih
    exact den_env s _ _ hs fun i hi => by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · omega

/-! ### The source evaluates to the value -/

/-- **The source rules compute the value**: an expression in scope evaluates under `SrcNatM` to
`den ρ`. -/
theorem src : ∀ (e : KExp) (ρ : List Nat), Sc ρ.length e → SrcNatM ρ e.toExpr (den ρ e)
  | lit n, ρ, _ | val n, ρ, _ => .lit ρ n
  | var i, ρ, hi => .bvar (by
      simp only [Sc] at hi
      simp [den, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
  | zero, ρ, _ => .zero ρ
  | succ a, ρ, ha => .succ (src a ρ ha)
  | op o a b, ρ, ⟨ha, hb⟩ => .op o rfl (src a ρ ha) (src b ρ hb)
  | cases d z b, ρ, ⟨hd, hz, hb⟩ => by
    have h1 := src d ρ hd
    have h2 := src z ρ (Sc.mono (Nat.zero_le _) hz)
    simp only [toExpr, den]
    cases h : den ρ d with
    | zero => rw [h] at h1; exact .casesZ rfl h1 h2
    | succ m =>
      rw [h] at h1
      exact .casesS rfl h1 (src b (m :: ρ) (Sc.mono (by simp) hb))
  | recN z s d, ρ, ⟨hz, hs, hd⟩ => by
    have h1 := src d ρ hd
    have h2 := src z ρ (Sc.mono (Nat.zero_le _) hz)
    have hS : ∀ c m, SrcNatM (c :: m :: ρ) s.toExpr (den (c :: m :: ρ) s) := fun c m =>
      src s _ (Sc.mono (by simp) hs)
    have P : ∀ n, SrcNatM ρ (recX z.toExpr (lam2 s.toExpr) (.lit (.natVal n)))
        (Nat.rec (motive := fun _ => Nat) (den ρ z) (fun n ih => den (ih :: n :: ρ) s) n) := by
      intro n
      induction n with
      | zero => exact .recZ rfl (.lit ρ 0) h2
      | succ m ih => exact .recS rfl (.lit ρ (m + 1)) ih (hS _ m)
    simp only [toExpr, den]
    cases h : den ρ d with
    | zero => rw [h] at h1; exact .recZ rfl h1 h2
    | succ m => rw [h] at h1; exact .recS rfl h1 (P m) (hS _ m)

/-! ### The emitted term -/

theorem _root_.AsmNat.NExp.closed_toLB (k : Nat) : ∀ e : NExp, closedn k e.toLB = true
  | .lit _ => by simp [NExp.toLB, primN, closedn]
  | .app1 _ _ a => by simp [NExp.toLB, closedn, NExp.closed_toLB k a]
  | .app2 _ _ a b => by
    simp [NExp.toLB, AsmNat.app2, closedn, NExp.closed_toLB k a, NExp.closed_toLB k b]

theorem closed_toLB : ∀ {k : Nat} (e : KExp), Sc k e → closedn k e.toLB = true
  | k, lit n, _ => NExp.closed_toLB k (litN n)
  | k, val n, _ => enc_closed n k
  | _, var i, hi => by simp only [Sc] at hi; simpa [toLB, closedn] using hi
  | _, zero, _ => by simp [toLB, primN, closedn]
  | _, succ a, ha => by simp [toLB, app2, primN, closedn, closed_toLB a ha]
  | _, op _ a b, ⟨ha, hb⟩ => by simp [toLB, app2, closedn, closed_toLB a ha, closed_toLB b hb]
  | k, cases d z b, ⟨hd, hz, hb⟩ => by
    have h1 := TargetLift.closedn_mono _ 0 (k + 1) (closed_toLB z hz) (Nat.zero_le _)
    have h2 := TargetLift.closedn_mono _ 1 (k + 2) (closed_toLB b hb) (by omega)
    simp [toLB, casesT', app2, primN, closedn, closednB, closed_toLB d hd, h1, h2]
  | k, recN z s d, ⟨hz, hs, hd⟩ => by
    have h1 := TargetLift.closedn_mono _ 0 k (closed_toLB z hz) (Nat.zero_le _)
    have h2 := TargetLift.closedn_mono _ 2 (k + 2) (closed_toLB s hs) (by omega)
    simp [toLB, mkApps, closedn, closed_toLB d hd, h1, h2]

/-- **Substitution in the emitted term**: `csubst` of a value at the variable `j` is the emitted
term of `inst`. -/
theorem csubst_toLB (v : Nat) : ∀ {j : Nat} (e : KExp), Sc (j + 1) e →
    csubst (enc v) j e.toLB = (inst j v e).toLB
  | j, lit n, _ => NExp.csubst_toLB (enc v) (litN n) j
  | j, val n, _ => csubst_of_closed (enc_closed0 n) _ _
  | j, var i, _ => by
    simp only [toLB, inst, csubst]
    by_cases h1 : i = j
    · subst h1; simp [toLB]
    · have h1' : ¬ j = i := fun h => h1 h.symm
      simp only [h1', h1, ↓reduceIte]
      split <;> rfl
  | j, zero, _ => by simp [toLB, inst, primN, csubst]
  | j, succ a, ha => by simp [toLB, inst, app2, primN, csubst, csubst_toLB v a ha]
  | j, op _ a b, ⟨ha, hb⟩ => by
    simp [toLB, inst, app2, csubst, csubst_toLB v a ha, csubst_toLB v b hb]
  | j, cases d z b, ⟨hd, hz, hb⟩ => by
    have h1 := TargetSubst.csubst_closedn (enc v) _ 0 (j + 1) (closed_toLB z hz) (Nat.zero_le _)
    have h2 := TargetSubst.csubst_closedn (enc v) _ 1 (j + 1 + 1) (closed_toLB b hb) (by omega)
    simp [toLB, inst, casesT', app2, primN, csubst, csubstB, csubst_toLB v d hd, h1, h2]
  | j, recN z s d, ⟨hz, hs, hd⟩ => by
    have h1 := TargetSubst.csubst_closedn (enc v) _ 0 j (closed_toLB z hz) (Nat.zero_le _)
    have h2 := TargetSubst.csubst_closedn (enc v) _ 2 (j + 1 + 1) (closed_toLB s hs) (by omega)
    simp [toLB, inst, mkApps, csubst, csubst_toLB v d hd, h1, h2]

/-! ### The emitted term evaluates to the value -/

/-- What the emitted term needs of the λ□ environment, node by node: the operations as axioms,
`Nat.add`/`Nat.shiftLeft` for a literal above the bound, `CaseEnv` (`Nat.sub`, `Nat.beq`, `Bool`,
the flags) for `Nat.casesOn` and `Nat.rec`, and `Nat.rec` linked to `recT` for
`Nat.rec`. -/
def Axs (ρ : RParams) : KExp → Prop
  | lit n => n ≤ machineMaxLiteral ∨ BigLitAxs ρ.lenv
  | val _ | var _ | zero => True
  | succ a => IsAx ρ.lenv ``Nat.add ∧ a.Axs ρ
  | op o a b => IsAx ρ.lenv o.name ∧ a.Axs ρ ∧ b.Axs ρ
  | cases d z b => CaseEnv ρ ∧ d.Axs ρ ∧ z.Axs ρ ∧ b.Axs ρ
  | recN z s d => CaseEnv ρ ∧ RecLinked ρ ∧ z.Axs ρ ∧ s.Axs ρ ∧ d.Axs ρ

theorem Axs_inst {ρ : RParams} (j v : Nat) : ∀ {e : KExp}, e.Axs ρ → (inst j v e).Axs ρ
  | lit _, h | val _, h | zero, h => h
  | var i, _ => by
    simp only [inst]
    split
    · trivial
    · split <;> trivial
  | succ a, ⟨h1, h2⟩ => ⟨h1, Axs_inst j v h2⟩
  | op _ a b, ⟨h1, h2, h3⟩ => ⟨h1, Axs_inst j v h2, Axs_inst j v h3⟩
  | cases _ _ _, ⟨h1, h2, h3, h4⟩ => ⟨h1, Axs_inst j v h2, h3, h4⟩
  | recN _ _ _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, Axs_inst j v h5⟩

variable (ρ : RParams)

theorem eval_lit (n : Nat) (h : n ≤ machineMaxLiteral ∨ BigLitAxs ρ.lenv) :
    EvR ρ RNat (litN n).toLB (enc n) := by
  rcases h with h | h
  · rw [litN_small h]
    show EvR ρ RNat (primN n) (enc n)
    rw [← enc_small h]
    exact enc_evalD n
  · exact litN_eval h n

/-- The constant `Nat.rec`, linked to `recT`, applied to `□`, an argument `z'`, a value `sv` and
an argument `d'`, evaluates as `recT` applied to their values. -/
theorem recK_eval (H : CaseEnv ρ) (hlink : RecLinked ρ) {z' d' zv sv w : LBTerm} {n : Nat}
    (hz : EvR ρ RNat z' zv) (hzv : EvR ρ RNat zv zv) (hsv : EvR ρ RNat sv sv)
    (hd : EvR ρ RNat d' (enc n)) (h : EvR ρ RNat (mkApps recT ([.box, zv, sv, enc n])) w) :
    EvR ρ RNat (mkApps (.const (kNat ``Nat.rec)) ([.box, z', sv, d'])) w := by
  have h0 : EvR ρ RNat (.const (kNat ``Nat.rec)) (mkApps recT List.nil) :=
    .delta hlink rfl (.atom (by simp [recT, lbAtom]))
  have h1 : EvR ρ RNat (.app (.const (kNat ``Nat.rec)) .box) (.app (mkApps recT List.nil) .box) :=
    .fixValue (argsv := List.nil) H.guarded h0 (.atom rfl) recT_unfold (by simp)
  have h2 : EvR ρ RNat (.app (.app (.const (kNat ``Nat.rec)) .box) z')
      (.app (mkApps recT ([.box])) zv) :=
    .fixValue (argsv := [.box]) H.guarded h1 hz recT_unfold (by simp)
  have h3 : EvR ρ RNat (.app (.app (.app (.const (kNat ``Nat.rec)) .box) z') sv)
      (.app (mkApps recT ([.box, zv])) sv) :=
    .fixValue (argsv := [.box, zv]) H.guarded h2 hsv recT_unfold (by simp)
  have g0 : EvR ρ RNat recT (mkApps recT List.nil) := .atom (by simp [recT, lbAtom])
  have g1 : EvR ρ RNat (.app recT .box) (.app (mkApps recT List.nil) .box) :=
    .fixValue (argsv := List.nil) H.guarded g0 (.atom rfl) recT_unfold (by simp)
  have g2 : EvR ρ RNat (.app (.app recT .box) zv) (.app (mkApps recT ([.box])) zv) :=
    .fixValue (argsv := [.box]) H.guarded g1 hzv recT_unfold (by simp)
  have g3 : EvR ρ RNat (.app (.app (.app recT .box) zv) sv) (.app (mkApps recT ([.box, zv])) sv) :=
    .fixValue (argsv := [.box, zv]) H.guarded g2 hsv recT_unfold (by simp)
  exact LBEvalD.app_vals h3 hd g3 (enc_evalD n) h

/-- The value of the model's recursor at the numerals. -/
theorem snat_rec (a : Nat) (F : Nat → Nat → Nat) (n : Nat) :
    snatEquiv (Nat.rec (motive := fun _ => AEl anat.{0}) (natEl a)
      (fun m c => natEl (F (snatEquiv c) m)) n) =
      Nat.rec (motive := fun _ => Nat) a (fun m ih => F ih m) n := by
  induction n with
  | zero => show snatEquiv (natEl a) = a; simp [natEl]
  | succ m ih =>
    show snatEquiv (natEl (F (snatEquiv (Nat.rec (motive := fun _ => AEl anat.{0}) (natEl a)
      (fun m c => natEl (F (snatEquiv c) m)) m)) m)) = F (Nat.rec (motive := fun _ => Nat) a
      (fun m ih => F ih m) m) m
    rw [ih]
    simp [natEl]

/-- **The emitted term of a closed expression evaluates under `LBEvalD RNat` to `enc` of its
value.** -/
theorem eval : ∀ (N : Nat) (e : KExp), e.size < N → Sc 0 e → e.Axs ρ →
    EvR ρ RNat e.toLB (enc (den List.nil e)) := by
  intro N
  induction N with
  | zero => intro e h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro e hN hs ha
    cases e with
    | lit n => exact eval_lit ρ n ha
    | val n => exact enc_evalD n
    | var i => simp [Sc] at hs
    | zero =>
      have : primN 0 = enc 0 := (enc_small (by decide)).symm
      show EvR ρ RNat (primN 0) (enc 0)
      rw [this]; exact enc_evalD 0
    | succ a =>
      obtain ⟨hadd, ha'⟩ := ha
      have e1 := ih a (by simp [size] at hN; omega) hs ha'
      have h1 : primN 1 = enc 1 := (enc_small (by decide)).symm
      show EvR ρ RNat (app2 ``Nat.add a.toLB (primN 1)) (enc (den List.nil a + 1))
      rw [h1]
      exact LBEvalD.ax2 hadd RNat_add e1 (enc_evalD 1) (opAdd_enc _ 1)
    | op o a b =>
      obtain ⟨hop, ha', hb'⟩ := ha
      have e1 := ih a (by simp [size] at hN; omega) hs.1 ha'
      have e2 := ih b (by simp [size] at hN; omega) hs.2 hb'
      exact LBEvalD.ax2 hop (KOp.rnat o) e1 e2
        (natOp_g_enc (op2 o.name fun x y => .nat (o.f x y)) ([den List.nil a, den List.nil b]) rfl)
    | cases d z b =>
      obtain ⟨H, hd, hz, hb⟩ := ha
      obtain ⟨hsd, hsz, hsb⟩ := hs
      have ed := ih d (by simp [size] at hN; omega) hsd hd
      have hb1 := TargetSubst.csubst_closedn (enc (den List.nil d)) _ 1 1 (closed_toLB b hsb) le_rfl
      have hz0 := csubst_of_closed (closed_toLB z hsz) (enc (den List.nil d)) 0
      have hsub : csubst (enc (den List.nil d)) 0
          (.case (boolInd, 0) (AsmNat.app2 ``Nat.beq (.bvar 0) (primN 0))
            ([(List.nil, .app (.lambda (.named "m") b.toLB) (AsmNat.app2 ``Nat.sub (.bvar 0) (primN 1))),
              (List.nil, z.toLB)])) =
          .case (boolInd, 0) (AsmNat.app2 ``Nat.beq (enc (den List.nil d)) (primN 0))
            ([(List.nil, .app (.lambda (.named "m") b.toLB)
                (AsmNat.app2 ``Nat.sub (enc (den List.nil d)) (primN 1))),
              (List.nil, z.toLB)]) := by
        simp [csubst, csubstB, AsmNat.app2, primN, hb1, hz0]
      show EvR ρ RNat (casesT' d.toLB z.toLB b.toLB) _
      refine .zeta ed ?_
      rw [hsub]
      cases hv : den List.nil d with
      | zero =>
        refine H.case_bool (b := true) (body := z.toLB)
          (H.ev_beq0 0 (enc_evalD 0)) ?_ ?_
        · rfl
        have := ih z (by simp [size] at hN; omega) hsz hz
        simpa [den, hv] using this
      | succ m =>
        have hdm : EvR ρ RNat (enc (m + 1)) (enc (m + 1)) := enc_evalD _
        refine H.case_bool (b := false)
          (body := .app (.lambda (.named "m") b.toLB) (AsmNat.app2 ``Nat.sub (enc (m + 1)) (primN 1)))
          (H.ev_beq0 (m + 1) hdm) ?_ ?_
        · rfl
        have hsub1 := H.ev_sub1 (m + 1) hdm
        rw [Nat.add_sub_cancel] at hsub1
        refine .beta (.atom rfl) hsub1 ?_
        rw [csubst_toLB m (j := 0) b hsb]
        have := ih (inst 0 m b) (by simp [size, size_inst] at hN ⊢; omega)
          (Sc.inst (k := 0) (by omega) hsb) (Axs_inst 0 m hb)
        rw [den_inst0 m (k := 0) b List.nil hsb] at this
        have hval : den List.nil (cases d z b) = den ([m]) b := by simp [den, hv]
        rw [hval]
        exact this
    | recN z s d =>
      obtain ⟨H, hlink, hz, hs', hd⟩ := ha
      obtain ⟨hsz, hss, hsd⟩ := hs
      have ez := ih z (by simp [size] at hN; omega) hsz hz
      have ed := ih d (by simp [size] at hN; omega) hsd hd
      have hsvc : closedn 0 (.lambda (.named "n") (.lambda (.named "ih") s.toLB)) = true := by
        simp [closedn, closed_toLB s hss]
      have hsvE : EvR ρ RNat (.lambda (.named "n") (.lambda (.named "ih") s.toLB))
          (.lambda (.named "n") (.lambda (.named "ih") s.toLB)) := .atom rfl
      have hS : ∀ (m : Nat) (c : AEl anat.{0}) (vc : LBTerm), anat.rel c vc → EvR ρ RNat vc vc →
          closedn 0 vc = true →
          CompR ρ RNat anat (natEl (den ([snatEquiv c, m]) s))
            (.app (.app (.lambda (.named "n") (.lambda (.named "ih") s.toLB)) (enc m)) vc) := by
        intro m c vc hc _ _
        have hvc : vc = enc (snatEquiv c) := hc
        subst hvc
        have e1 : EvR ρ RNat (.app (.lambda (.named "n") (.lambda (.named "ih") s.toLB)) (enc m))
            (.lambda (.named "ih") (csubst (enc m) 1 s.toLB)) :=
          .beta hsvE (enc_evalD m) (.atom rfl)
        have hs1 : Sc 1 (inst 1 m s) := Sc.inst (k := 1) (by omega) hss
        have e2 := ih (inst 0 (snatEquiv c) (inst 1 m s)) (by simp [size, size_inst] at hN ⊢; omega)
          (Sc.inst (k := 0) (by omega) hs1) (Axs_inst 0 _ (Axs_inst 1 m hs'))
        rw [den_inst0 _ (k := 0) _ List.nil hs1,
          den_inst m s ([snatEquiv c]) 1 (by simp) hss] at e2
        refine compR_of (.beta e1 (enc_evalD _) ?_) (enc_evalD _) (enc_closed0 _)
          ((anat_rel _ _).mpr rfl)
        rw [csubst_toLB m (j := 1) s hss, csubst_toLB _ (j := 0) _ hs1]
        exact e2
      have R := H.recT_realises (C := fun _ => anat.{0}) (z := natEl (den List.nil z))
        (s := fun m c => natEl (den ([snatEquiv c, m]) s)) (enc_evalD _) (enc_closed0 _)
        ((anat_rel _ _).mpr rfl) hsvE hsvc hS (den List.nil d)
      obtain ⟨w, hw, -, -, hr⟩ := R.get
      have hw' : w = enc (den List.nil (recN z s d)) := by
        have h1 : w = enc (snatEquiv (Nat.rec (motive := fun _ => AEl anat.{0}) (natEl (den List.nil z))
            (fun m c => natEl (den ([snatEquiv c, m]) s)) (den List.nil d))) := hr
        rw [h1, snat_rec (den List.nil z) (fun ih m => den ([ih, m]) s)]
        rfl
      subst hw'
      exact recK_eval ρ H hlink ez (enc_evalD _) hsvE ed hw

end KExp

/-! ## The main theorem -/

/-- The parameters of the model over a λ□ environment, at `defaultFlags`. -/
def ρOf (lenv : GlobalDeclarations) : RParams := ⟨defaultFlags, lenv, fun _ _ => .box, fun _ _ => .box⟩

/-- **The open step** of the main theorem, for the program `k` over the declarations `decls`:
the pure eraser emits `k.toLB`, in a λ□ environment that satisfies `KExp.Axs` (the operations
the term uses are axioms, `Nat.rec` is linked to `recT`). It is the eraser's run; `erasePure_nexpX`
proves the run for literals and operations, `hpureR` for the `Nat.rec` instance, and
`MachineInst.lean` discharges the step by kernel runs on its programs. -/
structure MachineHyp (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (k : KExp) : Prop where
  run : ∃ lenv inl, erasePure view cfg decls k.toExpr = .ok (.untyped lenv (some k.toLB), inl) ∧
    k.Axs (ρOf lenv)

/-- **The main theorem under `nat := .machine`** (realizability route): for a closed expression
`k` of the fragment that the `.machine` fragment test accepts, the source evaluates under the
kernel's rules (`SrcNatM`) to `v = k.den []`; given the eraser's run (`MachineHyp`), the program
the pure eraser emits evaluates under `LBEvalP RNat` to `enc v`, every `LBEvalD RNat` result is
`enc v`, and the program realises `v` at `anat` in `asmModelR` and at Metalean's `Nat` (`natZ`)
over the emitted environment. -/
theorem erase_realizes_machine {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {k : KExp} (hsc : k.Sc 0) (_hfrag : collectDepsMachine view cfg k.toExpr = .ok decls)
    (H : MachineHyp view cfg decls k) :
    SrcNatM List.nil k.toExpr (k.den List.nil) ∧
    ∃ lenv inl tb, erasePure view cfg decls k.toExpr = .ok (.untyped lenv (some tb), inl) ∧
      LBEvalP RNat defaultFlags lenv tb (enc (k.den List.nil)) ∧
      (∀ w, LBEvalD RNat defaultFlags lenv tb w → w = enc (k.den List.nil)) ∧
      CompR.{u} (ρOf lenv) RNat anat (natEl (k.den List.nil)) tb ∧
      CompFR.{u} (ρOf lenv) RNat natZ (nm (k.den List.nil)) tb := by
  refine ⟨k.src List.nil hsc, ?_⟩
  obtain ⟨lenv, inl, hrun, hax⟩ := H.run
  have he : EvR (ρOf lenv) RNat k.toLB (enc (k.den List.nil)) :=
    KExp.eval (ρOf lenv) (k.size + 1) k (Nat.lt_succ_self _) hsc hax
  have hc : CompR.{u} (ρOf lenv) RNat anat (natEl (k.den List.nil)) k.toLB :=
    compR_of he (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr rfl)
  exact ⟨lenv, inl, k.toLB, hrun, he.toP, fun w hw => LBEvalD.deterministic hw he, hc,
    (compR_iff_compFR _ _ _).mp hc⟩

/-- **The main theorem in the shape of `erase_correct`**: if the source evaluates to `v` under
the kernel's rules (`hev`), the program the pure eraser emits evaluates under `LBEvalP RNat` to
`enc v` and realises `v` (`SrcNatM` is deterministic, `SrcNatM.det`). -/
theorem erase_correct_machine {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {k : KExp} {v : Nat} (hsc : k.Sc 0) (hfrag : collectDepsMachine view cfg k.toExpr = .ok decls)
    (H : MachineHyp view cfg decls k) (hev : SrcNatM List.nil k.toExpr v) :
    ∃ lenv inl tb, erasePure view cfg decls k.toExpr = .ok (.untyped lenv (some tb), inl) ∧
      LBEvalP RNat defaultFlags lenv tb (enc v) ∧
      (∀ w, LBEvalD RNat defaultFlags lenv tb w → w = enc v) ∧
      CompR.{u} (ρOf lenv) RNat anat (natEl v) tb ∧
      CompFR.{u} (ρOf lenv) RNat natZ (nm v) tb := by
  obtain ⟨hsrc, h⟩ := erase_realizes_machine.{u} hsc hfrag H
  rw [SrcNatM.det hev hsrc]
  exact h

/-! ## The open step on the first-order sub-fragment -/

namespace KExp

/-- Literals and operations only. -/
def IsN : KExp → Prop
  | lit _ => True
  | op _ a b => IsN a ∧ IsN b
  | _ => False

/-- The expression of `NExp` with the same Lean form. -/
def toN : KExp → NExp
  | lit n => .lit n
  | op o a b => .app2 o.name o.f a.toN b.toN
  | _ => .lit 0

theorem toN_toExpr : ∀ {k : KExp}, k.IsN → k.toN.toExpr = k.toExpr
  | lit _, _ => rfl
  | op _ a b, ⟨ha, hb⟩ => by simp only [toN, NExp.toExpr, toExpr, toN_toExpr ha, toN_toExpr hb]

theorem toN_toLB : ∀ {k : KExp}, k.IsN → k.toN.expand.toLB = k.toLB
  | lit _, _ => rfl
  | op _ a b, ⟨ha, hb⟩ => by
    simp only [toN, NExp.expand, NExp.toLB, toLB, toN_toLB ha, toN_toLB hb]

theorem IsN.sc : ∀ {k : KExp}, k.IsN → k.Sc 0
  | lit _, _ => trivial
  | op _ _ _, ⟨ha, hb⟩ => ⟨IsN.sc ha, IsN.sc hb⟩

theorem litN_axs_of {lenv : GlobalDeclarations} (n : Nat) (h : (litN n).Axs lenv) :
    n ≤ machineMaxLiteral ∨ BigLitAxs lenv := by
  by_cases hn : n ≤ machineMaxLiteral
  · exact .inl hn
  · rw [litN_big (Nat.lt_of_not_le hn)] at h
    exact .inr ⟨h.1, h.2.1.1⟩

theorem axs_of_expand {lenv : GlobalDeclarations} :
    ∀ {k : KExp}, k.IsN → k.toN.expand.Axs lenv → k.Axs (ρOf lenv)
  | lit n, _, h => litN_axs_of n h
  | op _ _ _, ⟨ha, hb⟩, ⟨h1, h2, h3⟩ => ⟨h1, axs_of_expand ha h2, axs_of_expand hb h3⟩

end KExp

/-- **The open step on literals and operations**: for an expression of literals (of any size)
and kernel-accelerated operations, `MachineHyp` holds when the declarations give `Nat` and the
operations (and `Nat.add`, `Nat.shiftLeft` for the large literals) their types and the eraser emits
the operations as axioms (`erasePure_nexpX`). -/
theorem machineHyp_ops {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {k : KExp} (hk : k.IsN) (hD : OracleDecls decls) (hcfg : cfg.nat = .machine)
    (HB : BigLitDecls ⟨decls, view⟩ cfg) (hax : k.toN.OpsAx decls)
    (hem : k.toN.Emit ⟨decls, view⟩ cfg) (hinl : k.toN.NoInline view)
    (hfuel : k.toN.needX ≤ travFuel) : MachineHyp view cfg decls k := by
  obtain ⟨lenv, inl, hrun, hax'⟩ := erasePure_nexpX hD hcfg HB k.toN hax hem hinl hfuel
  rw [KExp.toN_toExpr hk, KExp.toN_toLB hk] at hrun
  exact ⟨⟨lenv, inl, hrun, KExp.axs_of_expand hk hax'⟩⟩

/-! ## The open step with `Nat.succ` and `Nat.zero` -/

namespace KExp

/-- Literals up to the bound, operations, `Nat.succ` and `Nat.zero`. -/
def IsM : KExp → Prop
  | lit k => k ≤ machineMaxLiteral
  | op _ a b => IsM a ∧ IsM b
  | succ a => IsM a
  | zero => True
  | _ => False

/-- The expression of `MExp` with the same Lean form. -/
def toM : KExp → MExp
  | lit k => .lit k
  | op o a b => .app2 o.name o.f a.toM b.toM
  | succ a => .succ a.toM
  | zero => .zero
  | _ => .zero

theorem toM_toExpr : ∀ {k : KExp}, k.IsM → k.toM.toExpr = k.toExpr
  | lit _, _ | zero, _ => rfl
  | op _ a b, ⟨ha, hb⟩ => by simp only [toM, MExp.toExpr, toExpr, toM_toExpr ha, toM_toExpr hb]
  | succ a, ha => by simp only [toM, MExp.toExpr, toExpr, toM_toExpr (k := a) ha]

theorem toM_toLB : ∀ {k : KExp}, k.IsM → k.toM.toN.toLB = k.toLB
  | lit k, hk => by simp only [toM, MExp.toN, NExp.toLB, toLB, litN_small hk]
  | zero, _ => rfl
  | op _ a b, ⟨ha, hb⟩ => by
    simp only [toM, MExp.toN, NExp.toLB, toLB, toM_toLB ha, toM_toLB hb]
  | succ a, ha => by
    simp only [toM, MExp.toN, succE, NExp.toLB, toLB, toM_toLB (k := a) ha]

theorem IsM.sc : ∀ {k : KExp}, k.IsM → k.Sc 0
  | lit _, _ | zero, _ => trivial
  | op _ _ _, ⟨ha, hb⟩ => ⟨IsM.sc ha, IsM.sc hb⟩
  | succ a, ha => IsM.sc (k := a) ha

theorem IsM.lits : ∀ {k : KExp}, k.IsM → k.toM.toN.Lits
  | lit _, hk => hk
  | zero, _ => (show (0 : Nat) ≤ machineMaxLiteral by decide)
  | op _ _ _, ⟨ha, hb⟩ => ⟨IsM.lits ha, IsM.lits hb⟩
  | succ a, ha => ⟨IsM.lits (k := a) ha, show (1 : Nat) ≤ machineMaxLiteral by decide⟩

theorem axs_of_toM {lenv : GlobalDeclarations} :
    ∀ {k : KExp}, k.IsM → k.toM.toN.Axs lenv → k.Axs (ρOf lenv)
  | lit _, hk, _ => .inl hk
  | zero, _, _ => trivial
  | op _ _ _, ⟨ha, hb⟩, ⟨h1, h2, h3⟩ => ⟨h1, axs_of_toM ha h2, axs_of_toM hb h3⟩
  | succ a, ha, ⟨h1, h2, _⟩ => ⟨h1, axs_of_toM (k := a) ha h2⟩

end KExp

/-- **The open step with `Nat.succ` and `Nat.zero`**: for an expression of literals up to the
bound, kernel-accelerated operations, `Nat.succ` and `Nat.zero`, `MachineHyp` holds when the
declarations declare `Nat` with its constructors as Lean does and give the operations their types
(`run_mexp`). -/
theorem machineHyp_mexp {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {k : KExp} (hk : k.IsM) (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩)
    (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none)
    (hax : k.toM.OpsAx decls) (hem : k.toM.Emit ⟨decls, view⟩ cfg)
    (hfuel : k.toM.need ≤ travFuel) : MachineHyp view cfg decls k := by
  obtain ⟨st', hrun, H, _, hr⟩ := run_mexp (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hN hcfg rfl hAdd k.toM hk.lits hax hem travFuel hfuel {} natInv_empty
  refine ⟨⟨st'.gdecls, st'.inlinings, ?_, KExp.axs_of_toM hk (NExp.Reg.axs H.ax hr)⟩⟩
  unfold erasePure
  rw [← KExp.toM_toExpr hk, ← KExp.toM_toLB hk, hrun]
  rfl

/-! ## The open step with one `Nat.casesOn` -/

/-- `CaseEnv` from `Nat.sub`, `Nat.beq` axioms and `Bool` as `register_inductive` emits it. -/
theorem caseEnv_of {lenv : GlobalDeclarations} (hsub : IsAx lenv ``Nat.sub)
    (hbeq : IsAx lenv ``Nat.beq) (hb : lookupInd lenv boolInd = some (mibBool, boolBody)) :
    CaseEnv (ρOf lenv) := by
  refine ⟨rfl, rfl, hsub, hbeq, fun b => ?_⟩
  cases b
  · refine ⟨⟨"Bool.false", 0⟩, ?_, rfl⟩
    unfold ctorIsPropParsDecl lookupCtor
    show Option.map _ (lookupInd lenv boolInd >>= _) = _
    rw [hb]
    rfl
  · refine ⟨⟨"Bool.true", 0⟩, ?_, rfl⟩
    unfold ctorIsPropParsDecl lookupCtor
    show Option.map _ (lookupInd lenv boolInd >>= _) = _
    rw [hb]
    rfl

namespace KExp

/-- Literals up to the bound, the variable `0` and operations: a successor arm over its own
variable. -/
def IsV : KExp → Prop
  | lit k => k ≤ machineMaxLiteral
  | var i => i = 0
  | op _ a b => IsV a ∧ IsV b
  | _ => False

/-- The expression of `VExp` with the same Lean form under the binder. -/
def toV : KExp → VExp
  | lit k => .lit k
  | var _ => .var
  | op o a b => .app2 o.name o.f a.toV b.toV
  | _ => .lit 0

theorem toV_toExprB : ∀ {k : KExp}, k.IsV → k.toV.toExprB = k.toExpr
  | lit _, _ => rfl
  | var i, hi => by simp only [IsV] at hi; subst hi; rfl
  | op _ a b, ⟨ha, hb⟩ => by
    simp only [toV, VExp.toExprB, toExpr, toV_toExprB (k := a) ha, toV_toExprB (k := b) hb]

theorem toV_toLB : ∀ {k : KExp}, k.IsV → k.toV.toLB (.bvar 0) = k.toLB
  | lit k, hk => by simp only [toV, VExp.toLB, toLB, litN_small hk, NExp.toLB]
  | var i, hi => by simp only [IsV] at hi; subst hi; rfl
  | op _ a b, ⟨ha, hb⟩ => by
    simp only [toV, VExp.toLB, toLB, toV_toLB (k := a) ha, toV_toLB (k := b) hb]

theorem IsV.sc : ∀ {k : KExp}, k.IsV → k.Sc 1
  | lit _, _ => trivial
  | var i, hi => by simp only [IsV] at hi; subst hi; simp [Sc]
  | op _ a b, ⟨ha, hb⟩ => ⟨IsV.sc (k := a) ha, IsV.sc (k := b) hb⟩

theorem IsV.frag : ∀ {k : KExp}, k.IsV → k.toV.Frag
  | lit _, hk => hk
  | var _, _ => trivial
  | op o a b, ⟨ha, hb⟩ => ⟨KOp.rnat o, IsV.frag (k := a) ha, IsV.frag (k := b) hb⟩

theorem axs_of_toV {lenv : GlobalDeclarations} :
    ∀ {k : KExp}, k.IsV → k.toV.Axs lenv → k.Axs (ρOf lenv)
  | lit _, hk, _ => .inl hk
  | var _, _, _ => trivial
  | op _ a b, ⟨ha, hb⟩, ⟨h1, h2, h3⟩ => ⟨h1, axs_of_toV (k := a) ha h2, axs_of_toV (k := b) hb h3⟩

theorem IsM.frag : ∀ {k : KExp}, k.IsM → k.toM.toN.Frag
  | lit _, hk => hk
  | zero, _ => (show (0 : Nat) ≤ machineMaxLiteral by decide)
  | op o a b, ⟨ha, hb⟩ => ⟨KOp.rnat o, IsM.frag (k := a) ha, IsM.frag (k := b) hb⟩
  | succ a, ha => ⟨RNat_add, IsM.frag (k := a) ha, show (1 : Nat) ≤ machineMaxLiteral by decide⟩

end KExp

/-- **The open step with one `Nat.casesOn`**: `Nat.casesOn (motive := fun _ => Nat) d z
(fun m => b)` with `d`, `z` of literals, operations, `Nat.succ`, `Nat.zero`, and `b` of
literals, operations and `m` (`run_casesV`). -/
theorem machineHyp_cases {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {d z b : KExp} (hd : d.IsM) (hz : z.IsM) (hb : b.IsV)
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hC : NatCasesDecls decls)
    (hBo : BoolCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none)
    (hSub : OpEmit ⟨decls, view⟩ cfg ``Nat.sub ∧ view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy decls ``Nat.sub nat2Ty)
    (hBeq : OpEmit ⟨decls, view⟩ cfg ``Nat.beq ∧ view.inlineAttr? ``Nat.beq = none)
    (hBeqT : OpTy decls ``Nat.beq cmpTy)
    (hax : d.toM.OpsAx decls ∧ z.toM.OpsAx decls ∧ b.toV.OpsAx decls)
    (hem : d.toM.Emit ⟨decls, view⟩ cfg ∧ z.toM.Emit ⟨decls, view⟩ cfg ∧
      b.toV.Emit ⟨decls, view⟩ cfg)
    (hfuel : d.toM.need + 4 ≤ travFuel ∧ z.toM.need + 5 ≤ travFuel ∧ b.toV.need + 9 ≤ travFuel) :
    MachineHyp view cfg decls (.cases d z b) := by
  obtain ⟨g, hg⟩ : ∃ g, travFuel = g + 15 := ⟨travFuel - 15, by decide⟩
  obtain ⟨st', ps', hrun, H, rd, rz, rB, rs, rb, hbo⟩ := run_casesV (pc := ⟨decls, view⟩)
    (tc := { «config» := cfg }) (ps := {}) (st := {}) hD hN hC hBo hcfg rfl hAdd hSub hSubT hBeq
    hBeqT d.toM z.toM b.toV ⟨hd.lits, hz.lits⟩ hb.frag hax hem g
    ⟨by omega, by omega, by omega⟩ natInv_empty
  have hsub : IsAx st'.gdecls ``Nat.sub := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp rs
    obtain ⟨rfl, hl⟩ := H.ax.reg _ kn hk
    exact hl
  have hbeq : IsAx st'.gdecls ``Nat.beq := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp rb
    obtain ⟨rfl, hl⟩ := H.ax.reg _ kn hk
    exact hl
  refine ⟨⟨st'.gdecls, st'.inlinings, ?_, caseEnv_of hsub hbeq hbo,
    KExp.axs_of_toM hd (NExp.Reg.axs H.ax rd), KExp.axs_of_toM hz (NExp.Reg.axs H.ax rz),
    KExp.axs_of_toV hb (VExp.Reg.axs H.ax rB)⟩⟩
  have he : (KExp.cases d z b).toExpr = casesE d.toM.toExpr z.toM.toExpr (lamM b.toV.toExprB) := by
    simp only [KExp.toExpr, KExp.toM_toExpr hd, KExp.toM_toExpr hz, KExp.toV_toExprB hb]
    rfl
  have hl : (KExp.cases d z b).toLB = casesTV d.toM.toN.toLB z.toM.toN.toLB b.toV := by
    simp only [KExp.toLB, KExp.toM_toLB hd, KExp.toM_toLB hz, casesTV, casesT',
      KExp.toV_toLB hb]
  unfold erasePure
  rw [he, hl, hg, hrun]
  rfl

end AsmNat.Machine
