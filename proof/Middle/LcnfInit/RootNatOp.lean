import LcnfProof.Init.NatAddVal
import LcnfProof.Init.HOpInv

/-!
# Binary `Nat` operations as values

At the `init` stage the instances of `-` and `%` on `Nat` store the global functions `Nat.sub`,
`Nat.mod` in a constructor, as the instance of `+` stores `Nat.add` (the LCNF front,
`LcnfProof/Init/NatAddVal.lean`). `lrel_natAdd` relates `.fn Nat.add []` to the constant `Nat.add`
by `LRel` at `nat ⇒ nat ⇒ nat`, under `AddSem` (the kernel's `Nat.add` on numerals) and the
unbounded builtins (`Prog.withNat`). The proof uses of `Nat.add` only `AddSem`, its δ-unfolding to
two leading λs, and the two applications of the builtin; `OpSem` states `AddSem` for any binary
operation `op` with meaning `f`, and `lrel_natOp` is `lrel_natAdd` for every such operation. The
builtin's applications hold for `Nat.sub` and `Nat.mod` with `-` and `%` (`withNat_sub_app`,
`withNat_mod_app`), so `lrel_natSub` and `lrel_natMod` remain conditional on `OpSem` only.

`OpSem` of `Nat.sub` is proved from the kernel's definitions in `RootNatSub.lean` (through
the pre-definition, `opSem_sub_of_env`) and `RootNatSubB.lean` (through `Nat.brecOn`,
`opSem_sub_of_brec`, which discharges the premise of `lrel_natSub` and `hsub_opSem`:
`lrel_natSub_of_brec`, `hsub_of_brec`). What is not proved: `OpSem` for `Nat.mod`. `AddSem` is
decided by `natAddEnvB` (the pre-definition of `Nat.add` and its matcher) or `brecEnvB`. `Nat.sub`
has the shape of `Nat.add` (`Nat.brecOn` on the second argument) with `Nat.pred` in the successor
case; `Nat.mod` is a matcher over `Nat.modCore` (`dite` on `Nat.decLt`, and `Nat.modCore.go` by
structural recursion on a fuel argument); no decider exists for it, and `OpSem` is a named
hypothesis of the instances of `Nat.mod`. The derived rule of `Nat.sub` (`builtinRule_sub`) is the
forward direction (some value agrees with `m - n`); `OpSem` is the inverse (every value does), and
no determinism theorem of `SrcEval` connects the two.

Under `OpSem`: the `let` of the constant (`nat_op_value`, `nat_sub_value`, `nat_mod_value`), and
the kernel terms `a - b`, `a % b` through their instance chains (`hsub_opSem`, `hmod_opSem`, with
`natHOp_inv` under the decided `hOpEnvB`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace Middle.LcnfInit.RootNatOp

open LcnfProof LcnfProof.Keq LcnfProof.Init LcnfProof.Init.CloRel

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- A binary operation `op` on `Nat` in the kernel semantics: the arguments of an application
evaluate, and on numbers the value is related to `f m n` (`AddSem` for `op`). -/
def OpSem (σ : EvalEnv) (C : Expr → Expr → Prop) (op : Name) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b v, SrcEval σ C (mkAppN (.const op []) [a, b].toArray) v →
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      ∀ m n, VRel σ va (.nat m) → VRel σ vb (.nat n) → VRel σ v (.nat (f m n))

/-- `AddSem` is `OpSem` of `Nat.add` and `+`. -/
theorem opSem_add : AddSem σ C ↔ OpSem σ C ``Nat.add (· + ·) := Iff.rfl

/-- **A binary operation on `Nat` as a value** (`lrel_natAdd` for every operation whose builtin
applies as `f` and whose kernel semantics is `OpSem`). -/
theorem lrel_natOp {P : Prog} {op : Name} {f : Nat → Nat → Nat} (hO : OpSem σ C op f)
    (hp1 : ∀ m, applyVal P.withNat 1 (.fn op []) [.nat m] = .ok (.fn op [.nat m]))
    (hp2 : ∀ m n, applyVal P.withNat 2 (.fn op [.nat m]) [.nat n] = .ok (.nat (f m n)))
    {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? op = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) :
    LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (.const op []) (.fn op []) := by
  intro x u hx ⟨hxv, hxt⟩ v hev _
  cases hxt with
  | nat m =>
  -- the kernel: `op x` evaluates to the λ `betaN E [x]`
  have hev1 : SrcEval σ C (mkAppN (.const op []) ([x] : List Expr).toArray) v := hev
  obtain ⟨vs, hl, hargs, hb⟩ := DeltaInv.srcEval_unfold_spine_inv hu [x] v
    (by rw [List.length_singleton]; omega) hev1
  obtain ⟨x', rfl⟩ : ∃ x', vs = [x'] := by
    match vs, hl with
    | [x'], _ => exact ⟨x', rfl⟩
  have hxx : x' = x := by
    cases hx with | mk _ hfix _ => exact hfix x' (hargs 0 x x' rfl rfl)
  subst hxx
  obtain ⟨n1, A1, b1, bi1, hbe⟩ :=
    DeltaInv.betaN_lam [x'] (Pure.instLevels ci.levelParams [] e) (by simp; omega)
  rw [hbe] at hb
  have hv := Keq.srcEval_lam_inv hb
  subst hv
  refine ⟨1, .fn op [.nat m], hp1 m, ?_⟩
  intro y u' hy ⟨hyv, hyt⟩ v' hev' _
  cases hyt with
  | nat n =>
  obtain ⟨y', hy', hbody⟩ := Keq.srcEval_app_lam_inv hev'
  have hyy : y' = y := by
    cases hy with | mk _ hfix _ => exact hfix y' hy'
  subst hyy
  -- the kernel: `op x y` evaluates to `v'`
  have hfull : SrcEval σ C (mkAppN (.const op []) ([x', y'] : List Expr).toArray) v' := by
    refine DeltaFwd.srcEval_unfold_spine hu [x', y'] [x', y'] v' (by simp; omega) rfl ?_ ?_
    · intro i a w ha hw
      cases i with
      | zero => simp at ha hw; subst ha hw; exact SrcSelf.srcEval_self (hargs 0 x' x' rfl rfl)
      | succ i =>
        cases i with
        | zero => simp at ha hw; subst ha hw; exact hy'
        | succ i => simp at ha
    · rw [show ([x', y'] : List Expr) = [x'] ++ [y'] from rfl,
        DeltaInv.betaN_append [x'] [y'] _ (by simp; omega), hbe]
      simpa [betaN, DeltaInv.betaN_nil'] using hbody
  obtain ⟨va, vb, hva, hvb, hvr⟩ := hO x' y' v' hfull
  have hva' : va = x' := by cases hx with | mk _ hfix _ => exact hfix va hva
  have hvb' : vb = y' := by cases hy with | mk _ hfix _ => exact hfix vb hvb
  subst hva' hvb'
  exact ⟨2, .nat (f m n), hp2 m n, hvr m n hxv hyv, .nat _⟩

/-! ## The builtins `Nat.sub` and `Nat.mod` of `Prog.withNat` -/

theorem withNat_sub_app1 {P : Prog} (hd : P.decl? ``Nat.sub = none) (m : Nat) :
    applyVal P.withNat 1 (.fn ``Nat.sub []) [.nat m] = .ok (.fn ``Nat.sub [.nat m]) := by
  simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2]

theorem withNat_sub_app2 {P : Prog} (hd : P.decl? ``Nat.sub = none) (m n : Nat) :
    applyVal P.withNat 2 (.fn ``Nat.sub [.nat m]) [.nat n] = .ok (.nat (m - n)) := by
  simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2, Res.ofOption, bind, Res.bind]

theorem withNat_mod_app1 {P : Prog} (hd : P.decl? ``Nat.mod = none) (m : Nat) :
    applyVal P.withNat 1 (.fn ``Nat.mod []) [.nat m] = .ok (.fn ``Nat.mod [.nat m]) := by
  simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2]

theorem withNat_mod_app2 {P : Prog} (hd : P.decl? ``Nat.mod = none) (m n : Nat) :
    applyVal P.withNat 2 (.fn ``Nat.mod [.nat m]) [.nat n] = .ok (.nat (m % n)) := by
  simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2, Res.ofOption, bind, Res.bind]

/-- **`Nat.sub` as a value**, under `OpSem` of `Nat.sub` and `-`. -/
theorem lrel_natSub {P : Prog} (hd : P.decl? ``Nat.sub = none) (hO : OpSem σ C ``Nat.sub (· - ·))
    {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? ``Nat.sub = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) :
    LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (.const ``Nat.sub []) (.fn ``Nat.sub []) :=
  lrel_natOp hO (withNat_sub_app1 hd) (withNat_sub_app2 hd) hu h2

/-- **`Nat.mod` as a value**, under `OpSem` of `Nat.mod` and `%`. -/
theorem lrel_natMod {P : Prog} (hd : P.decl? ``Nat.mod = none) (hO : OpSem σ C ``Nat.mod (· % ·))
    {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? ``Nat.mod = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) :
    LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (.const ``Nat.mod []) (.fn ``Nat.mod []) :=
  lrel_natOp hO (withNat_mod_app1 hd) (withNat_mod_app2 hd) hu h2

/-- `lrel_natOp` gives `lrel_natAdd` back. -/
theorem lrel_natAdd' {P : Prog} (hd : P.decl? ``Nat.add = none) (hA : AddSem σ C)
    {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? ``Nat.add = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) :
    LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (.const ``Nat.add []) (.fn ``Nat.add []) :=
  lrel_natOp (opSem_add.mp hA)
    (fun m => by simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2])
    (fun m n => by
      simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2, Res.ofOption, bind,
        Res.bind])
    hu h2

/-! ## `let a := op`: the global function as a value

`lrel_natAdd_unfold` and `nat_add_value` of the LCNF front for every operation of `lrel_natOp`: the
relation at the δ-unfolding of the constant, and the `let` of the constant in LCNF code, whose
run-time value is `.fn op []` and whose kernel value is the unfolding. -/

/-- `lrel_natOp` at the δ-unfolding of `op` (the kernel value of the constant). -/
theorem lrel_natOp_unfold {P : Prog} {op : Name} {f : Nat → Nat → Nat} (hO : OpSem σ C op f)
    (hp1 : ∀ m, applyVal P.withNat 1 (.fn op []) [.nat m] = .ok (.fn op [.nat m]))
    (hp2 : ∀ m n, applyVal P.withNat 2 (.fn op [.nat m]) [.nat n] = .ok (.nat (f m n)))
    {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? op = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) :
    LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (Pure.instLevels ci.levelParams [] e) (.fn op []) := by
  intro x u hx hxu v hev hvr
  obtain ⟨n1, A1, b1, bi1, hE⟩ : ∃ n1 A1 b1 bi1,
      Pure.instLevels ci.levelParams [] e = .lam n1 A1 b1 bi1 := by
    cases h : Pure.instLevels ci.levelParams [] e with
    | lam => exact ⟨_, _, _, _, rfl⟩
    | _ => rw [h] at h2; simp [lamArity] at h2
  rw [hE] at hev
  obtain ⟨x', hx', hb⟩ := Keq.srcEval_app_lam_inv hev
  have hc1 : SrcEval σ C (.app (.const op []) x) v := by
    have := DeltaFwd.srcEval_unfold_spine (C := C) (us := []) hu [x] [x'] v
      (by rw [List.length_singleton]; omega) rfl
      (fun i a w ha hw => by
        cases i with
        | zero => simp at ha hw; subst ha hw; exact hx'
        | succ i => simp at ha)
      (by rw [hE]; simpa [betaN, DeltaInv.betaN_nil'] using hb)
    exact this
  exact lrel_natOp hO hp1 hp2 hu h2 x u hx hxu v hc1 hvr

/-- **`let a := op`**: a binary operation on `Nat` as a value, related at `nat ⇒ nat ⇒ nat` to the
kernel value of the constant (`nat_add_value` for every operation of `lrel_natOp`). -/
theorem nat_op_value {P : Prog} {op : Name} {f : Nat → Nat → Nat} (hc : P.ctor? op = none)
    (hd : P.decl? op = none) (hO : OpSem σ C op f)
    (hp1 : ∀ m, applyVal P.withNat 1 (.fn op []) [.nat m] = .ok (.fn op [.nat m]))
    (hp2 : ∀ m n, applyVal P.withNat 2 (.fn op [.nat m]) [.nat n] = .ok (.nat (f m n)))
    {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? op = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) {v : Expr}
    (hev : SrcEval σ C (.const op []) v) (ρ : Env) :
    (∃ n T b bi, v = .lam n T b bi) ∧
      evalLet P.withNat 2 ρ (.const op [] #[]) = .ok (.fn op []) ∧
      LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
        v (.fn op []) := by
  obtain ⟨n1, A1, b1, bi1, hE⟩ : ∃ n1 A1 b1 bi1,
      Pure.instLevels ci.levelParams [] e = .lam n1 A1 b1 bi1 := by
    cases h : Pure.instLevels ci.levelParams [] e with
    | lam => exact ⟨_, _, _, _, rfl⟩
    | _ => rw [h] at h2; simp [lamArity] at h2
  have hv : v = Pure.instLevels ci.levelParams [] e := by
    have := DeltaInv.srcEval_unfold_spine_inv (C := C) (us := []) hu [] v (by simp) (by exact hev)
    obtain ⟨vs, hl, -, hb⟩ := this
    match vs, hl with
    | [], _ =>
      rw [DeltaInv.betaN_nil', hE] at hb
      rw [hE]; exact Keq.srcEval_lam_inv hb
  subst hv
  refine ⟨⟨n1, A1, b1, bi1, hE⟩, ?_, lrel_natOp_unfold hO hp1 hp2 hu h2⟩
  simp [evalLet, argVals, Prog.withNat, hc, hd, applyVal, bind, Res.bind, pure]

/-- **`let a := Nat.sub`**, under `OpSem` of `Nat.sub` and `-`. -/
theorem nat_sub_value {P : Prog} (hc : P.ctor? ``Nat.sub = none) (hd : P.decl? ``Nat.sub = none)
    (hO : OpSem σ C ``Nat.sub (· - ·)) {ci : ConstantInfo} {e : Expr}
    (hu : σ.unfold? ``Nat.sub = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) {v : Expr}
    (hev : SrcEval σ C (.const ``Nat.sub []) v) (ρ : Env) :
    (∃ n T b bi, v = .lam n T b bi) ∧
      evalLet P.withNat 2 ρ (.const ``Nat.sub [] #[]) = .ok (.fn ``Nat.sub []) ∧
      LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
        v (.fn ``Nat.sub []) :=
  nat_op_value hc hd hO (withNat_sub_app1 hd) (withNat_sub_app2 hd) hu h2 hev ρ

/-- **`let a := Nat.mod`**, under `OpSem` of `Nat.mod` and `%`. -/
theorem nat_mod_value {P : Prog} (hc : P.ctor? ``Nat.mod = none) (hd : P.decl? ``Nat.mod = none)
    (hO : OpSem σ C ``Nat.mod (· % ·)) {ci : ConstantInfo} {e : Expr}
    (hu : σ.unfold? ``Nat.mod = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) {v : Expr}
    (hev : SrcEval σ C (.const ``Nat.mod []) v) (ρ : Env) :
    (∃ n T b bi, v = .lam n T b bi) ∧
      evalLet P.withNat 2 ρ (.const ``Nat.mod [] #[]) = .ok (.fn ``Nat.mod []) ∧
      LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
        v (.fn ``Nat.mod []) :=
  nat_op_value hc hd hO (withNat_mod_app1 hd) (withNat_mod_app2 hd) hu h2 hev ρ

/-! ## The instance chains of `-` and `%`

`natHOp_inv` reduces every value of the kernel term `@HOp.hOp Nat Nat Nat
(@instHOp Nat instOpNat) a b` to a value of `Nat.op a b`, under `HOpEnv` (decided by `hOpEnvB`).
With `OpSem` of `Nat.op` the kernel term of `a - b` (`a % b`) has the semantics of `-` (`%`). -/

open LcnfProof.Init.HOpInv in
/-- **`OpSem` through an instance chain**: the kernel term of `a ∘ b` for an operation of `Ops`
(`@HOp.hOp Nat Nat Nat (@instHOp Nat instOpNat) a b`) has the semantics `OpSem` of `Nat.op`. -/
theorem hop_opSem {o : Ops} {f : Nat → Nat → Nat} (hσ : HOpEnv o σ) (hO : OpSem σ C o.fn f)
    {a b v : Expr}
    (h : SrcEval σ C (.app (.app (mkAppN (.const o.hopF [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const o.instH [.zero]) [natC, .const o.instN []].toArray].toArray)
      a) b) v) :
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      ∀ m n, VRel σ va (.nat m) → VRel σ vb (.nat n) → VRel σ v (.nat (f m n)) :=
  hO a b v (natHOp_inv hσ h)

open LcnfProof.Init.HOpInv in
/-- **`a - b` on `Nat` in the kernel**, under `hOpEnvB subOps` and `OpSem` of `Nat.sub`. -/
theorem hsub_opSem (hB : hOpEnvB subOps σ = true) (hO : OpSem σ C ``Nat.sub (· - ·))
    {a b v : Expr}
    (h : SrcEval σ C (.app (.app (mkAppN (.const ``HSub.hSub [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const ``instHSub [.zero]) [natC, .const ``instSubNat []].toArray].toArray)
      a) b) v) :
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      ∀ m n, VRel σ va (.nat m) → VRel σ vb (.nat n) → VRel σ v (.nat (m - n)) :=
  hop_opSem (o := subOps) (hOpEnv_of_B hB) hO h

open LcnfProof.Init.HOpInv in
/-- **`a % b` on `Nat` in the kernel**, under `hOpEnvB modOps` and `OpSem` of `Nat.mod`. -/
theorem hmod_opSem (hB : hOpEnvB modOps σ = true) (hO : OpSem σ C ``Nat.mod (· % ·))
    {a b v : Expr}
    (h : SrcEval σ C (.app (.app (mkAppN (.const ``HMod.hMod [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const ``instHMod [.zero]) [natC, .const ``Nat.instMod []].toArray].toArray)
      a) b) v) :
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      ∀ m n, VRel σ va (.nat m) → VRel σ vb (.nat n) → VRel σ v (.nat (m % n)) :=
  hop_opSem (o := modOps) (hOpEnv_of_B hB) hO h

end Middle.LcnfInit.RootNatOp
