import LcnfProof.Init.CloRel
import LcnfProof.Init.DeltaInv
import LcnfProof.Init.DeltaFwd
import LcnfProof.Keq.NatExt
import LcnfProof.Init.SrcSelf

/-!
# `Nat.add` as a value

The `init`-stage instance of `+` on `Nat` stores `Nat.add` itself in a constructor
(`instAddNat := let a := Nat.add; Add.mk ◾ a`): a global function used as a value, `.fn Nat.add []`
at run time, the constant `Nat.add` in the kernel. With the unbounded builtins (`Prog.withNat`,
`Keq/NatExt.lean`) the two are related by `LRel` at `nat ⇒ nat ⇒ nat` (`lrel_natAdd`), when the
kernel unfolds `Nat.add` by δ to a term with two leading λs and `AddSem` holds (the premise of
`VConv.natAdd`, decided by `natAddEnvB` or `brecEnvB`). With the 63-bit builtins of the program the
relation would fail on sums from `2 ^ 63`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.NatAddVal

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **`Nat.add` as a value.** -/
theorem lrel_natAdd {P : Prog} (hd : P.decl? ``Nat.add = none) (hA : AddSem σ C)
    {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? ``Nat.add = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) :
    LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (.const ``Nat.add []) (.fn ``Nat.add []) := by
  intro x u hx ⟨hxv, hxt⟩ v hev _
  cases hxt with
  | nat m =>
  -- the kernel: `Nat.add x` evaluates to the λ `betaN E [x]`
  have hev1 : SrcEval σ C (mkAppN (.const ``Nat.add []) ([x] : List Expr).toArray) v := hev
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
  refine ⟨1, .fn ``Nat.add [.nat m], ?_, ?_⟩
  · simp [applyVal, Prog.withNat, natPrimsInf, hd, natPrims, nat2]
  intro y u' hy ⟨hyv, hyt⟩ v' hev' _
  cases hyt with
  | nat n =>
  obtain ⟨y', hy', hbody⟩ := Keq.srcEval_app_lam_inv hev'
  have hyy : y' = y := by
    cases hy with | mk _ hfix _ => exact hfix y' hy'
  subst hyy
  -- the kernel: `Nat.add x y` evaluates to `v'`
  have hfull : SrcEval σ C (mkAppN (.const ``Nat.add []) ([x', y'] : List Expr).toArray) v' := by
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
  obtain ⟨va, vb, hva, hvb, hvr⟩ := hA x' y' v' hfull
  have hva' : va = x' := by cases hx with | mk _ hfix _ => exact hfix va hva
  have hvb' : vb = y' := by cases hy with | mk _ hfix _ => exact hfix vb hvb
  subst hva' hvb'
  refine ⟨2, .nat (m + n), ?_, hvr m n hxv hyv, .nat _⟩
  simp [applyVal, Prog.withNat, natPrimsInf, hd, natPrims, nat2, Res.ofOption, bind, Res.bind]

/-- `lrel_natAdd` at the δ-unfolding of `Nat.add` (the kernel value of the constant). -/
theorem lrel_natAdd_unfold {P : Prog} (hd : P.decl? ``Nat.add = none) (hA : AddSem σ C)
    {ci : ConstantInfo} {e : Expr}
    (hu : σ.unfold? ``Nat.add = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) :
    LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (Pure.instLevels ci.levelParams [] e) (.fn ``Nat.add []) := by
  intro x u hx hxu v hev hvr
  obtain ⟨n1, A1, b1, bi1, hE⟩ : ∃ n1 A1 b1 bi1,
      Pure.instLevels ci.levelParams [] e = .lam n1 A1 b1 bi1 := by
    cases h : Pure.instLevels ci.levelParams [] e with
    | lam => exact ⟨_, _, _, _, rfl⟩
    | _ => rw [h] at h2; simp [lamArity] at h2
  rw [hE] at hev
  obtain ⟨x', hx', hb⟩ := Keq.srcEval_app_lam_inv hev
  have hc1 : SrcEval σ C (.app (.const ``Nat.add []) x) v := by
    have := DeltaFwd.srcEval_unfold_spine (C := C) (us := []) hu [x] [x'] v
      (by rw [List.length_singleton]; omega) rfl
      (fun i a w ha hw => by
        cases i with
        | zero => simp at ha hw; subst ha hw; exact hx'
        | succ i => simp at ha)
      (by rw [hE]; simpa [betaN, DeltaInv.betaN_nil'] using hb)
    exact this
  exact lrel_natAdd hd hA hu h2 x u hx hxu v hc1 hvr

/-- **`let a := Nat.add`**: the global function as a value, related at `nat ⇒ nat ⇒ nat` to the
kernel value of the constant. -/
theorem nat_add_value {P : Prog} (hc : P.ctor? ``Nat.add = none) (hd : P.decl? ``Nat.add = none)
    (hA : AddSem σ C) {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? ``Nat.add = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) {v : Expr}
    (hev : SrcEval σ C (.const ``Nat.add []) v) (ρ : Env) :
    (∃ n T b bi, v = .lam n T b bi) ∧
      evalLet P.withNat 2 ρ (.const ``Nat.add [] #[]) = .ok (.fn ``Nat.add []) ∧
      LRel σ C P.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
        v (.fn ``Nat.add []) := by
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
  refine ⟨⟨n1, A1, b1, bi1, hE⟩, ?_, lrel_natAdd_unfold hd hA hu h2⟩
  simp [evalLet, argVals, Prog.withNat, hc, hd, applyVal, bind, Res.bind, pure]

/-- The value of a constant `c` that unfolds to a λ with at least two leading binders has at least
two leading binders (the arity `KVal` records at `nat ⇒ nat ⇒ nat`). -/
theorem const_lamArity {c : Name} {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? c = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) {v : Expr}
    (hev : SrcEval σ C (.const c []) v) : 2 ≤ lamArity v := by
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
  exact h2

/-- The value of `Nat.add` has at least two leading binders. -/
theorem nat_add_lamArity {ci : ConstantInfo} {e : Expr} (hu : σ.unfold? ``Nat.add = some (ci, e))
    (h2 : 2 ≤ lamArity (Pure.instLevels ci.levelParams [] e)) {v : Expr}
    (hev : SrcEval σ C (.const ``Nat.add []) v) : 2 ≤ lamArity v :=
  const_lamArity hu h2 hev

end LcnfProof.Init.NatAddVal
