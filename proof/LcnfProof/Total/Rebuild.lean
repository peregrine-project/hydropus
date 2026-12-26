import Lean.Expr

/-!
# A size of kernel values for recursion on rebuilt constructors

The recursion hypothesis of the simulation (`RecHyp`, `LcnfProof/Keq/SimRec.lean`) bounds the
kernel values of the variables of a recursion context by `sizeOf`, and a recursive call
(`VConv.recCall`) must pass a value of `sizeOf` below the bound. The function
`isSorted (x :: y :: rest) := … isSorted (y :: rest)` recurses, at the base phase, on the
discriminant `tail` of an inner `cases` (`isSorted tail.4`), while its kernel code rebuilds
`@List.cons Nat y rest`. The field value of `tail` is `@List.cons T' y rest` with the type argument
`T'` of the value, and `sizeOf (@List.cons Nat y rest)` is not bounded by
`sizeOf (@List.cons T' y rest)` for every `T'` (`sizeOf` counts the names; `sizeOf_rebuild_not_le`
with `T' = Sort 0`).

`vsz` is a size that gives `0` to constants, sorts and variables (names and levels are not
counted) and `n + 1` to the literal `n`. It has the three properties the simulation needs:

* the arguments of an application spine are smaller (`vsz_lt_mkAppN`), so the fields of a
  constructor value are smaller than the value (`RecHyp.ext_fields`);
* the predecessor of a number is smaller (`vsz_lit_pred_lt`, `vsz_lt_app`), as for `natCases`;
* a constructor rebuilt from the fields of a value with constant type arguments is not larger than
  the value (`vsz_rebuild_le`), so a recursive call on it respects the bound of the value
  (`vsz_rebuild_lt`).

The integration into `RecHyp`, a rule for the recursive call on a rebuilt constructor and its
decision in `chk` are not done.
-/

open Lean

namespace LcnfProof.Total

/-- The size of a kernel term with constants, sorts and variables of size `0`. -/
def vsz : Expr → Nat
  | .app f a => vsz f + vsz a + 1
  | .lit (.natVal n) => n + 1
  | .lam _ t b _ => vsz t + vsz b + 1
  | .forallE _ t b _ => vsz t + vsz b + 1
  | .letE _ t v b _ => vsz t + vsz v + vsz b + 1
  | .mdata _ e => vsz e + 1
  | .proj _ _ e => vsz e + 1
  | _ => 0

@[simp] theorem vsz_app (f a : Expr) : vsz (.app f a) = vsz f + vsz a + 1 := rfl
@[simp] theorem vsz_const (c : Name) (us : List Level) : vsz (.const c us) = 0 := rfl

/-- The size of the arguments of a spine. -/
def vszArgs : List Expr → Nat
  | [] => 0
  | a :: as => vsz a + 1 + vszArgs as

theorem mkAppN_cons (f a : Expr) (as : List Expr) :
    mkAppN f (a :: as).toArray = mkAppN (.app f a) as.toArray := by
  simp [mkAppN]; rfl

theorem vsz_mkAppN : ∀ (as : List Expr) (f : Expr), vsz (mkAppN f as.toArray) = vsz f + vszArgs as
  | [], f => by simp [mkAppN, vszArgs]
  | a :: as, f => by
    rw [mkAppN_cons, vsz_mkAppN as, vsz_app, vszArgs]; omega

theorem vszArgs_append (as bs : List Expr) : vszArgs (as ++ bs) = vszArgs as + vszArgs bs := by
  induction as with
  | nil => simp [vszArgs]
  | cons a as ih => simp only [List.cons_append, vszArgs, ih]; omega

theorem vsz_lt_vszArgs : ∀ {as : List Expr} {a : Expr}, a ∈ as → vsz a < vszArgs as
  | b :: bs, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [vszArgs]; omega
    · have := vsz_lt_vszArgs h; simp only [vszArgs]; omega

/-- **The arguments of a spine are smaller than the spine.** -/
theorem vsz_lt_mkAppN (f : Expr) {as : List Expr} {a : Expr} (h : a ∈ as) :
    vsz a < vsz (mkAppN f as.toArray) := by
  rw [vsz_mkAppN]; have := vsz_lt_vszArgs h; omega

/-- The argument of an application is smaller (`Nat.succ a` and `a`). -/
theorem vsz_lt_app (f a : Expr) : vsz a < vsz (.app f a) := by simp; omega

/-- The predecessor of a literal is smaller. -/
theorem vsz_lit_pred_lt (k : Nat) : vsz (.lit (.natVal k)) < vsz (.lit (.natVal (k + 1))) := by
  simp [vsz]

/-- Arguments of size `0`, no more of them than of other arguments: the spine is not larger. -/
theorem vszArgs_le_of_zero : ∀ {ps qs : List Expr}, (∀ p ∈ ps, vsz p = 0) →
    ps.length ≤ qs.length → vszArgs ps ≤ vszArgs qs
  | [], qs, _, _ => by simp [vszArgs]
  | p :: ps, q :: qs, h0, hl => by
    have hp := h0 p (by simp)
    have := vszArgs_le_of_zero (ps := ps) (qs := qs) (fun r hr => h0 r (by simp [hr]))
      (by simpa using hl)
    simp only [vszArgs, hp]; omega
  | _ :: _, [], _, hl => by simp at hl

/-- **A constructor rebuilt from the fields of a value is not larger than the value**, when the
rebuilt type arguments have size `0` (constants, such as `Nat`) and are not more numerous: the
head constant, its levels and the type arguments of the value do not matter. -/
theorem vsz_rebuild_le (c k : Name) (us us' : List Level) {ps ps' : List Expr} (fs : List Expr)
    (h0 : ∀ p ∈ ps, vsz p = 0) (hl : ps.length ≤ ps'.length) :
    vsz (mkAppN (.const c us) (ps ++ fs).toArray) ≤ vsz (mkAppN (.const k us') (ps' ++ fs).toArray) := by
  rw [vsz_mkAppN, vsz_mkAppN, vszArgs_append, vszArgs_append, vsz_const, vsz_const]
  have := vszArgs_le_of_zero (qs := ps') h0 hl
  omega

/-- **The bound of a recursive call on a rebuilt constructor**: if the value of the discriminant
is below the bound `B`, so is the constructor rebuilt from its fields with constant type
arguments (as `List.cons Nat y rest` from the value `List.cons T' y rest` of `tail`). -/
theorem vsz_rebuild_lt {B : Nat} (c k : Name) (us us' : List Level) {ps ps' : List Expr}
    (fs : List Expr) (h0 : ∀ p ∈ ps, vsz p = 0) (hl : ps.length ≤ ps'.length)
    (hB : vsz (mkAppN (.const k us') (ps' ++ fs).toArray) < B) :
    vsz (mkAppN (.const c us) (ps ++ fs).toArray) < B :=
  Nat.lt_of_le_of_lt (vsz_rebuild_le c k us us' fs h0 hl) hB

/-- The rebuilt `List.cons Nat y rest` and the value `List.cons T' y rest`, for any `T'`. -/
theorem vsz_cons_rebuild (us us' : List Level) (T' y rest : Expr) :
    vsz (mkAppN (.const ``List.cons us) #[.const ``Nat [], y, rest]) ≤
      vsz (mkAppN (.const ``List.cons us') #[T', y, rest]) :=
  vsz_rebuild_le (ps := [.const ``Nat []]) (ps' := [T']) ``List.cons ``List.cons us us' [y, rest]
    (by simp) (by simp)

/-- `sizeOf` has no such bound: with the type argument `Sort 0` in the value, the rebuilt
`List.cons Nat y rest` is larger than the value (the kernel semantics is untyped, so the type
argument of a value is any term). -/
theorem sizeOf_rebuild_not_le :
    ¬ sizeOf (mkAppN (.const ``List.cons [.zero]) #[.const ``Nat [], .lit (.natVal 0),
        .const ``List.nil [.zero]]) ≤
      sizeOf (mkAppN (.const ``List.cons [.zero]) #[.sort .zero, .lit (.natVal 0),
        .const ``List.nil [.zero]]) := by
  decide

end LcnfProof.Total
