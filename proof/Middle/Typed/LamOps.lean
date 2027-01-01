import Middle.Typed.Connect
import Middle.Typed.PRec

/-!
# λ□ terms that compute the operations of the kernel table

The models' erasure `erS` has no clause for `Nat.add` and the other operations of the table. Here 14 of them
(`opTab`; not `Nat.log2` and the three `Decidable` comparisons) get a closed λ□ term over the constructors and
the recursor of `Nat` (`recHN`), a primitive recursive definition that computes the operation (`PRec.lean`). It is
not the erasure of Lean's own definition.

* `PR.lb`: the λ□ term of a primitive recursive definition;
* `PR.ev`: **it evaluates to the value of the definition**, one induction for all definitions;
* `opLam t r`: the λ□ function of an operation with the definition `t`; `opLam_ev`: it computes the operation.

Only the recursor of `Nat` is used, so the operations with a number as result need no `Bool` in the λ□
environment. Counterpart: none.
-/

open Lean hiding Level
open EraseProof AsmNat Pipeline.Spec
open EraseProof.Partial hiding substl_app substl_lambda
open NaturalModel.SetModel.Real (RParams Final Ev substl_closed substl_app substl_lambda substl_bvar substl1
  csubst_substl1 evalHyps_holds)
open NaturalModel.Struct3.NatI (iidN recHN fixN fnN)
open LM.Glue (lbNum)

namespace Middle.Typed

/-- The λ□ term of a definition. -/
def PR.lb : PR → LBTerm
  | .var i => .bvar i
  | .zero => .construct iidN 0 List.nil
  | .succ a => .app (.construct iidN 1 List.nil) (lb a)
  | .prec z s m => .app (.app (.app recHN (lb z)) (.lambda .anon (.lambda .anon (lb s)))) (lb m)
  | .call f a b => .app (.app (.lambda .anon (.lambda .anon (lb f))) (lb a)) (lb b)

theorem PR.lb_closed : ∀ (t : PR) {k : Nat}, t.bnd k = true → closedn k t.lb = true
  | .var i, k, h => by simpa [lb, closedn, bnd] using h
  | .zero, _, _ => rfl
  | .succ a, k, h => by
    simp only [lb, closedn, Bool.and_eq_true]
    exact ⟨rfl, lb_closed a h⟩
  | .prec z s m, k, h => by
    simp only [bnd, Bool.and_eq_true] at h
    simp only [lb, closedn, Bool.and_eq_true]
    exact ⟨⟨⟨TargetLift.closedn_mono _ 0 k rfl (Nat.zero_le _), lb_closed z h.1.1⟩, lb_closed s h.1.2⟩,
      lb_closed m h.2⟩
  | .call f a b, k, h => by
    simp only [bnd, Bool.and_eq_true] at h
    simp only [lb, closedn, Bool.and_eq_true]
    exact ⟨⟨TargetLift.closedn_mono _ 2 (k + 2) (lb_closed f h.1.1) (by omega), lb_closed a h.1.2⟩,
      lb_closed b h.2⟩

section
variable {fb : Bool} {ρ : RParams}

/-- The λ□ values of an environment of numbers. -/
abbrev nums (γ : List Nat) : List LBTerm := γ.map lbNum

theorem nums_closed (γ : List Nat) : ∀ t ∈ nums γ, closedn 0 t = true := by
  intro t ht
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 ht
  exact lbNum_closed n

/-- **β for two arguments** at closed values. -/
theorem ev_beta2 {δ : List LBTerm} (hδ : ∀ t ∈ δ, closedn 0 t = true) {b f a a' x y r : LBTerm}
    (hf : Ev ρ f (substl δ (.lambda .anon (.lambda .anon b)))) (hx : closedn 0 x = true)
    (hy : closedn 0 y = true) (ex : Ev ρ a x) (ey : Ev ρ a' y) (h : Ev ρ (substl (y :: x :: δ) b) r) :
    Ev ρ (.app (.app f a) a') r := by
  have hδ' : ∀ t ∈ x :: δ, closedn 0 t = true := List.forall_mem_cons.2 ⟨hx, hδ⟩
  rw [substl_lambda] at hf
  refine NaturalModel.SetModel.Real.Ev.beta (na := .anon) (b := substl1 (x :: δ) b)
    (NaturalModel.SetModel.Real.Ev.beta hf ex ?_) ey ?_
  · rw [csubst_substl1 hx δ _ hδ, substl_lambda]
    exact .atom rfl
  · rw [csubst_substl1 hy (x :: δ) _ hδ']
    exact h

/-- **The λ□ recursor on a numeral** when the step computes: the value of the recursion. -/
theorem ev_rec (hL : LamOK fb ρ) {sv : LBTerm} (hs : closedn 0 sv = true) {g : Nat → Nat → Nat} {a : Nat}
    (hstep : ∀ n r, Ev ρ (.app (.app sv (lbNum n)) (lbNum r)) (lbNum (g n r))) :
    ∀ n, Ev ρ (.app (fnN (lbNum a) sv) (lbNum n)) (lbNum (iterN a g n)) := by
  have hzc := lbNum_closed a
  intro n
  induction n with
  | zero => exact hL.fnN_zero hzc hs (hL.numF a)
  | succ n ih =>
    refine hL.fnN_succ hzc hs (hL.numF n) (lbNum_closed n) ?_
    obtain ⟨p, q, e1, e2, e3⟩ := (evalHyps_holds.appSplit _ _ _).1 (hstep n (iterN a g n))
    obtain rfl := (hL.numF _).2 _ e2
    exact (evalHyps_holds.appSplit _ _ _).2 ⟨p, _, e1, hL.fixN_app hzc hs (.atom rfl) (hL.num n) ih, e3⟩

/-- **The λ□ term of a definition evaluates to its value.** -/
theorem PR.ev (hL : LamOK fb ρ) : ∀ (t : PR) (γ : List Nat), t.bnd γ.length = true →
    Ev ρ (substl (nums γ) t.lb) (lbNum (t.den γ))
  | .var i, γ, h => by
    have hi : i < γ.length := of_decide_eq_true h
    have hi' : i < (nums γ).length := by simpa using hi
    show Ev ρ (substl (nums γ) (.bvar i)) _
    rw [substl_bvar _ _ (nums_closed γ) hi']
    simp only [List.getElem_map, den, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
    exact hL.num _
  | .zero, γ, _ => by
    show Ev ρ (substl (nums γ) (.construct iidN 0 List.nil)) _
    rw [substl_closed _ _ rfl]
    exact hL.c0
  | .succ a, γ, h => by
    show Ev ρ (substl (nums γ) (.app (.construct iidN 1 List.nil) a.lb)) _
    rw [substl_app, substl_closed _ _ rfl]
    exact hL.c1 (PR.ev hL a γ h)
  | .prec z s m, γ, h => by
    simp only [bnd, Bool.and_eq_true] at h
    have ez := PR.ev hL z γ h.1.1
    have em := PR.ev hL m γ h.2
    have hγ := nums_closed γ
    have hsc : closedn 0 (substl (nums γ) (.lambda .anon (.lambda .anon s.lb))) = true := by
      refine TargetLift.closedn_substl _ _ 0 hγ ?_
      simpa [closedn] using lb_closed s h.1.2
    have hsv : Ev ρ (substl (nums γ) (.lambda .anon (.lambda .anon s.lb)))
        (substl (nums γ) (.lambda .anon (.lambda .anon s.lb))) := by
      rw [substl_lambda]; exact .atom rfl
    show Ev ρ (substl (nums γ) (.app (.app (.app recHN z.lb) (.lambda .anon (.lambda .anon s.lb))) m.lb)) _
    rw [substl_app, substl_app, substl_app, substl_closed _ _ (rfl : closedn 0 recHN = true)]
    refine hL.fixN_app (lbNum_closed _) hsc (hL.head (lbNum_closed _) hsc ez hsv) em ?_
    exact ev_rec hL hsc (g := fun n r => s.den (r :: n :: γ)) (fun n r =>
      ev_beta2 hγ hsv (lbNum_closed n) (lbNum_closed r) (hL.num n) (hL.num r)
        (PR.ev hL s (r :: n :: γ) h.1.2)) _
  | .call f a b, γ, h => by
    simp only [bnd, Bool.and_eq_true] at h
    have hfc : closedn 0 (.lambda .anon (.lambda .anon f.lb)) = true := by
      simpa [closedn] using lb_closed f h.1.1
    show Ev ρ (substl (nums γ) (.app (.app (.lambda .anon (.lambda .anon f.lb)) a.lb) b.lb)) _
    rw [substl_app, substl_app, substl_closed _ _ hfc]
    exact ev_beta2 (δ := List.nil) (by simp) (.atom rfl) (lbNum_closed _) (lbNum_closed _)
      (PR.ev hL a γ h.1.2) (PR.ev hL b γ h.2) (PR.ev hL f (b.den γ :: a.den γ :: List.nil) h.1.1)

end

/-! ## The operations -/

/-- The λ□ test for zero: `rec true (fun _ _ => false) m`. -/
def isZeroL (m : LBTerm) : LBTerm :=
  .app (.app (.app recHN (lbBool true)) (.lambda .anon (.lambda .anon (lbBool false)))) m

/-- The body of the λ□ term of an operation, in the two arguments. -/
def opBody (t : PR) : OpRes → LBTerm
  | .nat => t.lb
  | .bool => isZeroL t.lb

/-- **The λ□ term of an operation**: a closed function of two arguments. -/
def opLam (t : PR) (r : OpRes) : LBTerm := .lambda .anon (.lambda .anon (opBody t r))

/-- The λ□ value of a result. -/
def resL : NatRes → LBTerm
  | .nat n => lbNum n
  | .bool b => lbBool b
  | .dec b => lbBool b

theorem opLam_closed {t : PR} (h : t.bnd 2 = true) (r : OpRes) : closedn 0 (opLam t r) = true := by
  have := PR.lb_closed t h
  cases r with
  | nat => simpa [opLam, opBody, closedn] using this
  | bool =>
    simp only [opLam, opBody, isZeroL, closedn, Bool.and_eq_true]
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, this⟩

section
variable {fb : Bool} {ρ : RParams}

theorem ev_isZero (hL : LamOK fb ρ) (hb : fb = true) {m : LBTerm} {n : Nat} (hm : Ev ρ m (lbNum n)) :
    Ev ρ (isZeroL m) (lbBool (n == 0)) := by
  have hT : Final ρ (lbBool true) :=
    ⟨hL.bool hb true, fun _ hw => NaturalModel.SetModel.Real.Ev.det hw (hL.bool hb true)⟩
  have hs : closedn 0 (.lambda .anon (.lambda .anon (lbBool false))) = true := rfl
  refine hL.fixN_app (zv := lbBool true) rfl hs (hL.head rfl hs hT.1 (.atom rfl)) hm ?_
  have key : ∀ n, Ev ρ (.app (fnN (lbBool true) (.lambda .anon (.lambda .anon (lbBool false)))) (lbNum n))
      (lbBool (n == 0)) := by
    intro n
    induction n with
    | zero => exact hL.fnN_zero rfl hs hT
    | succ n ih =>
      refine hL.fnN_succ rfl hs (hL.numF n) (lbNum_closed n) ?_
      exact ev_beta2 (δ := List.nil) (by simp) (.atom rfl) (lbNum_closed n) (y := lbBool (n == 0)) rfl
        (hL.num n) (hL.fixN_app rfl hs (.atom rfl) (hL.num n) ih) (hL.bool hb false)
  exact key n

/-- **The λ□ term of an operation computes it on numerals.** A comparison needs the truth values in the λ□
environment. -/
theorem opLam_ev (hL : LamOK fb ρ) {t : PR} (h : t.bnd 2 = true) {r : OpRes} (hb : r = .bool → fb = true)
    (x y : Nat) : Ev ρ (.app (.app (opLam t r) (lbNum x)) (lbNum y)) (resL (resOf t r x y)) := by
  have e := PR.ev hL t (y :: x :: List.nil) h
  refine ev_beta2 (δ := List.nil) (by simp) (.atom rfl) (lbNum_closed x) (lbNum_closed y) (hL.num x)
    (hL.num y) ?_
  cases r with
  | nat => exact e
  | bool =>
    show Ev ρ (substl _ (isZeroL t.lb)) _
    unfold isZeroL
    rw [substl_app, substl_app, substl_app, substl_closed _ recHN rfl, substl_closed _ (lbBool true) rfl,
      substl_closed _ (.lambda .anon (.lambda .anon (lbBool false))) rfl]
    exact ev_isZero hL (hb rfl) e

end

end Middle.Typed
