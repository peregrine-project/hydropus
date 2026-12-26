import Middle.Typed.Infer
import Middle.Typed.PRec

/-!
# Closed heads in the source evaluation

`srcH σ h = some c`: the closed term `h`, applied to two terms that evaluate to literals, evaluates to the
result of the operation `c`, when `c` is in the table `opTab` (`srcH_sound`; it also asks `BoolDecl σ`). Three shapes:

* `h` evaluates to the constant `c` (`Nat.add`, `Add.add Nat instAddNat`);
* `h` evaluates to `fun a b => g a b` with such a `g` (`+`, `-`, `*`, `/`, `%` through `instHAdd` and the
  like);
* `h` evaluates to `fun a b => decide (a = b)` with the instance `Nat.decEq` (`==`).

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.Partial EraseProof.Machine EraseProof.Nest
open Middle.ComposeK.Iface15 Pipeline Pipeline.Spec AsmNat

namespace Middle.Typed

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- No spine with this head is short. -/
def noSpecB (σ : EvalEnv) (h : Lean.Expr) : Bool :=
  match h.getAppFn with
  | .const c _ => (specialArity σ c).isNone
  | _ => true

theorem noSpec_app {h : Lean.Expr} (hs : noSpecB σ h = true) (a : Lean.Expr) :
    noSpecB σ (.app h a) = true := hs

theorem not_short_noSpec {h : Lean.Expr} (hs : noSpecB σ h = true) (a : Lean.Expr) :
    ¬ ShortSpine σ (.app h a) := by
  rintro ⟨c, us, ar, h1, h2, -⟩
  unfold noSpecB at hs
  rw [show h.getAppFn = .const c us from h1] at hs
  simp [h2] at hs

theorem ev_run {n : Nat} {e v : Lean.Expr} (h : evalMA σ noOrc n e = some v) : SrcEvalMA σ C e v :=
  evalMA_sound σ noOrc C (fun _ _ _ _ _ _ h => nomatch h) n e v h

/-! ## The head evaluates to a constant of the table -/

/-- The constant, without universe levels, that the head evaluates to. -/
def srcOp (σ : EvalEnv) (h : Lean.Expr) : Option Name :=
  if noSpecB σ h then
    match evalMA σ noOrc 40 h with
    | some (.const c us) => if us = List.nil ∧ headFreeB σ c = true then some c else none
    | _ => none
  else none

theorem srcOp_sound {h a b : Lean.Expr} {c : Name} {op : NatOp} {x y : Nat} {v : Lean.Expr}
    (hh : srcOp σ h = some c) (hop : kernelOp? c = some op) (h2 : op.ar = 2)
    (ea : SrcEvalMA σ C a (.lit (.natVal x))) (eb : SrcEvalMA σ C b (.lit (.natVal y)))
    (hv : resExprA σ c List.nil (x :: y :: List.nil) (op.f (x :: y :: List.nil)) = some v) :
    SrcEvalMA σ C (.app (.app h a) b) v := by
  unfold srcOp at hh
  split at hh
  · rename_i hs
    split at hh
    · rename_i c' us he
      split at hh
      · rename_i hc
        cases hh
        obtain ⟨rfl, hf⟩ := hc
        have e1 : SrcEvalMA σ C (.app h a) (.app (.const c List.nil) (.lit (.natVal x))) := by
          refine .appCong (not_short_noSpec hs a) ?_ (ev_run he)
            (not_blocksCong_of_headFree (c := c) (us := List.nil) rfl hf) ea
          rintro ⟨c', us', as, op', he', hop', hlen⟩
          have he2 : (Lean.Expr.lit (.natVal x) :: List.nil).foldl Lean.Expr.app (.const c List.nil) =
              as.foldl Lean.Expr.app (.const c' us') := he'.trans (EraseProof.mkAppN_eq_foldl _ _)
          obtain ⟨rfl, -, rfl⟩ := EraseProof.foldl_app_const_inj he2
          rw [hop] at hop'
          cases hop'
          rw [h2] at hlen
          simp at hlen
        exact .kernelOpApp (ys := x :: List.nil) (us := List.nil) (not_short_noSpec (noSpec_app hs a) b)
          hop h2.symm e1 eb hv
      · cases hh
    · cases hh
  · cases hh

/-! ## Two β steps -/

/-- An application of a function value of two arguments. -/
theorem beta2 {h a b a' b' F v : Lean.Expr} {n₁ n₂ : Name} {T₁ T₂ : Lean.Expr} {i₁ i₂ : BinderInfo}
    (hs : noSpecB σ h = true) (eh : SrcEvalMA σ C h (.lam n₁ T₁ (.lam n₂ T₂ F i₂) i₁))
    (ea : SrcEvalMA σ C a a') (eb : SrcEvalMA σ C b b')
    (ev : SrcEvalMA σ C ((F.instantiate1' a' 1).instantiate1' b') v) :
    SrcEvalMA σ C (.app (.app h a) b) v :=
  .beta (n := n₂) (A := T₂.instantiate1' a') (bi := i₂) (not_short_noSpec (noSpec_app hs a) b)
    (.beta (not_short_noSpec hs a) eh ea (.atom trivial)) eb ev

/-! ## `==` through `Nat.decEq` -/

/-- The environment evaluates `decide (a = b)` with an instance that evaluates to `Nat.decEq`. -/
def decideOKB (σ : EvalEnv) (us : List Level) : Bool :=
  (match evalMA σ noOrc 5 (.const ``Decidable.decide us) with
    | some (.lam _ _ (.lam _ _ (.proj S 0 (.bvar 0)) _) _) => S == ``Decidable
    | _ => false) &&
  noSpecB σ (.const ``Decidable.decide us) && noSpecB σ (.const ``Eq List.nil) && headFreeB σ ``Eq &&
    decDeclB σ ⟨``Nat.decEq, ``Eq, List.nil⟩

theorem lit_inst (l : Literal) (a : Lean.Expr) (d : Nat) : (Lean.Expr.lit l).instantiate1' a d = .lit l :=
  (closedE6_lit l).1 a d

theorem ev_eqProp (hd : decDeclB σ ⟨``Nat.decEq, ``Eq, List.nil⟩ = true)
    (hs : noSpecB σ (.const ``Eq List.nil) = true) (hf : headFreeB σ ``Eq = true) (us : List Level)
    (x y : Nat) :
    SrcEvalMA σ C (.app (.app (.app (.const ``Eq us) (.const ``Nat List.nil)) (.lit (.natVal x)))
      (.lit (.natVal y))) (.app (.app (.app (.const ``Eq us) (.const ``Nat List.nil)) (.lit (.natVal x)))
      (.lit (.natVal y))) := by
  obtain ⟨-, -, -, hN, hE⟩ := decDeclB_spec hd
  have hk : ∀ e : Lean.Expr, e.getAppFn = .const ``Eq us → ¬ KernelFull e := by
    rintro e he ⟨c, us', as, op, rfl, hop, -⟩
    rw [EraseProof.Nest.getAppFn_mkAppN_const'] at he
    cases he
    revert hop
    have : kernelOp? ``Eq = none := by decide
    simp [this]
  have hs' : noSpecB σ (.const ``Eq us) = true := hs
  have hb : ∀ e : Lean.Expr, e.getAppFn = .const ``Eq us → ¬ BlocksCong σ e := fun e he =>
    not_blocksCong_of_headFree he hf
  refine .appCong (not_short_noSpec (h := .app (.app _ _) _) hs' _) (hk _ rfl) ?_ (hb _ rfl) .lit
  refine .appCong (not_short_noSpec (h := .app _ _) hs' _) (hk _ rfl) ?_ (hb _ rfl) .lit
  exact .appCong (not_short_noSpec hs' _) (hk _ rfl) (.constAtom hE) (hb _ rfl) (.constAtom hN)

theorem decV_closed (x y : Nat) (b : Bool) : ClosedE6 (decV ``Nat.decEq x y b) :=
  lbnd_closed ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, by cases b <;> trivial⟩,
    ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- The value of a comparison evaluates to itself. -/
theorem ev_decV (hBD : BoolDecl σ) (hd : decDeclB σ ⟨``Nat.decEq, ``Eq, List.nil⟩ = true)
    (hs : noSpecB σ (.const ``Eq List.nil) = true) (hf : headFreeB σ ``Eq = true) (x y : Nat) :
    SrcEvalMA σ C (decV ``Nat.decEq x y (x == y)) (decV ``Nat.decEq x y (x == y)) := by
  obtain ⟨-, -, ⟨cv, c1, c2, c3, c4, c5⟩, -⟩ := decDeclB_spec hd
  have e0 : SrcEvalMA σ C (decApp ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal y)))
      (decV ``Nat.decEq x y (x == y)) := by
    refine .kernelOp (op := opDecEq) (xs := x :: y :: List.nil) (by rfl) rfl rfl (fun i a k h1 h2 => ?_) ?_
    · match i with
      | 0 => simp at h1 h2; subst h1 h2; exact .lit
      | 1 => simp at h1 h2; subst h1 h2; exact .lit
      | _ + 2 => simp at h1
    · show decVal σ ``Nat.decEq List.nil (x :: y :: List.nil) (x == y) = _
      have hdo : decOp? ``Nat.decEq = some ⟨``Nat.decEq, ``Eq, List.nil⟩ := by rfl
      simp only [decVal, hdo, hd, ite_true]
  have e1 : SrcEvalMA σ C (decPf ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal y)))
      (decPf ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal y))) :=
    .proj (fs := boolE (x == y) :: decPf ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal y)) ::
        List.nil) e0 ⟨``Decidable.intro, List.nil, cv,
          decProp ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)) :: List.nil,
          c1, c2, c3, by simp [c4], by simp [c5], rfl⟩ rfl
  have eb : SrcEvalMA σ C (boolE (x == y)) (boolE (x == y)) := by
    cases x == y
    · exact (boolVal hBD false List.nil).2.1
    · exact (boolVal hBD true List.nil).2.1
  let as : List Lean.Expr := decProp ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal (x + 1)))
    (.lit (.natVal y)) :: boolE (x == y) :: decPf ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal y)) ::
    List.nil
  refine SrcEvalMA.ctor (us := List.nil) (as := as) (vs := as) c1 (by rw [c2]; decide)
    (by simp [as, c4, c5]) rfl (fun i a v h1 h2 => ?_)
  simp only [as] at h1 h2
  match i with
  | 0 => simp at h1 h2; subst h1 h2; exact ev_eqProp hd hs hf _ x y
  | 1 => simp at h1 h2; subst h1 h2; exact eb
  | 2 => simp at h1 h2; subst h1 h2; exact e1
  | _ + 3 => simp at h1

/-- `decide (x = y)` on literals, with an instance that evaluates to `Nat.decEq`. -/
theorem ev_decide (hBD : BoolDecl σ) {us ls : List Level} {d : Lean.Expr} (hok : decideOKB σ us = true)
    (hd : srcOp σ d = some ``Nat.decEq) (x y : Nat) :
    SrcEvalMA σ C (.app (.app (.const ``Decidable.decide us)
      (.app (.app (.app (.const ``Eq ls) (.const ``Nat List.nil)) (.lit (.natVal x))) (.lit (.natVal y))))
      (.app (.app d (.lit (.natVal x))) (.lit (.natVal y)))) (boolE (x == y)) := by
  unfold decideOKB at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  · split at h1
    · rename_i n₁ T₁ n₂ T₂ S i₂ i₁ he
      obtain rfl := eq_of_beq h1
      have ei : SrcEvalMA σ C (.app (.app d (.lit (.natVal x))) (.lit (.natVal y)))
          (decV ``Nat.decEq x y (x == y)) := by
        refine srcOp_sound hd (op := opDecEq) (by rfl) rfl .lit .lit ?_
        show decVal σ ``Nat.decEq List.nil (x :: y :: List.nil) (x == y) = _
        have hdo : decOp? ``Nat.decEq = some ⟨``Nat.decEq, ``Eq, List.nil⟩ := by rfl
        simp only [decVal, hdo, h5, ite_true]
      refine beta2 h2 (ev_run he) (ev_eqProp h5 h3 h4 ls x y) ei ?_
      have hl : ((Lean.Expr.proj ``Decidable 0 (.bvar 0)).instantiate1'
          (.app (.app (.app (.const ``Eq ls) (.const ``Nat List.nil)) (.lit (.natVal x)))
            (.lit (.natVal y))) 1).instantiate1' (decV ``Nat.decEq x y (x == y)) =
          .proj ``Decidable 0 (decV ``Nat.decEq x y (x == y)) := by
        show Lean.Expr.proj ``Decidable 0 ((decV ``Nat.decEq x y (x == y)).liftLooseBVars' 0 0) = _
        rw [(decV_closed x y (x == y)).2 0 0]
      rw [hl]
      obtain ⟨-, -, ⟨cv, c1, c2, c3, c4, c5⟩, -⟩ := decDeclB_spec h5
      refine .proj (fs := boolE (x == y) :: decPf ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal y)) ::
        List.nil) (ev_decV hBD h5 h3 h4 x y) ⟨``Decidable.intro, List.nil, cv,
          decProp ``Nat.decEq (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)) :: List.nil,
          c1, c2, c3, by simp [c4], by simp [c5], rfl⟩ rfl
    · cases h1

/-! ## The check of a head -/

/-- **The operation that a closed head computes.** -/
def srcH (σ : EvalEnv) (h : Lean.Expr) : Option Name :=
  match srcOp σ h with
  | some c => some c
  | none =>
    if noSpecB σ h then
      match evalMA σ noOrc 40 h with
      | some (.lam _ _ (.lam _ _ (.app (.app g (.bvar 1)) (.bvar 0)) _) _) =>
        if lbndB 0 g then srcOp σ g else none
      | some (.lam _ _ (.lam _ _ (.app (.app (.const D us)
          (.app (.app (.app (.const Q _) (.const N ns)) (.bvar 1)) (.bvar 0)))
          (.app (.app d (.bvar 1)) (.bvar 0))) _) _) =>
        if D = ``Decidable.decide ∧ Q = ``Eq ∧ N = ``Nat ∧ ns = List.nil ∧ lbndB 0 d = true ∧
          decideOKB σ us = true ∧ srcOp σ d = some ``Nat.decEq then some ``Nat.beq else none
      | _ => none
    else none

/-- The source value of a result of an operation of `PRec.lean`. -/
def ResV : NatRes → Lean.Expr → Prop
  | .nat n, v => v = .lit (.natVal n)
  | .bool b, v => v = .const (bName b) List.nil
  | .dec _, _ => False

theorem resV_of {c : Name} {xs : List Nat} {t : PR} {r : OpRes} (x y : Nat) :
    ∃ v, ResV (resOf t r x y) v ∧ resExprA σ c List.nil xs (resOf t r x y) = some v := by
  cases r with
  | nat => exact ⟨_, rfl, rfl⟩
  | bool =>
    refine ⟨_, rfl, ?_⟩
    simp only [resOf, resExprA, resExpr]
    cases t.den (y :: x :: List.nil) == 0 <;> rfl

theorem inst_two {g : Lean.Expr} (hg : ClosedE6 g) (x y : Nat) :
    (((Lean.Expr.app (.app g (.bvar 1)) (.bvar 0)).instantiate1' (.lit (.natVal x)) 1).instantiate1'
      (.lit (.natVal y))) = .app (.app g (.lit (.natVal x))) (.lit (.natVal y)) := by
  show Lean.Expr.app (.app ((g.instantiate1' _ 1).instantiate1' _ 0) (.lit _)) (.lit _) = _
  rw [hg.1, hg.1]

/-- **A checked head computes its operation on arguments that evaluate to literals.** -/
theorem srcH_sound (hBD : BoolDecl σ) {h : Lean.Expr} {c : Name} {t : PR} {r : OpRes}
    (hh : srcH σ h = some c) (hc : opPR c = some (t, r)) {a b : Lean.Expr} {x y : Nat}
    (ea : SrcEvalMA σ C a (.lit (.natVal x))) (eb : SrcEvalMA σ C b (.lit (.natVal y))) :
    ∃ v, ResV (resOf t r x y) v ∧ SrcEvalMA σ C (.app (.app h a) b) v := by
  obtain ⟨-, op, hop, har, hf⟩ := opPR_spec hc
  obtain ⟨v, hv, hr⟩ := resV_of (σ := σ) (c := c) (xs := x :: y :: List.nil) (t := t) (r := r) x y
  rw [← hf] at hr
  refine ⟨v, hv, ?_⟩
  unfold srcH at hh
  split at hh
  · rename_i c' h1
    cases hh
    exact srcOp_sound h1 hop har ea eb hr
  · split at hh
    · rename_i hs
      split at hh
      · rename_i he
        split at hh
        · rename_i hg
          refine beta2 hs (ev_run he) ea eb ?_
          rw [inst_two (lbnd_closed (lbnd_of_B hg))]
          exact srcOp_sound hh hop har .lit .lit hr
        · cases hh
      · rename_i D us Q ls N ns d i₂ i₁ he
        split at hh
        · rename_i hg
          obtain ⟨rfl, rfl, rfl, rfl, hd, hok, ho⟩ := hg
          cases hh
          refine beta2 hs (ev_run he) ea eb ?_
          have hdc := lbnd_closed (lbnd_of_B hd)
          have hk : kernelOp? ``Nat.beq = some opBeq := by rfl
          rw [hk] at hop
          cases hop
          have hv' : v = boolE (x == y) := by
            simp only [opBeq, op2, resExprA, resExpr, Option.some.injEq] at hr
            exact hr.symm
          rw [hv']
          have e := ev_decide (C := C) (ls := ls) hBD hok ho x y
          have hi : ((d.instantiate1' (.lit (.natVal x)) 1).instantiate1' (.lit (.natVal y)) 0) = d := by
            rw [hdc.1, hdc.1]
          rw [← hi] at e
          exact e
        · cases hh
      · cases hh
    · cases hh

end Middle.Typed
