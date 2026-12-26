import Middle.Typed.HeadSrc

/-!
# `<` and `≤` in the source evaluation

Lean elaborates `decide (a < b)` to `Decidable.decide (a < b) (Nat.decLt a b)` and `if a < b then t else e` to
`ite (a < b) (Nat.decLt a b) t e`; for `≤` the instance is `Nat.decLe a b`. `Nat.decLt` and `Nat.decLe` are
operations of the kernel table; on literals their value is `Decidable.intro` at the result (`decV`).

* `ev_prop`: the proposition `a < b` or `a ≤ b` evaluates to `Nat.le _ _` at literals;
* `ev_cmp`: the instance evaluates to `decV`;
* `ev_decideC`: `decide` returns the truth value;
* `ev_ite`: `ite` returns the value of the branch. It evaluates both branches: the evaluation is call by value and
  `ite` is a function (`ite` unfolds to `dite`, `dite` to `Bool.casesOn` on `decide`).

What the environment must satisfy is a check: `propOKB`, `atomHeadB` at `Nat.le`, `decHeadB`, `iteOKB`, `decDeclB` at
the comparison, and `BoolDecl σ`. `iteOKB` does not test the number of universe levels of `ite`; the type test of
`IteHead` (`CmpTr.lean`) does. Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.Partial EraseProof.Machine EraseProof.Nest
open Middle.ComposeK.Iface15 Pipeline Pipeline.Spec AsmNat

namespace Middle.Typed

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-! ## The two comparisons -/

/-- The comparisons `<` and `≤`. -/
inductive Cmp where
  | lt | le
deriving DecidableEq

/-- The operation that decides it. -/
def Cmp.nm : Cmp → Name
  | .lt => ``Nat.decLt
  | .le => ``Nat.decLe

/-- Its entry in the table of the comparisons. -/
def Cmp.o : Cmp → DecOp
  | .lt => ⟨``Nat.decLt, ``Nat.le, ``instLTNat :: ``Nat.lt :: List.nil⟩
  | .le => ⟨``Nat.decLe, ``Nat.le, ``instLENat :: List.nil⟩

/-- Its truth value. -/
def Cmp.f : Cmp → Nat → Nat → Bool
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)

/-- The value of the proposition on literals. -/
def Cmp.prop (c : Cmp) (x y : Nat) : Lean.Expr :=
  decProp c.nm (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y))

/-- The value of the instance on literals. -/
def Cmp.val (c : Cmp) (x y : Nat) : Lean.Expr := decV c.nm x y (c.f x y)

theorem Cmp.val_res {c : Cmp} (hd : decDeclB σ c.o = true) (x y : Nat) :
    ∃ op, kernelOp? c.nm = some op ∧ op.ar = 2 ∧
      resExprA σ c.nm List.nil (x :: y :: List.nil) (op.f (x :: y :: List.nil)) = some (c.val x y) := by
  cases c with
  | lt =>
    refine ⟨opDecLt, by rfl, rfl, ?_⟩
    show decVal σ ``Nat.decLt List.nil (x :: y :: List.nil) (decide (x < y)) = _
    have hdo : decOp? ``Nat.decLt = some (Cmp.o .lt) := by rfl
    simp only [decVal, hdo, hd, ite_true]
    rfl
  | le =>
    refine ⟨opDecLe, by rfl, rfl, ?_⟩
    show decVal σ ``Nat.decLe List.nil (x :: y :: List.nil) (decide (x ≤ y)) = _
    have hdo : decOp? ``Nat.decLe = some (Cmp.o .le) := by rfl
    simp only [decVal, hdo, hd, ite_true]
    rfl

theorem Cmp.prop_closed (c : Cmp) (x y : Nat) : ClosedE6 (c.prop x y) := by
  cases c <;> exact lbnd_closed ⟨⟨trivial, trivial⟩, trivial⟩

theorem Cmp.val_closed (c : Cmp) (x y : Nat) : ClosedE6 (c.val x y) := by
  cases c
  · refine lbnd_closed ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ?_⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    cases Cmp.f .lt x y <;> trivial
  · refine lbnd_closed ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ?_⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    cases Cmp.f .le x y <;> trivial

/-! ## Congruence at an atom -/

/-- A constant that is an atom of the evaluation, with no rule at its applications. -/
def atomHeadB (σ : EvalEnv) (c : Name) : Bool :=
  σ.isAtom c && headFreeB σ c && noSpecB σ (.const c List.nil) && (kernelOp? c).isNone

/-- An application of an atom evaluates its argument. -/
theorem ev_atomApp {c : Name} (h : atomHeadB σ c = true) {us : List Level} {f f' a a' : Lean.Expr}
    (hf : f.getAppFn = .const c us) (hf' : f'.getAppFn = .const c us) (ef : SrcEvalMA σ C f f')
    (ea : SrcEvalMA σ C a a') : SrcEvalMA σ C (.app f a) (.app f' a') := by
  simp only [atomHeadB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  refine .appCong (not_short_noSpec (h := f) ?_ a) ?_ ef (not_blocksCong_of_headFree hf' h.1.1.2) ea
  · have := h.1.2
    unfold noSpecB at this ⊢
    rw [hf]
    exact this
  · rintro ⟨c', us', as, op, he, hop, -⟩
    have h1 : (Lean.Expr.app f' a').getAppFn = .const c us := hf'
    rw [he, EraseProof.Nest.getAppFn_mkAppN_const'] at h1
    cases h1
    rw [h.2] at hop
    cases hop

theorem ev_atom {c : Name} (h : atomHeadB σ c = true) (us : List Level) :
    SrcEvalMA σ C (.const c us) (.const c us) := by
  simp only [atomHeadB, Bool.and_eq_true] at h
  exact .constAtom h.1.1.1

/-! ## The proposition -/

/-- The value of the proposition evaluates to itself. -/
theorem Cmp.prop_self (hN : atomHeadB σ ``Nat.le = true) (c : Cmp) (x y : Nat) :
    SrcEvalMA σ C (c.prop x y) (c.prop x y) := by
  cases c
  · exact ev_atomApp hN rfl rfl (ev_atomApp hN rfl rfl (ev_atom hN _) .lit) .lit
  · exact ev_atomApp hN rfl rfl (ev_atomApp hN rfl rfl (ev_atom hN _) .lit) .lit

/-- The closed term `q` is the relation of the comparison `c`. -/
def propOKB (σ : EvalEnv) (q : Lean.Expr) (c : Cmp) : Bool :=
  noSpecB σ q && atomHeadB σ ``Nat.le &&
    match c, evalMA σ noOrc 40 q with
    | .le, some (.const L us) => L == ``Nat.le && us.isEmpty
    | .lt, some (.lam _ _ (.lam _ _ (.app (.app (.const L us) (.app (.const S _) (.bvar 1)))
        (.bvar 0)) _) _) => L == ``Nat.le && us.isEmpty && S == ``Nat.succ
    | _, _ => false

/-- **The proposition evaluates to `Nat.le` at literals.** -/
theorem ev_prop {q a b : Lean.Expr} {c : Cmp} (hq : propOKB σ q c = true) {x y : Nat}
    (ea : SrcEvalMA σ C a (.lit (.natVal x))) (eb : SrcEvalMA σ C b (.lit (.natVal y))) :
    SrcEvalMA σ C (.app (.app q a) b) (c.prop x y) := by
  simp only [propOKB, Bool.and_eq_true] at hq
  obtain ⟨⟨hs, hN⟩, hq⟩ := hq
  split at hq
  · rename_i L us he
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hq
    obtain ⟨rfl, rfl⟩ := hq
    have hN' := hN
    simp only [atomHeadB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hN'
    have key : ∀ (f' a' : Lean.Expr), f'.getAppFn = .const ``Nat.le List.nil →
        ¬ KernelFull (.app f' a') := by
      rintro f' a' hf ⟨c', us', as, op, he', hop, -⟩
      have h1 : (Lean.Expr.app f' a').getAppFn = .const ``Nat.le List.nil := hf
      rw [he', EraseProof.Nest.getAppFn_mkAppN_const'] at h1
      cases h1
      rw [hN'.2] at hop
      cases hop
    refine .appCong (not_short_noSpec (noSpec_app hs a) b) (key _ _ rfl) ?_
      (not_blocksCong_of_headFree (c := ``Nat.le) (us := List.nil) rfl hN'.1.1.2) eb
    exact .appCong (not_short_noSpec hs a) (key _ _ rfl) (ev_run he)
      (not_blocksCong_of_headFree (c := ``Nat.le) (us := List.nil) rfl hN'.1.1.2) ea
  · rename_i L us S vs i₂ i₁ he
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    refine beta2 hs (ev_run he) ea eb ?_
    exact ev_atomApp hN rfl rfl (ev_atomApp hN rfl rfl (ev_atom hN _) (.natSucc .lit)) .lit
  · cases hq

/-! ## The instance -/

/-- **The instance evaluates to its value.** -/
theorem ev_cmp {c : Cmp} (hd : decDeclB σ c.o = true) {d a b : Lean.Expr} (hs : srcOp σ d = some c.nm)
    {x y : Nat} (ea : SrcEvalMA σ C a (.lit (.natVal x))) (eb : SrcEvalMA σ C b (.lit (.natVal y))) :
    SrcEvalMA σ C (.app (.app d a) b) (c.val x y) := by
  obtain ⟨op, h1, h2, h3⟩ := c.val_res hd x y
  exact srcOp_sound hs h1 h2 ea eb h3

theorem ev_boolE (hBD : BoolDecl σ) (b : Bool) : SrcEvalMA σ C (boolE b) (boolE b) := by
  cases b
  · exact (boolVal hBD false List.nil).2.1
  · exact (boolVal hBD true List.nil).2.1

/-- The value is a constructor of `Decidable` with the truth value as its first field. -/
theorem Cmp.val_ctor {c : Cmp} (hd : decDeclB σ c.o = true) (x y : Nat) :
    CtorValue σ ``Decidable (c.val x y) 0
      (boolE (c.f x y) :: decPf c.nm (.lit (.natVal x)) (.lit (.natVal y)) :: List.nil) := by
  obtain ⟨-, -, ⟨cv, c1, c2, c3, c4, c5⟩, -⟩ := decDeclB_spec hd
  exact ⟨``Decidable.intro, List.nil, cv, c.prop x y :: List.nil, c1, c2, c3, by simp [c4], by simp [c5], rfl⟩

/-- The value of a comparison evaluates to itself. -/
theorem Cmp.val_self (hBD : BoolDecl σ) (hN : atomHeadB σ ``Nat.le = true) {c : Cmp}
    (hd : decDeclB σ c.o = true) (x y : Nat) : SrcEvalMA σ C (c.val x y) (c.val x y) := by
  obtain ⟨-, -, ⟨cv, c1, c2, c3, c4, c5⟩, -⟩ := decDeclB_spec hd
  have e0 : SrcEvalMA σ C (decApp c.nm (.lit (.natVal x)) (.lit (.natVal y))) (c.val x y) := by
    obtain ⟨op, h1, h2, h3⟩ := c.val_res hd x y
    refine .kernelOp (xs := x :: y :: List.nil) h1 h2.symm rfl (fun i a k h1 h2 => ?_) h3
    match i with
    | 0 => simp at h1 h2; subst h1 h2; exact .lit
    | 1 => simp at h1 h2; subst h1 h2; exact .lit
    | _ + 2 => simp at h1
  have e1 : SrcEvalMA σ C (decPf c.nm (.lit (.natVal x)) (.lit (.natVal y)))
      (decPf c.nm (.lit (.natVal x)) (.lit (.natVal y))) := .proj e0 (c.val_ctor hd x y) rfl
  let as : List Lean.Expr := c.prop x y :: boolE (c.f x y) ::
    decPf c.nm (.lit (.natVal x)) (.lit (.natVal y)) :: List.nil
  refine SrcEvalMA.ctor (us := List.nil) (as := as) (vs := as) c1 (by rw [c2]; decide)
    (by simp [as, c4, c5]) rfl (fun i a v h1 h2 => ?_)
  simp only [as] at h1 h2
  match i with
  | 0 => simp at h1 h2; subst h1 h2; exact c.prop_self hN x y
  | 1 => simp at h1 h2; subst h1 h2; exact ev_boolE hBD _
  | 2 => simp at h1 h2; subst h1 h2; exact e1
  | _ + 3 => simp at h1

/-! ## `decide` -/

/-- `Decidable.decide` returns the first field. -/
def decHeadB (σ : EvalEnv) (us : List Level) : Bool :=
  (match evalMA σ noOrc 5 (.const ``Decidable.decide us) with
    | some (.lam _ _ (.lam _ _ (.proj S 0 (.bvar 0)) _) _) => S == ``Decidable
    | _ => false) && noSpecB σ (.const ``Decidable.decide us)

/-- **`decide` returns the truth value.** -/
theorem ev_decideC (hBD : BoolDecl σ) (hN : atomHeadB σ ``Nat.le = true) {c : Cmp}
    (hd : decDeclB σ c.o = true) {us : List Level} (hok : decHeadB σ us = true) {p p' i : Lean.Expr}
    {x y : Nat} (ep : SrcEvalMA σ C p p') (ei : SrcEvalMA σ C i (c.val x y)) :
    SrcEvalMA σ C (.app (.app (.const ``Decidable.decide us) p) i) (boolE (c.f x y)) := by
  simp only [decHeadB, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  split at h1
  · rename_i S i₂ i₁ he
    obtain rfl := eq_of_beq h1
    refine beta2 h2 (ev_run he) ep ei ?_
    have hl : ((Lean.Expr.proj ``Decidable 0 (.bvar 0)).instantiate1' p' 1).instantiate1' (c.val x y) =
        .proj ``Decidable 0 (c.val x y) := by
      show Lean.Expr.proj ``Decidable 0 ((c.val x y).liftLooseBVars' 0 0) = _
      rw [(c.val_closed x y).2 0 0]
    rw [hl]
    exact .proj (c.val_self hBD hN hd x y) (c.val_ctor hd x y) rfl
  · cases h1

/-! ## β at a function under a substitution -/

/-- **β at a λ under a substitution by closed values.** -/
theorem ev_betaL {γ : List Lean.Expr} (hc : ∀ y ∈ γ, ClosedE6 y) {h a v r T b : Lean.Expr} {n : Name}
    {bi : BinderInfo} (hs : ¬ ShortSpine σ (.app h a)) (eh : SrcEvalMA σ C h (instL γ (.lam n T b bi)))
    (ea : SrcEvalMA σ C a v) (hv : ClosedE6 v) (er : SrcEvalMA σ C (instL (v :: γ) b) r) :
    SrcEvalMA σ C (.app h a) r := by
  have hl : instL γ (.lam n T b bi) = .lam n (instL γ T) (instLd 1 γ b) bi := instLd_lam γ T b
  rw [hl] at eh
  exact .beta hs eh ea (by rw [inst_instLd_one hc hv]; exact er)

/-- A λ under a substitution is a value. -/
theorem ev_lamL (γ : List Lean.Expr) (n : Name) (T b : Lean.Expr) (bi : BinderInfo) :
    SrcEvalMA σ C (instL γ (.lam n T b bi)) (instL γ (.lam n T b bi)) := by
  have hl : instL γ (.lam n T b bi) = .lam n (instL γ T) (instLd 1 γ b) bi := instLd_lam γ T b
  rw [hl]
  exact .atom trivial

/-- **Five β steps** at closed values. -/
theorem ev_beta5 {h a₁ a₂ a₃ a₄ a₅ v₁ v₂ v₃ v₄ v₅ F r : Lean.Expr} {n₁ n₂ n₃ n₄ n₅ : Name}
    {T₁ T₂ T₃ T₄ T₅ : Lean.Expr} {i₁ i₂ i₃ i₄ i₅ : BinderInfo} (hs : noSpecB σ h = true)
    (eh : SrcEvalMA σ C h (.lam n₁ T₁ (.lam n₂ T₂ (.lam n₃ T₃ (.lam n₄ T₄ (.lam n₅ T₅ F i₅) i₄) i₃) i₂) i₁))
    (e₁ : SrcEvalMA σ C a₁ v₁) (e₂ : SrcEvalMA σ C a₂ v₂) (e₃ : SrcEvalMA σ C a₃ v₃)
    (e₄ : SrcEvalMA σ C a₄ v₄) (e₅ : SrcEvalMA σ C a₅ v₅)
    (hc : ∀ y ∈ v₅ :: v₄ :: v₃ :: v₂ :: v₁ :: List.nil, ClosedE6 y)
    (er : SrcEvalMA σ C (instL (v₅ :: v₄ :: v₃ :: v₂ :: v₁ :: List.nil) F) r) :
    SrcEvalMA σ C (.app (.app (.app (.app (.app h a₁) a₂) a₃) a₄) a₅) r := by
  simp only [List.forall_mem_cons] at hc
  obtain ⟨c₅, c₄, c₃, c₂, c₁, c₀⟩ := hc
  have s₁ := noSpec_app hs a₁
  have s₂ := noSpec_app s₁ a₂
  have s₃ := noSpec_app s₂ a₃
  have s₄ := noSpec_app s₃ a₄
  have g₁ : ∀ y ∈ v₁ :: List.nil, ClosedE6 y := List.forall_mem_cons.2 ⟨c₁, c₀⟩
  have g₂ : ∀ y ∈ v₂ :: v₁ :: List.nil, ClosedE6 y := List.forall_mem_cons.2 ⟨c₂, g₁⟩
  have g₃ : ∀ y ∈ v₃ :: v₂ :: v₁ :: List.nil, ClosedE6 y := List.forall_mem_cons.2 ⟨c₃, g₂⟩
  have g₄ : ∀ y ∈ v₄ :: v₃ :: v₂ :: v₁ :: List.nil, ClosedE6 y := List.forall_mem_cons.2 ⟨c₄, g₃⟩
  refine ev_betaL (n := n₅) (T := T₅) (bi := i₅) g₄ (not_short_noSpec s₄ a₅) ?_ e₅ c₅ er
  refine ev_betaL (n := n₄) (T := T₄) (bi := i₄) g₃ (not_short_noSpec s₃ a₄) ?_ e₄ c₄ (ev_lamL _ _ _ _ _)
  refine ev_betaL (n := n₃) (T := T₃) (bi := i₃) g₂ (not_short_noSpec s₂ a₃) ?_ e₃ c₃ (ev_lamL _ _ _ _ _)
  refine ev_betaL (n := n₂) (T := T₂) (bi := i₂) g₁ (not_short_noSpec s₁ a₂) ?_ e₂ c₂ (ev_lamL _ _ _ _ _)
  exact ev_betaL (n := n₁) (T := T₁) (bi := i₁) (γ := List.nil) (by simp) (not_short_noSpec hs a₁) eh e₁ c₁
    (ev_lamL _ _ _ _ _)

/-! ## `ite` -/

/-- `Bool.casesOn` is the recognized `casesOn` of `Bool`. -/
def boolCasesB (σ : EvalEnv) : Bool :=
  match σ.casesOn? ``Bool.casesOn with
  | some iv => iv.name == ``Bool && casesArity iv == 4 && casesMajor iv == 1 &&
      specialArity σ ``Bool.casesOn == some 4
  | none => false

/-- `dite` is `Bool.casesOn` on `decide`, applied to the proof. -/
def diteOKB (σ : EvalEnv) (us : List Level) : Bool :=
  noSpecB σ (.const ``dite us) && boolCasesB σ && atomHeadB σ ``Decidable.reflects_decide &&
    match evalMA σ noOrc 5 (.const ``dite us) with
    | some (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _
        (.app (.app (.app (.app (.app (.const K _) _) (.app (.app (.const D vs) (.bvar 3)) (.bvar 2)))
          (.bvar 0)) (.bvar 1)) (.app (.app (.const R _) (.bvar 3)) (.bvar 2))) _) _) _) _) _) =>
      K == ``Bool.casesOn && D == ``Decidable.decide && R == ``Decidable.reflects_decide && decHeadB σ vs
    | _ => false

/-- `ite` is `dite` at constant functions. -/
def iteOKB (σ : EvalEnv) (us : List Level) : Bool :=
  noSpecB σ (.const ``ite us) &&
    match evalMA σ noOrc 5 (.const ``ite us) with
    | some (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _
        (.app (.app (.app (.app (.app (.const D vs) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.lam _ T (.bvar 2) _))
          (.lam _ T' (.bvar 1) _)) _) _) _) _) _) =>
      D == ``dite && lbndB 5 T && lbndB 5 T' && diteOKB σ vs
    | _ => false

/-- `Bool.casesOn` returns the value of the branch. -/
theorem ev_boolCases (hBD : BoolDecl σ) (hK : boolCasesB σ = true) {us : List Level} {M m f t v : Lean.Expr}
    (b : Bool) (em : SrcEvalMA σ C m (boolE b)) (ev : SrcEvalMA σ C (if b then t else f) v) :
    SrcEvalMA σ C (.app (.app (.app (.app (.const ``Bool.casesOn us) M) m) f) t) v := by
  unfold boolCasesB at hK
  split at hK
  · rename_i iv hiv
    simp only [Bool.and_eq_true, beq_iff_eq] at hK
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hK
    obtain ⟨-, ⟨cf, f1, f2, f3, f4, f5⟩, ⟨ct, t1, t2, t3, t4, t5⟩⟩ := hBD
    cases b with
    | false =>
      refine .casesIota (as := M :: m :: f :: t :: List.nil) (m := m) (mv := boolE false) (i := 0)
        (fs := List.nil) (alt := f) hiv h2.symm (by rw [h3]; rfl) em ?_ (by rw [h3]; rfl) ev
      rw [h1]
      exact ⟨``Bool.false, List.nil, cf, List.nil, f1, f3, f2, f4.symm, f5.symm, rfl⟩
    | true =>
      refine .casesIota (as := M :: m :: f :: t :: List.nil) (m := m) (mv := boolE true) (i := 1)
        (fs := List.nil) (alt := t) hiv h2.symm (by rw [h3]; rfl) em ?_ (by rw [h3]; rfl) ev
      rw [h1]
      exact ⟨``Bool.true, List.nil, ct, List.nil, t1, t3, t2, t4.symm, t5.symm, rfl⟩
  · cases hK

/-- **`ite` returns the value of the branch.** -/
theorem ev_ite (hBD : BoolDecl σ) (hN : atomHeadB σ ``Nat.le = true) {c : Cmp}
    (hd : decDeclB σ c.o = true) {us : List Level} (hok : iteOKB σ us = true)
    {T p i t e tv ev : Lean.Expr} {x y : Nat} (eT : SrcEvalMA σ C T T) (cT : ClosedE6 T)
    (ep : SrcEvalMA σ C p (c.prop x y)) (ei : SrcEvalMA σ C i (c.val x y))
    (et : SrcEvalMA σ C t tv) (ct : ClosedE6 tv) (st : SrcEvalMA σ C tv tv)
    (ee : SrcEvalMA σ C e ev) (ce : ClosedE6 ev) (se : SrcEvalMA σ C ev ev) :
    SrcEvalMA σ C (.app (.app (.app (.app (.app (.const ``ite us) T) p) i) t) e)
      (if c.f x y then tv else ev) := by
  have cp := c.prop_closed x y
  have ci := c.val_closed x y
  have sp := c.prop_self (C := C) hN x y
  have si := c.val_self (C := C) hBD hN hd x y
  simp only [iteOKB, Bool.and_eq_true] at hok
  obtain ⟨hs, hok⟩ := hok
  split at hok
  · rename_i D vs n₁ T₁ j₁ n₂ T₂ j₂ i₅ i₄ i₃ i₂ i₁ he
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨rfl, hT₁⟩, hT₂⟩, hD⟩ := hok
    have hc : ∀ y' ∈ ev :: tv :: c.val x y :: c.prop x y :: T :: List.nil, ClosedE6 y' := by
      simp only [List.forall_mem_cons]
      exact ⟨ce, ct, ci, cp, cT, by simp⟩
    refine ev_beta5 hs (ev_run he) eT ep ei et ee hc ?_
    generalize hγ : ev :: tv :: c.val x y :: c.prop x y :: T :: List.nil = γ at hc
    have hlen : γ.length = 5 := by rw [← hγ]; rfl
    have b1 : instL γ (.bvar 1) = tv := instL_bvar hc (by rw [← hγ]; rfl)
    have b0 : instL γ (.bvar 0) = ev := instL_bvar hc (by rw [← hγ]; rfl)
    have b2 : instL γ (.bvar 2) = c.val x y := instL_bvar hc (by rw [← hγ]; rfl)
    have b3 : instL γ (.bvar 3) = c.prop x y := instL_bvar hc (by rw [← hγ]; rfl)
    have b4 : instL γ (.bvar 4) = T := instL_bvar hc (by rw [← hγ]; rfl)
    -- the two constant functions
    have cl : ∀ {n : Name} {A : Lean.Expr} {k : Nat} {j : BinderInfo}, lbndB 5 A = true → k < 6 →
        ClosedE6 (instL γ (.lam n A (.bvar k) j)) := by
      intro n A k j hA hk
      refine lbnd_closed (lbnd_instL γ _ (fun z hz => ClosedE6.lbnd (hc z hz) 0) ?_)
      rw [hlen]
      exact ⟨lbnd_of_B hA, hk⟩
    have app1 : ∀ {n : Name} {A : Lean.Expr} {k : Nat} {j : BinderInfo} {g z z' : Lean.Expr},
        SrcEvalMA σ C g (instL γ (.lam n A (.bvar (k + 1)) j)) → ¬ ShortSpine σ (.app g z) →
        SrcEvalMA σ C z z' → ClosedE6 z' → SrcEvalMA σ C (instL γ (.bvar k)) (instL γ (.bvar k)) →
        SrcEvalMA σ C (.app g z) (instL γ (.bvar k)) := by
      intro n A k j g z z' eg hg ez cz ek
      exact ev_betaL hc hg eg ez cz ek
    simp only [instL_app, instL_const7, b4, b3, b2]
    simp only [diteOKB, Bool.and_eq_true] at hD
    obtain ⟨⟨⟨hs', hK⟩, hR⟩, hD⟩ := hD
    split at hD
    · rename_i K ws M D' vs' R ws' i₅' i₄' i₃' i₂' i₁' he'
      simp only [Bool.and_eq_true, beq_iff_eq] at hD
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hD⟩ := hD
      have cF := cl (n := n₁) (j := j₁) (k := 2) hT₁ (by omega)
      have cG := cl (n := n₂) (j := j₂) (k := 1) hT₂ (by omega)
      have hc' : ∀ y' ∈ instL γ (.lam n₂ T₂ (.bvar 1) j₂) :: instL γ (.lam n₁ T₁ (.bvar 2) j₁) ::
          c.val x y :: c.prop x y :: T :: List.nil, ClosedE6 y' := by
        simp only [List.forall_mem_cons]
        exact ⟨cG, cF, ci, cp, cT, by simp⟩
      refine ev_beta5 hs' (ev_run he') eT sp si (ev_lamL _ _ _ _ _) (ev_lamL _ _ _ _ _) hc' ?_
      generalize hγ' : instL γ (.lam n₂ T₂ (.bvar 1) j₂) :: instL γ (.lam n₁ T₁ (.bvar 2) j₁) ::
          c.val x y :: c.prop x y :: T :: List.nil = γ' at hc'
      have d1 : instL γ' (.bvar 1) = instL γ (.lam n₁ T₁ (.bvar 2) j₁) :=
        instL_bvar hc' (by rw [← hγ']; rfl)
      have d0 : instL γ' (.bvar 0) = instL γ (.lam n₂ T₂ (.bvar 1) j₂) :=
        instL_bvar hc' (by rw [← hγ']; rfl)
      have d2 : instL γ' (.bvar 2) = c.val x y := instL_bvar hc' (by rw [← hγ']; rfl)
      have d3 : instL γ' (.bvar 3) = c.prop x y := instL_bvar hc' (by rw [← hγ']; rfl)
      simp only [instL_app, instL_const7, d3, d2, d1, d0]
      have hns : ∀ M' m f' t' z : Lean.Expr,
          ¬ ShortSpine σ (.app (.app (.app (.app (.app (.const ``Bool.casesOn ws) M') m) f') t') z) := by
        rintro M' m f' t' z ⟨c', us', ar, h1, h2, h3⟩
        cases h1
        have h4 : specialArity σ ``Bool.casesOn = some 4 := by
          unfold boolCasesB at hK
          split at hK
          · simp only [Bool.and_eq_true, beq_iff_eq] at hK
            exact hK.2
          · cases hK
        rw [h4] at h2
        cases h2
        simp only [OracleAtom.getAppNumArgs_app] at h3
        omega
      have eR : SrcEvalMA σ C (.app (.app (.const ``Decidable.reflects_decide ws') (c.prop x y))
          (c.val x y)) (.app (.app (.const ``Decidable.reflects_decide ws') (c.prop x y)) (c.val x y)) :=
        ev_atomApp hR rfl rfl (ev_atomApp hR rfl rfl (ev_atom hR _) sp) si
      have cR : ClosedE6 (.app (.app (.const ``Decidable.reflects_decide ws') (c.prop x y))
          (c.val x y)) :=
        lbnd_closed ⟨⟨trivial, ClosedE6.lbnd cp 0⟩, ClosedE6.lbnd ci 0⟩
      have em := ev_decideC (C := C) hBD hN hd hD sp si
      cases hb : c.f x y with
      | false =>
        rw [hb] at em
        have := app1 (k := 0) (ev_boolCases (us := ws) (M := instL γ' M)
          (t := instL γ (.lam n₁ T₁ (.bvar 2) j₁)) hBD hK false em (ev_lamL γ n₂ T₂ (.bvar 1) j₂))
          (hns _ _ _ _ _) eR cR (by rw [b0]; exact se)
        rw [b0] at this
        exact this
      | true =>
        rw [hb] at em
        have := app1 (k := 1) (ev_boolCases (us := ws) (M := instL γ' M)
          (f := instL γ (.lam n₂ T₂ (.bvar 1) j₂)) hBD hK true em (ev_lamL γ n₁ T₁ (.bvar 2) j₁))
          (hns _ _ _ _ _) eR cR (by rw [b1]; exact st)
        rw [b1] at this
        exact this
    · cases hD
  · cases hok

/-- A simple type evaluates to itself. -/
theorem ev_rdTy (hN : σ.isAtom ``Nat = true) (hB : σ.isAtom ``Bool = true) {T : Lean.Expr} {A : STy}
    (h : rdTy T = some A) : SrcEvalMA σ C T T := by
  cases T with
  | const c us =>
    simp only [rdTy] at h
    split at h
    · rename_i hc; rw [hc.1]; exact .constAtom hN
    · split at h
      · rename_i hc; rw [hc.1]; exact .constAtom hB
      · cases h
  | forallE => exact .atom trivial
  | _ => simp [rdTy] at h

end Middle.Typed
