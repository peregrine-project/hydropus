import Middle.ComposeK.NestFront.ConvTerm
import Middle.ComposeK.NestFront.CorrCheck
import Middle.Feat.Rec.WFCheck
import NaturalModel.AdeqUni.Eval

/-!
# Conversion over the declarations of a view

**What the end theorems need.** Lean's kernel has checked `f xs = rhs`. The evaluation unfolds `f` to a compiled body `pre`. So `fun xs => rhs` and `pre` must be the same
function: for the same arguments they must not give two different values.

**The statement.** `Conv v a b` relates two terms by β, δ for definitions, ζ, η, and by exchanging a proof for another proof. `Conv.common` says what this gives: without the types
of binders, levels and proofs (`er`), `a` and `b` have a common reduct. So the relation is not trivial for any view. It keeps numbers apart (`Conv.num`, `Conv.lit_inj`) and constants
without a definition, such as constructors (`Conv.head_inj`), and constructors are injective (`Common.app_inj`).

**What it does not say.** There is no rule for a match, a projection or a recursive call. So `Conv.same_lit` and `Conv.same_head` speak about arguments at which the result comes
without such a step, and `Conv` says nothing about a value of `SrcEval` that needs one. That the two functions have equal values follows for a right side that Lean's kernel has typed, by
the metatheory of Lean: a common reduct is then typed too. This last step is not proved here. For raw terms it is false: the constructor of a disjunction is a proof, and two
matches on `Or.inl h` and `Or.inr h'` are related.

**Why not a typed relation, or the values of `SrcEval`.** The program has nested types, and the typed environment has none, so a typed relation needs a type theory for
`Lean.Expr`. That `SrcEval` gives convertible terms the same values needs the confluence below with rules for `casesOn`, projections, quotients and three forms of recursors, and a
simulation of each rule of `SrcEval`. Both cost more than twice as much as this.

Three conditions of the rules matter. Theorems are not unfolded: with `theorem t (p : Prop) (h : p) : p := h` the terms `t X 0` and `t X 1` are two proofs, and unfolding would
give `0` and `1`. A function with a compiled body is not unfolded: the evaluation does not use its kernel value. The value of a definition has no loose variable: else unfolding does
not commute with β.
-/

open Lean Erasure EraseProof
open Middle.Feat.Rec.WFCheck (thmB headThm)
open NaturalModel.AdeqUni.Eval (IsNatVal)

namespace Middle.NestFront

/-- The constant is a function with a compiled body. It is not unfolded: its kernel value is no part of a program. -/
def hasSlot (v : EnvView) (c : Name) : Bool := (v.find? (Compiler.mkUnsafeRecName c)).isSome

/-- Each loose variable of the term is below `k`. -/
def looseB : Nat → Lean.Expr → Bool
  | k, .bvar i => decide (i < k)
  | k, .app f a => looseB k f && looseB k a
  | k, .lam _ t b _ => looseB k t && looseB (k + 1) b
  | k, .forallE _ t b _ => looseB k t && looseB (k + 1) b
  | k, .letE _ t x b _ => looseB k t && looseB k x && looseB (k + 1) b
  | k, .mdata _ e => looseB k e
  | k, .proj _ _ e => looseB k e
  | _, .const _ _ => true
  | _, .sort _ => true
  | _, .fvar _ => true
  | _, .mvar _ => true
  | _, .lit _ => true

/-- **What δ puts for a constant**, with its universe parameters: the value of a definition. Nothing for a theorem, and for a function with a compiled body. -/
def deltaValue? (v : EnvView) (c : Name) : Option (List Name × Lean.Expr) := if hasSlot v c then none else match v.find? c with
  | some (.defnInfo d) => if looseB 0 d.value then some (d.levelParams, d.value) else none
  | _ => none

/-- **Conversion over the declarations of a view.** -/
inductive Conv (v : EnvView) : Lean.Expr → Lean.Expr → Prop
  | refl (a : Lean.Expr) : Conv v a a
  | symm {a b : Lean.Expr} : Conv v a b → Conv v b a
  | trans {a b c : Lean.Expr} : Conv v a b → Conv v b c → Conv v a c
  | app {f g a b : Lean.Expr} : Conv v f g → Conv v a b → Conv v (.app f a) (.app g b)
  | lam {n m : Name} {i j : BinderInfo} {t s a b : Lean.Expr} : Conv v t s → Conv v a b → Conv v (.lam n t a i) (.lam m s b j)
  | pi {n m : Name} {i j : BinderInfo} {t s a b : Lean.Expr} : Conv v t s → Conv v a b → Conv v (.forallE n t a i) (.forallE m s b j)
  | letE {n m : Name} {i j : Bool} {t s x y a b : Lean.Expr} : Conv v t s → Conv v x y → Conv v a b → Conv v (.letE n t x a i) (.letE m s y b j)
  | proj {S : Name} {i : Nat} {a b : Lean.Expr} : Conv v a b → Conv v (.proj S i a) (.proj S i b)
  | mdata {m : MData} {a : Lean.Expr} : Conv v (.mdata m a) a
  | delta {c : Name} {us : List Level} {ps : List Name} {x : Lean.Expr} : deltaValue? v c = some (ps, x) → Conv v (.const c us) (Pure.instLevels ps us x)
  | beta {n : Name} {i : BinderInfo} {t b a : Lean.Expr} : Conv v (.app (.lam n t b i) a) (b.instantiate1' a)
  | zeta {n : Name} {i : Bool} {t x b : Lean.Expr} : Conv v (.letE n t x b i) (b.instantiate1' x)
  | eta {n : Name} {i : BinderInfo} {t f : Lean.Expr} : Conv v (.lam n t (.app (f.liftLooseBVars' 0 1) (.bvar 0)) i) f
  /-- Two terms with a theorem, or a constructor of an inductive proposition, at the head. -/
  | proof {a b : Lean.Expr} : headThm (thmB v) a = true → headThm (thmB v) b = true → Conv v a b

/-! ## Terms without types and proofs -/

open Conv0

/-- `e` without the types of binders, levels, metadata and proofs; `thm` are the constants that are proofs. A `let` is a redex. -/
def er (thm : Name → Bool) : Lean.Expr → T
  | .bvar i => .bvar i
  | .const c _ => if thm c then .proof else .const c
  | .lit l => .lit l
  | .sort _ => .sort
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .lam _ _ b _ => .lam (er thm b)
  | .app f a => .app (er thm f) (er thm a)
  | .forallE _ a b _ => .pi (er thm a) (er thm b)
  | .letE _ _ x b _ => .app (.lam (er thm b)) (er thm x)
  | .mdata _ e => er thm e
  | .proj S i e => .proj S i (er thm e)

/-- δ on the terms without types. -/
def deltaT (v : EnvView) (c : Name) : Option T := (deltaValue? v c).map fun p => er (thmB v) p.2

theorem er_lift (thm : Name → Bool) (d : Nat) : ∀ (e : Lean.Expr) (s : Nat),
    er thm (e.liftLooseBVars' s d) = (er thm e).ren fun i => if i < s then i else i + d := by
  have hu (s : Nat) : (up fun i => if i < s then i else i + d) = fun i => if i < s + 1 then i else i + d := by
    funext i
    cases i with
    | zero => simp [up]
    | succ i => simp only [up]; split <;> split <;> omega
  intro e
  induction e with
  | const c us => intro s; simp only [Lean.Expr.liftLooseBVars', er]; split <;> rfl
  | _ => intro s; simp_all [Lean.Expr.liftLooseBVars', er, T.ren]

/-- The substitution of `a` for the variable `d`. -/
def instR (a : T) (d i : Nat) : T := if i < d then .bvar i else if i = d then a.ren (· + d) else .bvar (i - 1)

theorem ups_instR (a : T) (d : Nat) : ups (instR a d) = instR a (d + 1) := by
  funext i
  cases i with
  | zero => simp [ups, instR]
  | succ i =>
    simp only [ups, instR, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    split
    · rfl
    · split
      · simp only [T.shift, ren_ren]; rfl
      · simp only [T.shift, T.ren]; congr 1; omega

theorem er_inst (thm : Name → Bool) (a : Lean.Expr) : ∀ (e : Lean.Expr) (d : Nat), er thm (e.instantiate1' a d) = (er thm e).sub (instR (er thm a) d) := by
  intro e
  induction e with
  | bvar i =>
    intro d
    simp only [Lean.Expr.instantiate1', er, T.sub, instR]
    split
    · rfl
    · split
      · rw [er_lift]; simp
      · rfl
  | const c us => intro d; simp only [Lean.Expr.instantiate1', er]; split <;> rfl
  | _ => intro d; simp_all [Lean.Expr.instantiate1', er, T.sub, ups_instR]

theorem er_inst0 (thm : Name → Bool) (e a : Lean.Expr) : er thm (e.instantiate1' a) = (er thm e).sub (one (er thm a)) := by
  rw [er_inst]
  congr 1; funext i
  cases i with
  | zero => simp only [instR, one, Nat.lt_irrefl, if_false, if_true]; rw [ren_eq_sub]; exact sub_bvar _
  | succ i => simp [instR, one]

theorem er_levels (thm : Name → Bool) (ps : List Name) (us : List Level) (e : Lean.Expr) : er thm (Pure.instLevels ps us e) = er thm e := by
  induction e <;> simp_all [Pure.instLevels, er]

theorem er_closed (thm : Name → Bool) : ∀ (e : Lean.Expr) (k : Nat), looseB k e = true → ∀ σ : Nat → T, (∀ i < k, σ i = .bvar i) → (er thm e).sub σ = er thm e := by
  have hu {k : Nat} {σ : Nat → T} (h : ∀ i < k, σ i = .bvar i) : ∀ i < k + 1, ups σ i = .bvar i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp only [ups, h i (by omega)]; rfl
  intro e
  induction e with
  | bvar i => intro k h σ hσ; exact hσ i (of_decide_eq_true h)
  | const c us => intro k _ σ _; simp only [er]; split <;> rfl
  | lam n t b i _ ih => intro k h σ hσ; simp only [looseB, Bool.and_eq_true] at h; simp only [er, T.sub, ih _ h.2 _ (hu hσ)]
  | app f a ih₁ ih₂ => intro k h σ hσ; simp only [looseB, Bool.and_eq_true] at h; simp only [er, T.sub, ih₁ _ h.1 _ hσ, ih₂ _ h.2 _ hσ]
  | forallE n t b i ih₁ ih₂ => intro k h σ hσ; simp only [looseB, Bool.and_eq_true] at h; simp only [er, T.sub, ih₁ _ h.1 _ hσ, ih₂ _ h.2 _ (hu hσ)]
  | letE n t x b i _ ih₁ ih₂ =>
    intro k h σ hσ; simp only [looseB, Bool.and_eq_true] at h; simp only [er, T.sub, ih₁ _ h.1.2 _ hσ, ih₂ _ h.2 _ (hu hσ)]
  | mdata m e ih => intro k h σ hσ; exact ih _ h _ hσ
  | proj S i e ih => intro k h σ hσ; simp only [er, T.sub, ih _ h _ hσ]
  | lit l => intro k _ σ _; rfl
  | sort u => intro k _ σ _; rfl
  | fvar x => intro k _ σ _; rfl
  | mvar x => intro k _ σ _; rfl

theorem deltaValue?_defn {v : EnvView} {c : Name} {p : List Name × Lean.Expr} (h : deltaValue? v c = some p) :
    ∃ d, v.find? c = some (.defnInfo d) ∧ looseB 0 d.value = true ∧ p = (d.levelParams, d.value) := by
  unfold deltaValue? at h
  split at h
  · cases h
  split at h
  · rename_i d hd
    split at h
    · rename_i hl; cases h; exact ⟨d, hd, hl, rfl⟩
    · cases h
  · cases h

theorem deltaT_closed (v : EnvView) : ClosedT (deltaT v) := by
  intro c x h σ
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨d, _, hl, rfl⟩ := deltaValue?_defn hp
  exact er_closed _ _ 0 hl σ fun i hi => absurd hi (Nat.not_lt_zero i)

/-- A proof reduces to the one proof. -/
theorem er_proof {δ : Name → Option T} {thm : Name → Bool} : ∀ {e : Lean.Expr}, headThm thm e = true → Red δ (er thm e) .proof := by
  intro e
  induction e with
  | const c us => intro h; have h : thm c = true := h; simp only [er, h, if_true]; exact .refl
  | app f a ih _ => intro h; exact ((ih h).lift (T.app · (er thm a)) fun _ _ h => .app h (.refl _)).tail .proofApp
  | _ => intro h; cases h

/-- **Convertible terms have a common reduct**, without the types of binders, levels and proofs. This holds for every view. -/
theorem Conv.common {v : EnvView} {a b : Lean.Expr} (h : Conv v a b) : Joins (deltaT v) (er (thmB v) a) (er (thmB v) b) := by
  have hδ := deltaT_closed v
  induction h with
  | refl a => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans hδ ih₂
  | app _ _ ih₁ ih₂ => exact ih₁.map₂ hδ (fun _ _ _ _ => .app) ih₂
  | lam _ _ _ ih => exact ih.map fun _ _ => .lam
  | pi _ _ ih₁ ih₂ => exact ih₁.map₂ hδ (fun _ _ _ _ => .pi) ih₂
  | letE _ _ _ _ ih₁ ih₂ => exact (ih₂.map fun _ _ => .lam).map₂ hδ (fun _ _ _ _ => .app) ih₁
  | proj _ ih => exact ih.map fun _ _ => .proj
  | mdata => exact .refl _
  | @delta c us ps x h =>
    obtain ⟨d, hd, _, _⟩ := deltaValue?_defn h
    have ht : thmB v c = false := by simp only [thmB, hd]
    rw [er_levels]
    simp only [er, ht]
    exact .of_red (.single (.delta (by simp only [deltaT, h, Option.map_some])))
  | beta => rw [er_inst0]; exact .of_red (.single (.beta (.refl _) (.refl _)))
  | zeta => rw [er_inst0]; exact .of_red (.single (.beta (.refl _) (.refl _)))
  | eta => exact .of_red (.single (.eta (by simp only [er, er_lift]; rfl) (.refl _)))
  | proof h₁ h₂ => exact ⟨.proof, er_proof h₁, er_proof h₂⟩

/-! ## What conversion keeps -/

/-- **Two literals are convertible only if they are equal.** -/
theorem Conv.lit_inj {v : EnvView} {l l' : Literal} (h : Conv v (.lit l) (.lit l')) : l = l' := by
  obtain ⟨c, h1, h2⟩ := h.common
  have := h1.lit.symm.trans h2.lit
  exact T.lit.inj this

theorem not_conv_zero_one (v : EnvView) : ¬ Conv v (.lit (.natVal 0)) (.lit (.natVal 1)) := fun h => by
  have := h.lit_inj
  cases this

/-- The constant at the head of an application. -/
def headConst? : Lean.Expr → Option Name
  | .const c _ => some c
  | .app f _ => headConst? f
  | _ => none

theorem er_head {thm : Name → Bool} {c : Name} (hc : thm c = false) : ∀ {e : Lean.Expr}, headConst? e = some c → (er thm e).head? = some c := by
  intro e
  induction e with
  | const c' us => intro h; cases h; simp only [er, hc]; rfl
  | app f a ih _ => intro h; exact ih h
  | _ => intro h; cases h

/-- The constant is no proof, and conversion does not unfold it, as for a constructor of a type. -/
def Rigid (v : EnvView) (c : Name) : Prop := thmB v c = false ∧ deltaValue? v c = none

/-- **Two applications of constants without a definition are convertible only if the constants are equal**: `true` and `false`, or `[]` and `a :: l`. -/
theorem Conv.head_inj {v : EnvView} {a b : Lean.Expr} {c d : Name} (h : Conv v a b) (ha : headConst? a = some c) (hb : headConst? b = some d)
    (hc : Rigid v c) (hd : Rigid v d) : c = d := by
  obtain ⟨x, h1, h2⟩ := h.common
  have e1 := h1.head (by simp only [deltaT, hc.2, Option.map_none]) (er_head hc.1 ha)
  have e2 := h2.head (by simp only [deltaT, hd.2, Option.map_none]) (er_head hd.1 hb)
  exact Option.some.inj (e1.symm.trans e2)

/-- `a` and `b` have a common reduct without the types of binders, levels and proofs. -/
def Common (v : EnvView) (a b : Lean.Expr) : Prop := Joins (deltaT v) (er (thmB v) a) (er (thmB v) b)

/-- **A constructor is injective**: if two applications of constants without a definition have a common reduct, then so do their functions and their last arguments. By
repetition this holds for all arguments. -/
theorem Common.app_inj {v : EnvView} {f g a b : Lean.Expr} {c d : Name} (h : Common v (.app f a) (.app g b)) (hf : headConst? f = some c) (hg : headConst? g = some d)
    (hc : Rigid v c) (hd : Rigid v d) : Common v f g ∧ Common v a b :=
  Joins.app_inj (by simp only [deltaT, hc.2, Option.map_none]) (by simp only [deltaT, hd.2, Option.map_none]) (er_head hc.1 hf) (er_head hd.1 hg) h

/-- **A literal is convertible to no application of a constant without a definition.** -/
theorem Common.not_lit_head {v : EnvView} {l : Literal} {b : Lean.Expr} {c : Name} (hb : headConst? b = some c) (hc : Rigid v c) : ¬ Common v (.lit l) b :=
  Joins.lit_head (by simp only [deltaT, hc.2, Option.map_none]) (er_head hc.1 hb)

/-- **Convertible numbers are equal**, for literals and for constructors of `Nat`. -/
theorem Common.num {v : EnvView} (hz : Rigid v ``Nat.zero) (hs : Rigid v ``Nat.succ) {a : Lean.Expr} {n : Nat} (ha : IsNatVal a n) :
    ∀ {b : Lean.Expr} {m : Nat}, IsNatVal b m → Common v a b → n = m := by
  have hzs : ``Nat.zero ≠ ``Nat.succ := by decide
  have head {a b : Lean.Expr} {c d : Name} (h : Common v a b) (ha : headConst? a = some c) (hb : headConst? b = some d) (hc : Rigid v c) (hd : Rigid v d) :
      c = d := by
    obtain ⟨x, h1, h2⟩ := h
    have e1 := h1.head (by simp only [deltaT, hc.2, Option.map_none]) (er_head hc.1 ha)
    have e2 := h2.head (by simp only [deltaT, hd.2, Option.map_none]) (er_head hd.1 hb)
    exact Option.some.inj (e1.symm.trans e2)
  induction ha with
  | lit =>
    intro b m hb h
    cases hb with
    | lit =>
      obtain ⟨c, h1, h2⟩ := h
      cases T.lit.inj (h1.lit.symm.trans h2.lit)
      rfl
    | zero => exact absurd h (Common.not_lit_head rfl hz)
    | succ => exact absurd h (Common.not_lit_head rfl hs)
  | zero =>
    intro b m hb h
    cases hb with
    | lit => exact absurd h.symm (Common.not_lit_head rfl hz)
    | zero => rfl
    | succ => exact absurd (head h rfl rfl hz hs) hzs
  | succ _ ih =>
    intro b m hb h
    cases hb with
    | lit => exact absurd h.symm (Common.not_lit_head rfl hs)
    | zero => exact absurd (head h rfl rfl hs hz).symm hzs
    | succ hb => rw [ih hb (h.app_inj rfl rfl hs hs).2]

/-- **Convertible numbers are equal.** -/
theorem Conv.num {v : EnvView} (hz : Rigid v ``Nat.zero) (hs : Rigid v ``Nat.succ) {a b : Lean.Expr} {n m : Nat} (h : Conv v a b) (ha : IsNatVal a n)
    (hb : IsNatVal b m) : n = m := Common.num hz hs ha hb h.common

theorem Conv.apps {v : EnvView} {f g : Lean.Expr} (h : Conv v f g) (as : List Lean.Expr) : Conv v (as.foldl .app f) (as.foldl .app g) := by
  induction as generalizing f g with
  | nil => exact h
  | cons a as ih => exact ih (.app h (.refl a))

/-- **Convertible functions give the same literal** for the same arguments. -/
theorem Conv.same_lit {v : EnvView} {f g : Lean.Expr} (h : Conv v f g) (as : List Lean.Expr) {l l' : Literal} (hf : Conv v (as.foldl .app f) (.lit l))
    (hg : Conv v (as.foldl .app g) (.lit l')) : l = l' := (hf.symm.trans ((h.apps as).trans hg)).lit_inj

/-- **Convertible functions give the same constructor** for the same arguments. -/
theorem Conv.same_head {v : EnvView} {f g : Lean.Expr} (h : Conv v f g) (as : List Lean.Expr) {a b : Lean.Expr} {c d : Name} (hf : Conv v (as.foldl .app f) a)
    (hg : Conv v (as.foldl .app g) b) (ha : headConst? a = some c) (hb : headConst? b = some d) (hc : Rigid v c) (hd : Rigid v d) : c = d :=
  (hf.symm.trans ((h.apps as).trans hg)).head_inj ha hb hc hd

end Middle.NestFront
