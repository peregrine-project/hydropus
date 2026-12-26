import Middle.Inline.Hyd.LazyArgs
import Middle.Typed.HeadTr
import EraseProof.Source.Defeq

/-!
# The unfolding of a typed term is convertible to it

`trM_inlineMacros`: where the body of each `@[macro_inline]` constant of the view is convertible to the constant (`TableOK`), the term that
`Erasure.inlineMacros` makes of a typed term has a translation, definitionally equal to the term's.

The work is done on `InstPre.PreTr`, the translation without typing premises, and on `St`, the transitive closure of `InstPre.Cg` (congruence
in every pair of contexts, with weak-head reduction and definitional equality at the leaves). Neither asks for typed subterms: an argument
of a saturated spine need be typed only under the telescope of a minor premise (`SatTr.args_typed`). Typing enters once, at the end.
-/

open Lean Erasure EraseProof EraseProof.InstPre
open Metalean (Sigs Env EnvWF Defeq CtxWF)
open Relation (ReflTransGen)

namespace Middle.Inline.Hyd.LazyArgs

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- Every constructor's field order in the table of names is a permutation, as `ProgEnv` makes it. -/
def OrdOK (B : Binds ζ) : Prop :=
  ∀ c {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s)) (o : List Nat),
    B c = some (.ctor η s k o) → MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields

/-- **The bodies that `inlineMacros` reads are convertible to their constants**: a constant `c` with a body is no inductive type,
constructor, recursor or quotient constant, and where `c.{us}` has a typed translation the body has one, definitionally equal. -/
def TableOK (E : Env ζ) (B : Binds ζ) (view : EnvView) : Prop :=
  ∀ c us b, macroBody? view c us = some b →
    (∀ bb, B c = some bb → bb.isSpecial = false) ∧
    ∀ (lps : List Name) (tc T : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil (.const c us) tc → Defeq E .nil tc tc T →
      ∃ tb, TrM E B lps .nil List.nil b tb ∧ Defeq E .nil tb tc T

/-! ## Congruence in several steps -/

/-- Congruent in finitely many steps, in every pair of contexts. -/
def St (E : Env ζ) {ℓ n : Nat} : Metalean.Expr ζ ℓ n → Metalean.Expr ζ ℓ n → Prop := ReflTransGen (Cg E)

namespace St

variable {ℓ n : Nat}

theorem refl {x : Metalean.Expr ζ ℓ n} : St E x x := ReflTransGen.refl

theorem of {x y : Metalean.Expr ζ ℓ n} (h : Cg E x y) : St E x y := ReflTransGen.single h

theorem trans {x y z : Metalean.Expr ζ ℓ n} (h : St E x y) (h' : St E y z) : St E x z := ReflTransGen.trans h h'

theorem red {x y : Metalean.Expr ζ ℓ n} (h : Metalean.WHRedS E x y) : St E x y := of fun {_ _} => .red not_false .refl h

/-- A function that keeps the congruence keeps it in several steps. -/
theorem map {m : Nat} {f : Metalean.Expr ζ ℓ n → Metalean.Expr ζ ℓ m} (hf : ∀ x y, Cg E x y → Cg E (f x) (f y))
    {x y : Metalean.Expr ζ ℓ n} (h : St E x y) : St E (f x) (f y) := by
  induction h with
  | refl => exact refl
  | tail _ hs ih => exact ih.trans (of (hf _ _ hs))

theorem wk {x y : Metalean.Expr ζ ℓ n} (h : St E x y) : St E x.wk y.wk := h.map fun _ _ h => h.wk

theorem app {f f' a a' : Metalean.Expr ζ ℓ n} (hf : St E f f') (ha : St E a a') : St E (.app f a) (.app f' a') :=
  (hf.map (f := (.app · a)) fun _ _ h {_ _} => .app h .refl).trans (ha.map (f := (.app f' ·)) fun _ _ h {_ _} => .app .refl h)

theorem lam {A A' : Metalean.Expr ζ ℓ n} {b b' : Metalean.Expr ζ ℓ (n + 1)} (hA : St E A A') (hb : St E b b') :
    St E (.lam A b) (.lam A' b') :=
  (hA.map (f := (.lam · b)) fun _ _ h {_ _} => .lam h .refl).trans (hb.map (f := (.lam A' ·)) fun _ _ h {_ _} => .lam .refl h)

theorem forallE {A A' : Metalean.Expr ζ ℓ n} {b b' : Metalean.Expr ζ ℓ (n + 1)} (hA : St E A A') (hb : St E b b') :
    St E (.forallE A b) (.forallE A' b') :=
  (hA.map (f := (.forallE · b)) fun _ _ h {_ _} => .forallE h .refl).trans
    (hb.map (f := (.forallE A' ·)) fun _ _ h {_ _} => .forallE .refl h)

theorem letE {A A' v v' b b' : Metalean.Expr ζ ℓ n} (hA : St E A A') (hv : St E v v') (hb : St E b b') :
    St E (.letE A v b.wk) (.letE A' v' b'.wk) := by
  refine (hA.map (f := (.letE · v b.wk)) fun _ _ h {_ _} => .letE h .refl .refl).trans
    ((hv.map (f := (.letE A' · b.wk)) fun _ _ h {_ _} => .letE .refl h ?_).trans
      (hb.map (f := fun x => .letE A' v' x.wk) fun _ _ h {_ _} => .letE .refl .refl ?_))
  · rw [Metalean.Expr.inst_wk, Metalean.Expr.inst_wk]; exact .refl
  · rw [Metalean.Expr.inst_wk, Metalean.Expr.inst_wk]; exact h

theorem appList {f f' : Metalean.Expr ζ ℓ n} (as : List (Metalean.Expr ζ ℓ n)) (h : St E f f') :
    St E (f.appList as) (f'.appList as) := by
  induction as generalizing f f' with
  | nil => exact h
  | cons a as ih => exact ih (h.app refl)

/-- Lists related entry by entry in several steps are related in several steps of all entries. -/
theorem list {as bs : List (Metalean.Expr ζ ℓ n)} (h : List.Forall₂ (St E) as bs) : ReflTransGen (List.Forall₂ (Cg E)) as bs := by
  induction h with
  | nil => exact .refl
  | @cons a b as bs hab hrest ih =>
    clear hrest
    have hr : ∀ l : List (Metalean.Expr ζ ℓ n), List.Forall₂ (Cg E) l l := fun l => List.forall₂_same.mpr fun _ _ {_ _} => .refl
    have h₁ : ReflTransGen (List.Forall₂ (Cg E)) (a :: as) (b :: as) := by
      induction hab with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail (.cons hs (hr as))
    refine h₁.trans ?_
    clear h₁
    induction ih with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (.cons (fun {_ _} => .refl) hs)

/-- A saturated image under arguments related in several steps. -/
theorem sat {b : MBinding ζ} {us : List Level} {as bs : List (Metalean.Expr ζ lps.length n)} {t : Metalean.Expr ζ lps.length n}
    (hs : SatTr E lps b us as t) (h : List.Forall₂ (St E) as bs) : ∃ t', SatTr E lps b us bs t' ∧ St E t t' := by
  replace h := list h
  induction h with
  | refl => exact ⟨t, hs, refl⟩
  | tail _ hstep ih =>
    obtain ⟨t₁, hs₁, h₁⟩ := ih
    obtain ⟨t₂, hs₂⟩ := SatTr.replace hs₁ _ hstep.length_eq.symm
    refine ⟨t₂, hs₂, h₁.trans (of fun {_ _} => SatTr.dcong hs₁ hs₂ hstep.length_eq fun i a b ha hb => ?_)⟩
    exact (List.forall₂_iff_get.mp hstep).2 i (List.getElem?_eq_some_iff.mp ha).1 (List.getElem?_eq_some_iff.mp hb).1 |> fun h => by
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      exact h

/-- **Terms related in several steps are definitionally equal where the first is typed.** -/
theorem defeq (hE : EnvWF E) {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : CtxWF E Γ) {x y T : Metalean.Expr ζ ℓ n} (h : St E x y)
    (hx : Defeq E Γ x x T) : Defeq E Γ x y T := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact ih.trans (DCong.defeq hE not_false (hs (Γ₁ := Γ) (Γ₂ := Γ)) hΓ (DCong.CtxConv.refl hΓ) ih.right)

end St

/-! ## Locals with related denotations -/

/-- Locals that denote terms related in several steps. -/
def LocSt (E : Env ζ) {ℓ n : Nat} (Δ₁ Δ₂ : MLCtx ζ ℓ n) : Prop :=
  (∀ i a, Δ₁.findB i = some a → ∃ b, Δ₂.findB i = some b ∧ St E a b) ∧
  ∀ x a, Δ₁.findF x = some a → ∃ b, Δ₂.findF x = some b ∧ St E a b

theorem LocSt.pushLam {ℓ n : Nat} {Δ₁ Δ₂ : MLCtx ζ ℓ n} (h : LocSt E Δ₁ Δ₂) : LocSt E (Δ₁.pushLam none) (Δ₂.pushLam none) := by
  constructor
  · intro i a ha
    cases i with
    | zero =>
      simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ha ⊢
      exact ⟨_, rfl, ha ▸ .refl⟩
    | succ i =>
      simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ha ⊢
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, hab⟩ := h.1 i a ha
      exact ⟨b.wk, ⟨b, hb, rfl⟩, hab.wk⟩
  · intro x a ha
    simp only [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, Option.map_eq_some_iff] at ha ⊢
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, hab⟩ := h.2 x a ha
    exact ⟨b.wk, ⟨b, hb, rfl⟩, hab.wk⟩

theorem LocSt.cons {ℓ n : Nat} {Δ₁ Δ₂ : MLCtx ζ ℓ n} {v₁ v₂ : Metalean.Expr ζ ℓ n} (h : LocSt E Δ₁ Δ₂) (hv : St E v₁ v₂) :
    LocSt E ((none, .vlet v₁) :: Δ₁) ((none, .vlet v₂) :: Δ₂) := by
  constructor
  · intro i a ha
    cases i with
    | zero =>
      simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at ha ⊢
      exact ⟨_, rfl, ha ▸ hv⟩
    | succ i => exact h.1 i a (by simpa [MLCtx.findB] using ha)
  · intro x a ha
    exact h.2 x a (by simpa [MLCtx.findF] using ha)

theorem LocSt.refl {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) : LocSt E Δ Δ :=
  ⟨fun _ a h => ⟨a, h, .refl⟩, fun _ a h => ⟨a, h, .refl⟩⟩

/-- The images of the arguments of a spine, each related to the old one. -/
theorem argsSt {n : Nat} {Δ : MLCtx ζ lps.length n} {as bs : List Lean.Expr} {as' : List (Metalean.Expr ζ lps.length n)}
    (hlen : as.length = as'.length) (hl : as.length = bs.length)
    (h : ∀ (i : Nat) a b a', as[i]? = some a → bs[i]? = some b → as'[i]? = some a' → ∃ b', PreTr E B lps Δ b b' ∧ St E a' b') :
    ∃ bs' : List (Metalean.Expr ζ lps.length n), bs.length = bs'.length ∧ List.Forall₂ (St E) as' bs' ∧
      ∀ (i : Nat) b b', bs[i]? = some b → bs'[i]? = some b' → PreTr E B lps Δ b b' := by
  induction as' generalizing as bs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hlen
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    exact ⟨[], rfl, .nil, fun i b b' h => by simp at h⟩
  | cons a' as' ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      cases bs with
      | nil => simp at hl
      | cons b bs =>
        obtain ⟨b', hb, hs⟩ := h 0 a b a' rfl rfl rfl
        obtain ⟨bs', h₁, h₂, h₃⟩ := ih (as := as) (bs := bs) (by simpa using hlen) (by simpa using hl)
          fun i a b a' ha hb ha' => h (i + 1) a b a' ha hb ha'
        refine ⟨b' :: bs', by simpa using h₁, .cons hs h₂, fun i x x' hx hx' => ?_⟩
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hx'; subst hx hx'; exact hb
        | succ i => exact h₃ i x x' (by simpa using hx) (by simpa using hx')

/-- **A pre-translation in locals with related denotations** gives one related to the old one. -/
theorem preTr_locSt {n : Nat} {Δ₁ : MLCtx ζ lps.length n} {e : Lean.Expr} {t₁ : Metalean.Expr ζ lps.length n}
    (h : PreTr E B lps Δ₁ e t₁) : ∀ {Δ₂ : MLCtx ζ lps.length n}, LocSt E Δ₁ Δ₂ → ∃ t₂, PreTr E B lps Δ₂ e t₂ ∧ St E t₁ t₂ := by
  induction h with
  | bvar h => intro _ hL; obtain ⟨b, hb, hc⟩ := hL.1 _ _ h; exact ⟨b, .bvar hb, hc⟩
  | fvar h => intro _ hL; obtain ⟨b, hb, hc⟩ := hL.2 _ _ h; exact ⟨b, .fvar hb, hc⟩
  | sort h => intros; exact ⟨_, .sort h, .refl⟩
  | const h₁ h₂ => intros; exact ⟨_, .const h₁ h₂, .refl⟩
  | lit h h₀ h₁ => intros; exact ⟨_, .lit h h₀ h₁, .refl⟩
  | special hb hs hlen _ hsat ih =>
    intro Δ₂ hL
    obtain ⟨as₂, h₁, h₂, h₃⟩ := argsSt (B := B) (Δ := Δ₂) hlen rfl fun i a b a' ha hb ha' => by
      rw [ha] at hb; cases hb; exact ih i a a' ha ha' hL
    obtain ⟨t₂, hsat₂, hst⟩ := St.sat hsat h₂
    exact ⟨t₂, .special hb hs h₁ h₃ hsat₂, hst⟩
  | app hns _ _ ih₁ ih₂ =>
    intro _ hL
    obtain ⟨f₂, hf, hcf⟩ := ih₁ hL
    obtain ⟨a₂, ha, hca⟩ := ih₂ hL
    exact ⟨_, .app hns hf ha, .app hcf hca⟩
  | lam _ _ ih₁ ih₂ =>
    intro _ hL
    obtain ⟨A₂, hA, hcA⟩ := ih₁ hL
    obtain ⟨b₂, hb, hcb⟩ := ih₂ hL.pushLam
    exact ⟨_, .lam hA hb, .lam hcA hcb⟩
  | forallE _ _ ih₁ ih₂ =>
    intro _ hL
    obtain ⟨A₂, hA, hcA⟩ := ih₁ hL
    obtain ⟨b₂, hb, hcb⟩ := ih₂ hL.pushLam
    exact ⟨_, .forallE hA hb, .forallE hcA hcb⟩
  | letE _ _ _ ih₁ ih₂ ih₃ =>
    intro _ hL
    obtain ⟨T₂, hT, hcT⟩ := ih₁ hL
    obtain ⟨v₂, hv, hcv⟩ := ih₂ hL
    obtain ⟨b₂, hb, hcb⟩ := ih₃ (hL.cons hcv)
    exact ⟨_, .letE hT hv hb, .letE hcT hcv hcb⟩
  | mdata _ ih => intro _ hL; obtain ⟨t₂, h, hc⟩ := ih hL; exact ⟨t₂, .mdata h, hc⟩
  | projStruct hst hi hS _ ih =>
    intro _ hL
    obtain ⟨e₂, h, hc⟩ := ih hL
    exact ⟨_, .projStruct hst hi hS h, hc.map (f := fun x => hst.projTerm _ _ _ _ x) fun _ _ h => projTerm_cg hst _ _ _ h⟩
  | projProof hi hS hs hc hr hf hns _ ih =>
    intro _ hL
    obtain ⟨e₂, h, hce⟩ := ih hL
    exact ⟨_, .projProof hi hS hs hc hr hf hns h, hce.map (f := fun x => projProofTerm E _ _ _ _ hi _ _ x)
      fun _ _ h {_ _} => TrDet.projProofTerm_dcong _ _ _ _ _ _ (fun _ => .refl) h⟩

/-! ## The body of a macro applied to its arguments -/

/-- One more argument, whatever the head. -/
theorem preTr_app {n : Nat} {Δ : MLCtx ζ lps.length n} {f a : Lean.Expr} {f' a' : Metalean.Expr ζ lps.length n}
    (hf : PreTr E B lps Δ f f') (ha : PreTr E B lps Δ a a') : ∃ t, PreTr E B lps Δ (.app f a) t ∧ St E (.app f' a') t := by
  by_cases hsp : SpecialHead B f
  · obtain ⟨t, ht, hr⟩ := PreTr.app_special hsp hf ha
    exact ⟨t, ht, .red hr⟩
  · exact ⟨_, .app hsp hf ha, .refl⟩

theorem preTr_apps {n : Nat} {Δ : MLCtx ζ lps.length n} {as : List Lean.Expr} {as' : List (Metalean.Expr ζ lps.length n)}
    (has : List.Forall₂ (PreTr E B lps Δ) as as') : ∀ {f : Lean.Expr} {f' : Metalean.Expr ζ lps.length n}, PreTr E B lps Δ f f' →
      ∃ t, PreTr E B lps Δ (as.foldl .app f) t ∧ St E (f'.appList as') t := by
  induction has with
  | nil => intro f f' hf; exact ⟨f', hf, .refl⟩
  | cons ha _ ih =>
    intro f f' hf
    obtain ⟨u, hu, hs⟩ := preTr_app hf ha
    obtain ⟨t, ht, hs'⟩ := ih hu
    exact ⟨t, ht, (St.appList _ hs).trans hs'⟩

/-- Instantiation of the innermost bound variable, without typing (`TrM.inst` on pre-translations). -/
theorem preTr_inst {n : Nat} {Δ : MLCtx ζ lps.length n} {b a : Lean.Expr} {b' : Metalean.Expr ζ lps.length (n + 1)}
    {a' : Metalean.Expr ζ lps.length n} (hb : PreTr E B lps (Δ.pushLam none) b b') (ha : PreTr E B lps Δ a a') :
    ∃ t, PreTr E B lps Δ (b.instantiate1' a) t ∧ Cg E (b'.inst a') t := by
  have W : MLCtx.InstA E B lps a 0 (Metalean.Subst.id.extend a') (Δ.pushLam none) Δ := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        subst ht
        refine ⟨by omega, fun _ => ⟨a', ?_, ?_⟩, by omega⟩
        · rw [liftLooseBVars'_zero]; exact ha
        · simp only [Metalean.Expr.subst, Metalean.Subst.extend_last]; exact fun {_ _} => .refl
      | succ i =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        refine ⟨by omega, by omega, fun _ => ⟨u, by simpa using hu, ?_⟩⟩
        rw [Metalean.Expr.wk_subst_extend, Metalean.Expr.subst_id]
        exact fun {_ _} => .refl
    · intro x t ht
      simp only [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      refine ⟨u, hu, ?_⟩
      rw [Metalean.Expr.wk_subst_extend, Metalean.Expr.subst_id]
      exact fun {_ _} => .refl
  exact hb.instA W

theorem preTr_lam_inv {n : Nat} {Δ : MLCtx ζ lps.length n} {x : Name} {T b : Lean.Expr} {bi : BinderInfo}
    {f' : Metalean.Expr ζ lps.length n} (h : PreTr E B lps Δ (.lam x T b bi) f') :
    ∃ T' b', f' = .lam T' b' ∧ PreTr E B lps (Δ.pushLam none) b b' := by
  generalize he : Lean.Expr.lam x T b bi = e at h
  cases h with
  | lam hA hb => cases he; exact ⟨_, _, rfl, hb⟩
  | special => exact absurd he (ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases he

/-- **`betaApp`**: a term applied to a spine, with its leading λs instantiated. -/
theorem preTr_betaApp {n : Nat} {Δ : MLCtx ζ lps.length n} {as : List Lean.Expr} {as' : List (Metalean.Expr ζ lps.length n)}
    (has : List.Forall₂ (PreTr E B lps Δ) as as') : ∀ {f : Lean.Expr} {f' : Metalean.Expr ζ lps.length n}, PreTr E B lps Δ f f' →
      ∃ t, PreTr E B lps Δ (betaApp f as) t ∧ St E (f'.appList as') t := by
  induction has with
  | nil =>
    intro f f' hf
    refine ⟨f', ?_, .refl⟩
    have : betaApp f List.nil = f := by cases f <;> simp [betaApp, mkAppN]
    rwa [this]
  | @cons a a' as as' ha has ih =>
    intro f f' hf
    by_cases hl : ∃ x T b bi, f = .lam x T b bi
    · obtain ⟨x, T, b, bi, rfl⟩ := hl
      obtain ⟨T', b', rfl, hb⟩ := preTr_lam_inv hf
      obtain ⟨u, hu, hc⟩ := preTr_inst hb ha
      obtain ⟨t, ht, hs⟩ := ih hu
      exact ⟨t, ht, (St.appList as' ((St.red (.single .beta)).trans (.of hc))).trans hs⟩
    · have : betaApp f (a :: as) = (a :: as).foldl .app f := by
        rw [← mkAppN_eq_foldl]
        cases f <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ hl
      rw [this]
      exact preTr_apps (.cons ha has) hf

/-! ## The unfolding -/

/-- A pre-translation in no locals is one in all locals. -/
theorem preTr_closed {n : Nat} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (h : PreTr E B lps List.nil e t) : PreTr E B lps Δ e t.wkClosed := by
  have := h.subst (dk := 0) (d := 0) (σ := fun i => i.elim0) (Δ' := Δ)
    ⟨fun _ _ h => by simp [MLCtx.findB] at h, fun _ _ h => by simp [MLCtx.findF] at h⟩
  rwa [liftLooseBVars'_zero, ← Middle.Typed.wkClosed_eq] at this

/-- The pre-translation of a spine whose head does not saturate. -/
theorem preTr_spine_inv {n : Nat} {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level}
    (hc : ∀ bb, B c = some bb → bb.isSpecial = false) : ∀ {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n} (acc : List Lean.Expr)
      (acc' : List (Metalean.Expr ζ lps.length n)), e.getAppFn = .const c us → PreTr E B lps Δ e t →
      List.Forall₂ (PreTr E B lps Δ) acc acc' →
      ∃ (kind : Metalean.ConstKind) (nl : Nat) (η : Metalean.Head ζ (.const kind nl)) (ls : Fin nl → Metalean.Level lps.length)
        (as' : List (Metalean.Expr ζ lps.length n)), B c = some (.const η) ∧ TrLevels lps us nl = some ls ∧
        List.Forall₂ (PreTr E B lps Δ) (appArgs e acc) as' ∧ t.appList acc' = (Metalean.Expr.const η ls).appList as' := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro t acc acc' he h hacc
    generalize hm : Lean.Expr.app f a = m at h
    cases h with
    | app hns hf ha =>
      cases hm
      exact ihf (a :: acc) (_ :: acc') he hf (.cons ha hacc)
    | special hb hs =>
      obtain ⟨c', us', b, hfn, hb', hs'⟩ := specialHead_of_app hm hb hs
      rw [show f.getAppFn = _ from he] at hfn
      cases hfn
      rw [hc _ hb'] at hs'; cases hs'
    | _ => cases hm
  | const c' us' =>
    intro t acc acc' he h hacc
    cases he
    generalize hm : Lean.Expr.const c us = m at h
    cases h with
    | const h₁ h₂ => cases hm; exact ⟨_, _, _, _, acc', h₁, h₂, hacc, rfl⟩
    | special hb hs =>
      have := congrArg Lean.Expr.getAppFn hm
      rw [mkAppN_eq_foldl, foldl_app_getAppFn] at this
      cases this
      rw [hc _ hb] at hs; cases hs
    | _ => cases hm
  | _ => intro _ _ _ he; cases he

/-- The unfolding of a spine whose constant has no body goes to the arguments, each to some depth below. -/
theorem inlineMacros_spine {view : EnvView} {c : Name} {us : List Level} (hn : macroBody? view c us = none) :
    ∀ (as : List Lean.Expr) (fuel : Nat), ∃ bs : List Lean.Expr,
      inlineMacros view fuel (as.foldr (fun a f => .app f a) (.const c us)) = bs.foldr (fun a f => .app f a) (.const c us) ∧
        List.Forall₂ (fun a b => ∃ k ≤ fuel - 1, b = inlineMacros view k a) as bs := by
  have hfn : ∀ as : List Lean.Expr, (as.foldr (fun a f => Lean.Expr.app f a) (.const c us)).getAppFn = .const c us := by
    intro as
    induction as with
    | nil => rfl
    | cons a as ih => exact ih
  intro as
  induction as with
  | nil =>
    intro fuel
    refine ⟨[], ?_, .nil⟩
    cases fuel with
    | zero => rfl
    | succ fuel => simp [inlineMacros, Lean.Expr.getAppFn, hn, mapSub]
  | cons a as ih =>
    intro fuel
    cases fuel with
    | zero =>
      refine ⟨a :: as, rfl, List.forall₂_same.mpr fun x _ => ⟨0, by omega, rfl⟩⟩
    | succ fuel =>
      obtain ⟨bs, hb, hbs⟩ := ih fuel
      refine ⟨inlineMacros view fuel a :: bs, ?_, .cons ⟨fuel, by omega, rfl⟩
        (hbs.imp fun _ _ ⟨k, hk, h⟩ => ⟨k, by omega, h⟩)⟩
      have := hfn (a :: as)
      rw [inlineMacros, this]
      simp only [hn, List.foldr_cons, mapSub, hb]

/-- **The unfolding, without typing**: the unfolded term has a pre-translation related to the old one. -/
theorem preTr_inlineMacros (hE : EnvWF E) {view : EnvView} (hT : TableOK E B view) : ∀ (fuel : Nat) {n : Nat}
    {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n}, PreTr E B lps Δ e t →
      ∃ t', PreTr E B lps Δ (inlineMacros view fuel e) t' ∧ St E t t' := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel IH =>
  intro n Δ e t h
  cases fuel with
  | zero => exact ⟨t, h, .refl⟩
  | succ fuel =>
    have ih := @IH fuel (by omega)
    by_cases hm : ∃ c us b, e.getAppFn = .const c us ∧ macroBody? view c us = some b
    · -- a macro: its body applied to the arguments, then the unfolding of the result
      obtain ⟨c, us, b, hfn, hb⟩ := hm
      obtain ⟨hns, hconv⟩ := hT c us b hb
      obtain ⟨kind, nl, η, ls, as', hB, hls, has, ht⟩ := preTr_spine_inv hns List.nil List.nil hfn h .nil
      obtain ⟨_, hty⟩ := Metalean.EntryWF.constType (Γ := .nil) (hE.entryWF η) ls
      obtain ⟨tb, htb, hq⟩ := hconv lps (.const η ls) _ (.const hB hls) (Defeq.constDF hty)
      obtain ⟨u, hu, hs⟩ := preTr_betaApp has (preTr_closed (Δ := Δ) (PreTr.ofTrM htb))
      obtain ⟨t', ht', hs'⟩ := ih hu
      have hred : inlineMacros view (fuel + 1) e = inlineMacros view fuel (betaApp b (appArgs e List.nil)) := by
        rw [inlineMacros, hfn]; simp only [hb]
      have hleaf : St E (Metalean.Expr.const η ls : Metalean.Expr ζ lps.length n) tb.wkClosed :=
        .of fun {Γ₁ _} => .leaf (by
          have := hq.symm.wkClosed (Γ := Γ₁)
          rwa [Middle.Typed.wkClosed_eq (Metalean.Expr.const η ls) (fun i => i.elim0)] at this)
      rw [hred]
      refine ⟨t', ht', ?_⟩
      have ht₀ : t = (Metalean.Expr.const η ls).appList as' := ht
      rw [ht₀]
      exact ((St.appList as' hleaf).trans hs).trans hs'
    · -- no macro: the subterms
      have hred : inlineMacros view (fuel + 1) e = mapSub (inlineMacros view fuel) e := by
        rw [inlineMacros]
        split
        · split
          · exact absurd ⟨_, _, _, by assumption, by assumption⟩ hm
          · rfl
        · rfl
      cases h with
      | @special c us _ _ as as' bb _ hB hs hlen hargs hsat =>
        have hn : macroBody? view c us = none := by
          by_contra hne
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
          exact hm ⟨c, us, b, by rw [mkAppN_eq_foldl, foldl_app_getAppFn]; rfl, hb⟩
        obtain ⟨bs, hbs, hrel⟩ := inlineMacros_spine hn as.reverse (fuel + 1)
        rw [List.foldr_reverse] at hbs
        have hrel' : List.Forall₂ (fun a b => ∃ k ≤ fuel, b = inlineMacros view k a) as bs.reverse := by
          simpa using List.rel_reverse hrel
        have he : inlineMacros view (fuel + 1) (mkAppN (.const c us) as.toArray) = mkAppN (.const c us) bs.reverse.toArray := by
          rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_reverse]; exact hbs
        obtain ⟨as₂, h₁, h₂, h₃⟩ := argsSt (E := E) (B := B) (Δ := Δ) hlen hrel'.length_eq fun i a b a' ha hb ha' => by
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
          obtain ⟨k, hk, hkb⟩ := (List.forall₂_iff_get.mp hrel').2 i hi hj
          simp only [List.get_eq_getElem] at hkb
          rw [hkb]
          exact IH k (by omega) (hargs i _ a' ha ha')
        obtain ⟨t₂, hsat₂, hst⟩ := St.sat hsat h₂
        rw [he]
        exact ⟨t₂, .special hB hs h₁ h₃ hsat₂, hst⟩
      | bvar h => rw [hred]; exact ⟨_, .bvar h, .refl⟩
      | fvar h => rw [hred]; exact ⟨_, .fvar h, .refl⟩
      | sort h => rw [hred]; exact ⟨_, .sort h, .refl⟩
      | const h₁ h₂ => rw [hred]; exact ⟨_, .const h₁ h₂, .refl⟩
      | lit h h₀ h₁ => rw [hred]; exact ⟨_, .lit h h₀ h₁, .refl⟩
      | app hns hf ha =>
        rw [hred]
        obtain ⟨f₂, hf, hcf⟩ := ih hf
        obtain ⟨a₂, ha, hca⟩ := ih ha
        obtain ⟨t', ht', hs⟩ := preTr_app hf ha
        exact ⟨t', ht', (hcf.app hca).trans hs⟩
      | lam hA hb =>
        rw [hred]
        obtain ⟨A₂, hA, hcA⟩ := ih hA
        obtain ⟨b₂, hb, hcb⟩ := ih hb
        exact ⟨_, .lam hA hb, .lam hcA hcb⟩
      | forallE hA hb =>
        rw [hred]
        obtain ⟨A₂, hA, hcA⟩ := ih hA
        obtain ⟨b₂, hb, hcb⟩ := ih hb
        exact ⟨_, .forallE hA hb, .forallE hcA hcb⟩
      | letE hT hv hb =>
        rw [hred]
        obtain ⟨T₂, hT, hcT⟩ := ih hT
        obtain ⟨v₂, hv, hcv⟩ := ih hv
        obtain ⟨b₂, hb, hcb⟩ := ih hb
        obtain ⟨b₃, hb, hcb'⟩ := preTr_locSt hb ((LocSt.refl Δ).cons hcv)
        exact ⟨_, .letE hT hv hb, .letE hcT hcv (hcb.trans hcb')⟩
      | mdata h => rw [hred]; obtain ⟨t₂, h, hc⟩ := ih h; exact ⟨t₂, .mdata h, hc⟩
      | projStruct hst hi hS h =>
        rw [hred]
        obtain ⟨e₂, h, hc⟩ := ih h
        exact ⟨_, .projStruct hst hi hS h, hc.map (f := fun x => hst.projTerm _ _ _ _ x) fun _ _ h => projTerm_cg hst _ _ _ h⟩
      | projProof hi hS hs hc hr hf hns h =>
        rw [hred]
        obtain ⟨e₂, h, hce⟩ := ih h
        exact ⟨_, .projProof hi hS hs hc hr hf hns h, hce.map (f := fun x => projProofTerm E _ _ _ _ hi _ _ x)
          fun _ _ h {_ _} => TrDet.projProofTerm_dcong _ _ _ _ _ _ (fun _ => .refl) h⟩

/-- **The unfolding of a typed term is convertible to it**, in every well-formed context. -/
theorem trM_inlineMacros (hE : EnvWF E) (hO : OrdOK B) {view : EnvView} (hT : TableOK E B view) (fuel : Nat) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}
    (hΓ : CtxWF E Γ) (h : TrM E B lps Γ Δ e t) (ht : Defeq E Γ t t T) :
    ∃ t', TrM E B lps Γ Δ (inlineMacros view fuel e) t' ∧ Defeq E Γ t' t T := by
  obtain ⟨t', h', hs⟩ := preTr_inlineMacros hE hT fuel (PreTr.ofTrM h)
  have hd := hs.defeq hE hΓ ht
  exact ⟨t', PreTr.recover (fun c => hO c) h' (Thin.id Γ) hΓ ⟨T, by rw [Metalean.Expr.rename_id]; exact hd.right⟩, hd.symm⟩

end Middle.Inline.Hyd.LazyArgs
