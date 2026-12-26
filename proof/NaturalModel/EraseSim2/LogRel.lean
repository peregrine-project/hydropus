import NaturalModel.EraseSim2.Closed
import NaturalModel.EraseSim.Rel
import NaturalModel.RealFund

/-!
# A step-indexed logical relation between two erasures

Left: a λ□ term of the program that the eraser emits, evaluated with `LBEval fl lenv`.
Right: a λ□ term that is the erasure of a Metalean term, evaluated with the step-counted `LBEvalN fl lenv`. The index `k` bounds the number of right steps the relation
is guaranteed for.

* `VRel k v w` (values): `□` on the left against any right value; `λ`s whose bodies, at every
  smaller index `j`, send `VRel j`-related closed values to `CR j`-related terms; equal
  constructor heads; applications of constructor spines, componentwise.
* `CR k a b` (closed terms): every right evaluation `b ⇓ w` in `i ≤ k` steps is matched by a
  left evaluation `a ⇓ v` with `VRel (k - i) v w`.
* `ORel n a b` (open terms with `n` free variables): both sides closed under `n` binders, and
  every closing instance by `SRel`-related substitutions is `CR`-related, at every index.

A substitution entry relates a closed left value `va` to a closed right *term* `e` by
`CR k va e` (the right side need not be a value: the erasure of Metalean terms inlines
`let`-bound values).

Compatibility lemmas: `orel_box`, `orel_bvar`, `orel_lam`, `orel_app`, `orel_ctor`, `orel_delta`,
`orel_letIn`. From them `errel_orel`: the syntactic relation `ErRel` implies `ORel`, and
`orel_sim` / `vrel_errel` give back the conclusion of `errel_sim` at first-order values.
-/

namespace NaturalModel.EraseSim2

open EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real

/-- The number of arguments of an application spine. -/
def nApps : LBTerm → Nat
  | .app f _ => nApps f + 1
  | _ => 0

/-- The spine `t` is a constructor applied to fewer arguments than its inductive's parameters. -/
def paramPos (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  match headOf t with
  | .construct ind c _ =>
    match lookupCtor lenv ind c with
    | some (mdecl, _, _) => decide (nApps t < mdecl.npars)
    | none => false
  | _ => false

/-- `i` is a parameter position of the constructor `c` of `ind`. -/
def ParamIdx (lenv : GlobalDeclarations) (ind : InductiveId) (c i : Nat) : Prop :=
  ∃ mdecl idecl cdecl, lookupCtor lenv ind c = some (mdecl, idecl, cdecl) ∧ i < mdecl.npars

section Def
variable (fl : WcbvFlags) (lenv : GlobalDeclarations)

/-- One unfolding of the value relation at index `k`, given the relation `L` at smaller
indices. -/
inductive VF (L : Nat → LBTerm → LBTerm → Prop) (k : Nat) : LBTerm → LBTerm → Prop
  | box (w : LBTerm) : VF L k .box w
  | lam {b b' : LBTerm} (na na' : BinderName) :
      (∀ j, j < k → ∀ va wa, closedn 0 va = true → closedn 0 wa = true →
        LBEval fl lenv va va → LBEval fl lenv wa wa → L j va wa →
        ∀ i, i ≤ j → ∀ w, LBEvalN fl lenv (csubst wa 0 b') w i →
          ∃ v, LBEval fl lenv (csubst va 0 b) v ∧ L (j - i) v w) →
      VF L k (.lambda na b) (.lambda na' b')
  | ctor (ind : InductiveId) (c : Nat) : VF L k (.construct ind c List.nil) (.construct ind c List.nil)
  | capp {f f' a a' : LBTerm} : isConstructApp f = true → isConstructApp f' = true →
      closedn 0 a = true → closedn 0 a' = true → LBEval fl lenv a a → LBEval fl lenv a' a' →
      VF L k f f' → VF L k a a' → VF L k (.app f a) (.app f' a')
  /-- A parameter of a constructor: any closed left value against the right `□`. -/
  | cpar {f f' a : LBTerm} : isConstructApp f = true → isConstructApp f' = true →
      paramPos lenv f' = true → closedn 0 a = true → LBEval fl lenv a a →
      VF L k f f' → VF L k (.app f a) (.app f' .box)
  /-- Fixpoints: whenever the right one unfolds, the left one unfolds with the same principal
  argument, and the unfoldings applied to related closed values are related at smaller indices. -/
  | fix0 {m m' : List (@FixDef LBTerm)} {idx : Nat} :
      (∀ narg fn', cunfoldFix m' idx = some (narg, fn') → ∃ fn, cunfoldFix m idx = some (narg, fn) ∧
        ∀ j, j < k → ∀ argsl argsr av wv,
          List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
            LBEval fl lenv b b ∧ L j a b) argsl argsr →
          closedn 0 av = true → closedn 0 wv = true → LBEval fl lenv av av → LBEval fl lenv wv wv →
          L j av wv → ∀ i, i ≤ j → ∀ w, LBEvalN fl lenv (.app (mkApps fn' argsr) wv) w i →
            ∃ v, LBEval fl lenv (.app (mkApps fn argsl) av) v ∧ L (j - i) v w) →
      VF L k (.fix m idx) (.fix m' idx)
  /-- Partial applications of fixpoints to closed values. -/
  | fapp {f f' a a' : LBTerm} : isFixApp f = true → isFixApp f' = true →
      closedn 0 a = true → closedn 0 a' = true → LBEval fl lenv a a → LBEval fl lenv a' a' →
      VF L k f f' → VF L k a a' → VF L k (.app f a) (.app f' a')

/-- The step-indexed value relation. -/
def VRel (k : Nat) (v w : LBTerm) : Prop :=
  VF fl lenv (fun j v w => if _h : j < k then VRel j v w else False) k v w
termination_by k

/-- The term relation at index `k` (closed terms). -/
def CR (k : Nat) (a b : LBTerm) : Prop :=
  ∀ i, i ≤ k → ∀ w, LBEvalN fl lenv b w i → ∃ v, LBEval fl lenv a v ∧ VRel fl lenv (k - i) v w

/-- Related closing substitutions: closed left values against closed right terms. -/
def SRel (k : Nat) (σl σr : List LBTerm) : Prop :=
  List.Forall₂ (fun va e => closedn 0 va = true ∧ closedn 0 e = true ∧ LBEval fl lenv va va ∧
    CR fl lenv k va e) σl σr

/-- The relation on open terms with `n` free variables. -/
def ORel (n : Nat) (a b : LBTerm) : Prop :=
  closedn n a = true ∧ closedn n b = true ∧
    ∀ k σl σr, σl.length = n → SRel fl lenv k σl σr → CR fl lenv k (substl σl a) (substl σr b)

end Def

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem lbeval_box_self' : LBEval fl lenv .box .box := .atom rfl

theorem vrel_eq (k : Nat) (v w : LBTerm) :
    VRel fl lenv k v w = VF fl lenv (fun j v w => if _h : j < k then VRel fl lenv j v w else False) k v w := by
  rw [VRel]

theorem dite_lt_iff {j k : Nat} {P : Prop} : (if _h : j < k then P else False) ↔ j < k ∧ P := by
  split <;> simp_all

/-! ## Introduction and inversion -/

theorem vrel_box (k : Nat) (w : LBTerm) : VRel fl lenv k .box w := by
  rw [vrel_eq]; exact .box w

theorem vrel_ctor (k : Nat) (ind : InductiveId) (c : Nat) :
    VRel fl lenv k (.construct ind c List.nil) (.construct ind c List.nil) := by
  rw [vrel_eq]; exact .ctor ind c

theorem vrel_capp {k : Nat} {f f' a a' : LBTerm} (hf : isConstructApp f = true)
    (hf' : isConstructApp f' = true) (hc₁ : closedn 0 a = true) (hc₂ : closedn 0 a' = true)
    (hv₁ : LBEval fl lenv a a) (hv₂ : LBEval fl lenv a' a')
    (h₁ : VRel fl lenv k f f') (h₂ : VRel fl lenv k a a') :
    VRel fl lenv k (.app f a) (.app f' a') := by
  rw [vrel_eq] at *; exact .capp hf hf' hc₁ hc₂ hv₁ hv₂ h₁ h₂

theorem vrel_lam_iff {k : Nat} {na na' : BinderName} {b b' : LBTerm} :
    VRel fl lenv k (.lambda na b) (.lambda na' b') ↔
      ∀ j, j < k → ∀ va wa, closedn 0 va = true → closedn 0 wa = true →
        LBEval fl lenv va va → LBEval fl lenv wa wa → VRel fl lenv j va wa →
        CR fl lenv j (csubst va 0 b) (csubst wa 0 b') := by
  rw [vrel_eq]
  constructor
  · intro h
    cases h with
    | lam _ _ H =>
      intro j hj va wa hva hwa hva' hwa' hr i hi w hw
      obtain ⟨v, hv, hL⟩ := H j hj va wa hva hwa hva' hwa' (dite_lt_iff.mpr ⟨hj, hr⟩) i hi w hw
      exact ⟨v, hv, (dite_lt_iff.mp hL).2⟩
  · intro H
    refine .lam na na' fun j hj va wa hva hwa hva' hwa' hL i hi w hw => ?_
    obtain ⟨v, hv, hr⟩ := H j hj va wa hva hwa hva' hwa' (dite_lt_iff.mp hL).2 i hi w hw
    exact ⟨v, hv, dite_lt_iff.mpr ⟨by omega, hr⟩⟩

theorem isConstructApp_app (f a : LBTerm) : isConstructApp (.app f a) = isConstructApp f := by
  simp [isConstructApp, headOf]

/-- The shapes of related values. -/
theorem vf_cases {L : Nat → LBTerm → LBTerm → Prop} {k : Nat} {v w : LBTerm}
    (h : VF fl lenv L k v w) :
    v = .box ∨ (∃ na b na' b', v = .lambda na b ∧ w = .lambda na' b') ∨
      (isConstructApp v = true ∧ isConstructApp w = true) ∨
      (isFixApp v = true ∧ isFixApp w = true) := by
  cases h with
  | box => exact .inl rfl
  | lam na na' _ => exact .inr (.inl ⟨_, _, _, _, rfl, rfl⟩)
  | ctor => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | capp hf hf' _ _ _ _ _ _ => exact .inr (.inr (.inl ⟨by rw [isConstructApp_app]; exact hf,
      by rw [isConstructApp_app]; exact hf'⟩))
  | fix0 _ => exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  | cpar hf hf' _ _ _ _ => exact .inr (.inr (.inl ⟨by rw [isConstructApp_app]; exact hf,
      by rw [isConstructApp_app]; exact hf'⟩))
  | fapp hf hf' _ _ _ _ _ _ => exact .inr (.inr (.inr ⟨by simpa [isFixApp, headOf] using hf,
      by simpa [isFixApp, headOf] using hf'⟩))

theorem vrel_cases {k : Nat} {v w : LBTerm} (h : VRel fl lenv k v w) :
    v = .box ∨ (∃ na b na' b', v = .lambda na b ∧ w = .lambda na' b') ∨
      (isConstructApp v = true ∧ isConstructApp w = true) ∨
      (isFixApp v = true ∧ isFixApp w = true) := by
  rw [vrel_eq] at h; exact vf_cases h

theorem nApps_mkApps_ctor {ind : InductiveId} {c : Nat} :
    ∀ (l : List LBTerm), nApps (mkApps (.construct ind c List.nil) l) = l.length := by
  intro l
  induction l using es_rev_ind with
  | hnil => rfl
  | hsnoc l z ih => rw [es_mkApps_snoc]; simp [nApps, ih]

theorem paramIdx_of_paramPos {ind : InductiveId} {c : Nat} {l : List LBTerm}
    (h : paramPos lenv (mkApps (.construct ind c List.nil) l) = true) :
    ParamIdx lenv ind c l.length := by
  unfold paramPos at h
  rw [headOf_mkApps] at h
  simp only [headOf] at h
  split at h
  · rename_i mdecl idecl cdecl hl
    rw [nApps_mkApps_ctor] at h
    exact ⟨mdecl, idecl, cdecl, hl, by simpa using h⟩
  · cases h

/-- A value related to a constructor spine is `□` or a constructor spine with the same head and
as many closed value arguments, related componentwise except at parameter positions where the
right argument is `□`. -/
theorem vf_inv_ctorApp {L : Nat → LBTerm → LBTerm → Prop} {k : Nat} {ind : InductiveId} {c : Nat} :
    ∀ (args : List LBTerm) {v : LBTerm}, VF fl lenv L k v (mkApps (.construct ind c List.nil) args) →
      v = .box ∨ ∃ args', v = mkApps (.construct ind c List.nil) args' ∧
        List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
          LBEval fl lenv b b) args' args ∧
        ∀ (i : Nat) a b, args'[i]? = some a → args[i]? = some b →
          VF fl lenv L k a b ∨ (b = .box ∧ ParamIdx lenv ind c i) := by
  intro args
  induction args using es_rev_ind with
  | hnil =>
    intro v h
    cases h with
    | box => exact .inl rfl
    | ctor => exact .inr ⟨[], rfl, .nil, fun i a b ha _ => by simp at ha⟩
  | hsnoc l z ih =>
    intro v h
    rw [es_mkApps_snoc] at h
    cases h with
    | box => exact .inl rfl
    | @capp _ _ a _ hf _ hca hca' hva hva' h₁ h₂ =>
      rcases ih h₁ with rfl | ⟨args', rfl, hargs, hpos⟩
      · simp [isConstructApp, headOf] at hf
      · refine .inr ⟨args' ++ [a], by rw [es_mkApps_snoc],
          forall₂_append hargs (.cons ⟨hca, hca', hva, hva'⟩ .nil), fun i x y hx hy => ?_⟩
        have hl := hargs.length_eq
        by_cases hi : i < args'.length
        · rw [List.getElem?_append_left hi] at hx
          rw [List.getElem?_append_left (by omega)] at hy
          exact hpos i x y hx hy
        · rw [List.getElem?_append_right (by omega)] at hx
          rw [List.getElem?_append_right (by omega)] at hy
          have h1 : i - args'.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          rw [h1] at hx; rw [← hl, h1] at hy
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
          subst hx hy
          exact .inl h₂
    | @cpar _ _ a hf _ hpp hca hva h₁ =>
      rcases ih h₁ with rfl | ⟨args', rfl, hargs, hpos⟩
      · simp [isConstructApp, headOf] at hf
      · refine .inr ⟨args' ++ [a], by rw [es_mkApps_snoc],
          forall₂_append hargs (.cons ⟨hca, rfl, hva, lbeval_box_self'⟩ .nil), fun i x y hx hy => ?_⟩
        have hl := hargs.length_eq
        by_cases hi : i < args'.length
        · rw [List.getElem?_append_left hi] at hx
          rw [List.getElem?_append_left (by omega)] at hy
          exact hpos i x y hx hy
        · rw [List.getElem?_append_right (by omega)] at hx
          rw [List.getElem?_append_right (by omega)] at hy
          have h1 : i - args'.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          rw [h1] at hx; rw [← hl, h1] at hy
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
          subst hx hy
          refine .inr ⟨rfl, ?_⟩
          have := paramIdx_of_paramPos hpp
          have hi' : i = l.length := by omega
          rw [hi']; exact this
    | fapp _ hf' _ _ _ _ _ _ =>
      simp [isFixApp, headOf_mkApps, headOf, isFixT] at hf'

theorem vrel_inv_ctorApp {k : Nat} {ind : InductiveId} {c : Nat} {args : List LBTerm} {v : LBTerm}
    (h : VRel fl lenv k v (mkApps (.construct ind c List.nil) args)) :
    v = .box ∨ ∃ args', v = mkApps (.construct ind c List.nil) args' ∧
      List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
        LBEval fl lenv b b) args' args ∧
      ∀ (i : Nat) a b, args'[i]? = some a → args[i]? = some b →
        VRel fl lenv k a b ∨ (b = .box ∧ ParamIdx lenv ind c i) := by
  rw [vrel_eq] at h
  rcases vf_inv_ctorApp args h with h | ⟨args', h₁, h₂, h₃⟩
  · exact .inl h
  · refine .inr ⟨args', h₁, h₂, fun i a b ha hb => ?_⟩
    rcases h₃ i a b ha hb with h | h
    · exact .inl (by rw [vrel_eq]; exact h)
    · exact .inr h

/-- A value related to a fixpoint spine is `□` or a fixpoint spine of as many closed values,
related componentwise, whose head is related to the right head. -/
theorem vf_inv_fixApp {L : Nat → LBTerm → LBTerm → Prop} {k : Nat} {m' : List (@FixDef LBTerm)}
    {idx : Nat} : ∀ (args : List LBTerm) {v : LBTerm}, VF fl lenv L k v (mkApps (.fix m' idx) args) →
      v = .box ∨ ∃ m args', v = mkApps (.fix m idx) args' ∧
        List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
          LBEval fl lenv b b ∧ VF fl lenv L k a b) args' args ∧
        VF fl lenv L k (.fix m idx) (.fix m' idx) := by
  intro args
  induction args using es_rev_ind with
  | hnil =>
    intro v h
    cases h with
    | box => exact .inl rfl
    | fix0 H => exact .inr ⟨_, [], rfl, .nil, .fix0 H⟩
  | hsnoc l z ih =>
    intro v h
    rw [es_mkApps_snoc] at h
    cases h with
    | box => exact .inl rfl
    | capp _ hf' _ _ _ _ _ _ => simp [isConstructApp, headOf_mkApps, headOf] at hf'
    | cpar _ hf' _ _ _ _ => simp [isConstructApp, headOf_mkApps, headOf] at hf'
    | @fapp _ _ a _ hf _ hca hca' hva hva' h₁ h₂ =>
      rcases ih h₁ with rfl | ⟨m, args', rfl, hargs, hfix⟩
      · simp [isFixApp, headOf, isFixT] at hf
      · refine .inr ⟨m, args' ++ [a], by rw [es_mkApps_snoc], ?_, hfix⟩
        exact forall₂_append hargs (.cons ⟨hca, hca', hva, hva', h₂⟩ .nil)

/-! ## Monotonicity -/

theorem vf_mono {k : Nat} {v w : LBTerm}
    (h : VF fl lenv (fun j v w => if _h : j < k then VRel fl lenv j v w else False) k v w) :
    ∀ k', k' ≤ k →
      VF fl lenv (fun j v w => if _h : j < k' then VRel fl lenv j v w else False) k' v w := by
  induction h with
  | box w => intro k' _; exact .box w
  | ctor ind c => intro k' _; exact .ctor ind c
  | capp hf hf' h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    intro k' hk; exact .capp hf hf' h₁ h₂ h₃ h₄ (ih₁ k' hk) (ih₂ k' hk)
  | cpar hf hf' hp h₁ h₂ _ ih => intro k' hk; exact .cpar hf hf' hp h₁ h₂ (ih k' hk)
  | fapp hf hf' h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    intro k' hk; exact .fapp hf hf' h₁ h₂ h₃ h₄ (ih₁ k' hk) (ih₂ k' hk)
  | fix0 H =>
    intro k' hk
    refine .fix0 fun narg fn' hu => ?_
    obtain ⟨fn, hfn, H'⟩ := H narg fn' hu
    refine ⟨fn, hfn, fun j hj argsl argsr av wv hargs hav hwv hav' hwv' hL i hi w hw => ?_⟩
    obtain ⟨v, hv, hr⟩ := H' j (by omega) argsl argsr av wv
      (hargs.imp fun _ _ ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, a4,
        dite_lt_iff.mpr ⟨by omega, (dite_lt_iff.mp a5).2⟩⟩)
      hav hwv hav' hwv' (dite_lt_iff.mpr ⟨by omega, (dite_lt_iff.mp hL).2⟩) i hi w hw
    exact ⟨v, hv, dite_lt_iff.mpr ⟨by omega, (dite_lt_iff.mp hr).2⟩⟩
  | lam na na' H =>
    intro k' hk
    refine .lam na na' fun j hj va wa hva hwa hva' hwa' hL i hi w hw => ?_
    obtain ⟨v, hv, hr⟩ := H j (by omega) va wa hva hwa hva' hwa'
      (dite_lt_iff.mpr ⟨by omega, (dite_lt_iff.mp hL).2⟩) i hi w hw
    exact ⟨v, hv, dite_lt_iff.mpr ⟨by omega, (dite_lt_iff.mp hr).2⟩⟩

theorem vrel_mono {k k' : Nat} {v w : LBTerm} (h : VRel fl lenv k v w) (hk : k' ≤ k) :
    VRel fl lenv k' v w := by
  rw [vrel_eq] at h ⊢; exact vf_mono h k' hk

theorem cr_mono {k k' : Nat} {a b : LBTerm} (h : CR fl lenv k a b) (hk : k' ≤ k) :
    CR fl lenv k' a b := by
  intro i hi w hw
  obtain ⟨v, hv, hr⟩ := h i (by omega) w hw
  exact ⟨v, hv, vrel_mono hr (by omega)⟩

theorem srel_mono {k k' : Nat} {σl σr : List LBTerm} (h : SRel fl lenv k σl σr) (hk : k' ≤ k) :
    SRel fl lenv k' σl σr :=
  h.imp fun _ _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, cr_mono hx.2.2.2 hk⟩

/-- Related values are related as terms. -/
theorem cr_of_vrel {k : Nat} {va wa : LBTerm} (hva : LBEval fl lenv va va)
    (hwa : LBEval fl lenv wa wa) (h : VRel fl lenv k va wa) : CR fl lenv k va wa := by
  intro i hi w hw
  obtain rfl := Test.LBEval.deterministic hw.toEval hwa
  exact ⟨va, hva, vrel_mono h (by omega)⟩

/-! ## Facts on substitution and evaluation -/

theorem substl_letIn : ∀ (σ : List LBTerm) (na : BinderName) (b c : LBTerm),
    substl σ (.letIn na b c) = .letIn na (substl σ b) (substl1 σ c)
  | [], _, _, _ => rfl
  | _ :: σ, na, _, _ => substl_letIn σ na _ _

theorem srel_closed {k : Nat} {σl σr : List LBTerm} (h : SRel fl lenv k σl σr) :
    (∀ t ∈ σl, closedn 0 t = true) ∧ (∀ t ∈ σr, closedn 0 t = true) := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx.1
      · exact ih.1 t ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx.2.1
      · exact ih.2 t ht

theorem inst_closed {n : Nat} {σ : List LBTerm} {a : LBTerm} (hσ : ∀ t ∈ σ, closedn 0 t = true)
    (hl : σ.length = n) (ha : closedn n a = true) : closedn 0 (substl σ a) = true :=
  TargetLift.closedn_substl σ a 0 hσ (by rw [Nat.zero_add, hl]; exact ha)

theorem lbevalN_lambda {na : BinderName} {b w : LBTerm} {i : Nat}
    (h : LBEvalN fl lenv (.lambda na b) w i) : w = .lambda na b ∧ i = 0 := by
  cases h with
  | atom => exact ⟨rfl, rfl⟩

theorem lbeval_box_self : LBEval fl lenv .box .box := .atom rfl

theorem lbeval_lambda_self (na : BinderName) (b : LBTerm) :
    LBEval fl lenv (.lambda na b) (.lambda na b) := .atom rfl

theorem mkApps_fix_ne_lam : ∀ (args : List LBTerm) {m : List (@FixDef LBTerm)} {i : Nat}
    {na : BinderName} {b : LBTerm}, mkApps (.fix m i) args ≠ .lambda na b := by
  intro args
  induction args using es_rev_ind with
  | hnil => intro m i na b h; cases h
  | hsnoc l z _ => intro m i na b h; rw [es_mkApps_snoc] at h; cases h

/-! ## Compatibility lemmas -/

section Compat
variable (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)

theorem orel_box {n : Nat} {b : LBTerm} (hb : closedn n b = true) : ORel fl lenv n .box b := by
  refine ⟨rfl, hb, fun k σl σr _ _ i _ w _ => ?_⟩
  rw [substl_closed σl _ rfl]
  exact ⟨.box, lbeval_box_self, vrel_box _ _⟩

theorem orel_bvar {n i : Nat} (hi : i < n) : ORel fl lenv n (.bvar i) (.bvar i) := by
  refine ⟨by simp [closedn, hi], by simp [closedn, hi], fun k σl σr hl hσ => ?_⟩
  have hl' : σr.length = n := by rw [← hσ.length_eq, hl]
  obtain ⟨cl, cr⟩ := srel_closed hσ
  rw [substl_bvar σl i cl (by omega), substl_bvar σr i cr (by omega)]
  exact (List.forall₂_iff_get.mp hσ).2 i (by omega) (by omega) |>.2.2.2

theorem orel_ctor (n : Nat) (ind : InductiveId) (c : Nat) :
    ORel fl lenv n (.construct ind c List.nil) (.construct ind c List.nil) := by
  refine ⟨rfl, rfl, fun k σl σr _ _ i _ w hw => ?_⟩
  rw [substl_closed σr _ rfl] at hw
  rw [substl_closed σl _ rfl]
  cases hw with
  | atom h => exact ⟨_, .atom h, vrel_ctor _ _ _⟩

include hcl in
theorem orel_delta {n : Nat} {kn : Kername} {cb : ConstantBody} {body b : LBTerm}
    (hl : lookupConst lenv kn = some cb) (hb : cb.cst_body = some body)
    (h : ORel fl lenv n body b) : ORel fl lenv n (.const kn) b := by
  refine ⟨rfl, h.2.1, fun k σl σr hlen hσ i hi w hw => ?_⟩
  obtain ⟨v, hv, hr⟩ := h.2.2 k σl σr hlen hσ i hi w hw
  rw [substl_closed σl _ (hcl kn cb body hl hb).1] at hv
  rw [substl_closed σl _ rfl]
  exact ⟨v, .delta hl hb hv, hr⟩

theorem orel_lam {n : Nat} {na na' : BinderName} {b b' : LBTerm} (h : ORel fl lenv (n + 1) b b') :
    ORel fl lenv n (.lambda na b) (.lambda na' b') := by
  refine ⟨h.1, h.2.1, fun k σl σr hlen hσ i hi w hw => ?_⟩
  rw [substl_lambda] at hw ⊢
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  rw [Nat.sub_zero, vrel_lam_iff]
  intro j hj va wa hva hwa hva' hwa' hr
  obtain ⟨cl, cr⟩ := srel_closed hσ
  rw [csubst_substl1 hva σl b cl, csubst_substl1 hwa σr b' cr]
  exact h.2.2 j (va :: σl) (wa :: σr) (by simp [hlen])
    (.cons ⟨hva, hwa, hva', cr_of_vrel hva' hwa' hr⟩ (srel_mono hσ (by omega)))

include hcl hfl in
theorem orel_letIn {n : Nat} {na na' : BinderName} {b b' c c' : LBTerm} (hb : ORel fl lenv n b b')
    (hc : ORel fl lenv (n + 1) c c') : ORel fl lenv n (.letIn na b c) (.letIn na' b' c') := by
  refine ⟨by simp [closedn, hb.1, hc.1], by simp [closedn, hb.2.1, hc.2.1],
    fun k σl σr hlen hσ i hi w hw => ?_⟩
  rw [substl_letIn] at hw ⊢
  have hlen' : σr.length = n := by rw [← hσ.length_eq, hlen]
  obtain ⟨cl, cr⟩ := srel_closed hσ
  cases hw with
  | atom h => simp [lbAtom] at h
  | @zeta _ wb n₁ _ _ n₂ _ hb' hc' =>
    obtain ⟨vb, hvb, hrb⟩ := hb.2.2 k σl σr hlen hσ n₁ (by omega) _ hb'
    have hvbc : closedn 0 vb = true := LBEval.closed hcl hfl hvb (inst_closed cl hlen hb.1)
    have hwbc := LBEval.closed hcl hfl hb'.toEval (inst_closed cr hlen' hb.2.1)
    rw [csubst_substl1 hwbc σr c' cr] at hc'
    obtain ⟨v, hv, hr⟩ := hc.2.2 (k - n₁) (vb :: σl) (wb :: σr) (by simp [hlen])
      (.cons ⟨hvbc, hwbc, hvb.idem, cr_of_vrel hvb.idem hb'.toEval.idem hrb⟩
        (srel_mono hσ (by omega))) n₂ (by omega) w hc'
    refine ⟨v, .zeta hvb (by rw [csubst_substl1 hvbc σl c cl]; exact hv), vrel_mono hr (by omega)⟩

end Compat

/-- Right values without `λ`. -/
def noLam : LBTerm → Bool
  | .lambda .. => false
  | .fix .. => false
  | .app f a => noLam f && noLam a
  | _ => true

theorem noLam_fixApp : ∀ {f : LBTerm}, isFixApp f = true → noLam f = false
  | .fix .., _ => rfl
  | .app g _, h => by
    simp only [isFixApp, headOf] at h
    simp only [noLam, noLam_fixApp (f := g) (by simpa [isFixApp] using h), Bool.false_and]
  | .box, h | .bvar _, h | .fvar _, h | .lambda .., h | .letIn .., h | .const _, h
  | .construct .., h | .case .., h | .proj .., h | .prim _, h => by
    simp [isFixApp, headOf, isFixT] at h

/-- `ErRel` with a left closed value against the right `□` at the parameter positions
of a constructor spine. -/
inductive ErRelP (lenv : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box (b : LBTerm) : ErRelP lenv .box b
  | construct (ind : InductiveId) (c : Nat) :
      ErRelP lenv (.construct ind c List.nil) (.construct ind c List.nil)
  | app {f f' a a' : LBTerm} : ErRelP lenv f f' → ErRelP lenv a a' → ErRelP lenv (.app f a) (.app f' a')
  | par {f f' a : LBTerm} : ErRelP lenv f f' → paramPos lenv f' = true → ErRelP lenv (.app f a) (.app f' .box)

/-- At right values without `λ` (first-order values), `VRel` is `ErRelP` (`ErRel` up to the
parameters of constructors). -/
theorem vrel_errel {k : Nat} {v w : LBTerm} (h : VRel fl lenv k v w) (hw : noLam w = true) :
    ErRelP lenv v w := by
  rw [vrel_eq] at h
  induction h with
  | box w => exact .box w
  | lam => simp [noLam] at hw
  | ctor ind c => exact .construct ind c
  | capp _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [noLam, Bool.and_eq_true] at hw
    exact .app (ih₁ hw.1) (ih₂ hw.2)
  | cpar _ _ hp _ _ _ ih =>
    simp only [noLam, Bool.and_eq_true] at hw
    exact .par (ih hw.1) hp
  | fix0 => simp [noLam] at hw
  | fapp _ hf' _ _ _ _ _ _ _ _ =>
    simp [noLam, noLam_fixApp hf'] at hw

end NaturalModel.EraseSim2
