import NaturalModel.Er.Gen.WalkSpine

/-!
# The walk through an alternative

The branch of a constructor binds all its fields at once, and a walk opens an alternative one binder at a time.
`Open` is the state of a walk whose scope does not cover the typing context yet; `Open.arg` binds one more variable of
the source with a given value. `walkAlt_snd`: if `walkAlt` accepts the alternative `e` under `r` binders, then `e`
applied to the last `r` values of the scope has the emitted erasure.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst WHRed)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an)

variable {ζ : Sigs}

section opened

variable {L : Type} {R : Option (Rc ζ)} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name}

/-- **The state of a walk whose scope need not cover the context.** -/
structure Open (E : Env ζ) (B : Binds ζ) (R : Option (Rc ζ)) {lps : List Name} (us : Fin lps.length → Metalean.Level 0) {m n₀ n : Nat}
    (Γ₀ : Ctx ζ lps.length 0 n₀) (Δ₀ : MLCtx ζ lps.length n₀) (τ : Subst ζ 0 n₀ n) (C : Cx ζ (Lab ζ) m n)
    (ls : List Local) (xs : List Slot) (k : Nat) : Prop where
  ok₀ : E[Γ₀] ⊢ ok
  loc : LocalsOK E B lps Γ₀ Δ₀ ls
  nobv : ∀ i, Δ₀.findB i = none
  fresh : ∀ j, k ≤ j → Δ₀.findF (fv j) = none
  wfC : E[C.Γ] ⊢ ok
  sub: SubstWF E Γ₀{us} C.Γ τ
  len : xs.length = m
  scope : ∀ (i : Nat) (x : FVarId) (g : SlotTag), xs[i]? = some (some (x, g)) → ∃ (v : Fin m)
    (t : Metalean.Expr ζ lps.length n₀), v.val + i + 1 = m ∧ Δ₀.findF x = some t ∧ C.s v = tm us τ t ∧ C.mk v = none ∧
      TagOK E B R C g (tm us τ t)
  self : SelfOK E R C

variable {us : Fin lps.length → Metalean.Level 0} {m n₀ n : Nat} {Γ₀ : Ctx ζ lps.length 0 n₀}
  {Δ₀ : MLCtx ζ lps.length n₀} {τ : Subst ζ 0 n₀ n} {C : Cx ζ (Lab ζ) m n} {ls : List Local}
  {xs : List Slot} {k : Nat}

theorem Node.open (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) : Open E B R us Γ₀ Δ₀ τ C ls xs k :=
  ⟨h.ok₀, h.loc, h.nobv, h.fresh, h.wfC, h.sub, h.len, h.scope, h.self⟩

theorem Open.node (h : Open E B R us Γ₀ Δ₀ τ C ls xs k) (hc : C.Cover) : Node E B R us Γ₀ Δ₀ τ C ls xs k :=
  ⟨h.ok₀, h.loc, h.nobv, h.fresh, h.wfC, h.sub, h.len, h.scope, hc, h.self⟩

theorem Open.defeq (h : Open E B R us Γ₀ Δ₀ τ C ls xs k) {a b T : Metalean.Expr ζ lps.length n₀}
    (ha : E[Γ₀] ⊢ a ≡ b : T) : E[C.Γ] ⊢ tm us τ a ≡ tm us τ b : tm us τ T := (ha.instLevel us).substitution h.sub

/-- A weakened term does not see the new value. -/
theorem tm_wk_extend (us : Fin lps.length → Metalean.Level 0) (τ : Subst ζ 0 n₀ n) (v : Metalean.Expr ζ 0 n)
    (t : Metalean.Expr ζ lps.length n₀) : tm us (τ.extend v) t.wk = tm us τ t := by
  show (t.wk{us}).subst (τ.extend v) = _
  have e : t.wk{us} = (t{us}).wk := by simp [Metalean.Expr.wk]
  rw [e, Metalean.Expr.wk_subst_extend]

/-- **One more variable with a given value.** -/
theorem Open.arg (h : Open E B R us Γ₀ Δ₀ τ C ls xs k) {x : Name} {A : Expr} {A' : Metalean.Expr ζ lps.length n₀}
    (hA : TrM E B lps Γ₀ Δ₀ A A') (hA' : E[Γ₀] ⊢ A' typ) {v : Metalean.Expr ζ 0 n} (hv : E[C.Γ] ⊢ v : tm us τ A')
    {g : SlotTag} (hg : TagOK E B R (C.letv v) g v) :
    Open E B R us (Γ₀.snoc A') (Δ₀.pushLam (some (fv k))) (τ.extend v) (C.letv v) (⟨fv k, x, A, none⟩ :: ls)
      (some (fv k, g) :: xs) (k + 1) := by
  have hx := h.fresh k (Nat.le_refl k)
  obtain ⟨u, hu⟩ := hA'
  refine ⟨.snoc h.ok₀ ⟨u, hu⟩, h.loc.pushFVar hx hA ⟨u, hu⟩ h.ok₀, fun i => ?_, fun j hj => ?_,
    h.wfC, Metalean.SubstEq.extend hv h.sub, by simp [h.len], fun i y g' hy => ?_, h.self.letv v⟩
  · simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, h.nobv i]
  · simp [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, fv_beq (show k ≠ j by omega), h.fresh j (by omega)]
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have e : tm us (τ.extend v) (.var (Fin.last n₀)) = v := Subst.extend_last ..
      refine ⟨Fin.last m, .var (Fin.last n₀), by simp, ?_, ?_, ?_, e.symm ▸ hg⟩
      · simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]
      · show C.s.extend v (Fin.last m) = τ.extend v (Fin.last n₀)
        rw [Subst.extend_last, Subst.extend_last]
      · exact Fin.snoc_last (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _
    | succ i =>
      simp only [List.getElem?_cons_succ] at hy
      obtain ⟨w, t, hw, ht, hs, hm, hg'⟩ := h.scope i y g' hy
      refine ⟨w.castSucc, t.wk, by simp; omega, ?_, ?_, ?_, (tm_wk_extend us τ v t).symm ▸ hg'.letv v⟩
      · simp [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, MLCtx.findF_ne hx ht, ht]
      · rw [tm_wk_extend]
        exact (Subst.extend_castSucc ..).trans hs
      · exact (Fin.snoc_castSucc (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _ _).trans hm

section first

variable {C : Cx ζ L m n}

/-- The first `i` of the values `v`. -/
def Cx.first (C : Cx ζ L m n) {N : Nat} (v : Fin N → Metalean.Expr ζ 0 n) (i : Nat) (h : i ≤ N) : Cx ζ L (m + i) n :=
  C.bind fun a : Fin i => v (a.castLE h)

theorem Cx.first_zero (C : Cx ζ L m n) {N : Nat} (v : Fin N → Metalean.Expr ζ 0 n) : C.first v 0 (Nat.zero_le N) = C := by
  obtain ⟨Γ, eqs, s, mk⟩ := C
  simp only [Cx.first, Cx.bind, Cx.of.injEq, heq_eq_eq, true_and]
  exact ⟨by funext i; exact Fin.append_left _ _ i, by funext i; exact Fin.append_left _ _ i⟩

theorem Cx.first_succ (C : Cx ζ L m n) {N : Nat} (v : Fin N → Metalean.Expr ζ 0 n) (i : Nat) (h : i + 1 ≤ N) :
    C.first v (i + 1) h = (C.first v i (Nat.le_of_succ_le h)).letv (v ⟨i, h⟩) := by
  simp only [Cx.first, Cx.bind, Cx.letv, Cx.of.injEq, heq_eq_eq, true_and]
  constructor
  · funext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine (Fin.append_right C.s (fun a : Fin (i + 1) => v (a.castLE h)) (Fin.last i)).trans ?_
      exact (Subst.extend_last (σ := Fin.append C.s fun a : Fin i => v (a.castLE _))
        (value := v ⟨i, h⟩)).symm
    · refine Eq.trans ?_ (Subst.extend_castSucc (σ := Fin.append C.s fun a : Fin i => v (a.castLE _)) ..).symm
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · rw [Fin.append_left]
        exact Fin.append_left _ _ a
      · rw [Fin.append_right]
        exact Fin.append_right _ _ a.castSucc
  · funext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact (Fin.append_right C.mk (fun _ : Fin (i + 1) => none) (Fin.last i)).trans
        (Fin.snoc_last (α := fun _ => Option (Mark ζ L n)) _ _).symm
    · refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ => Option (Mark ζ L n)) _ _ a).symm
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · rw [Fin.append_left]
        exact Fin.append_left _ _ a
      · rw [Fin.append_right]
        exact Fin.append_right _ _ a.castSucc

end first

theorem BaseOK.first {g : Tag} {T : Metalean.Expr ζ 0 n} (h : BaseOK E R C g T) {N : Nat} (v : Fin N → Metalean.Expr ζ 0 n) :
    ∀ (i : Nat) (hi : i ≤ N), BaseOK E R (C.first v i hi) g T
  | 0, _ => by rw [Cx.first_zero]; exact h
  | i + 1, hi => by rw [Cx.first_succ]; exact (h.first v i _).letv _

/-- Equal heads of a typed application spine. -/
theorem appList_cong (hE : EnvWF E) {ℓ : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) : ∀ {as : List (Metalean.Expr ζ ℓ n)}
    {f g F T : Metalean.Expr ζ ℓ n}, E[Γ] ⊢ f ≡ g : F → E[Γ] ⊢ f.appList as : T →
      E[Γ] ⊢ f.appList as ≡ g.appList as : T
  | [], _, _, _, _, hf, hT => Defeq.retype hE hΓ hf hT
  | a :: as, f, g, _, _, hf, hT => by
    obtain ⟨⟨T₁, hT₁⟩, -⟩ := InstPre.appList_inv (f := .app f a) (as := as) hT
    obtain ⟨A₂, B₂, hl, ha₂, -⟩ := hT₁.app_inv
    exact appList_cong hE hΓ (f := .app f a) (g := .app g a) (Defeq.app (Defeq.retype hE hΓ hf hl) ha₂) hT

end opened

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

/-- **The walk through an alternative**: `e` applied to the values that are not bound yet. The values have the tags
`gs`. -/
theorem walkAlt_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec) {m n Nf : Nat}
    {C : Cx ζ (Lab ζ) m n} {v : Fin Nf → Metalean.Expr ζ 0 n} (hc : (C.first v Nf (Nat.le_refl _)).Cover) :
    ∀ (gs : List SlotTag) (i : Nat) (hi : i ≤ Nf) (_ : i + gs.length = Nf)
      (_ : ∀ (q : Nat) (g : SlotTag) (hq : i + q < Nf), gs[q]? = some g →
        TagOK E B R (C.first v (i + q + 1) hq) g (v ⟨i + q, hq⟩)) {n₀ : Nat}
      {Γ₀ : Ctx ζ w.lps.length 0 n₀}
      {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n} {ls : List Local} {xs : List Slot} {k : Nat}
      (_ : Open E B R us Γ₀ Δ₀ τ (C.first v i hi) ls xs k) {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀}
      {tb : LBTerm}, ConstsIn Old e → TrM E B w.lps Γ₀ Δ₀ e t → (∃ T, E[Γ₀] ⊢ t : T) →
      Typed E C.Γ ((tm us τ t).appList ((List.ofFn v).drop i)) → walkAlt w rec gs ls xs k e tb = true →
      ErV E (genSys E ρ N A) (C.first v Nf (Nat.le_refl _)) ((tm us τ t).appList ((List.ofFn v).drop i)) (an tb) := by
  intro gs
  induction gs with
  | nil =>
    intro i hi hir hgs n₀ Γ₀ Δ₀ τ ls xs k h e t tb ho he ht hty hw
    obtain rfl : i = Nf := by simpa using hir
    rw [List.drop_eq_nil_of_le (by simp)]
    simp only [walkAlt] at hw
    exact hr (h.node hc) ho he ht hw
  | cons g r ih =>
    intro i hi hir hgs n₀ Γ₀ Δ₀ τ ls xs k h e t tb ho he ht hty hw
    rw [List.length_cons] at hir
    have hiN : i < Nf := by omega
    have hg0 : TagOK E B R ((C.first v i hi).letv (v ⟨i, hiN⟩)) g (v ⟨i, hiN⟩) := by
      have := hgs 0 g hiN rfl
      rwa [Cx.first_succ C v (i + 0) hiN] at this
    have hgs' : ∀ (q : Nat) (g : SlotTag) (hq : i + 1 + q < Nf), r[q]? = some g →
        TagOK E B R (C.first v (i + 1 + q + 1) hq) g (v ⟨i + 1 + q, hq⟩) := by
      intro q g' hq hg'
      have h1 := hgs (q + 1) g' (by omega) (by simpa using hg')
      have key : ∀ a b (ha : a < Nf) (hb : b < Nf), a = b → TagOK E B R (C.first v (a + 1) ha) g' (v ⟨a, ha⟩) →
          TagOK E B R (C.first v (b + 1) hb) g' (v ⟨b, hb⟩) := by
        rintro a _ ha hb rfl h; exact h
      exact key _ _ _ _ (by omega) h1
    have hdrop : (List.ofFn v).drop i = v ⟨i, hiN⟩ :: (List.ofFn v).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hiN)]; simp
    rw [hdrop] at hty ⊢
    have hwf : E[C.Γ] ⊢ ok := h.wfC
    obtain ⟨Ta, hTa⟩ := hty
    obtain ⟨⟨T₁, hT₁⟩, -⟩ := InstPre.appList_inv (f := .app (tm us τ t) (v ⟨i, hiN⟩)) hTa
    obtain ⟨A₂, B₂, hf₂, hv₂, -⟩ := hT₁.app_inv
    -- the step for a type `Π D' C'` of `t` and a term `t₂` that is `t` applied to the new variable
    have step : ∀ {x : Name} {D : Expr} {D' : Metalean.Expr ζ w.lps.length n₀}
        {C' : Metalean.Expr ζ w.lps.length (n₀ + 1)} {e₂ : Expr} {t₂ T₂ : Metalean.Expr ζ w.lps.length (n₀ + 1)},
        TrM E B w.lps Γ₀ Δ₀ D D' → E[Γ₀] ⊢ D' typ → E[Γ₀] ⊢ t : .forallE D' C' → ConstsIn Old e₂ →
        TrM E B w.lps (Γ₀.snoc D') (Δ₀.pushLam (some (fv k))) e₂ t₂ → E[Γ₀.snoc D'] ⊢ t₂ : T₂ →
        (E[C.Γ] ⊢ v ⟨i, hiN⟩ : tm us τ D' → ∃ F, E[C.Γ] ⊢ .app (tm us τ t) (v ⟨i, hiN⟩) ≡
          tm us (τ.extend (v ⟨i, hiN⟩)) t₂ : F) →
        walkAlt w rec r (⟨fv k, x, D, none⟩ :: ls) (some (fv k, g) :: xs) (k + 1) e₂ tb = true →
        ErV E (genSys E ρ N A) (C.first v Nf (Nat.le_refl _))
          ((tm us τ t).appList (v ⟨i, hiN⟩ :: (List.ofFn v).drop (i + 1))) (an tb) := by
      intro x D D' C' e₂ t₂ T₂ hD hDt htp ho₂ he₂ ht₂ hconv hw₂
      have hv : E[C.Γ] ⊢ v ⟨i, hiN⟩ : tm us τ D' := by
        have h1 := Defeq.uniqTy W.wf hwf hf₂ (h.defeq htp)
        exact (TypeEq.forallE_inj W.wf hwf h1).1.conv hv₂
      obtain ⟨F, hd⟩ := hconv hv
      have h' := h.arg (x := x) hD hDt (v := v ⟨i, hiN⟩) hv hg0
      rw [← Cx.first_succ C v i hiN] at h'
      have hd2 := appList_cong W.wf hwf (as := (List.ofFn v).drop (i + 1)) hd hTa
      have key := ih (i + 1) hiN (by omega) hgs' h' ho₂ he₂ ⟨_, ht₂⟩ ⟨_, hd2.right⟩ hw₂
      exact key.conv cvIn_gen hc (.defeq hd2)
    have hx := h.fresh k (Nat.le_refl k)
    have eta : ∀ {T : Expr} {x : Name} {D b : Expr} {bi : BinderInfo},
        Pure.inferType ⟨w.decls⟩ oracleFuel ls .nil e = .ok T → Pure.whnf ⟨w.decls⟩ oracleFuel ls T = .ok (.forallE x D b bi) →
        walkAlt w rec r (⟨fv k, x, D, none⟩ :: ls) (some (fv k, g) :: xs) (k + 1) (.app e (.fvar (fv k))) tb = true →
        ErV E (genSys E ρ N A) (C.first v Nf (Nat.le_refl _))
          ((tm us τ t).appList (v ⟨i, hiN⟩ :: (List.ofFn v).drop (i + 1))) (an tb) := by
      intro T x D b bi hT hW hw
      obtain ⟨T', hT', htT⟩ := Pure.inferType_sound W.prog W.wf W.sub h.ok₀ h.loc h.nobv he ht hT
      obtain ⟨D', C', hD, hC, hDt, heq⟩ :=
        Pure.whnf_forallE (cx := ⟨w.decls⟩) W.prog W.wf W.sub h.ok₀ h.loc hT' htT.regular hW
      have htp := heq.conv htT
      have hok : E[Γ₀.snoc D'] ⊢ ok := .snoc h.ok₀ hDt
      have hv : TrM E B w.lps (Γ₀.snoc D') (Δ₀.pushLam (some (fv k))) (.fvar (fv k)) (.var (Fin.last n₀)) :=
        TrM.fvar (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote])
      obtain ⟨t₂, ht₂, hred⟩ := TrM.apps (TrM.weakFV (A := D') hx he) (.cons hv .nil)
      have happ := app_var_typed htp hok
      have hd := Metalean.WHRedS.defeq W.wf hok hred happ
      refine step (x := x) hD hDt htp (show ConstsIn Old (.app e (.fvar (fv k))) from ⟨ho, trivial⟩) ht₂ hd.right
        (fun hv => ?_) hw
      have := (h.arg (x := x) hD hDt hv hg0).defeq hd
      have e1 : tm us (τ.extend (v ⟨i, hiN⟩)) (.app t.wk (.var (Fin.last n₀))) = .app (tm us τ t) (v ⟨i, hiN⟩) := by
        show Metalean.Expr.app (tm us (τ.extend _) t.wk) (τ.extend _ (Fin.last n₀)) = _
        rw [Subst.extend_last, tm_wk_extend]
      exact ⟨_, e1 ▸ this⟩
    by_cases hlam : ∃ x D b bi, e = .lam x D b bi
    · obtain ⟨x, D, b, bi, rfl⟩ := hlam
      rw [walkAlt] at hw
      obtain ⟨D', b', rfl, hD, hb⟩ := Steps.trM_lam_inv he
      obtain ⟨T, ht⟩ := ht
      obtain ⟨U, hDt, hbt, hTy⟩ := ht.lam_inv
      refine step (x := x) hD hDt (hTy.conv ht) (Steps.ConstsIn_inst_fvar (show ConstsIn Old b from ho.2)) (TrM.inst_fvar hx hb) hbt (fun hv => ?_) hw
      refine ⟨T₁, ?_⟩
      have := Metalean.WHRed.beta_defeq W.wf hwf hT₁
      have e1 : (((b'{us}).subst τ.lift).inst (v ⟨i, hiN⟩)) = tm us (τ.extend (v ⟨i, hiN⟩)) b' :=
        Metalean.Expr.inst_subst_lift ..
      exact e1 ▸ this
    · rw [walkAlt.eq_3 _ _ _ _ _ _ _ _ _ fun x D b bi h => hlam ⟨x, D, b, bi, h⟩] at hw
      split at hw
      · rename_i T hT
        split at hw
        · rename_i x D b bi hW
          exact eta hT hW hw
        · cases hw
      · cases hw

end NaturalModel.E4.Gen
