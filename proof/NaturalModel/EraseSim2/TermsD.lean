import NaturalModel.EraseSim2.LogRelG
import NaturalModel.EraseSim2.Wk
import NaturalModel.EraseSim.Special
import NaturalModel.EraseSim2.Pbl
import NaturalModel.EraseSim.Ctor

/-!
# The term lemma over contexts with `let`-bound locals

Left: the pipeline's erasure `tb` of a Lean term in a context `Δ` of λ- and `let`-bound locals
(one λ□ variable per local). Right: `erG Ep t` for a translation `t` (`TrM`), over the Metalean
variables of the λ-bound locals only (`erG` inlines `let`). The substitution relation `SD Δ`
relates a left closing substitution (one closed value per local) with a right one (one closed
value per Metalean variable): the left entry of a local `d` is `CR`-related to the right instance
of `erG Ep d` (for a λ-bound local, the right entry of its variable; for a `let`-bound local, the
right instance of the inlined value, a term that the right side may never evaluate).

`erases_orelD` is proved by induction on `Erases`, for outputs in `coreL` (`coreOK`
plus `letIn`; `PBL` requires the bound value to be in `LValL`: λ, `□`, variable, or constructor
applied within its arity to such). The constructor, `casesOn`-reduced
and spine cases are the fields of `ErasesSim2Open`.
-/

namespace NaturalModel.EraseSim2

open Lean EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real NaturalModel.Asm

/-- Left bound values that evaluate at every instance (decidable form of `LVal`). -/
def lvalB : LBTerm → Bool
  | .lambda .. => true
  | .box => true
  | .bvar _ => true
  | _ => false

theorem lval_of_lvalB : ∀ {v : LBTerm}, lvalB v = true → LVal v
  | .lambda .., _ => trivial
  | .box, _ => trivial
  | .bvar _, _ => trivial

/-- The λ□ core of the term lemma: `coreOK` and `let` (its bound value is constrained
by `PBL`, `LValL`). -/
def coreL : LBTerm → Bool
  | .box | .bvar _ | .const _ => true
  | .lambda _ b => coreL b
  | .app f a => !isBoxT f && coreL f && coreL a
  | .letIn _ v b => coreL v && coreL b
  | .construct _ _ List.nil => true
  | _ => false

theorem coreL_of_coreOK : ∀ {t : LBTerm}, coreOK t = true → coreL t = true
  | .box, _ | .bvar _, _ | .const _, _ => rfl
  | .lambda _ b, h => by simp only [coreOK] at h; simp only [coreL]; exact coreL_of_coreOK h
  | .app f a, h => by
    simp only [coreOK, Bool.and_eq_true] at h
    simp only [coreL, Bool.and_eq_true]
    exact ⟨⟨h.1.1, coreL_of_coreOK h.1.2⟩, coreL_of_coreOK h.2⟩
  | .construct _ _ List.nil, _ => rfl
  | .construct _ _ (_ :: _), h => by simp [coreOK] at h
  | .fvar _, h | .letIn .., h | .case .., h | .proj .., h | .fix .., h | .prim _, h => by
    simp [coreOK] at h

theorem coreL_mkApps_head : ∀ {h : LBTerm} {l : List LBTerm}, coreL (mkApps h l) = true →
    coreL h = true
  | _, [], hc => hc
  | _, _ :: l, hc => by
    have := coreL_mkApps_head (l := l) hc
    simp only [coreL, Bool.and_eq_true] at this
    exact this.1.2

/-- The spine condition of `spine_box`. -/
def spineOK : LBTerm → Bool
  | .app f _ => !isBoxT f && spineOK f
  | .fix .. => false
  | .fvar _ => false
  | _ => true

theorem spineOK_of_coreL : ∀ {t : LBTerm}, coreL t = true → spineOK t = true
  | .app f a, h => by
    simp only [coreL, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [spineOK, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨h.1.1, spineOK_of_coreL h.1.2⟩
  | .fix .., h => by simp [coreL] at h
  | .fvar _, h => by simp [coreL] at h
  | .box, _ | .bvar _, _ | .lambda .., _ | .letIn .., _ | .const _, _
  | .construct .., _ | .case .., _ | .proj .., _ | .prim _, _ => rfl

section Spine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- `spine_box` with the weaker `spineOK` in place of `coreOK`. -/
theorem spine_box' (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Expr}
    {tb : LBTerm} (h : Erases E B lps σ Γ Δ e tb) :
    ∀ c us, e.getAppFn = .const c us → ¬ SpecialSpine σ e → spineOK tb = true →
      ErasesDeps E B σ lenv tb → ∀ b, B c = some b → b.isSpecial = true → tb = .box := by
  refine Erases.rec
    (motive_1 := fun {n} Γ Δ e tb _ => ∀ c us, e.getAppFn = .const c us → ¬ SpecialSpine σ e →
      spineOK tb = true → ErasesDeps E B σ lenv tb → ∀ b, B c = some b → b.isSpecial = true →
      tb = .box)
    (motive_2 := fun _ _ _ _ _ _ => True)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case done | alam | intro => intros; trivial
  case bvar | fvar | lam | letE | proj | litZero | litSucc | mdata =>
    intros; rename_i he _ _ _ _ _ _
    simp [Expr.getAppFn] at he
  case app =>
    intro f n Γ Δ f' a a' _ _ _ ihf _ c us he hns hc hd b hB hsp
    simp only [spineOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases hd with
    | app hdf _ =>
      have := ihf c us (by simpa [Expr.getAppFn] using he)
        (fun h => hns (specialSpine_app h)) hc.2 hdf b hB hsp
      subst this
      simp [isBoxT] at hc
  case const =>
    intro c n Γ Δ us _ _ _ c' us' he _ _ hd b hB hsp
    simp only [Expr.getAppFn, Expr.const.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (const_not_special henv hsub hinjB hdefs hB hsp hd).elim
  case fixVar | constFix => intros; rename_i hc _ _ _ _; simp [spineOK] at hc
  case ctor =>
    intro c cv iid n Γ Δ us as as' h₁ _ _ _ _ _ _ c' us' he hns
    exact (hns ⟨c, us, mkAppN_const_getAppFn _ _ _, .inl ⟨cv, h₁⟩⟩).elim
  case cases =>
    intro c iv us iid n Γ Δ maj maj' pre alts extra brs extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns ⟨c, us, mkAppN_const_getAppFn _ _ _, .inr (.inl (by rw [h₁]; rfl))⟩).elim
  case casesReduced =>
    intro c iv cn cv n Γ Δ alt alt' us maj pre extra extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns ⟨c, us, mkAppN_const_getAppFn _ _ _, .inr (.inl (by rw [h₁]; rfl))⟩).elim
  case eta =>
    intro c us e' n Γ Δ t as h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (etaSpine_isSome h₁))).elim
  case quotMk =>
    intro c qv n Γ Δ a a' us α r extra extra' h₁ h₂
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁, h₂, quotEvalArity]))).elim
  case quotLift =>
    intro c qv n Γ Δ f f' q q' us α r β hh extra extra' h₁ h₂
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁, h₂, quotEvalArity]))).elim
  case recLet =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra mins' is' extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁]))).elim
  case recFix =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra ws is' extra' h₁
    intros; rename_i hns _ _ _ _ _
    exact (hns (specialSpine_of_specialArity (mkAppN_const_getAppFn _ _ _)
      (by simp [specialArity, h₁]))).elim
  case box => intros; rfl

end Spine

/-! ## Contexts and the substitution relation -/

section Ctx
variable {ζ : Metalean.Sigs}

/-- Contexts of bound locals only (no traversal free variables). -/
def LetCtx {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) : Prop := ∀ p ∈ Δ, p.1 = none

theorem LetCtx.findF {ℓ n : Nat} (x : FVarId) :
    ∀ {Δ : MLCtx ζ ℓ n}, LetCtx Δ → Δ.findF x = none
  | [], _ => rfl
  | (none, d) :: Δ, h => by
    simp only [MLCtx.findF]
    exact LetCtx.findF x fun q hq => h q (List.mem_cons_of_mem _ hq)
  | (some y, d) :: Δ, h => absurd (h _ List.mem_cons_self) (by simp)

theorem LetCtx.pushLam {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} (h : LetCtx Δ) : LetCtx (Δ.pushLam none) := by
  intro p hp
  simp only [MLCtx.pushLam, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨q, hq, rfl⟩
  · rfl
  · exact h q hq

theorem LetCtx.cons {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} (h : LetCtx Δ) (d : MLDecl ζ ℓ n) :
    LetCtx ((none, d) :: Δ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rfl
  · exact h p hp

theorem findB_lt {ℓ n : Nat} : ∀ {Δ : MLCtx ζ ℓ n} {i : Nat} {d : Metalean.Expr ζ ℓ n},
    Δ.findB i = some d → i < Δ.length
  | [], _, _, h => by simp [MLCtx.findB] at h
  | (none, _) :: _, 0, _, _ => by simp
  | (none, _) :: Δ, i + 1, _, h => by
    simp only [MLCtx.findB] at h
    have := findB_lt h
    simp; omega
  | (some _, _) :: Δ, i, _, h => by
    simp only [MLCtx.findB] at h
    have := findB_lt h
    simp; omega

end Ctx

section Rel
variable {ζ : Metalean.Sigs} (fl : WcbvFlags) (lenv : GlobalDeclarations) (Ep : ErParams ζ)

/-- The substitution relation of a context of bound locals. -/
def SD {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (k : Nat) (σl σr : List LBTerm) : Prop :=
  σl.length = Δ.length ∧ (∀ t ∈ σl, closedn 0 t = true ∧ LBEval fl lenv t t) ∧
    σr.length = n ∧ (∀ t ∈ σr, closedn 0 t = true) ∧
    ∀ (i : Nat) (d : Metalean.Expr ζ ℓ n) (hi : i < σl.length), Δ.findB i = some d →
      CR fl lenv k σl[i] (substl σr (erG Ep d))

/-- The relation of the term lemma. -/
def ORelD {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (a : LBTerm) (t : Metalean.Expr ζ ℓ n) : Prop :=
  closedn Δ.length a = true ∧ OR fl lenv (SD fl lenv Ep Δ) a (erG Ep t)

variable {fl lenv Ep}

theorem SD.ok {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) : SubOK fl lenv (SD fl lenv Ep Δ) Δ.length n where
  mono := fun ⟨h₁, h₂, h₃, h₄, h₅⟩ hk => ⟨h₁, h₂, h₃, h₄, fun i d hi hd => cr_mono (h₅ i d hi hd) hk⟩
  left := fun ⟨h₁, h₂, _⟩ => ⟨h₁, h₂⟩
  right := fun ⟨_, _, h₃, h₄, _⟩ => ⟨h₃, h₄⟩

theorem erG_closed (hc : Ep.Closed) {ℓ n : Nat} (t : Metalean.Expr ζ ℓ n) :
    closedn n (erG Ep t) = true := by
  have := er_instL Ep (fun _ => Metalean.Level.zero) t
  rw [erG, ← this]
  exact erClosed hc _

/-- Entering a λ binder. -/
theorem SD.push (hE : EpLift Ep) {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {k j : Nat}
    {σl σr : List LBTerm} {va wa : LBTerm} (h : SD fl lenv Ep Δ k σl σr) (hj : j < k)
    (hva : closedn 0 va = true) (hwa : closedn 0 wa = true) (hva' : LBEval fl lenv va va)
    (hwa' : LBEval fl lenv wa wa) (hr : VRel fl lenv j va wa) :
    SD fl lenv Ep (Δ.pushLam none) j (va :: σl) (wa :: σr) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨by simp [MLCtx.pushLam, h₁], ?_, by simp [h₃], ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hva, hva'⟩
    · exact h₂ t ht
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hwa
    · exact h₄ t ht
  · intro i d hi hd
    have hcl : ∀ t ∈ wa :: σr, closedn 0 t = true := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hwa
      · exact h₄ t ht
    match i, hi, hd with
    | 0, _, hd =>
      simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at hd
      subst hd
      have : erG Ep (Metalean.Expr.var (ζ := ζ) (ℓ := ℓ) (Fin.last n)) = .bvar 0 := by
        show LBTerm.bvar _ = _; simp
      simp only [List.getElem_cons_zero]
      rw [this, substl_bvar _ 0 hcl (by simp)]
      exact cr_of_vrel hva' hwa' hr
    | i + 1, hi, hd =>
      simp only [MLCtx.pushLam, MLCtx.findB] at hd
      rw [findB_map_wk] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [List.getElem_cons_succ]
      rw [erG_wk hE, substl_cons_lift]
      exact cr_mono (h₅ i d₀ (by simp at hi; omega) hd₀) (Nat.le_of_lt hj)

/-- Entering a `let` binder: the left entry is the left value of the bound term. -/
theorem SD.letE {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {k : Nat} {σl σr : List LBTerm} {va : LBTerm}
    {v₀ : Metalean.Expr ζ ℓ n} (h : SD fl lenv Ep Δ k σl σr) (hva : closedn 0 va = true)
    (hva' : LBEval fl lenv va va) (hr : CR fl lenv k va (substl σr (erG Ep v₀))) :
    SD fl lenv Ep ((none, .vlet v₀) :: Δ) k (va :: σl) σr := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨by simp [h₁], ?_, h₃, h₄, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hva, hva'⟩
    · exact h₂ t ht
  · intro i d hi hd
    match i, hi, hd with
    | 0, _, hd =>
      simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at hd
      subst hd
      exact hr
    | i + 1, hi, hd =>
      simp only [MLCtx.findB] at hd
      exact h₅ i d (by simp at hi; omega) hd

end Rel

/-! ## Inversion and erasure of `let` -/

section Inv
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem mkAppN_ne_letE {c : Name} {us : List Level} {as : List Expr} {x : Name} {T v b : Expr}
    {nd : Bool} : mkAppN (.const c us) as.toArray ≠ .letE x T v b nd := by
  intro h
  have := mkAppN_const_getAppFn c us as
  rw [h] at this
  simp [Expr.getAppFn] at this

theorem trM_letE_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Expr} {nd : Bool} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.letE x T v b nd) t) :
    ∃ T' v' b', t = .letE T' v' b'.wk ∧ TrM E B lps Γ Δ v v' ∧
      TrM E B lps Γ ((none, .vlet v') :: Δ) b b' := by
  generalize he : Expr.letE x T v b nd = e at h
  cases h with
  | letE _ hv hb => cases he; exact ⟨_, _, _, rfl, hv, hb⟩
  | special => exact absurd he.symm mkAppN_ne_letE
  | _ => cases he

theorem erG_letE_wk (Ep : ErParams ζ) {ℓ n : Nat} (T v : Metalean.Expr ζ ℓ n)
    (b : Metalean.Expr ζ ℓ n) : erG Ep (.letE T v b.wk) = erG Ep b := by
  have h₁ := er_instL Ep (fun _ => Metalean.Level.zero) (Metalean.Expr.letE T v b.wk)
  have h₂ := er_instL Ep (fun _ => Metalean.Level.zero) b
  rw [erG, erG, ← h₁, ← h₂]
  show erCore Ep (zn _) = erCore Ep (zn _)
  congr 1
  show zn (Metalean.Expr.letE _ _ (b.wk.instL _)) = _
  rw [zn_letE, show (b.wk).instL (fun _ => Metalean.Level.zero) =
    (b.instL (fun _ => Metalean.Level.zero)).wk from Metalean.Expr.instL_wk _ b,
    Metalean.Expr.inst_wk]
  rfl

theorem trM_lit_inv' {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {k : Nat} {t : Metalean.Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.lit (.natVal k)) t) :
    ∃ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) ∧ t = natLitM ηNat k := by
  generalize he : Lean.Expr.lit (.natVal k) = e at h
  cases h with
  | lit hB _ _ => cases he; exact ⟨_, hB, rfl⟩
  | special =>
    exfalso
    have hfn := congrArg Lean.Expr.getAppFn he
    rw [mkAppN_const_getAppFn] at hfn
    simp [Lean.Expr.getAppFn] at hfn
  | _ => cases he

theorem trM_lit_pred {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {k : Nat} {ηNat : Metalean.Head ζ (.inductive natSig)}
    (h : TrM E B lps Γ Δ (.lit (.natVal (k + 1))) (natLitM ηNat (k + 1))) :
    TrM E B lps Γ Δ (.lit (.natVal k)) (natLitM ηNat k) := by
  generalize he : Lean.Expr.lit (.natVal (k + 1)) = e at h
  generalize ht : natLitM (ℓ := lps.length) (n := n) ηNat (k + 1) = t at h
  cases h with
  | lit hB h0 h1 =>
    cases he
    rename_i η' _ _
    have : η' = ηNat := by
      simp only [natLitM] at ht
      cases ht; rfl
    subst this
    exact .lit hB h0 h1
  | special =>
    exfalso
    have hfn := congrArg Lean.Expr.getAppFn he
    rw [mkAppN_const_getAppFn] at hfn
    simp [Lean.Expr.getAppFn] at hfn
  | _ => cases he

theorem trM_quotMk_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {α r a : Expr} {extra : List Expr} {η : Metalean.Head ζ .quot}
    {t : Metalean.Expr ζ lps.length n} (hB : B c = some (.quot η .ctor))
    (h : TrM E B lps Γ Δ (mkAppN (.const c us) ([α, r, a] ++ extra).toArray) t) :
    ∃ u α' r' a', ∃ rest : List (Metalean.Expr ζ lps.length n),
      t = (Metalean.Expr.quotMk η u α' r' a').appList rest ∧ TrM E B lps Γ Δ a a' ∧
      extra.length = rest.length ∧
      ∀ (i : Nat) x x', extra[i]? = some x → rest[i]? = some x' → TrM E B lps Γ Δ x x' := by
  rw [mkAppN_eq_foldl] at h
  generalize hm : ([α, r, a] ++ extra).foldl Lean.Expr.app (Lean.Expr.const c us) = m at h
  have hfn : m.getAppFn = .const c us := by rw [← hm, foldl_app_getAppFn]; rfl
  cases h with
  | bvar | fvar | sort | lam | forallE | letE | mdata | lit | projStruct | projProof =>
    cases hfn
  | const hc =>
    cases hfn
    rw [hB] at hc
    cases hc
  | app hns =>
    exact absurd ⟨c, us, _, hfn, hB, rfl⟩ hns
  | @special c' us' _ _ _ as₂ as' b _ hb _ hl hargs hsat =>
    rw [mkAppN_eq_foldl] at hm
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hm
    rw [hB] at hb
    cases hb
    cases hsat with
    | quotEta _ hlt _ => simp [quotArity] at hlt hl; omega
    | quotMk _ =>
      refine ⟨_, _, _, _, _, rfl, hargs 2 a _ rfl rfl, by simp at hl; omega, ?_⟩
      intro i x x' hx hx'
      exact hargs (3 + i) x x' (by simpa [Nat.add_comm] using hx) (by simpa [Nat.add_comm] using hx')

theorem trM_quotLift_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {α r β f hh q : Expr} {extra : List Expr} {η : Metalean.Head ζ .quot}
    {t : Metalean.Expr ζ lps.length n} (hB : B c = some (.quot η .lift))
    (h : TrM E B lps Γ Δ (mkAppN (.const c us) ([α, r, β, f, hh, q] ++ extra).toArray) t) :
    ∃ u v α' r' β' f' h' q', ∃ rest : List (Metalean.Expr ζ lps.length n),
      t = (Metalean.Expr.quotLift η u v α' r' β' f' h' q').appList rest ∧ TrM E B lps Γ Δ f f' ∧
      TrM E B lps Γ Δ q q' ∧ extra.length = rest.length ∧
      ∀ (i : Nat) x x', extra[i]? = some x → rest[i]? = some x' → TrM E B lps Γ Δ x x' := by
  rw [mkAppN_eq_foldl] at h
  generalize hm : ([α, r, β, f, hh, q] ++ extra).foldl Lean.Expr.app (Lean.Expr.const c us) = m at h
  have hfn : m.getAppFn = .const c us := by rw [← hm, foldl_app_getAppFn]; rfl
  cases h with
  | bvar | fvar | sort | lam | forallE | letE | mdata | lit | projStruct | projProof =>
    cases hfn
  | const hc =>
    cases hfn
    rw [hB] at hc
    cases hc
  | app hns =>
    exact absurd ⟨c, us, _, hfn, hB, rfl⟩ hns
  | @special c' us' _ _ _ as₂ as' b _ hb _ hl hargs hsat =>
    rw [mkAppN_eq_foldl] at hm
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hm
    rw [hB] at hb
    cases hb
    cases hsat with
    | quotEta _ hlt _ => simp [quotArity] at hlt hl; omega
    | quotLift _ =>
      refine ⟨_, _, _, _, _, _, _, _, _, rfl, hargs 3 f _ rfl rfl, hargs 5 q _ rfl rfl,
        by simp at hl; omega, ?_⟩
      intro i x x' hx hx'
      exact hargs (6 + i) x x' (by simpa [Nat.add_comm] using hx) (by simpa [Nat.add_comm] using hx')

end Inv

theorem substl_mkApps : ∀ (σ : List LBTerm) (f : LBTerm) (args : List LBTerm),
    substl σ (mkApps f args) = mkApps (substl σ f) (args.map (substl σ))
  | σ, f, [] => rfl
  | σ, f, a :: args => by
    simp only [mkApps, List.map_cons]
    rw [substl_mkApps σ (.app f a) args, substl_app]

theorem lvalL_term {fl : WcbvFlags} {lenv : GlobalDeclarations}
    (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    {v : LBTerm} (hv : LValL lenv v) (hcv : closedn nl v = true) {k : Nat} {σl σr : List LBTerm}
    (hσ : S k σl σr) : ∃ va, LBEval fl lenv (substl σl v) va := by
  induction hv with
  | lam na b => exact lval_term hS (v := .lambda na b) trivial hcv hσ
  | box => exact lval_term hS (v := .box) trivial hcv hσ
  | bvar i => exact lval_term hS (v := .bvar i) trivial hcv hσ
  | @ctor ind c args mdecl idecl cdecl hlk hlen _ ih =>
    have hca := (cl_mkApps.mp hcv).2
    rw [substl_mkApps, substl_closed σl _ rfl]
    have : ∀ (l : List LBTerm), l.length ≤ mdecl.npars + cdecl.nargs → (∀ a ∈ l, a ∈ args) →
        ∃ vs, LBEval fl lenv (mkApps (.construct ind c List.nil) (l.map (substl σl)))
          (mkApps (.construct ind c List.nil) vs) ∧ vs.length = l.length := by
      intro l
      induction l using es_rev_ind with
      | hnil => intro _ _; exact ⟨List.nil, .atom (by simp [mkApps, lbAtom, hfl, hlk]), rfl⟩
      | hsnoc l z ihl =>
        intro hl hmem
        obtain ⟨vs, hvs, hlvs⟩ := ihl (by simp at hl; omega) (fun a ha => hmem a (by simp [ha]))
        have hz : z ∈ args := hmem z (by simp)
        obtain ⟨vz, hvz⟩ := ih z hz (hca z hz)
        refine ⟨vs ++ [vz], ?_, by simp [hlvs]⟩
        rw [List.map_append, List.map_singleton, es_mkApps_snoc, es_mkApps_snoc]
        exact .construct hfl hlk hvs (by simp at hl; omega) hvz
    obtain ⟨vs, hvs, -⟩ := this args hlen (fun a ha => ha)
    exact ⟨_, hvs⟩


/-! ## Constructor spines with value parameters -/

theorem lbeval_ctorSpine {fl : WcbvFlags} {lenv : GlobalDeclarations}
    (hfl : fl.with_constructor_as_block = false) {ind : InductiveId} {c : Nat} :
    ∀ (l : List LBTerm) {w : LBTerm}, LBEval fl lenv (mkApps (.construct ind c List.nil) l) w →
      ∃ l', w = mkApps (.construct ind c List.nil) l' ∧ l'.length = l.length := by
  intro l
  induction l using es_rev_ind with
  | hnil =>
    intro w h
    cases h with
    | atom => exact ⟨[], rfl, rfl⟩
    | constructBlock hb => rw [hfl] at hb; cases hb
  | hsnoc l z ih =>
    intro w h
    rw [es_mkApps_snoc] at h
    have nb : ∀ l', mkApps (.construct ind c List.nil) l' ≠ .box := by
      intro l' e
      rcases List.eq_nil_or_concat l' with rfl | ⟨i, x, rfl⟩
      · cases e
      · rw [List.concat_eq_append, es_mkApps_snoc] at e; cases e
    have nl : ∀ l' na b, mkApps (.construct ind c List.nil) l' ≠ .lambda na b := by
      intro l' na b e
      rcases List.eq_nil_or_concat l' with rfl | ⟨i, x, rfl⟩
      · cases e
      · rw [List.concat_eq_append, es_mkApps_snoc] at e; cases e
    cases h with
    | box h₁ _ => obtain ⟨l', e, -⟩ := ih h₁; exact absurd e.symm (nb l')
    | beta h₁ _ _ => obtain ⟨l', e, -⟩ := ih h₁; exact absurd e.symm (nl l' _ _)
    | fix _ h₁ _ _ _ =>
      obtain ⟨l', e, -⟩ := ih h₁
      have := congrArg headOf e
      simp [headOf_mkApps, headOf] at this
    | fixValue _ h₁ _ _ _ =>
      obtain ⟨l', e, -⟩ := ih h₁
      have := congrArg headOf e
      simp [headOf_mkApps, headOf] at this
    | fix' _ h₁ _ _ _ =>
      obtain ⟨l', e, -⟩ := ih h₁
      have := congrArg headOf e
      simp [headOf_mkApps, headOf] at this
    | @construct _ _ _ _ _ _ _ _ a' _ _ h₁ _ _ =>
      obtain ⟨l', e, hl⟩ := ih h₁
      refine ⟨l' ++ [a'], ?_, by simp [hl]⟩
      rw [es_mkApps_snoc, e]
    | appCong h₁ hnot _ =>
      obtain ⟨l', rfl, -⟩ := ih h₁
      simp [isConstructApp, headOf_mkApps, headOf] at hnot
    | atom h => simp [lbAtom] at h

theorem npOf_of_lookupCtor {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat}
    {md : MutualInductiveBody} {id : OneInductiveBody} {cd : ConstructorBody}
    (h : lookupCtor lenv ind c = some (md, id, cd)) : npOf lenv ind = md.npars := by
  unfold lookupCtor at h
  unfold npOf
  cases hl : lookupInd lenv ind with
  | none => simp [hl] at h
  | some q =>
    obtain ⟨mib, oib⟩ := q
    cases hc : oib.ctors[c]? with
    | none => simp [hl, hc] at h
    | some cb => simp_all

/-- A constructor spine applied at a parameter position: a left `LValL` term against the right
`□`, when the right head evaluates only to constructor spines with fewer arguments than the
parameters. -/
theorem or_app_par {fl : WcbvFlags} {lenv : GlobalDeclarations} (hcl : LenvClosed lenv)
    (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    {f f' a : LBTerm} (hcf : closedn nl f = true) (hca : closedn nl a = true)
    (hla : LValL lenv a) (hf : OR fl lenv S f f')
    (hhead : ∀ {k σl σr}, S k σl σr → ∀ w, LBEval fl lenv (substl σr f') w →
      ∃ ind c args, w = mkApps (.construct ind c List.nil) args ∧ args.length < npOf lenv ind) :
    OR fl lenv S (.app f a) (.app f' .box) := by
  intro k σl σr hσ i hi w hw
  rw [substl_app] at hw ⊢
  rw [substl_closed σr .box rfl] at hw
  have cl := hS.closedL hσ
  have hlen := (hS.left hσ).1
  obtain ⟨va, hva⟩ := lvalL_term hfl hS hla hca hσ
  have hvac : closedn 0 va = true := LBEval.closed hcl hfl hva (inst_closed cl hlen hca)
  have hF := hf k σl σr hσ
  have notc : ∀ {n₁ : Nat} {w₁ : LBTerm}, LBEvalN fl lenv (substl σr f') w₁ n₁ →
      isConstructApp w₁ = true := by
    intro n₁ w₁ h
    obtain ⟨ind, c, args, rfl, -⟩ := hhead hσ _ h.toEval
    simp [isConstructApp, headOf_mkApps, headOf]
  cases hw with
  | box h₁ _ => have := notc h₁; simp [isConstructApp, headOf] at this
  | beta h₁ _ _ => have := notc h₁; simp [isConstructApp, headOf] at this
  | fix _ h₁ _ _ _ => have := notc h₁; simp [isConstructApp, headOf_mkApps, headOf] at this
  | fixValue _ h₁ _ _ _ => have := notc h₁; simp [isConstructApp, headOf_mkApps, headOf] at this
  | fix' _ h₁ _ _ _ => have := notc h₁; simp [isConstructApp, headOf] at this
  | appCong h₁ hnot _ => have := notc h₁; simp [this] at hnot
  | atom h => simp [lbAtom] at h
  | construct _ hlk h₁ hlt h₂ =>
    cases h₂ with
    | atom =>
      obtain ⟨vf, hvf, hrf⟩ := hF _ (by omega) _ h₁
      obtain ⟨ind', c', args', e, hlt'⟩ := hhead hσ _ h₁.toEval
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj e
      rcases vrel_inv_ctorApp hrf with rfl | ⟨argsl, rfl, hargs, -⟩
      · exact ⟨.box, .box hvf hva, vrel_box _ _⟩
      · refine ⟨_, .construct hfl hlk hvf (by rw [hargs.length_eq]; exact hlt) hva, ?_⟩
        rw [vrel_eq]
        refine .cpar (by simp [isConstructApp, headOf_mkApps, headOf])
          (by simp [isConstructApp, headOf_mkApps, headOf]) ?_ hvac hva.idem ?_
        · unfold paramPos
          rw [headOf_mkApps]
          simp only [headOf, hlk, nApps_mkApps_ctor]
          rw [← npOf_of_lookupCtor hlk]
          simpa using hlt'
        · rw [← vrel_eq]; exact vrel_mono hrf (by omega)

/-- Constructor spines: at a parameter position a left `LValL` term against the right `□`, at the
other positions related arguments. -/
theorem or_spine_ctor {fl : WcbvFlags} {lenv : GlobalDeclarations} (hcl : LenvClosed lenv)
    (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    {ind : InductiveId} {c : Nat} :
    ∀ (as rs : List LBTerm), as.length = rs.length →
      (∀ (i : Nat) a r, as[i]? = some a → rs[i]? = some r → closedn nl a = true ∧
        closedn nr r = true ∧ ((i < npOf lenv ind ∧ r = .box ∧ LValL lenv a) ∨ OR fl lenv S a r)) →
      OR fl lenv S (mkApps (.construct ind c List.nil) as) (mkApps (.construct ind c List.nil) rs) := by
  intro as
  induction as using es_rev_ind with
  | hnil =>
    intro rs hl _
    rcases rs with _ | ⟨_, _⟩
    · exact or_ctor _ _
    · simp at hl
  | hsnoc l z ih =>
    intro rs hl H
    rcases List.eq_nil_or_concat rs with rfl | ⟨l', z', rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at H hl ⊢
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
      have Hl : ∀ (i : Nat) a r, l[i]? = some a → l'[i]? = some r → closedn nl a = true ∧
          closedn nr r = true ∧ ((i < npOf lenv ind ∧ r = .box ∧ LValL lenv a) ∨ OR fl lenv S a r) :=
        fun i a r ha hr => H i a r (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha)
          (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr)
      have ihl := ih l' hl Hl
      obtain ⟨hcz, hcz', hz⟩ := H l.length z z' (by simp) (by simp [hl])
      have hcl₁ : closedn nl (mkApps (.construct ind c List.nil) l) = true :=
        cl_mkApps.mpr ⟨rfl, fun a ha => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          obtain ⟨r, hr⟩ : ∃ r, l'[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          exact (Hl i _ r (List.getElem?_eq_getElem hi) hr).1⟩
      have hcl₂ : closedn nr (mkApps (.construct ind c List.nil) l') = true :=
        cl_mkApps.mpr ⟨rfl, fun r hr => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
          obtain ⟨a, ha⟩ : ∃ a, l[i]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          exact (Hl i a _ ha (List.getElem?_eq_getElem hi)).2.1⟩
      rw [es_mkApps_snoc, es_mkApps_snoc]
      rcases hz with ⟨hlt, rfl, hla⟩ | hz
      · refine or_app_par hcl hfl hS hcl₁ hcz hla ihl fun {k σl σr} hσ w hw => ?_
        rw [substl_mkApps, substl_closed σr _ rfl] at hw
        obtain ⟨l'', rfl, hl''⟩ := lbeval_ctorSpine hfl _ hw
        exact ⟨ind, c, l'', rfl, by rw [hl'', List.length_map, ← hl]; exact hlt⟩
      · exact or_app hcl hfl hS hcl₁ hcz hcl₂ hcz' ihl hz

theorem coreL_mkApps_args : ∀ {h : LBTerm} {l : List LBTerm},
    coreL (mkApps h l) = true → ∀ x ∈ l, coreL x = true
  | _, [], _ => fun x hx => by cases hx
  | h, a :: l, hc => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := coreL_mkApps_head (h := .app h x) (l := l) hc
      simp only [coreL, Bool.and_eq_true] at this
      exact this.2
    · exact coreL_mkApps_args (h := .app h a) hc x hx

theorem PBL.mkApps_inv {lenv : GlobalDeclarations} {top : Bool} : ∀ {h : LBTerm} {l : List LBTerm},
    PBL lenv top (mkApps h l) → PBL lenv top h ∧ ∀ x ∈ l, PBL lenv false x
  | _, [], hp => ⟨hp, fun _ hx => by cases hx⟩
  | h, a :: l, hp => by
    obtain ⟨h₁, h₂⟩ := PBL.mkApps_inv (h := .app h a) (l := l) hp
    obtain ⟨h₃, h₄⟩ := h₁.app_inv
    refine ⟨h₃, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h₄
    · exact h₂ x hx

theorem or_mkApps {fl : WcbvFlags} {lenv : GlobalDeclarations} (hcl : LenvClosed lenv)
    (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr) :
    ∀ {as bs : List LBTerm}, List.Forall₂ (fun a b => closedn nl a = true ∧ closedn nr b = true ∧
      OR fl lenv S a b) as bs →
    ∀ {f f' : LBTerm}, closedn nl f = true → closedn nr f' = true → OR fl lenv S f f' →
      OR fl lenv S (mkApps f as) (mkApps f' bs)
  | [], [], .nil, _, _, _, _, h => h
  | _ :: _, _ :: _, .cons ⟨ha, hb, hab⟩ hrest, _, _, hf, hf', h => by
    refine or_mkApps hcl hfl hS hrest ?_ ?_ (or_app hcl hfl hS hf ha hf' hb h hab)
    · simp [closedn, hf, ha]
    · simp [closedn, hf', hb]

/-- The arguments of a spine, from their induction hypotheses. -/
theorem spine_args {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {fl : WcbvFlags} {lenv : GlobalDeclarations} {Ep : ErParams ζ}
    (hcl : LenvClosed lenv) (hc : Ep.Closed) {n : Nat} {Δ : MLCtx ζ lps.length n}
    {extra : List Expr} {extra' : List LBTerm} {rest : List (Metalean.Expr ζ lps.length n)}
    {Γ : Metalean.Ctx ζ lps.length 0 n}
    (hl₁ : extra.length = extra'.length) (hl₂ : extra.length = rest.length)
    (ih : ∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' →
      ∀ Γ' t, TrM E B lps Γ' Δ x t → ORelD fl lenv Ep Δ x' t)
    (ht : ∀ (i : Nat) x x', extra[i]? = some x → rest[i]? = some x' → TrM E B lps Γ Δ x x') :
    List.Forall₂ (fun a b => closedn Δ.length a = true ∧ closedn n b = true ∧
      OR fl lenv (SD fl lenv Ep Δ) a b) extra' (rest.map (erG Ep)) := by
  refine forall₂_of_getElem? (by simp [← hl₁, hl₂]) fun i a b ha hb => ?_
  rw [List.getElem?_map] at hb
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨x, hx⟩ : ∃ x, extra[i]? = some x :=
    es_exists_getElem? (by rw [hl₁]; exact (List.getElem?_eq_some_iff.mp ha).1)
  have := ih i x a hx ha Γ r (ht i x r hx hr)
  exact ⟨this.1, erG_closed hc _, this.2⟩

/-! ## The term lemma -/

section Main
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {σ : EvalEnv} {lenv : GlobalDeclarations} {Ep : ErParams ζ}
  {fl : WcbvFlags}

/-- Every translation of `e` in a context where the bound variable `j` denotes `v` erases to a
term with `erG v` at a strict occurrence. -/
def RightStrict {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (Ep : ErParams ζ) {n : Nat} (j : Nat) (e : Expr) : Prop :=
  ∀ {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ' : MLCtx ζ lps.length n}
    {v t : Metalean.Expr ζ lps.length n}, Δ'.findB j = some v → TrM E B lps Γ' Δ' e t →
    StrictAt (erG Ep v) (erG Ep t)

variable (E B lps σ lenv Ep fl) in
/-- The cases of the term lemma that are not proved here. -/
structure ErasesSim2Open : Prop where
  /-- Constructor spines, given the induction hypotheses for the arguments. -/
  ctor : ∀ {n : Nat} {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {as : List Expr} {as' : List LBTerm} {cv : ConstructorVal}
    {iid : InductiveId} {t : Metalean.Expr ζ lps.length n},
    findDecl σ.decls c = some (.ctorInfo cv) → ¬ PropInductive E B cv.induct →
    IndIdOf σ cv.induct = some iid → cv.numParams + cv.numFields ≤ as.length →
    as.length = as'.length → LetCtx Δ →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesDeps E B σ lenv a' →
      PBL lenv false a' → coreL a' = true → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta →
        ORelD fl lenv Ep Δ a' ta) →
    ErasesDeps E B σ lenv (mkApps (.construct iid cv.cidx List.nil) as') →
    ∀ {top : Bool}, PBL lenv top (mkApps (.construct iid cv.cidx List.nil) as') →
    coreL (mkApps (.construct iid cv.cidx List.nil) as') = true →
    TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t →
    ORelD fl lenv Ep Δ (mkApps (.construct iid cv.cidx List.nil) as') t
  /-- Constructor spines keep a strict occurrence at a field or extra argument position (from
  `CtorEncP`, `rightStrict_ctor`). -/
  ctorStrict : ∀ {n j : Nat} {c : Name} {us : List Level} {as : List Expr} {cv : ConstructorVal}
    {iid : InductiveId} {i : Nat} {a : Expr}, findDecl σ.decls c = some (.ctorInfo cv) →
    IndIdOf σ cv.induct = some iid → cv.numParams + cv.numFields ≤ as.length →
    npOf lenv iid ≤ i → as[i]? = some a → RightStrict E B lps Ep (n := n) j a →
    RightStrict E B lps Ep (n := n) j (mkAppN (.const c us) as.toArray)
  /-- `casesOn` reduced at erasure time. -/
  casesReduced : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ Δ' : MLCtx ζ lps.length n}
    {e : Expr} {tb : LBTerm} {t : Metalean.Expr ζ lps.length n}, Erases E B lps σ Γ Δ e tb →
    (∃ c us iv, e.getAppFn = .const c us ∧ σ.casesOn? c = some iv) → LetCtx Δ' →
    Δ'.length = Δ.length → TrM E B lps Γ' Δ' e t → coreL tb = true → ORelD fl lenv Ep Δ' tb t
  /-- η-expanded special spines. -/
  eta : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ Δ' : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {as : List Expr} {e' : Expr} {tb : LBTerm}
    {t : Metalean.Expr ζ lps.length n}, σ.etaSpine? c us as = some e' → Erases E B lps σ Γ Δ e' tb →
    LetCtx Δ' → Δ'.length = Δ.length → TrM E B lps Γ' Δ' (mkAppN (.const c us) as.toArray) t →
    coreL tb = true → ORelD fl lenv Ep Δ' tb t
  /-- Recursor spines, erased to a fixpoint with let-bound or substituted minors. -/
  recr : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ Δ' : MLCtx ζ lps.length n}
    {e : Expr} {tb : LBTerm} {t : Metalean.Expr ζ lps.length n}, Erases E B lps σ Γ Δ e tb →
    (∃ c us rv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.recInfo rv)) →
    LetCtx Δ' → Δ'.length = Δ.length → TrM E B lps Γ' Δ' e t → coreL tb = true →
    ORelD fl lenv Ep Δ' tb t
  /-- The erasure of `Nat`'s constructors is the pipeline's (an encoding condition). -/
  lit : ∀ (ηNat : Metalean.Head ζ (.inductive natSig)) (iid : InductiveId),
    B ``Nat = some (.ind ηNat 0) → IndIdOf σ ``Nat = some iid →
    Ep.ctor ηNat 0 0 List.nil = .construct iid 0 List.nil ∧
      ∀ w, Ep.ctor ηNat 0 1 (List.cons w List.nil) = .app (.construct iid 1 List.nil) w

variable (fl) in
/-- The environment relation at the λ□ constant `k`, in the step-indexed relation. -/
def GoodK2 (B : Binds ζ) (lenv : GlobalDeclarations) (Ep : ErParams ζ) (k : Kername) : Prop :=
  ∀ (c : Name) {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
    toKername c = k → B c = some (.const η) → ∀ j, CR fl lenv j (.const k) (Ep.cst η)

theorem goodK2_of_goodK (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) (hc : Ep.Closed) {k : Kername} (h : GoodK B lenv Ep k) :
    GoodK2 fl B lenv Ep k := by
  intro c kind nl η hk hB j
  have := errel_orel hcl hfl (h c η hk hB) 0 rfl (hc.cst η)
  simpa [substl] using this.2.2 j List.nil List.nil rfl .nil

theorem hasConst_letIn {k : Kername} {na : BinderName} {v b : LBTerm} :
    (HasConst k v → HasConst k (.letIn na v b)) ∧ (HasConst k b → HasConst k (.letIn na v b)) :=
  ⟨.inl, .inr⟩

open Metalean (Defeq)

/-- The substitution relation of the term lemma: at the top level (`topf = true`: no λ entered, not
inside an argument) independent of the index. -/
def STop (fl : WcbvFlags) (lenv : GlobalDeclarations) (Ep : ErParams ζ) (topf : Bool) {ℓ n : Nat}
    (Δ : MLCtx ζ ℓ n) (k : Nat) (σl σr : List LBTerm) : Prop :=
  if topf then ∀ k', SD fl lenv Ep Δ k' σl σr else SD fl lenv Ep Δ k σl σr

/-- The relation of the term lemma, at the top level or not. -/
def ORelD2 (fl : WcbvFlags) (lenv : GlobalDeclarations) (Ep : ErParams ζ) (topf : Bool) {ℓ n : Nat}
    (Δ : MLCtx ζ ℓ n) (a : LBTerm) (t : Metalean.Expr ζ ℓ n) : Prop :=
  closedn Δ.length a = true ∧ OR fl lenv (STop fl lenv Ep topf Δ) a (erG Ep t)

theorem STop_false {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {k : Nat} {σl σr : List LBTerm} :
    STop fl lenv Ep false Δ k σl σr ↔ SD fl lenv Ep Δ k σl σr := by simp [STop]

theorem STop_true {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {k : Nat} {σl σr : List LBTerm} :
    STop fl lenv Ep true Δ k σl σr ↔ ∀ k', SD fl lenv Ep Δ k' σl σr := by simp [STop]

theorem STop.sd {topf : Bool} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {k : Nat} {σl σr : List LBTerm}
    (h : STop fl lenv Ep topf Δ k σl σr) : SD fl lenv Ep Δ k σl σr := by
  cases topf
  · exact STop_false.mp h
  · exact STop_true.mp h k

theorem STop.ok (topf : Bool) {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) :
    SubOK fl lenv (STop fl lenv Ep topf Δ) Δ.length n where
  mono := fun h hk => by
    cases topf
    · exact STop_false.mpr ((SD.ok Δ).mono (STop_false.mp h) hk)
    · exact STop_true.mpr (STop_true.mp h)
  left := fun h => (SD.ok Δ).left (STop.sd h)
  right := fun h => (SD.ok Δ).right (STop.sd h)

theorem ORelD.toD2 {topf : Bool} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {a : LBTerm} {t : Metalean.Expr ζ ℓ n}
    (h : ORelD fl lenv Ep Δ a t) : ORelD2 fl lenv Ep topf Δ a t :=
  ⟨h.1, or_mono (fun hσ => STop.sd hσ) h.2⟩

theorem ORelD2.toD {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {a : LBTerm} {t : Metalean.Expr ζ ℓ n}
    (h : ORelD2 fl lenv Ep false Δ a t) : ORelD fl lenv Ep Δ a t :=
  ⟨h.1, or_mono (fun hσ => STop_false.mpr hσ) h.2⟩

theorem or_top_of_false {topf : Bool} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {a b : LBTerm}
    (h : OR fl lenv (STop fl lenv Ep false Δ) a b) : OR fl lenv (STop fl lenv Ep topf Δ) a b :=
  or_mono (fun hσ => STop_false.mpr (STop.sd hσ)) h

theorem typed_appList_head {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ (rest : List (Metalean.Expr ζ ℓ n)) {h T : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ h.appList rest : T → ∃ T', E[Γ] ⊢ h : T'
  | [], _, _, hT => ⟨_, hT⟩
  | r :: rest, h, T, hT => by
    obtain ⟨T', hT'⟩ := typed_appList_head rest (h := .app h r) hT
    obtain ⟨_, _, hf, -, -⟩ := Metalean.Defeq.app_inv hT'
    exact ⟨_, hf⟩

end Main

end NaturalModel.EraseSim2
