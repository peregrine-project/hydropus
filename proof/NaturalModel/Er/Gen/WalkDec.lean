import NaturalModel.Er.Gen.WalkRec
import NaturalModel.Er.Gen.WalkFact
import NaturalModel.Er.Gen.WfMeas

/-!
# A recursive call that is smaller by a relation

`decOK_snd`: a call that `decOK` accepts is smaller by the relation of the definition. The check finds a theorem of the environment with the statement `r a b`, at
variables of the scope, and compares `a` with the measure of the call and `b` with that of the current call. The comparison reads what the matches say (`eqVar`), so the
theorem may be stated for the arguments after the matches.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NV1 (app_typed)

variable {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {lps : List Name}

theorem isParams_eq : ∀ {vs : List Level} {lps : List Name}, isParams vs lps = true → vs = lps.map .param
  | .nil, .nil, _ => rfl
  | .nil, _ :: _, h => by simp [isParams] at h
  | v :: _, .nil, h => by cases v <;> simp [isParams] at h
  | v :: vs, a :: lps, h => by
    cases v <;> simp [isParams] at h
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, ← isParams_eq h]

/-- `openEq` accepts only equal terms. -/
theorem openEq_sound : ∀ {a b : Expr}, openEq a b = true → a = b := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp_all [openEq]
  | fvar x =>
    intro b h; cases b <;> simp [openEq] at h
    rename_i y
    cases x; cases y; cases h; rfl
  | mvar _ => intro b h; cases b <;> simp [openEq] at h
  | sort u =>
    intro b h; cases b <;> simp [openEq] at h
    rw [Middle.Feat.BrecOn.levelEqE_soundR h]
  | const c us =>
    intro b h; cases b <;> simp [openEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [Middle.Feat.BrecOn.levelsEqE_sound h]
  | app f a ihf iha =>
    intro b h; cases b <;> simp [openEq] at h
    rw [ihf h.1, iha h.2]
  | lam x t b bi iht ihb =>
    intro b' h; cases b' <;> simp [openEq] at h
    obtain ⟨⟨⟨rfl, hbi⟩, ht⟩, hb⟩ := h
    rw [Middle.Feat.BrecOn.binderInfoEqE_sound hbi, iht ht, ihb hb]
  | forallE x t b bi iht ihb =>
    intro b' h; cases b' <;> simp [openEq] at h
    obtain ⟨⟨⟨rfl, hbi⟩, ht⟩, hb⟩ := h
    rw [Middle.Feat.BrecOn.binderInfoEqE_sound hbi, iht ht, ihb hb]
  | letE x t v b nd iht ihv ihb =>
    intro b' h; cases b' <;> simp [openEq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, ht⟩, hv⟩, hb⟩ := h
    rw [iht ht, ihv hv, ihb hb]
  | lit l =>
    intro b h; cases b <;> simp [openEq] at h
    rw [Middle.Feat.BrecOn.literalEqE_sound h]
  | mdata _ _ _ => intro b h; cases b <;> simp [openEq] at h
  | proj S i e ih =>
    intro b h; cases b <;> simp [openEq] at h
    obtain ⟨⟨rfl, rfl⟩, he⟩ := h
    rw [ih he]

/-- The translation of an application whose head is not special. -/
theorem trM_apps_ns {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {f : Expr} {as : List Expr}
    {f' : Metalean.Expr ζ lps.length n} {as' : List (Metalean.Expr ζ lps.length n)} (hns : ¬ SpecialHead B f)
    (hf : TrM E B lps Γ Δ f f') (has : List.Forall₂ (TrM E B lps Γ Δ) as as') :
    TrM E B lps Γ Δ (mkAppN f as.toArray) (f'.appList as') := by
  rw [mkAppN_toArray]
  induction has generalizing f f' with
  | nil => exact hf
  | @cons a a' as as' ha _ ih =>
    have hns' : ¬ SpecialHead B (.app f a) := fun ⟨c, us, b, h, hb, hs⟩ => hns ⟨c, us, b, h, hb, hs⟩
    exact ih hns' (.app hns' hf ha)

theorem not_special_const {c : Name} {vs : List Level} {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)}
    (hB : B c = some (.const η)) : ¬ SpecialHead B (.const c vs) := by
  rintro ⟨c', vs', b, hc, hb, hs⟩
  cases hc
  rw [hB] at hb
  cases hb; cases hs

/-- A definition with the level parameters `lps`. -/
theorem def_typed (henv : ProgEnv P ζ E B) (hE : EnvWF E) {decls : List ConstantInfo} (hsub : SubEnv decls P) {c : Name}
    {d : DefinitionVal} (hd : findConst decls c = some (.defnInfo d)) (hlp : d.levelParams = lps) :
    ∃ η : Head ζ (.const .def lps.length), B c = some (.const η) ∧ TrLevels lps (lps.map .param) lps.length = some .param ∧
      ∃ T₁, TrM E B lps .nil .nil d.type T₁ ∧ E[.nil] ⊢ .const η .param : T₁ := by
  have hdP := OracleWhnf.findConst_sub hsub hd
  have hnd : d.levelParams.Nodup := henv.levelParams_nodup (findDecl_eq_some hdP).1
  rw [← hlp]
  obtain ⟨η, hB, -⟩ := henv.lookup_def hdP
  refine ⟨η, hB, ?_⟩
  obtain ⟨b, hb, T₁, f₀, hT₁, hf₀, hfT⟩ := henv.lookup hE hdP
  rw [hB] at hb
  cases hb
  obtain ⟨l₀, rfl, hl₀⟩ := SrcDefeq.trM_const_inv' hB (show TrM E B d.levelParams .nil .nil (.const c _) f₀ from by
    rw [← (findDecl_eq_some hdP).2]; exact hf₀)
  obtain ⟨hk, hlp⟩ := SrcDefeq.trLevels_params_nodup hnd hl₀
  obtain rfl : l₀ = .param := funext fun i => by rw [hlp i]; rfl
  exact ⟨hl₀, T₁, hT₁, hfT⟩

/-! ## Terms that compute to one term -/

section stat

variable {decls : List ConstantInfo} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {ls : List Local}

/-- Two translations of one term are equal. -/
theorem trM_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr} {a b T : Metalean.Expr ζ lps.length n} (ha : TrM E B lps Γ Δ e a)
    (hb : TrM E B lps Γ Δ e b) (hat : E[Γ] ⊢ a : T) (hbt : ∃ U, E[Γ] ⊢ b : U) : E[Γ] ⊢ a ≡ b : T :=
  DCong.defeq₂ hE (ha.dcong hb (LocCong.refl Δ)) hΓ hΓ (DCong.CtxConv.refl hΓ) hbt hat

theorem whnfEq_snd (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv decls P) (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B lps Γ Δ ls)
    {e₁ e₂ : Expr} {a b T U : Metalean.Expr ζ lps.length n} (ha : TrM E B lps Γ Δ e₁ a) (hb : TrM E B lps Γ Δ e₂ b)
    (hat : E[Γ] ⊢ a : T) (hbt : E[Γ] ⊢ b : U) (h : whnfEq decls ls e₁ e₂ = true) : E[Γ] ⊢ a ≡ b : T := by
  unfold whnfEq at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain rfl := openEq_sound h
    exact trM_eq hE hΓ ha hb hat ⟨_, hbt⟩
  · split at h
    case h_2 => cases h
    rename_i w₁ w₂ h1 h2
    obtain rfl := openEq_sound h
    obtain ⟨a', ha', da⟩ := Pure.whnf_sound henv hE hsub hΓ hloc ha hat h1
    obtain ⟨b', hb', db⟩ := Pure.whnf_sound henv hE hsub hΓ hloc hb hbt h2
    have d := trM_eq hE hΓ ha' hb' da.right ⟨_, db.right⟩
    exact da.trans (d.trans (Defeq.retype hE hΓ db.symm d.right))

theorem appTy_snd (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv decls P) (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B lps Γ Δ ls) :
    ∀ {zs : List Expr} {T T' : Expr} {p T₀ : Metalean.Expr ζ lps.length n}, appTy decls ls T zs = some T' → TrM E B lps Γ Δ T T₀ →
      E[Γ] ⊢ p : T₀ → ∃ ts T₁, List.Forall₂ (TrM E B lps Γ Δ) zs ts ∧ TrM E B lps Γ Δ T' T₁ ∧ E[Γ] ⊢ p.appList ts : T₁
  | [], T, T', p, T₀, h, hT, hp => by
    have : T = T' := by cases T <;> simpa [appTy] using h
    subst this
    exact ⟨[], T₀, .nil, hT, hp⟩
  | z :: zs, T, T', p, T₀, h, hT, hp => by
    unfold appTy at h
    split at h
    · cases ‹z :: zs = []›
    · rename_i x D b bi z' zs' hz
      cases hz
      split at h
      case h_2 => cases h
      rename_i l hl
      split at h
      case isFalse => cases h
      rename_i hty
      obtain ⟨D', C, rfl, hD, hb⟩ := SrcDefeq.trM_forallE_inv hT
      obtain ⟨A, t, hA, hF, htA, -⟩ := hloc l (List.mem_of_find?_eq_some hl)
      have hx := (fvarId_beq_iff _ _).mp (by simpa using List.find?_some hl)
      rw [hx] at hF
      obtain ⟨_, hr⟩ := hp.regular
      obtain ⟨⟨_, hDt⟩, _, hCt⟩ := Defeq.forallE_inv hr
      obtain ⟨_, hAt⟩ := htA.regular
      have d := whnfEq_snd henv hE hsub hΓ hloc hD hA hDt hAt hty
      have htD : E[Γ] ⊢ t : D' := (TypeEq.ofDefEq d.symm).conv htA
      obtain ⟨C₁, hC₁, dC⟩ := TrM.inst hE hΓ henv.metaOrderOK hb (.fvar hF) htD hCt
      obtain ⟨ts, T₁, h1, h2, h3⟩ := appTy_snd henv hE hsub hΓ hloc (p := .app p t) h hC₁
        ((TypeEq.ofDefEq dC.symm).conv (app_typed hp htD))
      exact ⟨t :: ts, T₁, .cons (.fvar hF) h1, h2, h3⟩
    · cases h

end stat

/-! ## Equal arguments -/

/-- A spine with equal arguments. -/
theorem cvG_appList {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {f : Metalean.Expr ζ 0 n} :
    ∀ {as bs : List (Metalean.Expr ζ 0 n)}, List.Forall₂ (CvG E Γ G) as bs → Typed E Γ (f.appList as) → Typed E Γ (f.appList bs) →
      CvG E Γ G (f.appList as) (f.appList bs) := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro bs h ha _; cases h; exact .defeq ha.choose_spec
  | append_singleton as a ih =>
    intro bs h ha hb
    obtain ⟨bs, b, hbs, hab, rfl⟩ : ∃ bs' b, List.Forall₂ (CvG E Γ G) as bs' ∧ CvG E Γ G a b ∧ bs = bs' ++ [b] := by
      obtain ⟨h1, h2⟩ := List.forall₂_iff_get.1 h
      rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
      · simp at h1
      · rw [List.concat_eq_append] at h ⊢
        have hl : as.length = bs'.length := by simpa using h.length_eq
        refine ⟨bs', b, ?_, ?_, rfl⟩
        · have := List.forall₂_take as.length h
          rwa [List.take_left' rfl, List.take_left' hl.symm] at this
        · have := List.forall₂_drop as.length h
          rw [List.drop_left' rfl, List.drop_left' hl.symm] at this
          cases this; assumption
    rw [appList_snoc] at ha hb ⊢
    rw [appList_snoc]
    obtain ⟨_, ha'⟩ := ha
    obtain ⟨_, hb'⟩ := hb
    obtain ⟨_, _, h1, -, -⟩ := ha'.app_inv
    obtain ⟨_, _, h2, -, -⟩ := hb'.app_inv
    exact .app ⟨_, ha'⟩ ⟨_, hb'⟩ (ih hbs ⟨_, h1⟩ ⟨_, h2⟩) hab

/-- **The arguments of a function with a closed telescope** are a typed substitution, at all levels. -/
theorem substWF_of_appsL (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {b : Nat} (Δ : Ctx ζ ℓ 0 b) :
    ∀ {f : Metalean.Expr ζ ℓ n} {T : Metalean.Expr ζ ℓ b} (xs : Fin b → Metalean.Expr ζ ℓ n) {U : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ f : (Δ.pi T).subst Fin.elim0 → E[Γ] ⊢ f.apps xs : U →
      SubstWF E Δ Γ xs ∧ E[Γ] ⊢ f.apps xs : T.subst xs := by
  induction Δ with
  | nil =>
    intro f T xs U hf _
    refine ⟨fun v => v.elim0, ?_⟩
    rw [Metalean.Expr.apps_zero, show xs = Fin.elim0 from funext fun v => v.elim0]
    exact hf
  | @snoc b Δ t ih =>
    intro f T xs U hf hU
    let xs₀ : Fin b → Metalean.Expr ζ ℓ n := fun p => xs p.castSucc
    rw [Metalean.Expr.apps_last] at hU ⊢
    obtain ⟨A, C, hf', ha, -⟩ := hU.app_inv
    obtain ⟨h1, h2⟩ := ih (T := .forallE t T) xs₀ hf hf'
    have h3 := (TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf' h2)).1.conv ha
    obtain ⟨_, hr⟩ := h2.regular
    obtain ⟨l₁, l₂, hA, hB, -⟩ := hr.forallE_ty_inv
    have happ := Metalean.Defeq.appDF hA hB h2 h3 (hB.inst_congr h3)
    have hx : Metalean.Subst.extend xs₀ (xs (Fin.last b)) = xs := Fin.snoc_init_self xs
    rw [Metalean.Expr.inst_subst_lift, hx] at happ
    refine ⟨?_, happ⟩
    have := Metalean.SubstEq.extend h3 h1
    rw [hx] at this
    exact this

section call

variable {R : Option (Rc ζ)} {N : Names ζ} {A : AllowG ζ} {w : WCtx} {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
  {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

theorem tm_appList (us : Fin w.lps.length → Metalean.Level 0) (τ : Subst ζ 0 n₀ n) (f : Metalean.Expr ζ w.lps.length n₀)
    (as : List (Metalean.Expr ζ w.lps.length n₀)) : tm us τ (f.appList as) = (tm us τ f).appList (as.map (tm us τ)) := by
  show ((f.appList as){us}).subst τ = _
  rw [ML.Expr.instL_appList, CasesWhred.subst_appList]
  congr 1
  exact List.map_map

/-- Lists of terms that are related by a sound test. -/
theorem allBy_snd {r : Expr → Expr → Bool} (hr : ∀ {e₁ e₂ : Expr} {a b : Metalean.Expr ζ w.lps.length n₀},
      TrM E B w.lps Γ₀ Δ₀ e₁ a → TrM E B w.lps Γ₀ Δ₀ e₂ b → (∃ T, E[Γ₀] ⊢ a : T) → (∃ T, E[Γ₀] ⊢ b : T) → r e₁ e₂ = true →
        CvG E C.Γ C.eqs (tm us τ a) (tm us τ b)) : ∀ {es₁ es₂ : List Expr}
    {as bs : List (Metalean.Expr ζ w.lps.length n₀)}, List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) es₁ as →
      List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) es₂ bs → (∀ a ∈ as, ∃ T, E[Γ₀] ⊢ a : T) → (∀ a ∈ bs, ∃ T, E[Γ₀] ⊢ a : T) →
      allBy r es₁ es₂ = true → List.Forall₂ (CvG E C.Γ C.eqs) (as.map (tm us τ)) (bs.map (tm us τ))
  | _, _, _, _, .nil, .nil, _, _, _ => .nil
  | _, _, _, _, .nil, .cons _ _, _, _, hq => by cases hq
  | _, _, _, _, .cons _ _, .nil, _, _, hq => by cases hq
  | _, _, _, _, .cons ha has, .cons hb hbs, hat, hbt, hq => by
    simp only [allBy, Bool.and_eq_true] at hq
    exact .cons (hr ha hb (hat _ List.mem_cons_self) (hbt _ List.mem_cons_self) hq.1)
      (allBy_snd hr has hbs (fun a h => hat a (List.mem_cons_of_mem _ h)) (fun a h => hbt a (List.mem_cons_of_mem _ h)) hq.2)

/-- What the test `argEqF … f` says. -/
def ArgEqOK (E : Env ζ) (B : Binds ζ) (w : WCtx) (us : Fin w.lps.length → Metalean.Level 0) (Γ₀ : Ctx ζ w.lps.length 0 n₀)
    (Δ₀ : MLCtx ζ w.lps.length n₀) (τ : Subst ζ 0 n₀ n) (C : Cx ζ (Lab ζ) m n) (ls : List Local) (xs : List Slot) (f : Nat) : Prop :=
  ∀ {e₁ e₂ : Expr} {a b : Metalean.Expr ζ w.lps.length n₀}, TrM E B w.lps Γ₀ Δ₀ e₁ a → TrM E B w.lps Γ₀ Δ₀ e₂ b →
    (∃ T, E[Γ₀] ⊢ a : T) → (∃ T, E[Γ₀] ⊢ b : T) → argEqF w.decls ls xs f e₁ e₂ = true →
    CvG E C.Γ C.eqs (tm us τ a) (tm us τ b)

theorem argEqF_succ (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {f : Nat}
    (ih : ArgEqOK E B w us Γ₀ Δ₀ τ C ls xs f) : ArgEqOK E B w us Γ₀ Δ₀ τ C ls xs (f + 1) := by
  intro e₁ e₂ a b ha hb ⟨T, hat⟩ ⟨U, hbt⟩ hq
  unfold argEqF at hq
  rw [Bool.or_eq_true, Bool.or_eq_true] at hq
  rcases hq with (hq | hq) | hq
  · obtain rfl := openEq_sound hq
    exact .defeq (h.defeq (trM_eq W.wf h.ok₀ ha hb hat ⟨_, hbt⟩))
  · -- a definition at equal arguments
    split at hq
    case h_2 => cases hq
    rename_i c vs as d vs' bs hs₁ hs₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨⟨⟨rfl, hv⟩, hc⟩, hq⟩ := hq
    obtain rfl := Middle.Feat.BrecOn.levelsEqE_sound hv
    obtain ⟨nl, η, hB⟩ : ∃ (nl : Nat) (η : Head ζ (.const .def nl)), B c = some (.const η) := by
      split at hc
      · rename_i v hv
        obtain ⟨η, hB, -⟩ := W.prog.lookup_def (OracleWhnf.findConst_sub W.sub hv)
        exact ⟨_, η, hB⟩
      · cases hc
    have h₁ := CasesShape.spine_mkAppN e₁
    have h₂ := CasesShape.spine_mkAppN e₂
    rw [hs₁] at h₁
    rw [hs₂] at h₂
    rw [← h₁] at ha
    rw [← h₂] at hb
    obtain ⟨c₁, as', hc₁, has, rfl⟩ := CasesWhred.trM_spine_inv (not_special_const hB) _ ha
    obtain ⟨c₂, bs', hc₂, hbs, rfl⟩ := CasesWhred.trM_spine_inv (not_special_const hB) _ hb
    obtain ⟨l₁, rfl, hl₁⟩ := SrcDefeq.trM_const_inv' hB hc₁
    obtain ⟨l₂, rfl, hl₂⟩ := SrcDefeq.trM_const_inv' hB hc₂
    obtain rfl := TrDet.TrLevels.det hl₁ hl₂
    have t₁ := h.typed ⟨_, hat⟩
    have t₂ := h.typed ⟨_, hbt⟩
    rw [tm_appList] at t₁ t₂ ⊢
    rw [tm_appList]
    exact cvG_appList (allBy_snd ih has hbs (InstPre.appList_inv hat).2 (InstPre.appList_inv hbt).2 hq) t₁ t₂
  · split at hq
    case h_2 => cases hq
    rename_i i j h1 h2
    obtain rfl := beq_iff_eq.1 hq
    obtain ⟨v, hv, c1, -⟩ := eqVar_snd W h _ ha hat h1
    obtain ⟨v', hv', c2, -⟩ := eqVar_snd W h _ hb hbt h2
    obtain rfl : v = v' := Fin.ext (hv.trans hv'.symm)
    exact c1.trans c2.symm

/-- **Terms that `argEqF` accepts are equal** under the guards of the context. -/
theorem argEqF_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) : ∀ f, ArgEqOK E B w us Γ₀ Δ₀ τ C ls xs f
  | 0 => fun ha hb ⟨_, hat⟩ hbt hq => by
    obtain rfl := openEq_sound hq
    exact .defeq (h.defeq (trM_eq W.wf h.ok₀ ha hb hat hbt))
  | f + 1 => argEqF_succ W h (argEqF_snd W h f)

theorem argsEq_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) : ∀ {es₁ es₂ : List Expr}
    {as bs : List (Metalean.Expr ζ w.lps.length n₀)}, List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) es₁ as →
      List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) es₂ bs → (∀ a ∈ as, ∃ T, E[Γ₀] ⊢ a : T) → (∀ a ∈ bs, ∃ T, E[Γ₀] ⊢ a : T) →
      argsEq w.decls ls xs es₁ es₂ = true → List.Forall₂ (CvG E C.Γ C.eqs) (as.map (tm us τ)) (bs.map (tm us τ)) :=
  allBy_snd (argEqF_snd W h 16)

/-! ## The check of a call -/

theorem lvl_param (hnd : w.lps.Nodup) {vs : List Level} (hvs : isParams vs w.lps = true) {l : Fin w.lps.length → Metalean.Level w.lps.length}
    (h : TrLevels w.lps vs w.lps.length = some l) : l = .param := by
  rw [isParams_eq hvs] at h
  obtain ⟨_, h⟩ := SrcDefeq.trLevels_params_nodup hnd h
  exact funext fun i => by rw [h i]; rfl

theorem isAt_head {ls : List Local} {xs : List Slot} {c : Name} {bs : List Expr} {e : Expr} (h : isAt w ls xs c bs e = true) :
    ∃ vs, e.getAppFn = .const c vs := by
  unfold isAt at h
  split at h
  case h_2 => cases h
  rename_i d vs as hsp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, -⟩, -⟩ := h
  have es := CasesShape.spine_mkAppN e
  rw [hsp] at es
  refine ⟨vs, ?_⟩
  rw [← es, mkAppN_eq_foldl, foldl_app_getAppFn]
  rfl

/-- The translation of `isAt`. -/
theorem isAt_snd (W : WEnv E P B R N A w us Old) (hnd : w.lps.Nodup) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name}
    {η : Head ζ (.const .def w.lps.length)} (hB : B c = some (.const η)) {bs : List Expr} {bs' : List (Metalean.Expr ζ w.lps.length n₀)}
    (hbs : List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) bs bs') (hbt : ∃ T, E[Γ₀] ⊢ (Metalean.Expr.const η .param).appList bs' : T) {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T) (hq : isAt w ls xs c bs e = true) :
    CvG E C.Γ C.eqs (tm us τ t) ((Metalean.Expr.const η us).appList (bs'.map (tm us τ))) := by
  unfold isAt at hq
  split at hq
  case h_2 => cases hq
  rename_i d vs as hsp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨rfl, hvs⟩, hq⟩ := hq
  have es := CasesShape.spine_mkAppN e
  rw [hsp] at es
  rw [← es] at he
  obtain ⟨f', as', hf, has, rfl⟩ := CasesWhred.trM_spine_inv (not_special_const hB) as he
  obtain ⟨l, rfl, hl⟩ := SrcDefeq.trM_const_inv' hB hf
  obtain rfl := lvl_param hnd hvs hl
  obtain ⟨T, ht⟩ := ht
  obtain ⟨U, hbt⟩ := hbt
  have e0 : tm us τ (.const η .param) = .const η us := rfl
  have h1 := h.defeq ht
  have h2 := h.defeq hbt
  rw [tm_appList, e0] at h1 h2 ⊢
  exact cvG_appList (argsEq_snd W h has hbs (InstPre.appList_inv ht).2 (InstPre.appList_inv hbt).2 hq) ⟨_, h1⟩ ⟨_, h2⟩

/-- **A call that `decOK` accepts is smaller.** -/
theorem decOK_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {f : Name} {K : Nat}
    {η : Head ζ (.const .def w.lps.length)} (hf : B f = some (.const η)) {wm : WfM} {x : WfD ζ w.lps.length K} (S : WfSt E B η wm x)
    {as : List Expr} {as' : List (Metalean.Expr ζ w.lps.length n₀)} (has : List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) as as') (hl : as.length = K)
    {vs₀ : List Level} {l₀ : Fin w.lps.length → Metalean.Level w.lps.length} (hvs : isParams vs₀ w.lps = true)
    (hl₀ : TrLevels w.lps vs₀ w.lps.length = some l₀) (hat : ∃ T, E[Γ₀] ⊢ (Metalean.Expr.const η l₀).appList as' : T) {cur : Subst ζ 0 (0 + K) n}
    (hcv : ∀ a : Fin K, ∃ v : Fin m, v.val = 1 + a.val ∧ C.s v = cur (Fin.natAdd 0 a)) (hd : decOK w ls xs f K wm as = true)
    {σ' : Subst ζ 0 (0 + K) n} (hσ : as'.map (tm us τ) = List.ofFn σ') (M : Nat) :
    DcG E C.Γ C.eqs ⟨.wf (x.lab us), 0, M, List.nil, 0, List.ofFn fun a : Fin K => cur (Fin.natAdd 0 a)⟩
      (List.ofFn fun a : Fin K => σ' (Fin.natAdd 0 a)) := by
  unfold decOK at hd
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hd
  obtain ⟨⟨⟨⟨hpos, hfd⟩, hα⟩, hr⟩, hdec⟩ := hd
  -- the variables of the current call
  split at hfd
  case h_2 => cases hfd
  rename_i d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfd
  obtain ⟨hlp, hty⟩ := hfd
  have hnd : w.lps.Nodup := hlp ▸ W.prog.levelParams_nodup (findDecl_eq_some (OracleWhnf.findConst_sub W.sub hd)).1
  obtain rfl := lvl_param hnd hvs hl₀
  obtain ⟨η', hB', hls, T₁, hT₁, hfT⟩ := def_typed W.prog W.wf W.sub hd hlp
  rw [hf] at hB'
  cases hB'
  obtain ⟨T', hT'⟩ := Option.isSome_iff_exists.1 hty
  obtain ⟨_, hr₁⟩ := hfT.regular
  have hfT0 : E[Γ₀] ⊢ .const η .param : T₁.wkClosed := by simpa using hfT.wkClosed (Γ := Γ₀)
  obtain ⟨cs, _, hcs, -, hct⟩ := appTy_snd W.prog W.wf W.sub h.ok₀ h.loc hT'
    (OracleWhnf.trM_closed W.prog.metaOrderOK h.ok₀ hT₁ ⟨_, hr₁.wkClosed (Γ := Γ₀)⟩) hfT0
  have hcl : cs.length = K := by rw [← hcs.length_eq]; simp [selfVars]
  have hal : as'.length = K := by rw [← has.length_eq, hl]
  have hcur : cs.map (tm us τ) = List.ofFn cur := by
    rw [Rc.ofFn_zero_add]
    refine List.ext_getElem (by simp [hcl]) fun a h₁ h₂ => ?_
    have ha : a < K := by simpa using h₂
    obtain ⟨v, t, hv, ht, hs⟩ := posOf_snd h (hpos a ha)
    have h3 := (List.forall₂_iff_get.1 hcs).2 a (by simpa [selfVars] using ha) (by omega)
    simp only [selfVars, List.get_eq_getElem, List.getElem_map, List.getElem_range] at h3
    have h4 := EraseSim.trM_fvar_inv h3
    rw [ht] at h4
    cases h4
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← hs]
    obtain ⟨v', hv', e⟩ := hcv ⟨a, ha⟩
    obtain rfl : v = v' := Fin.ext (by rw [hv, hv']; exact Nat.add_comm _ _)
    exact e
  -- substitutions of the static context and of the context of the walk
  have stat : ∀ {bs : List (Metalean.Expr ζ w.lps.length n₀)}, bs.length = K →
      (∃ T, E[Γ₀] ⊢ (Metalean.Expr.const η .param).appList bs : T) → ∀ {ρ : Subst ζ 0 (0 + K) n}, bs.map (tm us τ) = List.ofFn ρ →
      SubstWF E (x.Θ{us}) C.Γ ρ ∧ ∃ ρ₀ : Subst ζ w.lps.length (0 + K) n₀, bs = List.ofFn ρ₀ ∧ SubstWF E x.Θ Γ₀ ρ₀ := by
    rintro bs hb ⟨T, ht⟩ ρ hρ
    obtain ⟨ρ₀, rfl⟩ : ∃ ρ₀ : Subst ζ w.lps.length (0 + K) n₀, bs = List.ofFn ρ₀ :=
      ⟨fun a => bs[a.val]'(by have := a.isLt; omega), List.ext_getElem (by simp [hb]) fun i h₁ h₂ => by simp⟩
    refine ⟨?_, ρ₀, rfl, ?_⟩
    · have h1 := h.defeq ht
      rw [tm_appList, hρ, appList_ofFn] at h1
      have h2 := (S.fn.instLevel us).substitution (show SubstWF E .nil C.Γ Fin.elim0 from fun v => v.elim0)
      rw [Metalean.Ctx.pi_instL] at h2
      exact (substWF_of_appsL W.wf h.wfC (x.Θ{us}) ρ h2 h1).1
    · rw [appList_ofFn] at ht
      exact (substWF_of_appsL W.wf h.ok₀ x.Θ ρ₀ (S.fn.substitution (show SubstWF E .nil Γ₀ Fin.elim0 from fun v => v.elim0)) ht).1
  obtain ⟨wcur, ρc, ec, sc⟩ := stat hcl ⟨_, hct⟩ hcur
  obtain ⟨wσ, ρa, ea, sa⟩ := stat hal hat hσ
  have vs : ∀ (θ : Head ζ (.const .def w.lps.length)) (ρ : Subst ζ w.lps.length (0 + K) n₀),
      (vapp θ (0 + K)).subst ρ = (Metalean.Expr.const θ .param).appList (List.ofFn ρ) := by
    intro θ ρ
    unfold vapp
    rw [CasesWhred.subst_appList, List.map_ofFn]
    rfl
  have tr : ∀ {c : Name} {θ : Head ζ (.const .def w.lps.length)} {es : List Expr} {bs : List (Metalean.Expr ζ w.lps.length n₀)},
      B c = some (.const θ) → List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) es bs → TrM E B w.lps Γ₀ Δ₀ (cstP w.lps c es) ((Metalean.Expr.const θ .param).appList bs) :=
    fun hB hb => trM_apps_ns (not_special_const hB) (.const hB hls) hb
  have eqC : ∀ {c : Name} {θ : Head ζ (.const .def w.lps.length)} {V : Metalean.Expr ζ w.lps.length (0 + K)}, B c = some (.const θ) →
      E[x.Θ] ⊢ vapp θ (0 + K) : V → whnfEq w.decls ls (cstP w.lps c as) (cstP w.lps c (selfVars K)) = true →
      E[C.Γ] ⊢ (Metalean.Expr.const θ us).appList (List.ofFn σ') ≡ (Metalean.Expr.const θ us).appList (List.ofFn cur) :
        tm us τ (V.subst ρa) := by
    intro c θ V hB hV hq
    have h1 := hV.substitution sa
    have h2 := hV.substitution sc
    rw [vs, ← ea] at h1
    rw [vs, ← ec] at h2
    have := h.defeq (whnfEq_snd W.prog W.wf W.sub h.ok₀ h.loc (tr hB has) (tr hB hcs) h1 h2 hq)
    rw [tm_appList, tm_appList, hσ, hcur] at this
    exact this
  have eα := eqC S.hα S.tα hα
  have er := eqC S.hr S.tr hr
  -- the theorem
  obtain ⟨d', -, hdec⟩ := List.any_eq_true.1 hdec
  split at hdec
  case h_2 => cases hdec
  rename_i th hth
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
  obtain ⟨hlph, hdec⟩ := hdec
  obtain ⟨zs, -, hdec⟩ := List.any_eq_true.1 hdec
  split at hdec
  case h_2 => cases hdec
  rename_i Td hTd
  obtain ⟨H, t₀, hH, hpr⟩ : ∃ H t₀ : Metalean.Expr ζ w.lps.length 0, TrM E B w.lps .nil .nil th.type H ∧ E[.nil] ⊢ t₀ : H := by
    rw [← hlph]
    obtain ⟨_, -, H, t₀, hH, -, hpr⟩ := W.prog.lookup W.wf (OracleWhnf.findConst_sub W.sub hth)
    exact ⟨H, t₀, hH, hpr⟩
  obtain ⟨_, hr₂⟩ := hpr.regular
  obtain ⟨ts, Tm, -, hTm, hprT⟩ := appTy_snd W.prog W.wf W.sub h.ok₀ h.loc hTd
    (OracleWhnf.trM_closed W.prog.metaOrderOK h.ok₀ hH ⟨_, hr₂.wkClosed (Γ := Γ₀)⟩) (hpr.wkClosed (Γ := Γ₀))
  unfold isDecTy at hdec
  split at hdec
  case h_2 => cases hdec
  rename_i r a b
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨hdr, hda⟩, hdb⟩ := hdec
  -- the head of `r` is a constant, so the two applications are translated as applications
  have hns : ¬ SpecialHead B r := by
    obtain ⟨vs', hv⟩ := isAt_head hdr
    rintro ⟨c, us', b', hc, hb, hs⟩
    rw [hv] at hc
    cases hc
    rw [S.hr] at hb
    cases hb; cases hs
  obtain ⟨r', l', hr', hl', rfl⟩ := CasesWhred.trM_spine_inv hns (a :: b :: List.nil)
    (show TrM E B w.lps Γ₀ Δ₀ (mkAppN r (a :: b :: List.nil).toArray) Tm from by rw [mkAppN_toArray]; exact hTm)
  obtain _ | ⟨ha', _ | ⟨hb', _ | _⟩⟩ := hl'
  rename_i a' b'
  obtain ⟨_, hAt⟩ := hprT.regular
  obtain ⟨_, _, hf1, hb1, -⟩ := (show E[Γ₀] ⊢ .app (.app r' a') b' : _ from hAt).app_inv
  obtain ⟨_, _, hr1, ha1, -⟩ := hf1.app_inv
  -- the parts at the arguments of the two calls
  have part : ∀ {c : Name} {θ : Head ζ (.const .def w.lps.length)} {V : Metalean.Expr ζ w.lps.length (0 + K)} {es : List Expr}
      {bs : List (Metalean.Expr ζ w.lps.length n₀)} {ρ₀ : Subst ζ w.lps.length (0 + K) n₀} {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀},
      B c = some (.const θ) → E[x.Θ] ⊢ vapp θ (0 + K) : V → bs = List.ofFn ρ₀ → SubstWF E x.Θ Γ₀ ρ₀ → List.Forall₂ (TrM E B w.lps Γ₀ Δ₀) es bs →
      TrM E B w.lps Γ₀ Δ₀ e t → (∃ U, E[Γ₀] ⊢ t : U) → isAt w ls xs c es e = true →
      CvG E C.Γ C.eqs (tm us τ t) ((Metalean.Expr.const θ us).appList (bs.map (tm us τ))) := by
    intro c θ V es bs ρ₀ e t hB hV hb hρ hes he ht hq
    have h1 := hV.substitution hρ
    rw [vs, ← hb] at h1
    exact isAt_snd W hnd h hB hes ⟨_, h1⟩ he ht hq
  have cr := part S.hr S.tr ec sc hcs hr' ⟨_, hr1⟩ hdr
  have ca := part S.ha S.ta ea sa has ha' ⟨_, ha1⟩ hda
  have cb := part S.ha S.ta ec sc hcs hb' ⟨_, hb1⟩ hdb
  rw [hcur] at cr cb
  rw [hσ] at ca
  -- the relation at the two measures is typed
  have trc : E[C.Γ] ⊢ (Metalean.Expr.const x.ηr us).appList (List.ofFn cur) :
      .forallE ((Metalean.Expr.const x.ηα us).appList (List.ofFn cur))
        (.forallE ((Metalean.Expr.const x.ηα us).appList (List.ofFn cur)).wk (.sort .zero)) := by
    have h1 := (S.tr.instLevel us).substitution wcur
    have e : ((vapp x.ηα (0 + K)).wk){us} = ((vapp x.ηα (0 + K)){us}).wk := by simp [Metalean.Expr.wk]
    rw [← vapp_tm, ← vapp_tm, ← Metalean.Expr.wk_subst_lift, ← e]
    exact h1
  have tac := (S.ta.instLevel us).substitution wcur
  have taσ := (S.ta.instLevel us).substitution wσ
  rw [vapp_tm, vapp_tm] at tac taσ
  have taσ' := (TypeEq.ofDefEq (Defeq.retype W.wf h.wfC eα (by
    have h1 := (S.tα.instLevel us).substitution wσ
    rw [vapp_tm] at h1
    exact h1))).conv taσ
  have tapp := app_typed trc taσ'
  have tapp' : E[C.Γ] ⊢ .app ((Metalean.Expr.const x.ηr us).appList (List.ofFn cur)) ((Metalean.Expr.const x.ηa us).appList (List.ofFn σ')) :
      .forallE ((Metalean.Expr.const x.ηα us).appList (List.ofFn cur)) (.sort .zero) := by
    have e : ∀ A z : Metalean.Expr ζ 0 n, A.wk.inst z = A := fun A z => by
      unfold Metalean.Expr.inst
      rw [Metalean.Expr.wk_subst_extend, Metalean.Expr.subst_id]
    have h1 := tapp
    change E[C.Γ] ⊢ _ : .forallE (((Metalean.Expr.const x.ηα us).appList (List.ofFn cur)).wk.inst _) (.sort .zero) at h1
    rw [e] at h1
    exact h1
  refine S.dc us wcur wσ (.defeq eα) (.defeq er) (h.defeq hprT) ?_ M
  have h1 := h.defeq hf1
  have h2 := h.defeq hAt
  exact .app ⟨_, h2⟩ ⟨_, app_typed tapp' tac⟩ (.app ⟨_, h1⟩ ⟨_, tapp'⟩ cr ca) cb

end call

end NaturalModel.E4.Gen
