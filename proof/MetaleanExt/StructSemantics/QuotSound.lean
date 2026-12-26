module

public import MetaleanExt.StructSemantics.Quotient

/-!
# Soundness of the quotient rules

For a quotient head `η` whose values are those of `QuotModel.quotSem` (`QuotHeadOK`) and whose
equality head is interpreted by equality of values (`EqValid`), the rules `quotDF`, `quotMkDF`,
`quotLiftDF`, `quotIndDF` and `quotIota` are sound.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

open QuotModel

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {Q : QuotModel M} {H : HeadSem ζ M}
  {ℓ : Nat} {ν : Param ℓ → Nat}

variable (Q H) in
/-- The quotient head `η` has the values of `quotSem`. -/
structure QuotHeadOK (η : Head ζ .quot) : Prop where
  quot : H.quot η = Q.quotSem.quot
  quotMk : H.quotMk η = Q.quotSem.quotMk
  quotLift : H.quotLift η = Q.quotSem.quotLift
  quotInd : H.quotInd η = Q.quotSem.quotInd

variable (H) in
/-- The head `ηeq` of `Eq.sig` is interpreted by equality of values: for a type `α` of the level
of the block and members `a`, `b` of `α`, `Eq α a b` is a proposition that holds exactly when
`a = b`. -/
def EqValid (ηeq : Head ζ (.inductive Eq.sig)) : Prop :=
  ∀ (us : Fin 1 → Nat) (ps : Fin 2 → M.Obj) (is : Fin 1 → M.Obj),
    (∃ c : M.U (us 0), ps 0 = M.tyVal ⟨us 0, c⟩) → M.Mem (ps 1) (M.decode (ps 0)) →
    M.Mem (is 0) (M.decode (ps 0)) →
    ∃ c : M.U 0, H.ind ηeq 0 us ps is = M.tyVal ⟨0, c⟩ ∧ (Nonempty (M.El c) ↔ ps 1 = is 0)

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem decode_of_sound_sort {α α' : Expr ζ ℓ n} {l : Level ℓ}
    (ih : Sound E M H ν Γ α α' (.sort l)) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) :
    M.decode (den E M H ν Γ α γ) = tyAt (l.eval ν) (den E M H ν Γ α γ) := by
  have h := (ih γ hγ).2
  rw [den_sort] at h
  exact decode_of_mem_sortVal h

/-- A member of `B` is a member of every type equal to `B`. -/
theorem exists_enc_of_eq {A B : M.Ty} (h : A = B) (x : M.Elt B) :
    ∃ x' : M.Elt A, M.enc A x' = M.enc B x := by
  subst h; exact ⟨x, rfl⟩

variable {η : Head ζ .quot}

theorem sound_quot (hq : QuotHeadOK Q H η) {l : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (ihα : Sound E M H ν Γ α₁ α₂ (.sort l)) (ihr : Sound E M H ν Γ r₁ r₂ (Quot.relType α₁)) :
    Sound E M H ν Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂) (.sort (.max .one l)) := by
  intro γ hγ
  simp only [den_quot, den_sort, hq.quot]
  refine ⟨by rw [(ihα γ hγ).1, (ihr γ hγ).1], ?_⟩
  exact tyVal_mem_sortVal (Q.quotTy _ _ _) (by simp [QuotModel.quotTy])

theorem sound_quotMk (hq : QuotHeadOK Q H η) {l : Level ℓ} {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ ℓ n}
    (ihα : Sound E M H ν Γ α₁ α₂ (.sort l)) (ihr : Sound E M H ν Γ r₁ r₂ (Quot.relType α₁))
    (iha : Sound E M H ν Γ a₁ a₂ α₁) :
    Sound E M H ν Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁) := by
  intro γ hγ
  have ha := (iha γ hγ).2
  rw [decode_of_sound_sort ihα hγ] at ha
  simp only [den_quotMk, den_quot, hq.quotMk, hq.quot]
  refine ⟨by rw [(ihα γ hγ).1, (ihr γ hγ).1, (iha γ hγ).1], ?_⟩
  show M.Mem _ (M.decode (M.tyVal _))
  rw [M.decode_tyVal]
  exact quotMk_mem ha

theorem decode_den_quot (hq : QuotHeadOK Q H η) {l : Level ℓ} {α r : Expr ζ ℓ n}
    (γ : Fin n → M.Obj) :
    M.decode (den E M H ν Γ (.quot η l α r) γ) =
      Q.quotTy (l.eval ν) (den E M H ν Γ α γ) (den E M H ν Γ r γ) := by
  simp only [den_quot, hq.quot]
  exact M.decode_tyVal _

/-- Application of a member of `∀ x : t, t'` to a member of `t`. -/
theorem mem_app_forallE (hE : EnvWF E) {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {l : Level ℓ}
    (hΓt : E[Γ.snoc t] ⊢ ok) (ht' : E[Γ.snoc t] ⊢ t' : .sort l) {γ : Fin n → M.Obj} {f : M.Obj}
    (hf : M.Mem f (M.decode (den E M H ν Γ (.forallE t t') γ)))
    {B : M.Ty} (hB : M.decode (den E M H ν Γ t γ) = B) (x : M.Elt B) :
    M.Mem (M.app f (M.enc B x)) ⟨l.eval ν, M.decodeAt _ (den E M H ν (Γ.snoc t) t'
      (Fin.snoc (α := fun _ => M.Obj) γ (M.enc B x)))⟩ := by
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at hf
  obtain ⟨x', hx'⟩ := exists_enc_of_eq hB x
  have h := M.app_mem x' hf
  rwa [hx'] at h

theorem sound_quotLift (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hq : QuotHeadOK Q H η) {l₁ l₂ : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ ℓ n}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁) (hβ : E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂)
    (ihα : Sound E M H ν Γ α₁ α₂ (.sort l₁)) (ihr : Sound E M H ν Γ r₁ r₂ (Quot.relType α₁))
    (ihβ : Sound E M H ν Γ β₁ β₂ (.sort l₂)) (ihf : Sound E M H ν Γ f₁ f₂ (.forallE α₁ β₁.wk))
    (ihh : Sound E M H ν Γ h₁ h₂ (Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁))
    (iha : Sound E M H ν Γ a₁ a₂ (.quot η l₁ α₁ r₁)) :
    Sound E M H ν Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂)
      β₁ := by
  intro γ hγ
  have F : SubstFacts E M H ν := substFacts hE
  simp only [den_quotLift, hq.quotLift]
  refine ⟨by rw [(ihα γ hγ).1, (ihr γ hγ).1, (ihβ γ hγ).1, (ihf γ hγ).1, (ihh γ hγ).1,
    (iha γ hγ).1], ?_⟩
  have ha := (iha γ hγ).2
  rw [decode_den_quot hq] at ha
  rw [quotLift_eq ha]
  have hΓα : E[Γ.snoc α₁] ⊢ ok := hΓ.snoc ⟨_, hα.left⟩
  have hβw : E[Γ.snoc α₁] ⊢ β₁.wk : .sort l₂ := hβ.left.wk α₁
  have h := mem_app_forallE hE hΓα hβw (ihf γ hγ).2 (decode_of_sound_sort ihα hγ)
    ((Q.quotEquivM _ _) (M.toElt ha)).out
  rw [F.wk hΓ ⟨_, hα.left⟩ hβ.left] at h
  rwa [decode_of_sound_sort ihβ hγ]

theorem sound_quotInd (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hq : QuotHeadOK Q H η) {l : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ ℓ n}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβ : E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁)
    (ihα : Sound E M H ν Γ α₁ α₂ (.sort l)) (ihr : Sound E M H ν Γ r₁ r₂ (Quot.relType α₁))
    (ihβ : Sound E M H ν Γ β₁ β₂ (Quot.motiveType η l α₁ r₁))
    (ihf : Sound E M H ν Γ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁))
    (iha : Sound E M H ν Γ a₁ a₂ (.quot η l α₁ r₁)) :
    Sound E M H ν Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁) := by
  intro γ hγ
  have F : SubstFacts E M H ν := substFacts hE
  simp only [den_quotInd, hq.quotInd]
  refine ⟨rfl, ?_⟩
  show M.Mem none _
  -- the motive is a family of propositions on the quotient
  have hΓq : E[Γ.snoc (.quot η l α₁ r₁)] ⊢ ok := hΓ.snoc ⟨_, .quotDF hα.left hr.left⟩
  have hprop : E[Γ.snoc (.quot η l α₁ r₁)] ⊢ (.prop : Expr ζ ℓ (n + 1)) : .sort (.succ .zero) :=
    .sortDF
  have hqa := (iha γ hγ).2
  rw [decode_den_quot hq] at hqa
  have hβa := mem_app_forallE hE hΓq hprop (ihβ γ hγ).2 (decode_den_quot hq γ) (M.toElt hqa)
  rw [M.enc_toElt, den_sort] at hβa
  have hβa' : M.Mem (M.app (den E M H ν Γ β₁ γ) (den E M H ν Γ a₁ γ)) ⟨1, M.univ 0⟩ := by
    have e : M.decodeAt ((Level.succ .zero).eval ν) (sortVal M ν (.zero : Level ℓ)) = M.univ 0 :=
      M.decodeAt_tyVal' 1 (M.univ 0)
    rw [e] at hβa
    exact hβa
  obtain ⟨c, hc⟩ := M.mem_univ_iff.1 hβa'
  rw [den_app, hc, M.decode_tyVal, M.mem_zero]
  refine ⟨rfl, ?_⟩
  -- the class of the major premise and the minor premise at its representative
  obtain ⟨a, ha, hqa'⟩ := exists_quotMk hqa
  have hΓα : E[Γ.snoc α₁] ⊢ ok := hΓ.snoc ⟨_, hα.left⟩
  have hαwk : E[Γ.snoc α₁] ⊢ α₁.wk : .sort l := hα.left.wk α₁
  have hrwk : E[Γ.snoc α₁] ⊢ r₁.wk : Quot.relType α₁.wk := by
    simpa [Expr.wk, Quot.relType] using hr.left.wk α₁
  have hvar : E[Γ.snoc α₁] ⊢ .var (Fin.last n) : α₁.wk := by
    have := Defeq.var (Γ := Γ.snoc α₁) (v := Fin.last n) (by rw [Ctx.get_last]; exact hαwk)
    rwa [Ctx.get_last] at this
  have hquotwk : E[Γ.snoc α₁] ⊢ .quot η l α₁.wk r₁.wk : .sort (.max .one l) :=
    .quotDF hαwk hrwk
  have hmk : E[Γ.snoc α₁] ⊢ Quot.minorQuotMk η l α₁ r₁ : .quot η l α₁.wk r₁.wk :=
    .quotMkDF hαwk hrwk hvar
  have hβwk : E[Γ.snoc α₁] ⊢ β₁.wk : .forallE (.quot η l α₁.wk r₁.wk) .prop := by
    simpa [Quot.motiveType, Expr.wk] using hβ.left.wk α₁
  have happ : E[Γ.snoc α₁] ⊢ .app β₁.wk (Quot.minorQuotMk η l α₁ r₁) : .prop :=
    .appDF (t' := .prop) hquotwk .sortDF hβwk hmk .sortDF
  have hA := decode_of_sound_sort ihα hγ
  have hf := mem_app_forallE hE hΓα happ (ihf γ hγ).2 hA (M.toElt ha)
  rw [M.enc_toElt] at hf
  have hbody : den E M H ν (Γ.snoc α₁) (.app β₁.wk (Quot.minorQuotMk η l α₁ r₁))
      (Fin.snoc (α := fun _ => M.Obj) γ a) = M.tyVal ⟨0, c⟩ := by
    simp only [den_app, den_quotMk, den_var, Fin.snoc_last, hq.quotMk]
    rw [F.wk hΓ ⟨_, hα.left⟩ hβ.left, F.wk hΓ ⟨_, hα.left⟩ hα.left,
      F.wk hΓ ⟨_, hα.left⟩ hr.left, ← hqa', ← hc]
  rw [hbody] at hf
  have hf' : M.Mem (M.app (den E M H ν Γ f₁ γ) a) ⟨0, M.decodeAt 0 (M.tyVal ⟨0, c⟩)⟩ := hf
  rw [M.decodeAt_tyVal'] at hf'
  obtain ⟨y, -⟩ := hf'
  exact ⟨y⟩

/-- The value of a `Π`-type, read at its level. -/
theorem decode_den_forallE (hE : EnvWF E) {m : Nat} {Γ' : Ctx ζ ℓ 0 m} {t : Expr ζ ℓ m}
    {t' : Expr ζ ℓ (m + 1)} {k : Level ℓ} (hΓt : E[Γ'.snoc t] ⊢ ok)
    (ht' : E[Γ'.snoc t] ⊢ t' : .sort k) (δ : Fin m → M.Obj) {L : Nat}
    (hL : L = Nat.imax (M.decode (den E M H ν Γ' t δ)).1 (k.eval ν)) :
    (⟨L, M.decodeAt L (den E M H ν Γ' (.forallE t t') δ)⟩ : M.Ty) =
      M.decode (den E M H ν Γ' (.forallE t t') δ) := by
  subst hL
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal]
  unfold ModelCore.piTy
  rw [M.decodeAt_tyVal']

/-- **Compatibility**: a member of `compatType` makes `f` constant on related elements. -/
theorem compat_of_mem (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hEq : EqValid H (E.get η).eqHead)
    {l₁ l₂ : Level ℓ} {α r β f h : Expr ζ ℓ n}
    (hα : E[Γ] ⊢ α : .sort l₁) (hr : E[Γ] ⊢ r : Quot.relType α) (hβ : E[Γ] ⊢ β : .sort l₂)
    (hf : E[Γ] ⊢ f : .forallE α β.wk)
    (ihα : Sound E M H ν Γ α α (.sort l₁)) (ihr : Sound E M H ν Γ r r (Quot.relType α))
    (ihβ : Sound E M H ν Γ β β (.sort l₂)) (ihf : Sound E M H ν Γ f f (.forallE α β.wk))
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ)
    (hh : M.Mem (den E M H ν Γ h γ)
      (M.decode (den E M H ν Γ (Quot.compatType (E.get η).eqHead l₂ α r β f) γ))) :
    ∀ x y, M.relOf (tyAt (l₁.eval ν) (den E M H ν Γ α γ)) (den E M H ν Γ r γ) x y →
      M.app (den E M H ν Γ f γ) (M.enc (tyAt (l₁.eval ν) (den E M H ν Γ α γ)) x) =
        M.app (den E M H ν Γ f γ) (M.enc (tyAt (l₁.eval ν) (den E M H ν Γ α γ)) y) := by
  have F : SubstFacts E M H ν := substFacts hE
  set A : M.Ty := tyAt (l₁.eval ν) (den E M H ν Γ α γ) with hAdef
  intro x y hxy
  have hA : M.decode (den E M H ν Γ α γ) = A := decode_of_sound_sort ihα hγ
  -- typings, as in `Quot.compatType_isType`
  have hα₁ : E[Γ.snoc α] ⊢ α.wk : .sort l₁ := hα.wk α
  have hα₂ : E[(Γ.snoc α).snoc α.wk] ⊢ α.wk.wk : .sort l₁ := hα₁.wk α.wk
  have ha₁ : E[Γ.snoc α] ⊢ .var (Fin.last n) : α.wk := by
    have := Defeq.var (Γ := Γ.snoc α) (v := Fin.last n) (by rw [Ctx.get_last]; exact hα₁)
    rwa [Ctx.get_last] at this
  have ha₂ : E[(Γ.snoc α).snoc α.wk] ⊢ .var (Fin.last n).castSucc : α.wk.wk := by
    have h := ha₁.wk α.wk
    have hv : (Expr.var (Fin.last n) : Expr ζ ℓ (n + 1)).wk = .var (Fin.last n).castSucc := by
      simp [Expr.wk, Expr.wkFrom]
    rwa [hv] at h
  have hb₂ : E[(Γ.snoc α).snoc α.wk] ⊢ .var (Fin.last (n + 1)) : α.wk.wk := by
    have := Defeq.var (Γ := (Γ.snoc α).snoc α.wk) (v := Fin.last (n + 1))
      (by rw [Ctx.get_last]; exact hα₂)
    rwa [Ctx.get_last] at this
  have hr₂ : E[(Γ.snoc α).snoc α.wk] ⊢ r.wk.wk : Quot.relType α.wk.wk := by
    simpa [Expr.wk, Quot.relType] using (hr.wk α).wk α.wk
  have hcod : E[((Γ.snoc α).snoc α.wk).snoc α.wk.wk] ⊢
      Expr.forallE α.wk.wk.wk .prop : .sort (.imax l₁ .one) :=
    .forallEDF (hα₂.wk _) .sortDF .sortDF
  have h₁ := Defeq.appDF hα₂ hcod hr₂ ha₂ (hcod.inst_congr ha₂)
  have h₁' : E[(Γ.snoc α).snoc α.wk] ⊢ r.wk.wk.app (.var (Fin.last n).castSucc) :
      .forallE α.wk.wk .prop := by
    have hty : (Expr.forallE α.wk.wk.wk .prop).inst (.var (Fin.last n).castSucc) =
        Expr.forallE α.wk.wk (.prop : Expr ζ ℓ (n + 2 + 1)) := by
      rw [Expr.inst, Expr.subst, ← Expr.inst, Expr.inst_wk]
      rfl
    rwa [hty] at h₁
  have hP : E[(Γ.snoc α).snoc α.wk] ⊢
      (r.wk.wk.app (.var (Fin.last n).castSucc)).app (.var (Fin.last (n + 1))) : .prop :=
    .appDF (t' := .prop) hα₂ .sortDF h₁' hb₂ .sortDF
  set P := (r.wk.wk.app (.var (Fin.last n).castSucc)).app (.var (Fin.last (n + 1))) with hPdef
  have hβ₃ := ((hβ.wk α).wk α.wk).wk P
  have hf₃' : E[((Γ.snoc α).snoc α.wk).snoc P] ⊢ f.wk.wk.wk : .forallE α.wk.wk.wk β.wk.wk.wk.wk := by
    simpa [Expr.wk] using ((hf.wk α).wk α.wk).wk P
  have hα₃ := hα₂.wk P
  have ha₃ : E[((Γ.snoc α).snoc α.wk).snoc P] ⊢ .var (Fin.last n).castSucc.castSucc :
      α.wk.wk.wk := by
    have h := ha₂.wk P
    have hv : (Expr.var (Fin.last n).castSucc : Expr ζ ℓ (n + 2)).wk =
        .var (Fin.last n).castSucc.castSucc := by
      simp [Expr.wk, Expr.wkFrom]
    rwa [hv] at h
  have hb₃ : E[((Γ.snoc α).snoc α.wk).snoc P] ⊢ .var (Fin.last (n + 1)).castSucc :
      α.wk.wk.wk := by
    have h := hb₂.wk P
    have hv : (Expr.var (Fin.last (n + 1)) : Expr ζ ℓ (n + 2)).wk =
        .var (Fin.last (n + 1)).castSucc := by
      simp [Expr.wk, Expr.wkFrom]
    rwa [hv] at h
  have hβ₄ := hβ₃.wk α.wk.wk.wk
  have hfa := Defeq.appDF hα₃ hβ₄ hf₃' ha₃ (hβ₄.inst_congr ha₃)
  have hfb := Defeq.appDF hα₃ hβ₄ hf₃' hb₃ (hβ₄.inst_congr hb₃)
  rw [Expr.inst_wk] at hfa hfb
  have heq := Quot.eqApp_congr (hE.eqBlock η) hβ₃ hfa hfb
  have h₃ := Defeq.forallEDF hP heq heq
  have h₂ := Defeq.forallEDF hα₁ h₃ h₃
  -- contexts
  have hΓα : E[Γ.snoc α] ⊢ ok := hΓ.snoc ⟨_, hα⟩
  have hΓαα : E[(Γ.snoc α).snoc α.wk] ⊢ ok := hΓα.snoc ⟨_, hα₁⟩
  have hΓααP : E[((Γ.snoc α).snoc α.wk).snoc P] ⊢ ok := hΓαα.snoc ⟨_, hP⟩
  set δ1 := Fin.snoc (α := fun _ => M.Obj) γ (M.enc A x) with hδ1
  set δ2 := Fin.snoc (α := fun _ => M.Obj) δ1 (M.enc A y) with hδ2
  have hA1 : M.decode (den E M H ν (Γ.snoc α) α.wk δ1) = A := by
    rw [F.wk hΓ ⟨_, hα⟩ hα]; exact hA
  -- the relation
  have hrel1 : E[Γ.snoc α] ⊢ Expr.forallE α.wk .prop : .sort (.imax l₁ (.succ .zero)) :=
    .forallEDF hα₁ .sortDF .sortDF
  have mr1 := mem_app_forallE hE hΓα hrel1 (ihr γ hγ).2 hA x
  rw [decode_den_forallE hE hΓαα .sortDF δ1 (by rw [hA1, Level.eval_imax])] at mr1
  have mr2 := mem_app_forallE hE hΓαα .sortDF mr1 hA1 y
  rw [den_sort] at mr2
  have mr2' : M.Mem (M.app (M.app (den E M H ν Γ r γ) (M.enc A x)) (M.enc A y)) ⟨1, M.univ 0⟩ := by
    have e : M.decodeAt ((Level.succ .zero).eval ν) (sortVal M ν (.zero : Level ℓ)) = M.univ 0 :=
      M.decodeAt_tyVal' 1 (M.univ 0)
    rw [e] at mr2
    exact mr2
  obtain ⟨c, hc⟩ := M.mem_univ_iff.1 mr2'
  have hxy' : Nonempty (M.El c) := by
    have h0 := hxy
    unfold StructModel.relOf at h0
    rw [hc, M.decodeAt_tyVal'] at h0
    exact h0
  obtain ⟨p⟩ := hxy'
  -- the compatibility proof, applied
  have mh1 := mem_app_forallE hE hΓα h₂ hh hA x
  rw [decode_den_forallE hE hΓαα h₃ δ1 (by rw [hA1, Level.eval_imax])] at mh1
  have mh2 := mem_app_forallE hE hΓαα h₃ mh1 hA1 y
  have hP2 : M.decode (den E M H ν ((Γ.snoc α).snoc α.wk) P δ2) = ⟨0, c⟩ := by
    simp only [hPdef, den_app, den_var, Fin.snoc_castSucc, Fin.snoc_last, hδ2, hδ1]
    rw [F.wk hΓα ⟨_, hα₁⟩ (hr.wk α), F.wk hΓ ⟨_, hα⟩ hr, hc]
    exact M.decode_tyVal _
  rw [decode_den_forallE hE hΓααP heq δ2 (by rw [hP2]; simp)] at mh2
  have mh3 := mem_app_forallE hE hΓααP heq mh2 hP2 p
  set δ3 := Fin.snoc (α := fun _ => M.Obj) δ2 (M.enc ⟨0, c⟩ p) with hδ3
  have hfw : ∀ v, den E M H ν (((Γ.snoc α).snoc α.wk).snoc P) f.wk.wk.wk
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
        (Fin.snoc (α := fun _ => M.Obj) γ (M.enc A x)) (M.enc A y)) v) =
      den E M H ν Γ f γ := by
    intro v
    rw [F.wk hΓαα ⟨_, hP⟩ ((hf.wk α).wk α.wk), F.wk hΓα ⟨_, hα₁⟩ (hf.wk α),
      F.wk hΓ ⟨_, hα⟩ hf]
  have hβw : den E M H ν (((Γ.snoc α).snoc α.wk).snoc P) β.wk.wk.wk δ3 = den E M H ν Γ β γ := by
    rw [hδ3, hδ2, hδ1, F.wk hΓαα ⟨_, hP⟩ ((hβ.wk α).wk α.wk), F.wk hΓα ⟨_, hα₁⟩ (hβ.wk α),
      F.wk hΓ ⟨_, hα⟩ hβ]
  have hβty : M.decode (den E M H ν Γ β γ) = ⟨l₂.eval ν, M.decodeAt _ (den E M H ν Γ β γ)⟩ :=
    decode_of_sound_sort ihβ hγ
  have hfm : ∀ z : M.Elt A, M.Mem (M.app (den E M H ν Γ f γ) (M.enc A z))
      (M.decode (den E M H ν Γ β γ)) := by
    intro z
    have h := mem_app_forallE hE hΓα (hβ.wk α) (ihf γ hγ).2 hA z
    rw [F.wk hΓ ⟨_, hα⟩ hβ] at h
    rwa [hβty]
  have h0 : ∃ c : M.U ((fun i => (![l₂] i).eval ν) 0),
      (fun q => den E M H ν (((Γ.snoc α).snoc α.wk).snoc P)
        (![β.wk.wk.wk, .app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)] q) δ3) 0 =
        M.tyVal ⟨(fun i => (![l₂] i).eval ν) 0, c⟩ := by
    have hm := (ihβ γ hγ).2
    rw [den_sort] at hm
    obtain ⟨c, hc⟩ := mem_sortVal_iff.1 hm
    exact ⟨c, hβw.trans hc⟩
  have hps1 : den E M H ν (((Γ.snoc α).snoc α.wk).snoc P)
        (![β.wk.wk.wk, .app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)] 1) δ3 =
      M.app (den E M H ν Γ f γ) (M.enc A x) := by
    change den E M H ν _ (.app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)) δ3 = _
    rw [den_app, den_var, hδ3, hδ2, hδ1, hfw]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have his0 : den E M H ν (((Γ.snoc α).snoc α.wk).snoc P)
        (![.app f.wk.wk.wk (.var (Fin.last (n + 1)).castSucc)] 0) δ3 =
      M.app (den E M H ν Γ f γ) (M.enc A y) := by
    change den E M H ν _ (.app f.wk.wk.wk (.var (Fin.last (n + 1)).castSucc)) δ3 = _
    rw [den_app, den_var, hδ3, hδ2, hδ1, hfw]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hps0 : den E M H ν (((Γ.snoc α).snoc α.wk).snoc P)
        (![β.wk.wk.wk, .app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)] 0) δ3 =
      den E M H ν Γ β γ := hβw
  obtain ⟨c', hc', hiff⟩ := hEq (fun i => (![l₂] i).eval ν)
    (fun q => den E M H ν (((Γ.snoc α).snoc α.wk).snoc P)
      (![β.wk.wk.wk, .app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)] q) δ3)
    (fun i => den E M H ν (((Γ.snoc α).snoc α.wk).snoc P)
      (![.app f.wk.wk.wk (.var (Fin.last (n + 1)).castSucc)] i) δ3) h0
    (by rw [hps1, hps0]; exact hfm x) (by rw [his0, hps0]; exact hfm y)
  have hden : den E M H ν (((Γ.snoc α).snoc α.wk).snoc P)
      (Quot.eqApp (E.get η).eqHead l₂ β.wk.wk.wk
        (.app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc))
        (.app f.wk.wk.wk (.var (Fin.last (n + 1)).castSucc))) δ3 = M.tyVal ⟨0, c'⟩ := by
    rw [Quot.eqApp, den_ind]
    exact hc'
  rw [hden] at mh3
  have mh3' : M.Mem (M.app (M.app (M.app (den E M H ν Γ h γ) (M.enc A x)) (M.enc A y))
      (M.enc ⟨0, c⟩ p)) ⟨0, M.decodeAt 0 (M.tyVal ⟨0, c'⟩)⟩ := mh3
  rw [M.decodeAt_tyVal'] at mh3'
  obtain ⟨q, -⟩ := mh3'
  have he := hiff.1 ⟨q⟩
  rw [hps1, his0] at he
  exact he

theorem sound_quotIota (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hq : QuotHeadOK Q H η)
    (hEq : EqValid H (E.get η).eqHead) {l₁ l₂ : Level ℓ} {α r β f h a : Expr ζ ℓ n}
    (hα : E[Γ] ⊢ α : .sort l₁) (hr : E[Γ] ⊢ r : Quot.relType α) (hβ : E[Γ] ⊢ β : .sort l₂)
    (hf : E[Γ] ⊢ f : .forallE α β.wk)
    (ihα : Sound E M H ν Γ α α (.sort l₁)) (ihr : Sound E M H ν Γ r r (Quot.relType α))
    (ihβ : Sound E M H ν Γ β β (.sort l₂)) (ihf : Sound E M H ν Γ f f (.forallE α β.wk))
    (ihh : Sound E M H ν Γ h h (Quot.compatType (E.get η).eqHead l₂ α r β f))
    (iha : Sound E M H ν Γ a a α) (ihfa : Sound E M H ν Γ (.app f a) (.app f a) β) :
    Sound E M H ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a) β := by
  intro γ hγ
  have ha := (iha γ hγ).2
  rw [decode_of_sound_sort ihα hγ] at ha
  have hc := compat_of_mem hE hΓ hEq hα hr hβ hf ihα ihr ihβ ihf hγ (ihh γ hγ).2
  have heq : den E M H ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) γ =
      den E M H ν Γ (.app f a) γ := by
    simp only [den_quotLift, den_quotMk, den_app, hq.quotLift, hq.quotMk]
    exact quotLift_mk ha hc
  exact ⟨heq, heq ▸ (ihfa γ hγ).2⟩

end Metalean.StructSemantics
