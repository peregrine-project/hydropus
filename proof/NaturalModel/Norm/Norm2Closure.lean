import NaturalModel.Norm.Norm2BinTy

/-!
# Closure of the relation under weak-head reduction

`TyB2U.head` closes the relation under weak-head expansion of the left argument. Weak-head
reduction is deterministic, so a term that reduces to a weak-head normal form `w`
and to `s` has `s ⤳ₓ* w` (`WHRedXS.to_whnf`); the relation, whose cases are stated through
reductions to normal forms (neutrals, constructors), is then also closed under reduction of the
left argument: `NeRX.red`, `NeCompat2.red`, `IndEl.red`, and `TyB2U.red`, given the same closure of
the universe relation. This is the first of the two missing parts of `recrDF` at structures of
level other than `0` (a constructor major reduces by ι to the minor applied to its fields, while
`StructEl` relates its projections, which reduce to the fields).
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ : Sigs} {E : Env ζ}

theorem NeRX.red {n : Nat} {Γ : Ctx ζ 0 0 n} {t s t' : Expr ζ 0 n} (hts : E ⊢ t ⤳ₓ* s)
    (h : NeRX E Γ t t') : NeRX E Γ s t' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e, e', WHRedXS.to_whnf (.ne h3.isNe.1) h1 hts, h2, h3⟩

theorem NeCompat2.red {n : Nat} {Γ : Ctx ζ 0 0 n} {A B A' : Expr ζ 0 n} (hAB : E ⊢ A ⤳ₓ* B)
    (h : NeCompat2 E Γ A A') : NeCompat2 E Γ B A' := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  exact ⟨w, w', WHRedXS.to_whnf h2 h1 hAB, h2, h3, h4, h5⟩

theorem IndEl.red {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {PF : FRel ζ ι n} {s₀ : Fin ι.nsorts} {t s t' : Expr ζ 0 n}
    (hts : E ⊢ t ⤳ₓ* s) (h : IndEl E Γ η ls PF s₀ t t') : IndEl E Γ η ls PF s₀ s t' := by
  cases h with
  | ctor h1 h2 hself hrel hcv hr =>
    exact .ctor (WHRedXS.to_whnf (.ctor _ _ _ _ _ _ _) h1 hts) h2 hself hrel hcv hr
  | ne h => exact .ne (h.red hts)

variable (hE : EnvWF E)
include hE

/-- **The relation is closed under weak-head reduction of the left argument**, given that the
universe relation is (and symmetric and transitive, as in `TyB2U.head`). -/
theorem TyB2U.red {K : Nat} {U : URel ζ K}
    (hUr : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (t s A' : Expr ζ 0 n),
      U l hl Γ t A' → E ⊢ t ⤳ₓ* s → E[Γ] ⊢ t : .sort l → U l hl Γ s A')
    (hUs : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n),
      U l hl Γ A A' → U l hl Γ A' A)
    (hUt : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' A'' : Expr ζ 0 n),
      E[Γ] ⊢ ok → U l hl Γ A A' → U l hl Γ A' A'' → U l hl Γ A A'')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) : E[Γ] ⊢ ok → ∀ {t s t' : Expr ζ 0 n}, E ⊢ t ⤳ₓ* s →
      E[Γ] ⊢ t : T → P t t' → P s t' := by
  induction h with
  | prop hT hP =>
    intro hΓ t s t' hred ht hs
    rw [hP] at hs ⊢
    exact (WHRedXS.defeq hE hΓ hred ht).symm.trans hs
  | ne hl hT hTe he hP =>
    intro hΓ t s t' hred ht hs
    rw [hP] at hs ⊢
    exact ⟨(WHRedXS.defeq hE hΓ hred ht).symm.trans hs.1, hs.2.red hred⟩
  | @univ n Γ T l hl P hT hTs hP =>
    intro hΓ t s t' hred ht hs
    rw [hP] at hs ⊢
    have ht' : E[Γ] ⊢ t : .sort l := (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTs)).conv ht
    exact ⟨(WHRedXS.defeq hE hΓ hred ht).symm.trans hs.1, hUr l hl _ t s t' hs.2.1 hred ht',
      hs.2.2.red hred⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ ihB =>
    intro hΓ t s t' hred ht hs
    rw [hP] at hs ⊢
    refine ⟨(WHRedXS.defeq hE hΓ hred ht).symm.trans hs.1, fun Δ ρ a a' hρ ha => ?_⟩
    have hTpi := TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTp)
    have htpi : E[Δ] ⊢ Norm.ren ρ t : .forallE (Norm.ren ρ A) (B.subst (renS ρ).lift) :=
      hρ.defeq (hTpi.conv ht)
    have haA : E[Δ] ⊢ a : Norm.ren ρ A := ((hdom Δ ρ hρ).typed ha).left
    exact ihB Δ ρ a a' hρ ha hρ.wf (WHRedXS.app (WHRedXS.ren ρ hred))
      (app_congr htpi haA) (hs.2 Δ ρ a a' hρ ha)
  | ind PF hns hl hT hTi hF hresp hP ih =>
    intro hΓ t s t' hred ht hs
    rw [hP] at hs ⊢
    exact ⟨(WHRedXS.defeq hE hΓ hred ht).symm.trans hs.1, hs.2.red hred⟩
  | @struct n Γ T ι η s c ls ps is P hs PF hps hl hT hTi hF hresp hP ih =>
    intro hΓ t u u' hred ht hu
    rw [hP] at hu ⊢
    refine ⟨(WHRedXS.defeq hE hΓ hred ht).symm.trans hu.1, ?_⟩
    have htI : E[Γ] ⊢ t : .ind η s ls ps hs.indices := by
      have := (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTi)).conv ht
      rwa [hs.indices_eq is] at this
    have hF0 : ∀ f fds, PreRel (PF Γ Ren.id) s c fds fds f →
        TyB2U E K U Γ (fieldTy E η s c ls ps fds f) (PF Γ Ren.id s c fds f) := fun f fds pre => by
      have := hF Γ Ren.id (TRen.id hΓ) f fds pre
      simpa only [ren_id_eq] using this
    have ih0 : ∀ f fds, PreRel (PF Γ Ren.id) s c fds fds f → ∀ {a b b' : Expr ζ 0 n},
        E ⊢ a ⤳ₓ* b → E[Γ] ⊢ a : fieldTy E η s c ls ps fds f → PF Γ Ren.id s c fds f a b' →
          PF Γ Ren.id s c fds f b b' := fun f fds pre a b b' hr ha hb => by
      have h := ih Γ Ren.id (TRen.id hΓ) f fds pre hΓ (t := a) (s := b) (t' := b')
      simp only [ren_id_eq] at h
      exact h hr ha hb
    have e := hresp Γ Ren.id (TRen.id hΓ)
    -- the projections of `t` related to themselves, and to those of `u`
    have pxx : ∀ f, PreRel (PF Γ Ren.id) s c (fun g => hs.projTerm η ls ps g t)
        (fun g => hs.projTerm η ls ps g t) f := fun f g _ => hu.2.1 g
    have hut : ∀ f, PF Γ Ren.id s c (fun g => hs.projTerm η ls ps g t) f
        (hs.projTerm η ls ps f u) (hs.projTerm η ls ps f t) := fun f =>
      ih0 f _ (pxx f) (proj_red hs hl hred f) (proj_facts hE hΓ hs hps htI f) (hu.2.1 f)
    have hper : ∀ f, _ := fun f => TyB2U.per hE hUs hUt (hF0 f _ (pxx f)) hΓ
    have pxy : ∀ f, PreRel (PF Γ Ren.id) s c (fun g => hs.projTerm η ls ps g t)
        (fun g => hs.projTerm η ls ps g u) f := fun f g _ => (hper g).1 _ _ (hut g)
    refine ⟨fun f => ?_, fun f => ?_⟩
    · have huu := (hper f).2 _ _ _ (hut f) ((hper f).1 _ _ (hut f))
      exact (e f _ _ (pxy f) _ _).1 huu
    · have h1 := ih0 f _ (pxx f) (proj_red hs hl hred f) (proj_facts hE hΓ hs hps htI f)
        (hu.2.2 f)
      exact (e f _ _ (pxy f) _ _).1 h1

/-- **The relation at a type is the relation at its weak-head reducts.** -/
theorem TyB2U.redTy {K : Nat} {U : URel ζ K} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {T T' : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) (hred : E ⊢ T ⤳ₓ* T') : TyB2U E K U Γ T' P := by
  cases h with
  | prop hT hP =>
    have D := WHRedXS.defeq hE hΓ hred hT
    have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D
    exact .prop D.symm.left fun t t' => (hP t t').trans ⟨hTT.conv, hTT.symm.conv⟩
  | ne hl hT hTe he hP =>
    have D := WHRedXS.defeq hE hΓ hred hT
    have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D
    exact .ne hl D.symm.left (WHRedXS.to_whnf (.ne he) hTe hred) he fun t t' =>
      (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | univ l hl hT hTs hP =>
    have D := WHRedXS.defeq hE hΓ hred hT
    have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D
    exact .univ l hl D.symm.left (WHRedXS.to_whnf (.sort _) hTs hred) fun A A' =>
      (hP A A').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | pi PA PB hl hT hTp hA hB hdom hcod hresp hP =>
    have D := WHRedXS.defeq hE hΓ hred hT
    have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D
    exact .pi PA PB hl D.symm.left (WHRedXS.to_whnf (.forallE _ _) hTp hred) hA hB hdom hcod
      hresp fun f f' => (hP f f').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | ind PF hns hl hT hTi hF hresp hP =>
    have D := WHRedXS.defeq hE hΓ hred hT
    have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D
    exact .ind PF hns hl D.symm.left (WHRedXS.to_whnf (.ind _ _ _ _ _) hTi hred) hF hresp
      fun t t' => (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | struct hs PF hps hl hT hTi hF hresp hP =>
    have D := WHRedXS.defeq hE hΓ hred hT
    have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D
    exact .struct hs PF hps hl D.symm.left (WHRedXS.to_whnf (.ind _ _ _ _ _) hTi hred) hF hresp
      fun t t' => (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)

theorem TyB2.redTy {K n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {T T' : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hred : E ⊢ T ⤳ₓ* T') :
    TyB2 E K Γ T' P := by
  rw [TyB2_eq] at h ⊢
  exact TyB2U.redTy hE hΓ h hred

theorem UnivB2.red {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {t s A' : Expr ζ 0 n}
    (h : UnivB2 E l Γ t A') (hred : E ⊢ t ⤳ₓ* s) : UnivB2 E l Γ s A' := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  exact ⟨P, TyB2.redTy hE hρ.wf h1 (WHRedXS.ren ρ hred), h2⟩

/-- **`TyB2` relations are closed under weak-head reduction of the left argument.** -/
theorem TyB2.red {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t s t' : Expr ζ 0 n} (hred : E ⊢ t ⤳ₓ* s) (ht : E[Γ] ⊢ t : T) (hs : P t t') : P s t' := by
  rw [TyB2_eq] at h
  exact TyB2U.red hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
    (fun _ _ _ _ _ _ _ h hred _ => UnivB2.red hE h hred)
    (fun _ _ _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ _ _ h h' => h.trans hE h') h hΓ hred ht hs

end NaturalModel.Norm
