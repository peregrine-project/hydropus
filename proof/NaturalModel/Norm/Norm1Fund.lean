import NaturalModel.Norm.Norm1Reflect

/-!
# The fundamental lemma for the core

Over environments of definitions and opaque constants (`CoreSigs`: no inductive block, no
quotient, no axiom), every typed term is an element of a reducible type at every semantic
substitution (`fund`). The proof is by induction on Metalean's `Defeq`.

The open steps are the fields of `NormCoreOpen`: the no-confusion of the type formers
(a sort is not `≡` to a Π-type; a neutral is not `≡` to a sort or a Π-type). They are used for
the determinism of `Ty` (`Ty.det`) at application and for the inversion of the elements of a
sort (`Red.sort_ty`).
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

/-! ## Core signatures -/

/-- Signatures of definitions and opaque constants only. -/
inductive CoreSigs : Sigs → Prop
  | nil : CoreSigs .nil
  | def {ζ : Sigs} {ℓ : Nat} : CoreSigs ζ → CoreSigs (ζ.snoc (.const .def ℓ))
  | opaque {ζ : Sigs} {ℓ : Nat} : CoreSigs ζ → CoreSigs (ζ.snoc (.const .opaque ℓ))

theorem CoreEnv.sigs {E : Env ζ} (h : CoreEnv E) : CoreSigs ζ := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | «opaque» _ ih => exact .opaque ih

theorem CoreSigs.not_ind (h : CoreSigs ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) : False := by
  induction h with
  | nil => cases η
  | «def» _ ih => cases η with | there η => exact ih η
  | «opaque» _ ih => cases η with | there η => exact ih η

theorem CoreSigs.not_quot (h : CoreSigs ζ) (η : Head ζ .quot) : False := by
  induction h with
  | nil => cases η
  | «def» _ ih => cases η with | there η => exact ih η
  | «opaque» _ ih => cases η with | there η => exact ih η

theorem CoreSigs.not_axiom (h : CoreSigs ζ) {k : Nat} (η : Head ζ (.const .axiom k)) : False := by
  induction h with
  | nil => cases η
  | «def» _ ih => cases η with | there η => exact ih η
  | «opaque» _ ih => cases η with | there η => exact ih η

/-! ## The open steps -/

/-- The open steps of the core normalization proof: no-confusion of the type formers. Each
holds in every consistent model that separates sorts, Π-types and neutral types. -/
structure NormCoreOpen (E : Env ζ) : Prop where
  /-- A sort is not a Π-type. -/
  sort_pi : ∀ {n : Nat} (Δ : Ctx ζ 0 0 n) (l : Level 0) (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)),
    E[Δ] ⊢ ok → ¬ E[Δ] ⊢ .sort l ≡ .forallE A B typ
  /-- A neutral is not a sort. -/
  ne_sort : ∀ {n : Nat} (Δ : Ctx ζ 0 0 n) (e T : Expr ζ 0 n) (l : Level 0),
    E[Δ] ⊢ ok → Ne E Δ e T → ¬ E[Δ] ⊢ e ≡ .sort l typ
  /-- A neutral is not a Π-type. -/
  ne_pi : ∀ {n : Nat} (Δ : Ctx ζ 0 0 n) (e T A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)),
    E[Δ] ⊢ ok → Ne E Δ e T → ¬ E[Δ] ⊢ e ≡ .forallE A B typ

/-! ## Semantic substitutions -/

/-- `σ : Δ → Γ` sends every variable to an element of its substituted type. -/
def SemSub (E : Env ζ) {n m : Nat} (Δ : Ctx ζ 0 0 m) (Γ : Ctx ζ 0 0 n) (σ : Subst ζ 0 n m) :
    Prop :=
  E[Δ] ⊢ ok ∧ ∀ v, Red E Δ ((Γ.get v).subst σ) (σ v)

section
variable {E : Env ζ} {n m : Nat} {Δ : Ctx ζ 0 0 m} {Γ : Ctx ζ 0 0 n} {σ : Subst ζ 0 n m}

theorem SemSub.substWF (h : SemSub E Δ Γ σ) : E[Δ] ⊢ σ ⊣ Γ := fun v => (h.2 v).typed

theorem SemSub.mono (h : SemSub E Δ Γ σ) {k : Nat} {Θ : Ctx ζ 0 0 k} {ρ : Ren m k}
    (hρ : TRen E Θ Δ ρ) : SemSub E Θ Γ (σ.comp (renS ρ)) := by
  refine ⟨hρ.wf, fun v => ?_⟩
  have h' := (h.2 v).mono hρ
  simp only [ren, Expr.subst_subst] at h'
  exact h'

theorem SemSub.extend (h : SemSub E Δ Γ σ) {A : Expr ζ 0 n} {a : Expr ζ 0 m}
    (ha : Red E Δ (A.subst σ) a) : SemSub E Δ (Γ.snoc A) (σ.extend a) := by
  refine ⟨h.1, fun v => ?_⟩
  cases v using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend] using ha
  | cast v =>
    rw [Γ.get_snoc A v.castSucc (Nat.ne_of_lt v.isLt), Subst.extend_castSucc]
    simpa [Expr.wk_subst_extend] using h.2 v

end

/-! ## Inversions -/

theorem level_imax_eq_zero {u v : Level 0} (h : Level.imax u v = .zero) : v = .zero := by
  have h' := congrArg (Level.eval fun _ => 0) h
  simp only [Level.eval_imax, Level.eval_zero] at h'
  apply Level.ext
  intro ν
  have hν : ν = fun _ => 0 := funext fun p => p.elim0
  subst hν
  simpa using h'

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

/-- The elements of a reducible proposition are its proofs. -/
theorem TyU.prop_inv {K : Nat}
    {U : ∀ l : Level 0, lev l < K → ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Prop}
    {n : Nat} {Γ : Ctx ζ 0 0 n} {X : Expr ζ 0 n} {P : Expr ζ 0 n → Prop} (hΓ : E[Γ] ⊢ ok)
    (h : TyU E K U Γ X P) (hX : E[Γ] ⊢ X : .prop) (t : Expr ζ 0 n) : P t ↔ E[Γ] ⊢ t : X := by
  cases h with
  | prop _ _ hP => exact hP t
  | ne hl hN _ =>
    exact absurd (TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ (hN.typed hΓ) hX)) hl
  | univ l hl hT _ =>
    have D := TypeEq.defeq_of_sort hE hΓ hT hX
    exact absurd (TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ .sortDF D.right))
      (Level.succ_ne_zero l)
  | pi PA PB hl hT hB _ _ _ =>
    have D := TypeEq.defeq_of_sort hE hΓ hT hX
    obtain ⟨⟨l₁, hA⟩, _⟩ := forallE_typ_inv hT
    have hs := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ (.forallEDF hA hB hB) D.right)
    exact absurd (level_imax_eq_zero hs) hl

end


theorem lev_ne_zero {l : Level 0} (h : l ≠ .zero) : lev l ≠ 0 := by
  intro h'
  apply h
  apply Level.ext
  intro ν
  have hν : ν = fun _ => 0 := funext fun p => p.elim0
  subst hν
  simpa [lev] using h'

theorem lev_imax_ge {l₁ l₂ : Level 0} (h : l₂ ≠ .zero) :
    lev l₁ ≤ lev (.imax l₁ l₂) ∧ lev l₂ ≤ lev (.imax l₁ l₂) := by
  have h2 := lev_ne_zero h
  simp only [lev, Level.eval_imax] at h2 ⊢
  rw [Nat.imax_eq_max h2]
  exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

omit hE in
/-- A neutral type is reducible, at any bound. -/
theorem Ty.ofNeK {K n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {l : Level 0} (hΓ : E[Γ] ⊢ ok)
    (hA : NeK E Γ (.sort l) A) : ∃ P, Ty E K Γ A P := by
  by_cases hl0 : l = .zero
  · subst hl0
    exact ⟨_, by rw [Ty_eq]; exact .prop (hA.typed hΓ) hA.toNfK_sort fun _ => Iff.rfl⟩
  · exact ⟨_, by rw [Ty_eq]; exact .ne hl0 hA fun _ => Iff.rfl⟩

/-- A reducible type of sort `l` is reducible below the bound `lev l`. -/
theorem Ty.lower {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Prop}
    (h : Ty E K Γ T P) (hΓ : E[Γ] ⊢ ok) {l : Level 0} (hT : E[Γ] ⊢ T : .sort l) :
    Ty E (lev l) Γ T P := by
  rw [Ty_eq] at h
  induction h generalizing l with
  | prop hT' hN hP => rw [Ty_eq]; exact .prop hT' hN hP
  | ne hl hN hP => rw [Ty_eq]; exact .ne hl hN hP
  | univ l' hl' hT' hP =>
    have D := TypeEq.defeq_of_sort hE hΓ hT' hT
    have hs := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ .sortDF D.right)
    subst hs
    rw [Ty_eq]
    exact .univ l' (by simp [lev]) hT' hP
  | @pi n Γ T A B l₂ P PA PB hl hT' hB hA hBc hP ihA ihB =>
    have D := TypeEq.defeq_of_sort hE hΓ hT' hT
    obtain ⟨l₁, l₂', hA1, hB2, hs⟩ := Defeq.forallE_ty_inv D.right
    have h22 := TypeEq.sort_inj hE (hΓ.snoc ⟨_, hA1⟩) (Defeq.uniqTy hE (hΓ.snoc ⟨_, hA1⟩) hB hB2)
    subst h22
    have hl' := TypeEq.sort_inj hE hΓ hs
    subst hl'
    have hle := lev_imax_ge (l₁ := l₁) hl
    rw [Ty_eq]
    refine .pi PA PB hl hT' hB (fun Δ ρ hρ => ?_) (fun Δ ρ a hρ ha => ?_) hP
    · have h1 := Ty.cumul hle.1 (ihA Δ ρ hρ hρ.wf (hρ.defeq hA1))
      rwa [Ty_eq] at h1
    · have haT : E[Δ] ⊢ a : ren ρ A := (hA Δ ρ hρ).typed hρ.wf ha
      have hcod : E[Δ] ⊢ cod B ρ a : .sort l₂ :=
        (hB.substitution (SubstWF.lift ⟨_, hA1⟩ hρ.substWF)).substitution (SubstWF.inst hρ.wf haT)
      have h1 := Ty.cumul hle.2 (ihB Δ ρ a hρ ha hρ.wf hcod)
      rwa [Ty_eq] at h1

/-- The elements of a sort are reducible types. -/
theorem Red.sort_ty (hO : NormCoreOpen E) {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n}
    {l : Level 0} (h : Red E Γ (.sort l) A) (hΓ : E[Γ] ⊢ ok) : ∃ P, Ty E (lev l) Γ A P := by
  obtain ⟨K, P, hT, hA, _⟩ := h
  rw [Ty_eq] at hT
  cases hT with
  | prop hT' _ _ =>
    exact absurd (TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ .sortDF hT')) (Level.succ_ne_zero l)
  | ne _ _ hP => exact Ty.ofNeK hΓ ((hP A).1 hA)
  | univ l' _ hT' hP =>
    have hs := TypeEq.sort_inj hE hΓ hT'
    subst hs
    exact ((hP A).1 hA).2
  | pi _ _ _ hT' _ _ _ _ => exact absurd hT' (hO.sort_pi Γ l _ _ hΓ)


/-- Determinism: two reducibility derivations of the same type have the same elements. -/
theorem Ty.det (hO : NormCoreOpen E) {K n : Nat} {Γ : Ctx ζ 0 0 n} {X : Expr ζ 0 n}
    {P : Expr ζ 0 n → Prop} (h : Ty E K Γ X P) : ∀ {K' : Nat} {P' : Expr ζ 0 n → Prop},
    Ty E K' Γ X P' → E[Γ] ⊢ ok → ∀ t, P t ↔ P' t := by
  rw [Ty_eq] at h
  induction h with
  | prop hX _ hP =>
    intro K' P' h' hΓ t
    rw [Ty_eq] at h'
    exact (hP t).trans (h'.prop_inv hE hΓ hX t).symm
  | @ne n Γ X l P hl hN hP =>
    intro K' P' h' hΓ t
    rw [Ty_eq] at h'
    obtain ⟨e, he, hXe⟩ := hN Γ Ren.id (TRen.id hΓ)
    simp only [ren_id_eq, ren_sort] at he hXe
    cases h' with
    | prop hX' _ _ =>
      exact absurd (TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ (hN.typed hΓ) hX')) hl
    | ne _ _ hP' => exact (hP t).trans (hP' t).symm
    | univ l' _ hT' _ =>
      exact absurd ((TypeEq.ofDefEq hXe).symm.trans hT') (hO.ne_sort Γ e _ l' hΓ he)
    | pi _ _ _ hT' _ _ _ _ =>
      exact absurd ((TypeEq.ofDefEq hXe).symm.trans hT') (hO.ne_pi Γ e _ _ _ hΓ he)
  | @univ n Γ X l hl P hT hP =>
    intro K' P' h' hΓ t
    rw [Ty_eq] at h'
    cases h' with
    | prop hX' _ _ =>
      have D := TypeEq.defeq_of_sort hE hΓ hT hX'
      exact absurd (TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ .sortDF D.right))
        (Level.succ_ne_zero l)
    | ne _ hN' _ =>
      obtain ⟨e, he, hXe⟩ := hN' Γ Ren.id (TRen.id hΓ)
      simp only [ren_id_eq, ren_sort] at he hXe
      exact absurd ((TypeEq.ofDefEq hXe).symm.trans hT) (hO.ne_sort Γ e _ l hΓ he)
    | univ l' _ hT' hP' =>
      have hs := TypeEq.sort_inj hE hΓ (hT.symm.trans hT')
      subst hs
      exact (hP t).trans (hP' t).symm
    | pi _ _ _ hT' _ _ _ _ => exact absurd (hT.symm.trans hT') (hO.sort_pi Γ l _ _ hΓ)
  | @pi n Γ X A B l₂ P PA PB hl hT hB hA hBc hP ihA ihB =>
    intro K' P' h' hΓ
    rw [Ty_eq] at h'
    cases h' with
    | prop hX' _ _ =>
      have D := TypeEq.defeq_of_sort hE hΓ hT hX'
      obtain ⟨⟨l₁, hA1⟩, _⟩ := forallE_typ_inv hT
      have hs := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ (.forallEDF hA1 hB hB) D.right)
      exact absurd (level_imax_eq_zero hs) hl
    | ne _ hN' _ =>
      obtain ⟨e, he, hXe⟩ := hN' Γ Ren.id (TRen.id hΓ)
      simp only [ren_id_eq, ren_sort] at he hXe
      exact absurd ((TypeEq.ofDefEq hXe).symm.trans hT) (hO.ne_pi Γ e _ _ _ hΓ he)
    | univ l' _ hT' _ => exact absurd (hT'.symm.trans hT) (hO.sort_pi Γ l' _ _ hΓ)
    | @pi _ _ _ A' B' l₂' _ PA' PB' hl' hT' hB' hA' hBc' hP' =>
      obtain ⟨hAA', hBB', -⟩ := TypeEq.forallE_inj hE hΓ (hT.symm.trans hT')
      obtain ⟨⟨l₁, hA1⟩, _⟩ := forallE_typ_inv hT
      have hdom : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
          ∀ t, PA Δ ρ t ↔ PA' Δ ρ t := by
        intro m Δ ρ hρ
        have h2 : Ty E K' Δ (ren ρ A) (PA' Δ ρ) := by
          have h3 := hA' Δ ρ hρ
          rw [← Ty_eq] at h3
          exact h3.satTy hE hρ.wf (hρ.typeEq hAA'.symm)
        exact ihA Δ ρ hρ h2 hρ.wf
      have hcodeq : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (a : Expr ζ 0 m), TRen E Δ Γ ρ →
          E[Δ] ⊢ a : ren ρ A → E[Δ] ⊢ cod B' ρ a ≡ cod B ρ a typ := by
        intro m Δ ρ a hρ ha
        exact TypeEq.inst_congr
          (TypeEq.substitution (SubstWF.lift ⟨_, hA1⟩ hρ.substWF) hBB'.symm) ha
      have hcod : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (a : Expr ζ 0 m)
          (hρ : TRen E Δ Γ ρ), PA Δ ρ a → ∀ t, PB Δ ρ a t ↔ PB' Δ ρ a t := by
        intro m Δ ρ a hρ ha
        have haT : E[Δ] ⊢ a : ren ρ A := (hA Δ ρ hρ).typed hρ.wf ha
        have h2 : Ty E K' Δ (cod B ρ a) (PB' Δ ρ a) := by
          have h3 := hBc' Δ ρ a hρ ((hdom Δ ρ hρ a).1 ha)
          rw [← Ty_eq] at h3
          exact h3.satTy hE hρ.wf (hcodeq Δ ρ a hρ haT)
        exact ihB Δ ρ a hρ ha h2 hρ.wf
      intro f
      refine (hP f).trans (Iff.trans ?_ (hP' f).symm)
      refine and_congr_right fun _ => ⟨fun hk {m} Δ ρ a hρ ha => ?_, fun hk {m} Δ ρ a hρ ha => ?_⟩
      · have ha' := (hdom Δ ρ hρ a).2 ha
        exact (hcod Δ ρ a hρ ha' _).1 (hk Δ ρ a hρ ha')
      · exact (hcod Δ ρ a hρ ha _).2 (hk Δ ρ a hρ ((hdom Δ ρ hρ a).1 ha))

end


/-! ## Substitution lemmas -/

theorem subst_lift_inst {n m : Nat} (e : Expr ζ 0 (n + 1)) (σ : Subst ζ 0 n m)
    (a : Expr ζ 0 m) : (e.subst σ.lift).inst a = e.subst (σ.extend a) := by
  rw [Expr.inst, Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last =>
    show (σ.lift (Fin.last n)).subst (Subst.id.extend a) = σ.extend a (Fin.last n)
    simp
  | cast v =>
    show (σ.lift v.castSucc).subst (Subst.id.extend a) = σ.extend a v.castSucc
    simp [Expr.wk_subst_extend]

theorem ren_subst {n m k : Nat} (σ : Subst ζ 0 n m) (ρ : Ren m k) (e : Expr ζ 0 n) :
    ren ρ (e.subst σ) = e.subst (σ.comp (renS ρ)) := by
  simp only [ren, Expr.subst_subst]

theorem cod_subst {n m k : Nat} (e : Expr ζ 0 (n + 1)) (σ : Subst ζ 0 n m) (ρ : Ren m k)
    (a : Expr ζ 0 k) : cod (e.subst σ.lift) ρ a = e.subst ((σ.comp (renS ρ)).extend a) := by
  simp only [cod, Expr.subst_subst, Subst.lift_comp]
  exact subst_lift_inst _ _ _

/-! ## Case lemmas of the fundamental lemma -/

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

omit hE in
theorem Red.of_ty_sort {n : Nat} {Δ : Ctx ζ 0 0 n} {X : Expr ζ 0 n} {l : Level 0}
    (hX : E[Δ] ⊢ X : .sort l) (h : ∃ P, Ty E (lev l) Δ X P) : Red E Δ (.sort l) X := by
  have hU : Ty E (lev l + 1) Δ (.sort l) fun A => E[Δ] ⊢ A : .sort l ∧ ∃ P, Ty E (lev l) Δ A P := by
    rw [Ty_eq]
    exact .univ l (Nat.lt_succ_self _) (.ofDefEq .sortDF) fun _ => Iff.rfl
  exact ⟨lev l + 1, _, hU, ⟨hX, h⟩, hX⟩

omit hE in
theorem red_sort {n : Nat} {Δ : Ctx ζ 0 0 n} (l : Level 0) :
    Red E Δ (.sort (.succ l)) (.sort l) := by
  have h1 : Ty E (lev l + 1) Δ (.sort l) fun A => E[Δ] ⊢ A : .sort l ∧ ∃ P, Ty E (lev l) Δ A P := by
    rw [Ty_eq]
    exact .univ l (by simp [lev]) (.ofDefEq .sortDF) fun _ => Iff.rfl
  have h2 : Ty E (lev l + 2) Δ (.sort (.succ l)) fun A =>
      E[Δ] ⊢ A : .sort (.succ l) ∧ ∃ P, Ty E (lev (.succ l)) Δ A P := by
    rw [Ty_eq]
    exact .univ (.succ l) (by simp [lev]) (.ofDefEq .sortDF) fun _ => Iff.rfl
  have hl : lev (.succ l) = lev l + 1 := by simp [lev]
  have h3 : Ty E (lev (.succ l)) Δ (.sort l) fun A =>
      E[Δ] ⊢ A : .sort l ∧ ∃ P, Ty E (lev l) Δ A P := by
    rw [hl]; exact h1
  exact ⟨lev l + 2, _, h2, ⟨.sortDF, _, h3⟩, .sortDF⟩

/-- Application: the element predicate of the function type, at the identity renaming. -/
theorem red_app (hO : NormCoreOpen E) {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok)
    {f a A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} (hf : Red E Δ (.forallE A B) f)
    (ha : Red E Δ A a) {K' : Nat} {P' : Expr ζ 0 n → Prop} (hcod : Ty E K' Δ (B.inst a) P') :
    Red E Δ (B.inst a) (.app f a) := by
  obtain ⟨K, P, hTy, hPf, hfty⟩ := hf
  have happ : E[Δ] ⊢ .app f a : B.inst a := app_congr_fn hΔ hfty ha.typed
  rw [Ty_eq] at hTy
  cases hTy with
  | prop hX _ _ =>
    obtain ⟨l₁, l₂, _, hB2, hs⟩ := Defeq.forallE_ty_inv hX
    have h0 := level_imax_eq_zero (TypeEq.sort_inj hE hΔ hs).symm
    subst h0
    have hBa : E[Δ] ⊢ B.inst a : .prop :=
      hB2.substitution (SubstWF.inst hΔ ha.typed)
    rw [Ty_eq] at hcod
    exact ⟨K', P', by rw [Ty_eq]; exact hcod, (hcod.prop_inv hE hΔ hBa _).2 happ, happ⟩
  | ne _ hN _ =>
    obtain ⟨e, he, hXe⟩ := hN Δ Ren.id (TRen.id hΔ)
    simp only [ren_id_eq, ren_sort] at he hXe
    exact absurd (TypeEq.ofDefEq hXe).symm (hO.ne_pi Δ e _ _ _ hΔ he)
  | univ l _ hT _ => exact absurd hT.symm (hO.sort_pi Δ l _ _ hΔ)
  | @pi _ _ _ A₀ B₀ l₂ _ PA PB hl hT hB hA hBc hP =>
    obtain ⟨_, hk⟩ := (hP f).1 hPf
    obtain ⟨hAA, hBB, -⟩ := TypeEq.forallE_inj hE hΔ hT
    obtain ⟨Ka, Pa, hTa, hPa, hat⟩ := ha
    have hA0 : Ty E K Δ A (PA Δ Ren.id) := by
      have h1 := hA Δ Ren.id (TRen.id hΔ)
      rw [ren_id_eq, ← Ty_eq] at h1
      exact h1.satTy hE hΔ hAA.symm
    have ha0 : PA Δ Ren.id a := (hTa.det hE hO hA0 hΔ a).1 hPa
    have hb := hk Δ Ren.id a (TRen.id hΔ) ha0
    rw [ren_id_eq] at hb
    have hB0 : Ty E K Δ (B.inst a) (PB Δ Ren.id a) := by
      have h1 := hBc Δ Ren.id a (TRen.id hΔ) ha0
      rw [← Ty_eq] at h1
      have hcodeq : cod B₀ Ren.id a = B₀.inst a := by
        simp [cod, renS_id, Subst.lift_id, Expr.inst]
      rw [hcodeq] at h1
      exact h1.satTy hE hΔ (TypeEq.inst_congr hBB.symm hat)
    exact ⟨K, _, hB0, hb, happ⟩


/-- A Π-type whose domain and codomain are reducible has normal forms at its sort. -/
theorem nfK_forallE {n : Nat} {Δ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    {l₁ l₂ : Level 0} (hA : E[Δ] ⊢ A : .sort l₁) (hB : E[Δ.snoc A] ⊢ B : .sort l₂)
    (hdom : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k), TRen E Θ Δ ρ →
      ∃ P, Ty E (lev l₁) Θ (ren ρ A) P)
    (hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k), TRen E Θ Δ ρ →
      Red E Θ (ren ρ A) a → ∃ P, Ty E (lev l₂) Θ (cod B ρ a) P) :
    NfK E Δ (.sort (.imax l₁ l₂)) (.forallE A B) := by
  intro k Θ ρ hρ
  obtain ⟨PA, hPA⟩ := hdom Θ ρ hρ
  obtain ⟨A', hA'nf, hAA'⟩ : ∃ A', Nf E Θ A' (.sort l₁) ∧ E[Θ] ⊢ ren ρ A ≡ A' : .sort l₁ := by
    have := (Ty.reflect_reify hE _ hPA hρ.wf).2.2 l₁ (hρ.defeq hA) Θ Ren.id (TRen.id hρ.wf)
    simp only [ren_id_eq, ren_sort] at this
    exact this
  have hok : E[Θ.snoc A'] ⊢ ok := hρ.wf.snoc ⟨_, hAA'.right⟩
  have hw := (TRen.wk hok).comp hρ
  obtain ⟨PA', hPA'⟩ := hdom _ _ hw
  have hxNe : NeK E (Θ.snoc A') (ren (Ren.comp (Ren.wkFrom k) ρ) A) (.var (Fin.last k)) := by
    have h0 : NeK E (Θ.snoc A') ((Θ.snoc A').get (Fin.last k)) (.var (Fin.last k)) := NeK.var _
    rw [Ctx.get_last] at h0
    refine h0.convTy ?_
    rw [← ren_ren, ren_wkFrom]
    exact .ofDefEq (hAA'.symm.wk A')
  have hx : Red E (Θ.snoc A') (ren (Ren.comp (Ren.wkFrom k) ρ) A) (.var (Fin.last k)) :=
    ⟨_, _, hPA', (Ty.reflect_reify hE _ hPA' hok).1 _ hxNe, hxNe.typed hok⟩
  obtain ⟨PB, hPB⟩ := hcod _ _ _ hw hx
  rw [cod_wk_last] at hPB
  have hB₁ : E[Θ.snoc (ren ρ A)] ⊢ B.subst (renS ρ).lift : .sort l₂ :=
    hB.substitution (SubstWF.lift ⟨_, hA⟩ hρ.substWF)
  have hB' : E[Θ.snoc A'] ⊢ B.subst (renS ρ).lift : .sort l₂ :=
    Defeq.snocConvTy (.ofDefEq hAA') hB₁
  obtain ⟨B', hB'nf, hBB'⟩ : ∃ B', Nf E (Θ.snoc A') B' (.sort l₂) ∧
      E[Θ.snoc A'] ⊢ B.subst (renS ρ).lift ≡ B' : .sort l₂ := by
    have := (Ty.reflect_reify hE _ hPB hok).2.2 l₂ hB' _ Ren.id (TRen.id hok)
    simp only [ren_id_eq, ren_sort] at this
    exact this
  have hBB1 : E[Θ.snoc (ren ρ A)] ⊢ B.subst (renS ρ).lift ≡ B' : .sort l₂ :=
    Defeq.snocConvTy (.ofDefEq hAA'.symm) hBB'
  exact ⟨.forallE A' B', Nf.pi hA'nf hB'nf, .forallEDF hAA' hBB1 hBB'⟩

omit hE in
open Classical in
/-- The Π-case of the reducibility relation from reducible domains and codomains, with the
codomain predicates chosen subject to a condition `Q`. -/
theorem pi_cons {n : Nat} {Δ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    {l₁ l₂ : Level 0} (hl : l₂ ≠ .zero) (hA : E[Δ] ⊢ A : .sort l₁)
    (hB : E[Δ.snoc A] ⊢ B : .sort l₂)
    (hdom : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k), TRen E Θ Δ ρ →
      ∃ P, Ty E (lev l₁) Θ (ren ρ A) P)
    (Q : ∀ {k : Nat}, Ctx ζ 0 0 k → Ren n k → Expr ζ 0 k → (Expr ζ 0 k → Prop) → Prop)
    (hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k), TRen E Θ Δ ρ →
      Red E Θ (ren ρ A) a → ∃ P, Ty E (lev l₂) Θ (cod B ρ a) P ∧ Q Θ ρ a P) :
    ∃ P, Ty E (lev (.imax l₁ l₂)) Δ (.forallE A B) P ∧
      ∀ f, E[Δ] ⊢ f : .forallE A B → (∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k)
        (a : Expr ζ 0 k), TRen E Θ Δ ρ → Red E Θ (ren ρ A) a → ∀ PB,
          Ty E (lev l₂) Θ (cod B ρ a) PB → Q Θ ρ a PB → PB (.app (ren ρ f) a)) → P f := by
  have hle := lev_imax_ge (l₁ := l₁) hl
  let PA : KPred ζ n := fun Θ ρ =>
    if h : TRen E Θ Δ ρ then Classical.choose (hdom Θ ρ h) else fun _ => False
  have hPA : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (h : TRen E Θ Δ ρ),
      PA Θ ρ = Classical.choose (hdom Θ ρ h) := fun Θ ρ h => dite_eq_left h
  have hred : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k)
      (h : TRen E Θ Δ ρ), PA Θ ρ a → Red E Θ (ren ρ A) a := by
    intro k Θ ρ a h ha
    rw [hPA Θ ρ h] at ha
    have hT := Classical.choose_spec (hdom Θ ρ h)
    exact ⟨_, _, hT, ha, hT.typed h.wf ha⟩
  let PB : KPred2 ζ n := fun Θ ρ a =>
    if h : TRen E Θ Δ ρ ∧ PA Θ ρ a then Classical.choose (hcod Θ ρ a h.1 (hred Θ ρ a h.1 h.2))
    else fun _ => False
  have hPB : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k)
      (h : TRen E Θ Δ ρ) (ha : PA Θ ρ a),
      PB Θ ρ a = Classical.choose (hcod Θ ρ a h (hred Θ ρ a h ha)) :=
    fun Θ ρ a h ha => dite_eq_left ⟨h, ha⟩
  have hTy : Ty E (lev (.imax l₁ l₂)) Δ (.forallE A B) fun f =>
      E[Δ] ⊢ f : .forallE A B ∧ ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k),
        TRen E Θ Δ ρ → PA Θ ρ a → PB Θ ρ a (.app (ren ρ f) a) := by
    rw [Ty_eq]
    refine .pi PA PB hl (.ofDefEq (.forallEDF hA hB hB)) hB (fun Θ ρ hρ => ?_)
      (fun Θ ρ a hρ ha => ?_) fun _ => Iff.rfl
    · have h1 := Ty.cumul hle.1 (Classical.choose_spec (hdom Θ ρ hρ))
      rw [Ty_eq, ← hPA Θ ρ hρ] at h1
      exact h1
    · have h1 := Ty.cumul hle.2 (Classical.choose_spec (hcod Θ ρ a hρ (hred Θ ρ a hρ ha))).1
      rw [Ty_eq, ← hPB Θ ρ a hρ ha] at h1
      exact h1
  refine ⟨_, hTy, fun f hf hk => ⟨hf, fun Θ ρ a hρ ha => ?_⟩⟩
  have hs := Classical.choose_spec (hcod Θ ρ a hρ (hred Θ ρ a hρ ha))
  rw [hPB Θ ρ a hρ ha]
  exact hk Θ ρ a hρ (hred Θ ρ a hρ ha) _ hs.1 hs.2

/-- A Π-type with reducible domain and codomain is a reducible type at its sort. -/
theorem pi_ty {n : Nat} {Δ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    {l₁ l₂ : Level 0} (hA : E[Δ] ⊢ A : .sort l₁) (hB : E[Δ.snoc A] ⊢ B : .sort l₂)
    (hdom : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k), TRen E Θ Δ ρ →
      ∃ P, Ty E (lev l₁) Θ (ren ρ A) P)
    (hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k), TRen E Θ Δ ρ →
      Red E Θ (ren ρ A) a → ∃ P, Ty E (lev l₂) Θ (cod B ρ a) P) :
    ∃ P, Ty E (lev (.imax l₁ l₂)) Δ (.forallE A B) P := by
  by_cases hl : l₂ = .zero
  · subst hl
    have hNf := nfK_forallE hE hA hB hdom hcod
    have hty := Defeq.forallEDF hA hB hB
    rw [Level.imax_zero] at hNf hty ⊢
    exact ⟨_, by rw [Ty_eq]; exact .prop hty hNf fun _ => Iff.rfl⟩
  · obtain ⟨P, hP, _⟩ := pi_cons hl hA hB hdom (fun _ _ _ _ => True)
      fun Θ ρ a hρ ha => (hcod Θ ρ a hρ ha).imp fun _ h => ⟨h, trivial⟩
    exact ⟨P, hP⟩

/-- A λ whose body is an element at every argument is an element of the Π-type. -/
theorem pi_red {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {A : Expr ζ 0 n}
    {B b : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (hA : E[Δ] ⊢ A : .sort l₁)
    (hB : E[Δ.snoc A] ⊢ B : .sort l₂) (hb : E[Δ.snoc A] ⊢ b : B)
    (hdom : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k), TRen E Θ Δ ρ →
      ∃ P, Ty E (lev l₁) Θ (ren ρ A) P)
    (hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k), TRen E Θ Δ ρ →
      Red E Θ (ren ρ A) a → ∃ P, Ty E (lev l₂) Θ (cod B ρ a) P)
    (hbody : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k) (a : Expr ζ 0 k), TRen E Θ Δ ρ →
      Red E Θ (ren ρ A) a → Red E Θ (cod B ρ a) (cod b ρ a)) :
    Red E Δ (.forallE A B) (.lam A b) := by
  have hlam : E[Δ] ⊢ .lam A b : .forallE A B := .lamDF hA hB hB hb hb
  by_cases hl : l₂ = .zero
  · subst hl
    obtain ⟨P, hP⟩ := pi_ty hE hA hB hdom hcod
    have hty := Defeq.forallEDF hA hB hB
    rw [Level.imax_zero] at hty
    have hP' := hP
    rw [Ty_eq] at hP'
    exact ⟨_, P, hP, (hP'.prop_inv hE hΔ hty _).2 hlam, hlam⟩
  · have hB₁ : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren n k), TRen E Θ Δ ρ →
        E[Θ.snoc (ren ρ A)] ⊢ B.subst (renS ρ).lift : .sort l₂ := fun Θ ρ hρ =>
      hB.substitution (SubstWF.lift ⟨_, hA⟩ hρ.substWF)
    obtain ⟨P, hP, hlamP⟩ := pi_cons hl hA hB hdom (fun Θ ρ a PB => PB (cod b ρ a))
      fun Θ ρ a hρ ha => by
        obtain ⟨K, P, hT, hPb, _⟩ := hbody Θ ρ a hρ ha
        have hcodty : E[Θ] ⊢ cod B ρ a : .sort l₂ :=
          (hB₁ Θ ρ hρ).substitution (SubstWF.inst hρ.wf ha.typed)
        exact ⟨P, hT.lower hE hρ.wf hcodty, hPb⟩
    refine ⟨_, P, hP, hlamP _ hlam fun Θ ρ a hρ ha PB hPB hb' => ?_, hlam⟩
    have hbeta : E[Θ] ⊢ .app (ren ρ (.lam A b)) a ≡ cod b ρ a : cod B ρ a :=
      .beta (hρ.defeq hA) (hB₁ Θ ρ hρ)
        (hb.substitution (SubstWF.lift ⟨_, hA⟩ hρ.substWF)) ha.typed
        ((hB₁ Θ ρ hρ).substitution (SubstWF.inst hρ.wf ha.typed))
        ((hb.substitution (SubstWF.lift ⟨_, hA⟩ hρ.substWF)).substitution
          (SubstWF.inst hρ.wf ha.typed))
    exact hPB.sat hE hρ.wf hb' hbeta.symm

end


/-! ## Constants -/

/-- The values of the definitions are elements of their types (in every context). -/
def DefRed (E : Env ζ) : Prop :=
  ∀ {k : Nat} (η : Head ζ (.const .def k)) (ls : Fin k → Level 0) {n : Nat} (Δ : Ctx ζ 0 0 n),
    E[Δ] ⊢ ok → Red E Δ ((E.get η).constType{ls}.wkClosed) ((E.get η).defValue{ls}.wkClosed)

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

/-- Opaque constants are neutral at every renaming. -/
theorem NeK.opaque {k n : Nat} {Δ : Ctx ζ 0 0 n} (η : Head ζ (.const .opaque k))
    (ls : Fin k → Level 0) :
    NeK E Δ ((E.get η).constType{ls}.wkClosed) (.const η ls) := by
  intro m Θ ρ hρ
  have hT : E[Θ] ⊢ (E.get η).constType{ls}.wkClosed typ := (hE.entryWF η).constType ls
  obtain ⟨u, hu⟩ := hT
  refine ⟨.const η ls, ?_, ?_⟩
  · rw [ren, Expr.wkClosed_subst]; exact .opaque η ls
  · show E[Θ] ⊢ .const η ls ≡ .const η ls : (Expr.wkClosed _).subst (renS ρ)
    rw [Expr.wkClosed_subst]; exact .constDF hu

theorem both_of_left {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {σ : Subst ζ 0 n m}
    (hs : SemSub E Δ Γ σ) {e₁ e₂ t : Expr ζ 0 n} (D : E[Γ] ⊢ e₁ ≡ e₂ : t)
    (h : Red E Δ (t.subst σ) (e₁.subst σ)) :
    Red E Δ (t.subst σ) (e₁.subst σ) ∧ Red E Δ (t.subst σ) (e₂.subst σ) :=
  ⟨h, h.sat hE hs.1 (D.substitution hs.substWF)⟩

theorem both_of_right {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {σ : Subst ζ 0 n m}
    (hs : SemSub E Δ Γ σ) {e₁ e₂ t : Expr ζ 0 n} (D : E[Γ] ⊢ e₁ ≡ e₂ : t)
    (h : Red E Δ (t.subst σ) (e₂.subst σ)) :
    Red E Δ (t.subst σ) (e₁.subst σ) ∧ Red E Δ (t.subst σ) (e₂.subst σ) :=
  ⟨h.sat hE hs.1 (D.substitution hs.substWF).symm, h⟩

/-! ## The fundamental lemma -/

/-- **The fundamental lemma** for the core: both sides of a derivable `≡` are elements of the
substituted type at every semantic substitution. -/
theorem fund (hC : CoreSigs ζ) (hO : NormCoreOpen E) (hD : DefRed E) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n} (d : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (σ : Subst ζ 0 n m), SemSub E Δ Γ σ →
      Red E Δ (t.subst σ) (e₁.subst σ) ∧ Red E Δ (t.subst σ) (e₂.subst σ) := by
  induction d with
  | var _ => intro m Δ σ hs; exact ⟨hs.2 _, hs.2 _⟩
  | symm _ ih => intro m Δ σ hs; exact (ih Δ σ hs).symm
  | trans _ _ ih₁ ih₂ => intro m Δ σ hs; exact ⟨(ih₁ Δ σ hs).1, (ih₂ Δ σ hs).2⟩
  | sortDF => intro m Δ σ hs; exact ⟨red_sort _, red_sort _⟩
  | @constDF n nlevels kind Γ η ls l htype ih =>
    intro m Δ σ hs
    simp only [Expr.subst, Expr.wkClosed_subst]
    have hred : Red E Δ ((E.get η).constType{ls}.wkClosed) (.const η ls) := by
      cases kind with
      | «axiom» => exact (hC.not_axiom η).elim
      | «opaque» =>
        have hT := (ih Δ σ hs).1
        rw [Expr.wkClosed_subst] at hT
        obtain ⟨P, hP⟩ := Red.sort_ty hE hO hT hs.1
        have hNe := NeK.opaque hE (Δ := Δ) η ls
        exact ⟨_, P, hP, (Ty.reflect_reify hE _ hP hs.1).1 _ hNe, hNe.typed hs.1⟩
      | «def» =>
        obtain ⟨u, hu⟩ : E[Δ] ⊢ (E.get η).constType{ls}.wkClosed typ :=
          (hE.entryWF η).constType ls
        exact (hD η ls Δ hs.1).sat hE hs.1 (Defeq.delta hu ((hE.entryWF η).defValue ls)).symm
    exact ⟨hred, hred⟩
  | indDF => exact (hC.not_ind ‹_›).elim
  | ctorDF => exact (hC.not_ind ‹_›).elim
  | recrDF => exact (hC.not_ind ‹_›).elim
  | etaStruct => exact (hC.not_ind ‹_›).elim
  | iota => exact (hC.not_ind ‹_›).elim
  | quotDF => exact (hC.not_quot ‹_›).elim
  | quotMkDF => exact (hC.not_quot ‹_›).elim
  | quotLiftDF => exact (hC.not_quot ‹_›).elim
  | quotIndDF => exact (hC.not_quot ‹_›).elim
  | quotIota => exact (hC.not_quot ‹_›).elim
  | appDF ht ht' hf ha hres _ iht' ihf iha _ =>
    intro m Δ σ hs
    refine both_of_left hE hs (.appDF ht ht' hf ha hres) ?_
    rw [Expr.inst_subst]
    have hf' := (ihf Δ σ hs).1
    have ha' := (iha Δ σ hs).1
    have hcod := (iht' Δ _ (hs.extend ha')).1
    obtain ⟨P, hP⟩ := Red.sort_ty hE hO hcod hs.1
    rw [← subst_lift_inst] at hP
    exact red_app hE hO hs.1 hf' ha' hP
  | lamDF ht ht'₁ ht'₂ he₁ he₂ iht iht'₁ _ ihe₁ _ =>
    intro m Δ σ hs
    refine both_of_left hE hs (.lamDF ht ht'₁ ht'₂ he₁ he₂) ?_
    have hσ := SubstWF.lift ⟨_, ht.left⟩ hs.substWF
    exact pi_red hE hs.1 (iht Δ σ hs).1.typed (ht'₁.substitution hσ) (he₁.left.substitution hσ)
      (fun Θ ρ hρ => by
        rw [ren_subst]; exact Red.sort_ty hE hO (iht Θ _ (hs.mono hρ)).1 hρ.wf)
      (fun Θ ρ a hρ ha => by
        rw [cod_subst]; rw [ren_subst] at ha
        exact Red.sort_ty hE hO (iht'₁ Θ _ ((hs.mono hρ).extend ha)).1 hρ.wf)
      (fun Θ ρ a hρ ha => by
        rw [cod_subst, cod_subst]; rw [ren_subst] at ha
        exact (ihe₁ Θ _ ((hs.mono hρ).extend ha)).1)
  | forallEDF ht ht'₁ ht'₂ iht iht'₁ _ =>
    intro m Δ σ hs
    refine both_of_left hE hs (.forallEDF ht ht'₁ ht'₂) ?_
    have hσ := SubstWF.lift ⟨_, ht.left⟩ hs.substWF
    exact Red.of_ty_sort ((Defeq.forallEDF ht ht'₁ ht'₂).substitution hs.substWF).left
      (pi_ty hE (iht Δ σ hs).1.typed (ht'₁.left.substitution hσ)
        (fun Θ ρ hρ => by
          rw [ren_subst]; exact Red.sort_ty hE hO (iht Θ _ (hs.mono hρ)).1 hρ.wf)
        (fun Θ ρ a hρ ha => by
          rw [cod_subst]; rw [ren_subst] at ha
          exact Red.sort_ty hE hO (iht'₁ Θ _ ((hs.mono hρ).extend ha)).1 hρ.wf))
  | defeqDF ht _ _ ihe =>
    intro m Δ σ hs
    have hT := TypeEq.ofDefEq (ht.substitution hs.substWF)
    exact ⟨(ihe Δ σ hs).1.satTy hE hs.1 hT, (ihe Δ σ hs).2.satTy hE hs.1 hT⟩
  | beta ht ht' he' he htype hbody _ _ _ _ _ ihbody =>
    intro m Δ σ hs
    exact both_of_right hE hs (.beta ht ht' he' he htype hbody) (ihbody Δ σ hs).1
  | zeta ht hv hr hbody _ _ _ ihbody =>
    intro m Δ σ hs
    exact both_of_right hE hs (.zeta ht hv hr hbody) (ihbody Δ σ hs).1
  | eta ht ht' htw hew he _ _ _ _ ihe =>
    intro m Δ σ hs
    exact both_of_right hE hs (.eta ht ht' htw hew he) (ihe Δ σ hs).1
  | proofIrrel _ _ _ _ ih₁ ih₂ =>
    intro m Δ σ hs
    exact ⟨(ih₁ Δ σ hs).1, (ih₂ Δ σ hs).1⟩
  | delta htype hval _ ihval =>
    intro m Δ σ hs
    exact both_of_right hE hs (.delta htype hval) (ihval Δ σ hs).1

end

end NaturalModel.Norm
