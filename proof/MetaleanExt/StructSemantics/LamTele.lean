module

public import MetaleanExt.StructSemantics.TeleSem

/-!
# Abstraction over a telescope

`lamDen Γ Δ T γ B`: the value of `λ Δ, b` at `γ` when the body `b` has the value `B δ` at the
valuation `δ` of `Γ ++ Δ`; the domains are the values of the entries of `Δ`, the levels are those
that `den` uses for `Ctx.pi T Δ`.

* `mem_lamDen`: if `B` takes values in `T`, then `lamDen Γ Δ T γ B` is a member of `Π Δ, T`;
* `appChain_lamDen`: applied to a valuation of `Δ` it gives the value of the body (`β`).

These are the converse of `mem_appChain_pi`; the recursor values (induction hypotheses and the
recursive fields of a tree) are built with them.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) {ℓ : Nat}
  (ν : Param ℓ → Nat)

/-- Abstraction over a telescope, the values of the body given as a function of the values of the
telescope; `u` is the level of the body. -/
noncomputable def lamLv {n : Nat} (Γ : Ctx ζ ℓ 0 n) {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) :
    Nat → (Fin n → M.Obj) → ((Fin k → M.Obj) → M.Obj) → M.Obj :=
  Tele.addInduction (motive := fun {k} _ => Nat → (Fin n → M.Obj) → ((Fin k → M.Obj) → M.Obj) →
      M.Obj)
    (fun _ _ B => B Fin.elim0)
    (fun k Δ A rec u γ B => rec (Nat.imax ((tyLevel E (Γ ++ Δ) A).eval ν) u) γ fun tv =>
      M.lam (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) u
        fun x => B (Fin.snoc (α := fun _ => M.Obj) tv x))
    Δ

variable {E M H ν}

theorem lamLv_nil {n : Nat} (Γ : Ctx ζ ℓ 0 n) (u : Nat) (γ : Fin n → M.Obj)
    (B : (Fin 0 → M.Obj) → M.Obj) :
    lamLv E M H ν Γ (k := 0) .nil u γ B = B Fin.elim0 := rfl

theorem lamLv_snoc {n k : Nat} (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + k)) (A : Expr ζ ℓ (n + k))
    (u : Nat) (γ : Fin n → M.Obj) (B : (Fin (k + 1) → M.Obj) → M.Obj) :
    lamLv E M H ν Γ (k := k + 1) (Δ.snoc A) u γ B =
      lamLv E M H ν Γ Δ (Nat.imax ((tyLevel E (Γ ++ Δ) A).eval ν) u) γ fun tv =>
        M.lam (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) u
          fun x => B (Fin.snoc (α := fun _ => M.Obj) tv x) := rfl

theorem fin_append_zero {n : Nat} (γ : Fin n → M.Obj) (tv : Fin 0 → M.Obj) :
    Fin.append γ tv = γ := by
  funext i; simp [Fin.append, Fin.addCases, Fin.castLT]

theorem fin_append_init_snoc {n k : Nat} (γ : Fin n → M.Obj) (tv : Fin (k + 1) → M.Obj) :
    Fin.append γ tv = Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv))
      (tv (Fin.last k)) := by
  conv_lhs => rw [← Fin.snoc_init_self tv, Fin.append_snoc]

/-- The value of a `Π` over `A` with a body typed in `Sort u` is a type of level `imax lA u`. -/
theorem forallE_sem (hE : EnvWF E) {m : Nat} {Γ' : Ctx ζ ℓ 0 m} {A : Expr ζ ℓ m}
    {T : Expr ζ ℓ (m + 1)} {lA u : Level ℓ} (hΓA : E[Γ'.snoc A] ⊢ ok)
    (hT : E[Γ'.snoc A] ⊢ T : .sort u)
    (hAsem : ∀ δ, CtxVal E M H ν Γ' δ → ∃ c, den E M H ν Γ' A δ = M.tyVal ⟨lA.eval ν, c⟩) :
    ∀ δ, CtxVal E M H ν Γ' δ →
      ∃ c, den E M H ν Γ' (.forallE A T) δ = M.tyVal ⟨(Level.imax lA u).eval ν, c⟩ := by
  intro δ hδ
  rw [den_forallE_eq hE hΓA hT]
  obtain ⟨cA, hcA⟩ := hAsem δ hδ
  have hl : (M.decode (den E M H ν Γ' A δ)).1 = lA.eval ν := by
    rw [hcA, M.decode_tyVal]
  unfold ModelCore.piTy
  rw [Level.eval_imax, ← hl]
  exact ⟨_, rfl⟩

/-- **Abstraction over a telescope is a member of the `Π`-type.** -/
theorem mem_lamLv (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ)
    {T : Expr ζ ℓ (n + k)} {u : Level ℓ} (hT : E[Γ ++ Δ] ⊢ T : .sort u)
    (hTsem : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ → ∃ c, den E M H ν (Γ ++ Δ) T δ = M.tyVal ⟨u.eval ν, c⟩)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) {B : (Fin k → M.Obj) → M.Obj}
    (hB : ∀ tv : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) →
      M.Mem (B tv) (M.decode (den E M H ν (Γ ++ Δ) T (Fin.append γ tv)))) :
    M.Mem (lamLv E M H ν Γ Δ (u.eval ν) γ B) (M.decode (den E M H ν Γ (Ctx.pi T Δ) γ)) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil =>
    have h := hB Fin.elim0 (by rw [fin_append_zero]; exact hγ)
    rw [fin_append_zero] at h
    exact h
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ hT hTsem hB
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have hT' : E[Γ ++ Δ] ⊢ Expr.forallE A T : .sort (.imax lA u) := .forallEDF hA hT hT
    rw [lamLv_snoc, tyLevel_eq hE hΓΔ' hA, ← Level.eval_imax]
    refine ih hΓΔ' hsem' hT' (forallE_sem hE hΓΔ hT hAsem) ?_
    intro tv htv
    rw [den_forallE_eq hE hΓΔ hT, M.decode_tyVal]
    refine M.lam_mem _ _ fun x => ?_
    have hx : CtxVal E M H ν ((Γ ++ Δ).snoc A)
        (Fin.append (m := n) (n := k + 1) γ (Fin.snoc (n := k) (α := fun _ => M.Obj) tv
          (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) x))) := by
      rw [Fin.append_snoc]
      exact ⟨by simpa using htv, by simpa using ⟨x, rfl⟩⟩
    have h := hB _ hx
    rw [Fin.append_snoc] at h hx
    obtain ⟨c, hc⟩ := hTsem _ hx
    rw [hc, M.decode_tyVal] at h
    rw [hc, M.decodeAt_tyVal']
    exact h

/-- **`β` for abstraction over a telescope.** -/
theorem appChain_lamLv (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ)
    {T : Expr ζ ℓ (n + k)} {u : Level ℓ} (hT : E[Γ ++ Δ] ⊢ T : .sort u)
    (hTsem : ∀ δ, CtxVal E M H ν (Γ ++ Δ) δ → ∃ c, den E M H ν (Γ ++ Δ) T δ = M.tyVal ⟨u.eval ν, c⟩)
    {γ : Fin n → M.Obj} {B : (Fin k → M.Obj) → M.Obj}
    (hB : ∀ tv : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) →
      M.Mem (B tv) (M.decode (den E M H ν (Γ ++ Δ) T (Fin.append γ tv))))
    (tv : Fin k → M.Obj) (htv : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv)) :
    appChain (lamLv E M H ν Γ Δ (u.eval ν) γ B) tv = B tv := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => exact congrArg B (funext fun i => i.elim0)
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ hT hTsem hB htv
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    have hT' : E[Γ ++ Δ] ⊢ Expr.forallE A T : .sort (.imax lA u) := .forallEDF hA hT hT
    rw [fin_append_init_snoc] at htv
    obtain ⟨htv', hlast⟩ := htv
    simp only [Fin.init_snoc, Fin.snoc_last] at htv' hlast
    have hB' : ∀ tv' : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv') →
        ∀ x, M.Mem (B (Fin.snoc (α := fun _ => M.Obj) tv'
          (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) x)))
          ⟨u.eval ν, M.decodeAt _ (den E M H ν ((Γ ++ Δ).snoc A) T
            (Fin.snoc (α := fun _ => M.Obj) (Fin.append γ tv')
              (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) x)))⟩ := by
      intro tv' htv' x
      have hx : CtxVal E M H ν ((Γ ++ Δ).snoc A)
          (Fin.append (m := n) (n := k + 1) γ (Fin.snoc (n := k) (α := fun _ => M.Obj) tv'
            (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) x))) := by
        rw [Fin.append_snoc]
        exact ⟨by simpa using htv', by simpa using ⟨x, rfl⟩⟩
      have h := hB _ hx
      rw [Fin.append_snoc] at h hx
      obtain ⟨c, hc⟩ := hTsem _ hx
      rw [hc, M.decode_tyVal] at h
      rw [hc, M.decodeAt_tyVal']
      exact h
    have hmem : ∀ tv' : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv') →
        M.Mem (M.lam (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) (u.eval ν)
          fun x => B (Fin.snoc (α := fun _ => M.Obj) tv' x))
          (M.decode (den E M H ν (Γ ++ Δ) (.forallE A T) (Fin.append γ tv'))) := by
      intro tv' htv'
      rw [den_forallE_eq hE hΓΔ hT, M.decode_tyVal]
      exact M.lam_mem _ _ fun x => hB' tv' htv' x
    rw [lamLv_snoc, tyLevel_eq hE hΓΔ' hA, ← Level.eval_imax]
    change M.app (appChain _ (Fin.init tv)) (tv (Fin.last k)) = _
    rw [ih hΓΔ' hsem' hT' (forallE_sem hE hΓΔ hT hAsem) hmem (Fin.init tv) htv']
    obtain ⟨x, hx⟩ := hlast
    rw [← hx, M.beta _ _ x (hB' _ htv'), hx, Fin.snoc_init_self]

/-! ## Semantic codomains -/

variable (E M H ν) in
/-- The `Π`-type over a telescope of a family of codes of level `u`; the levels are those of
`lamLv`. -/
noncomputable def piLv {n : Nat} (Γ : Ctx ζ ℓ 0 n) {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) :
    (u : Nat) → (Fin n → M.Obj) → ((Fin k → M.Obj) → M.U u) → M.Ty :=
  Tele.addInduction (motive := fun {k} _ => (u : Nat) → (Fin n → M.Obj) →
      ((Fin k → M.Obj) → M.U u) → M.Ty)
    (fun u _ C => ⟨u, C Fin.elim0⟩)
    (fun k Δ A rec u γ C => rec (Nat.imax ((tyLevel E (Γ ++ Δ) A).eval ν) u) γ fun tv =>
      M.decodeAt _ (M.tyVal (M.piTy (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) u
        fun x => C (Fin.snoc (α := fun _ => M.Obj) tv
          (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) x)))))
    Δ

theorem piLv_nil {n : Nat} (Γ : Ctx ζ ℓ 0 n) (u : Nat) (γ : Fin n → M.Obj)
    (C : (Fin 0 → M.Obj) → M.U u) :
    piLv E M H ν Γ (k := 0) .nil u γ C = ⟨u, C Fin.elim0⟩ := rfl

theorem piLv_snoc {n k : Nat} (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + k)) (A : Expr ζ ℓ (n + k))
    (u : Nat) (γ : Fin n → M.Obj) (C : (Fin (k + 1) → M.Obj) → M.U u) :
    piLv E M H ν Γ (k := k + 1) (Δ.snoc A) u γ C =
      piLv E M H ν Γ Δ (Nat.imax ((tyLevel E (Γ ++ Δ) A).eval ν) u) γ fun tv =>
        M.decodeAt _ (M.tyVal (M.piTy (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) u
          fun x => C (Fin.snoc (α := fun _ => M.Obj) tv
            (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) x)))) := rfl

theorem ty_decodeAt (P : M.Ty) {l : Nat} (h : P.1 = l) : (⟨l, M.decodeAt l (M.tyVal P)⟩ : M.Ty) = P := by
  obtain ⟨l', c⟩ := P
  subst h
  rw [M.decodeAt_tyVal']

/-- The level of the `Π` at a stage of a semantic telescope. -/
theorem piLv_stage (hE : EnvWF E) {m : Nat} {Γ' : Ctx ζ ℓ 0 m} {A : Expr ζ ℓ m} {lA : Level ℓ}
    (hΓ' : E[Γ'] ⊢ ok) (hA : E[Γ'] ⊢ A : .sort lA)
    (hAsem : ∀ δ, CtxVal E M H ν Γ' δ → ∃ c, den E M H ν Γ' A δ = M.tyVal ⟨lA.eval ν, c⟩)
    {δ : Fin m → M.Obj} (hδ : CtxVal E M H ν Γ' δ) (u : Nat)
    (F : M.Elt (M.decode (den E M H ν Γ' A δ)) → M.U u) :
    (⟨Nat.imax ((tyLevel E Γ' A).eval ν) u, M.decodeAt _ (M.tyVal (M.piTy
      (M.decode (den E M H ν Γ' A δ)) u F))⟩ : M.Ty) = M.piTy (M.decode (den E M H ν Γ' A δ)) u F := by
  apply ty_decodeAt
  obtain ⟨c, hc⟩ := hAsem δ hδ
  have : (M.decode (den E M H ν Γ' A δ)).1 = lA.eval ν := by rw [hc, M.decode_tyVal]
  rw [tyLevel_eq hE hΓ' hA]
  exact congrArg (Nat.imax · u) this

/-- **Abstraction over a telescope is a member of the semantic `Π`-type.** -/
theorem mem_lamLv_piLv (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) {u : Nat}
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) {B : (Fin k → M.Obj) → M.Obj}
    {C : (Fin k → M.Obj) → M.U u}
    (hB : ∀ tv : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) → M.Mem (B tv) ⟨u, C tv⟩) :
    M.Mem (lamLv E M H ν Γ Δ u γ B) (piLv E M H ν Γ Δ u γ C) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => exact hB Fin.elim0 (by rw [fin_append_zero]; exact hγ)
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ hB
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    rw [lamLv_snoc, piLv_snoc]
    refine ih hΓΔ' hsem' fun tv htv => ?_
    rw [piLv_stage hE hΓΔ' hA hAsem htv]
    refine M.lam_mem _ _ fun x => ?_
    refine hB _ ?_
    rw [Fin.append_snoc]
    exact ⟨by simpa using htv, by simpa using ⟨x, rfl⟩⟩

/-- **`β` for abstraction over a telescope**, semantic codomain. -/
theorem appChain_lamLv_sem (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) {u : Nat}
    {γ : Fin n → M.Obj} {B : (Fin k → M.Obj) → M.Obj} {C : (Fin k → M.Obj) → M.U u}
    (hB : ∀ tv : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) → M.Mem (B tv) ⟨u, C tv⟩)
    (tv : Fin k → M.Obj) (htv : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv)) :
    appChain (lamLv E M H ν Γ Δ u γ B) tv = B tv := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => exact congrArg B (funext fun i => i.elim0)
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ hB htv
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    rw [fin_append_init_snoc] at htv
    obtain ⟨htv', hlast⟩ := htv
    simp only [Fin.init_snoc, Fin.snoc_last] at htv' hlast
    have hB' : ∀ tv' : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv') →
        ∀ x, M.Mem (B (Fin.snoc (α := fun _ => M.Obj) tv'
          (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) x)))
          ⟨u, C (Fin.snoc (α := fun _ => M.Obj) tv'
            (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) x))⟩ := by
      intro tv' htv' x
      refine hB _ ?_
      rw [Fin.append_snoc]
      exact ⟨by simpa using htv', by simpa using ⟨x, rfl⟩⟩
    rw [lamLv_snoc]
    change M.app (appChain _ (Fin.init tv)) (tv (Fin.last k)) = _
    rw [ih hΓΔ' hsem' (C := fun tv' => M.decodeAt _ (M.tyVal (M.piTy
        (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) u fun x =>
          C (Fin.snoc (α := fun _ => M.Obj) tv'
            (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv'))) x)))))
      (fun tv' htv' => by
        rw [piLv_stage hE hΓΔ' hA hAsem htv']
        exact M.lam_mem _ _ fun x => hB' tv' htv' x) (Fin.init tv) htv']
    obtain ⟨x, hx⟩ := hlast
    rw [← hx, M.beta _ _ x (hB' _ htv'), hx, Fin.snoc_init_self]

/-- **Application of a member of a semantic `Π`-type** to a valuation of the telescope. -/
theorem mem_appChain_piLv (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) {u : Nat}
    {γ : Fin n → M.Obj} {C : (Fin k → M.Obj) → M.U u} {g : M.Obj}
    (hg : M.Mem g (piLv E M H ν Γ Δ u γ C))
    (tv : Fin k → M.Obj) (htv : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv)) :
    M.Mem (appChain g tv) ⟨u, C tv⟩ := by
  induction Δ using Tele.addInduction generalizing u with
  | nil =>
    have : tv = Fin.elim0 := funext fun i => i.elim0
    subst this
    exact hg
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ htv
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    rw [fin_append_init_snoc] at htv
    obtain ⟨htv', hlast⟩ := htv
    simp only [Fin.init_snoc, Fin.snoc_last] at htv' hlast
    rw [piLv_snoc] at hg
    have h1 := ih hΓΔ' hsem' hg (Fin.init tv) htv'
    rw [piLv_stage hE hΓΔ' hA hAsem htv'] at h1
    obtain ⟨x, hx⟩ := hlast
    have h2 := M.app_mem x h1
    change M.Mem (M.app (appChain g (Fin.init tv)) (tv (Fin.last k))) _
    rw [← hx]
    convert h2 using 3
    rw [hx, Fin.snoc_init_self]

/-- **Extensionality for semantic `Π`-types over a telescope.** -/
theorem piLv_ext (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) {u : Nat}
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) {C : (Fin k → M.Obj) → M.U u} {g g' : M.Obj}
    (hg : M.Mem g (piLv E M H ν Γ Δ u γ C)) (hg' : M.Mem g' (piLv E M H ν Γ Δ u γ C))
    (h : ∀ tv : Fin k → M.Obj, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) →
      appChain g tv = appChain g' tv) : g = g' := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => exact h Fin.elim0 (by rw [fin_append_zero]; exact hγ)
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ h
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    rw [piLv_snoc] at hg hg'
    refine ih hΓΔ' hsem' hg hg' fun tv htv => ?_
    have hf := mem_appChain_piLv hE _ hΓΔ' hsem' hg tv htv
    have hf' := mem_appChain_piLv hE _ hΓΔ' hsem' hg' tv htv
    rw [piLv_stage hE hΓΔ' hA hAsem htv] at hf hf'
    rw [← M.eta hf, ← M.eta hf']
    refine M.lam_congr _ _ fun x => ?_
    have hx : CtxVal E M H ν ((Γ ++ Δ).snoc A)
        (Fin.append (m := n) (n := k + 1) γ (Fin.snoc (n := k) (α := fun _ => M.Obj) tv
          (M.enc (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) x))) := by
      rw [Fin.append_snoc]
      exact ⟨by simpa using htv, by simpa using ⟨x, rfl⟩⟩
    have := h _ hx
    change M.app (appChain g (Fin.init (Fin.snoc (α := fun _ => M.Obj) tv _)))
        (Fin.snoc (α := fun _ => M.Obj) tv _ (Fin.last k)) =
      M.app (appChain g' (Fin.init (Fin.snoc (α := fun _ => M.Obj) tv _)))
        (Fin.snoc (α := fun _ => M.Obj) tv _ (Fin.last k)) at this
    rw [Fin.init_snoc] at this
    simpa only [Fin.snoc_last] using this

/-- A semantic `Π`-type over a telescope with codomain of level `0` is of level `0`. -/
theorem piLv_level_zero {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) :
    ∀ {u : Nat} (γ : Fin n → M.Obj) (C : (Fin k → M.Obj) → M.U u), u = 0 →
      (piLv E M H ν Γ Δ u γ C).1 = 0 := by
  induction Δ using Tele.addInduction with
  | nil => intro u γ C hu; exact hu
  | snoc k Δ A ih =>
    intro u γ C hu
    rw [piLv_snoc]
    exact ih γ _ (by subst hu; simp [Nat.imax])

end Metalean.StructSemantics
