import NaturalModel.Tower.WfPrem

/-!
# A relation between the assembly tower and arbitrary set models

`N j`, `j : J`, is any family of structural set models, each with a model `H₂ j` of the environment.
The realizers of a second assembly tower are names `Λ` of families of values, one in each `N j`
(`Hull`): countably many, closed under the interpretation of terms. The realizers of a function `g`
are the names of functions that send the names of an argument, as far as they lie in the domain in
every model, to names of the value of `g` (`cmpAlg`). The domain of a function of `N j` is well
defined, because `Π`-codes of a structural model are injective (`domN_iff`).

A family instead of one model gives that the number denoted by a closed term of type `Nat` is the
same in all the models `N j`.

`RT Γ e T`: at related valuations the values of `e` in the `N j` are a realizer of its value in the
tower.
`fundamentalN`: every well-typed term whose kept heads are good satisfies it. No erasure occurs: the
theorem compares the two values of one term, also where the kernel cannot compute it (transport along
`propext`, `Quot.sound`, choice in proofs).
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open Metalean Metalean.StructSemantics
open NaturalModel.Struct3 (snd decode_of_typ ν0 AsmStruct RealizerAlg ProofOracle OracleOK Allow Uses)
open NaturalModel.Struct3.WfFix (app_den_lam den_typeEq ctxVal_mem)

universe u v w

/-! ## Functions of a structural model -/

section dom

variable {N : StructModel.{w}}

/-- `a` lies in the domain of the function `f` of `N`. -/
def DomN (f a : N.Obj) : Prop :=
  ∃ (A : N.Ty) (l : ℕ) (B : N.Elt A → N.U l), l ≠ 0 ∧ N.Mem f (N.piTy A l B) ∧ N.Mem a A

/-- A value of a type of positive level determines the type. -/
theorem enc_ty {T T' : N.Ty} (h : T.1 ≠ 0) (h' : T'.1 ≠ 0) {f : N.Obj} (hf : N.Mem f T)
    (hf' : N.Mem f T') : T = T' := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨x', hx⟩ := hf'
  rw [N.enc_ne_zero h, N.enc_ne_zero h'] at hx
  have h1 := Option.some.inj hx
  obtain ⟨l, c⟩ := T
  obtain ⟨l', c'⟩ := T'
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
  rfl

theorem piTy_dom {A A' : N.Ty} {l l' : ℕ} {B : N.Elt A → N.U l} {B' : N.Elt A' → N.U l'} (hl : l ≠ 0)
    (hl' : l' ≠ 0) (h : N.piTy A l B = N.piTy A' l' B') : A = A' := by
  obtain ⟨k, c⟩ := A
  obtain ⟨k', c'⟩ := A'
  have e := N.pi_inj ⟨k, l, c, B⟩ ⟨k', l', c', B'⟩ hl hl' h
  injection e with e1 e2 e3 e4
  subst e1
  obtain rfl := eq_of_heq e3
  rfl

/-- **The domain of a member of a `Π`-type.** -/
theorem domN_iff {A : N.Ty} {l : ℕ} {B : N.Elt A → N.U l} (hl : l ≠ 0) {f a : N.Obj}
    (hf : N.Mem f (N.piTy A l B)) : DomN f a ↔ N.Mem a A := by
  refine ⟨fun ⟨A', l', B', hl', hf', ha⟩ => ?_, fun h => ⟨A, l, B, hl, hf, h⟩⟩
  rw [piTy_dom hl hl' (enc_ty (N.piTy_ne_zero A hl B) (N.piTy_ne_zero A' hl' B') hf hf')]
  exact ha

end dom

/-! ## Names -/

/-- **Names of countably many families of values**, closed under the interpretation of terms. -/
structure Hull {ζ : Sigs} (E : Env ζ) {J : Type v} (N : J → StructModel.{w})
    (H₂ : ∀ j, HeadSem ζ (N j)) where
  Λ : Type
  small : Countable Λ
  val : Λ → ∀ j, (N j).Obj
  inj : Function.Injective val
  den : ∀ {n : ℕ} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) (δ : Fin n → Λ),
    ∃ r, ∀ j, val r j = den E (N j) (H₂ j) ν0 Γ e fun i => val (δ i) j

/-- **The realizers of the comparison**: an element of a universe has every realizer; a function `g`
has the names of the functions that respect the relations. -/
def cmpAlg {J : Type v} {N : J → StructModel.{w}} {Λ : Type} (val : Λ → ∀ j, (N j).Obj) :
    RealizerAlg.{u} Λ where
  univR _ := True
  piR RA RB g f := ∀ x a, RA x a → (∀ j, DomN (val f j) (val a j)) →
    ∀ r, (∀ j, val r j = (N j).app (val f j) (val a j)) → RB x (g x) r

section rel

variable {M : StructModel.{u}} {J : Type v} {N : J → StructModel.{w}} {Λ : Type}
  {val : Λ → ∀ j, (N j).Obj} (S : AsmStruct M (cmpAlg.{u} val))

/-- The realizers at a `Π`-type of positive level. -/
theorem relO_pi {A : M.Ty} {l : ℕ} (hl : l ≠ 0) {B : M.Elt A → M.U l} {f : M.Obj} {rf : Λ}
    (hf : M.Mem f (M.piTy A l B)) :
    S.RelO (M.piTy A l B) f rf ↔ ∀ (x : M.Elt A) (a : Λ), S.RelO A (M.enc A x) a →
      (∀ j, DomN (val rf j) (val a j)) → ∀ r, (∀ j, val r j = (N j).app (val rf j) (val a j)) →
        S.RelO ⟨l, B x⟩ (M.app f (M.enc A x)) r := by
  obtain ⟨y, rfl⟩ := hf
  rw [S.relO_enc]
  refine (S.rel_pi A.2 B hl y rf).trans ?_
  have happ : ∀ x : M.Elt A, M.app (M.enc (M.piTy A l B) y) (M.enc A x) =
      M.enc ⟨l, B x⟩ (M.piEquiv A.2 B y x) := fun x => by
    have h := M.app_enc A hl B (M.piEquiv A.2 B y) x
    rwa [show M.piElt A l B (M.piEquiv A.2 B y) = y from (M.piEquiv A.2 B).symm_apply_apply y] at h
  constructor
  · intro h x a ha hd r hr
    rw [happ x, S.relO_enc]
    exact h x a (S.relO_enc.1 ha) hd r hr
  · intro h x a ha hd r hr
    have := h x a (S.relO_enc.2 ha) hd r hr
    rwa [happ x, S.relO_enc] at this

end rel

/-! ## The judgement -/

section judge

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {J : Type v} {N : J → StructModel.{w}}
  {H₁ : HeadSem ζ M} {H₂ : ∀ j, HeadSem ζ (N j)} (hull : Hull E N H₂)
  (S : AsmStruct M (cmpAlg.{u} hull.val))

variable (E H₁) in
/-- Related valuations of a context. -/
structure RC {n : ℕ} (Γ : Ctx ζ 0 0 n) (γ : Fin n → M.Obj) (δ : Fin n → hull.Λ) : Prop where
  left : CtxVal E M H₁ ν0 Γ γ
  right : ∀ j, CtxVal E (N j) (H₂ j) ν0 Γ fun i => hull.val (δ i) j
  rel : ∀ v : Fin n, S.RelO (M.decode (den E M H₁ ν0 Γ (Γ.get v) γ)) (γ v) (δ v)

variable (H₁) in
/-- **The values of `e` in the `N j` realise the value of `e` in the tower**, at related valuations.
-/
def RT {n : ℕ} (Γ : Ctx ζ 0 0 n) (e T : Expr ζ 0 n) : Prop :=
  ∀ γ δ, RC E H₁ hull S Γ γ δ →
    ∀ r, (∀ j, hull.val r j = den E (N j) (H₂ j) ν0 Γ e (fun i => hull.val (δ i) j)) →
    S.RelO (M.decode (den E M H₁ ν0 Γ T γ)) (den E M H₁ ν0 Γ e γ) r

theorem val_snoc {n : ℕ} (δ : Fin n → hull.Λ) (a : hull.Λ) (j : J) :
    (fun i => hull.val (Fin.snoc (α := fun _ => hull.Λ) δ a i) j) =
      Fin.snoc (α := fun _ => (N j).Obj) (fun i => hull.val (δ i) j) (hull.val a j) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

variable (hE : EnvWF E) (HS₁ : HeadSound E M H₁ ν0)
  (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0)

theorem RC.nil : RC E H₁ hull S .nil Fin.elim0 Fin.elim0 :=
  ⟨trivial, fun _ => trivial, fun v => v.elim0⟩

include hE

variable {hull S}
variable {n : ℕ} {Γ : Ctx ζ 0 0 n}

theorem RC.snoc (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n} (ht : E[Γ] ⊢ t typ) {γ : Fin n → M.Obj}
    {δ : Fin n → hull.Λ} (h : RC E H₁ hull S Γ γ δ) {x : M.Obj} {a : hull.Λ}
    (hx : S.RelO (M.decode (den E M H₁ ν0 Γ t γ)) x a)
    (ha : ∀ j, (N j).Mem (hull.val a j)
      ((N j).decode (den E (N j) (H₂ j) ν0 Γ t fun i => hull.val (δ i) j))) :
    RC E H₁ hull S (Γ.snoc t) (Fin.snoc (α := fun _ => M.Obj) γ x)
      (Fin.snoc (α := fun _ => hull.Λ) δ a) := by
  refine ⟨ctxVal_mem h.left (S.relO_mem hx), ?_, fun v => ?_⟩
  · intro j; rw [val_snoc]; exact ctxVal_mem (h.right j) (ha j)
  · have F : SubstFacts E M H₁ ν0 := substFacts hE
    obtain ⟨u, ht'⟩ := ht
    cases v using Fin.lastCases with
    | last =>
      rw [Ctx.get_last, F.wk hΓ ⟨u, ht'⟩ ht' γ x, Fin.snoc_last, Fin.snoc_last]
      exact hx
    | cast v =>
      obtain ⟨u', hu'⟩ := CtxWF.get v hΓ
      rw [Γ.get_snoc t v.castSucc (Nat.ne_of_lt v.isLt)]
      simp only [Fin.castLT_castSucc, Fin.snoc_castSucc]
      rw [F.wk hΓ ⟨u, ht'⟩ hu' γ x]
      exact h.rel v

include HS₁

/-- Terms of propositions are related. -/
theorem rt_zero (hΓ : E[Γ] ⊢ ok) {e T : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 = 0) : RT H₁ hull S Γ e T := by
  intro γ δ hr r _
  refine (S.relO_zero ?_ r).2 (snd hE HS₁ hΓ he hr.left).2
  rw [decode_of_typ hE HS₁ hΓ hT hr.left]
  exact hl

/-- Types are related in their universe. -/
theorem rt_sort (hΓ : E[Γ] ⊢ ok) {e : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : .sort l) :
    RT H₁ hull S Γ e (.sort l) := by
  intro γ δ hr r _
  have hm := (snd hE HS₁ hΓ he hr.left).2
  rw [den_sort, decode_sortVal] at hm ⊢
  exact S.relO_univ.2 ⟨hm, trivial⟩

include HS₂

/-- Convertible terms are related at the same time. -/
theorem rt_conv_tm (hΓ : E[Γ] ⊢ ok) {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T)
    (h₂ : RT H₁ hull S Γ e₂ T) : RT H₁ hull S Γ e₁ T := by
  intro γ δ hr r hv
  rw [(snd hE HS₁ hΓ h hr.left).1]
  exact h₂ γ δ hr r fun j => (hv j).trans (snd hE (HS₂ j) hΓ h (hr.right j)).1

omit HS₂ in
/-- Conversion of the type. -/
theorem rt_conv_ty (hΓ : E[Γ] ⊢ ok) {e T₁ T₂ : Expr ζ 0 n} {l : Level 0}
    (h : E[Γ] ⊢ T₁ ≡ T₂ : .sort l) (h₁ : RT H₁ hull S Γ e T₁) : RT H₁ hull S Γ e T₂ := by
  intro γ δ hr r hv
  rw [← (snd hE HS₁ hΓ h hr.left).1]
  exact h₁ γ δ hr r hv

/-- **Application.** -/
theorem rt_app (hΓ : E[Γ] ⊢ ok) {f a t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hf : E[Γ] ⊢ f : .forallE t t')
    (ha : E[Γ] ⊢ a : t) (ihf : RT H₁ hull S Γ f (.forallE t t')) (iha : RT H₁ hull S Γ a t) :
    RT H₁ hull S Γ (.app f a) (t'.inst a) := by
  by_cases hl : l₂.eval ν0 = 0
  · exact rt_zero hE HS₁ hΓ (Defeq.appDF ht ht' hf ha (ht'.inst_congr ha)) (ht'.inst_congr ha) hl
  intro γ δ hr r hv
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨rf, hrf⟩ := hull.den Γ f δ
  obtain ⟨ra, hra⟩ := hull.den Γ a δ
  have R := ihf γ δ hr rf hrf
  have Ra := iha γ δ hr ra hra
  have mf := (snd hE HS₁ hΓ hf hr.left).2
  have mf' := fun j => (snd hE (HS₂ j) hΓ hf (hr.right j)).2
  have ma' := fun j => (snd hE (HS₂ j) hΓ ha (hr.right j)).2
  obtain ⟨x, hx⟩ := S.relO_mem Ra
  simp only [den_forallE_eq hE hΓt ht', StructModel.decode_tyVal] at R mf mf'
  rw [← hx] at Ra
  have h := (relO_pi S hl mf).1 R x ra Ra
    (fun j => (domN_iff hl (hrf j ▸ mf' j)).2 (hra j ▸ ma' j)) r
    fun j => by rw [hv, den_app, hrf, hra]
  rw [den_app, (substFacts hE).inst hΓ ht' ha γ, ← hx,
    decode_of_typ hE HS₁ hΓt ht' (ctxVal_snoc hr.left x)]
  exact h

/-- Application, with the typing premises from the typing of the function. -/
theorem rt_app' (hΓ : E[Γ] ⊢ ok) {f a t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)}
    (hf : E[Γ] ⊢ f : .forallE t t') (ha : E[Γ] ⊢ a : t) (ihf : RT H₁ hull S Γ f (.forallE t t'))
    (iha : RT H₁ hull S Γ a t) : RT H₁ hull S Γ (.app f a) (t'.inst a) := by
  obtain ⟨_, hP⟩ := hf.regular
  obtain ⟨l1, l2, ht, ht', -⟩ := Defeq.forallE_ty_inv hP
  exact rt_app hE HS₁ HS₂ hΓ ht ht' hf ha ihf iha

/-- **`λ`.** -/
theorem rt_lam (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n} {e' t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (he' : E[Γ.snoc t] ⊢ e' : t')
    (ih : RT H₁ hull S (Γ.snoc t) e' t') : RT H₁ hull S Γ (.lam t e') (.forallE t t') := by
  have hlam := Defeq.lamDF ht ht' ht' he' he'
  by_cases hl : l₂.eval ν0 = 0
  · exact rt_zero hE HS₁ hΓ hlam (Defeq.forallEDF ht ht' ht')
      (by rw [Level.eval_imax, hl, Nat.imax_zero_right])
  intro γ δ hr r hv
  have hΓt := hΓ.snoc ⟨_, ht⟩
  have mf := (snd hE HS₁ hΓ hlam hr.left).2
  have mf' := fun j => (snd hE (HS₂ j) hΓ hlam (hr.right j)).2
  simp only [den_forallE_eq hE hΓt ht', StructModel.decode_tyVal] at mf mf' ⊢
  refine (relO_pi S hl mf).2 fun x a hx hd s hs => ?_
  have ma := fun j => (domN_iff hl (mf' j)).1 (hv j ▸ hd j)
  have hr' := hr.snoc hE hΓ ⟨_, ht⟩ hx ma
  have h := ih _ _ hr' s fun j => by
    rw [hs, hv, val_snoc]; exact app_den_lam hE (HS₂ j) hΓ ⟨_, ht⟩ he' (hr.right j) (ma j)
  rw [app_den_lam hE HS₁ hΓ ⟨_, ht⟩ he' hr.left ⟨x, rfl⟩,
    ← decode_of_typ hE HS₁ hΓt ht' (ctxVal_snoc hr.left x)]
  exact h

omit HS₂ in
theorem rt_var (hΓ : E[Γ] ⊢ ok) (v : Fin n) : RT H₁ hull S Γ (.var v) (Γ.get v) := by
  intro γ δ hr r hv
  simp only [den_var] at hv
  obtain rfl := hull.inj (funext hv)
  rw [den_var]
  exact hr.rel v

end judge

end NaturalModel.Tower.Cmp
