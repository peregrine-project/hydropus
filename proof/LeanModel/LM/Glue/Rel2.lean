import LM.Glue.Tag
import NaturalModel.Struct3.Fund

/-!
# A relation between two models by recursion on type codes

`M` and `N` are two `LeanModel`s, in any two universes, with the codes of `Tag.lean`. `RelT NR t t'`
relates elements of codes with the tags `t` and `t'`:

* propositions: everything is related; the other inductive types: the parameter `NR`;
* universes: everything is related;
* `Π`-types: functions that send related arguments to related values;
* quotients: classes with related representatives.

The relation is a function of the pair of codes, and it is total on propositions and on universes.
So the excluded middle, `propext` and `Quot.sound` respect it (their types are propositions), and
transport along a proof of an equality respects it (the two types have the same code in `M` and the
same code in `N`).

`CR Γ e T`: at related valuations of `Γ` the values of `e` in `M` and in `N` are related at the
types of `T`. `fundamental2`: every well-typed term satisfies it, if the constants, constructors,
recursors and quotient operations of the environment do (`Heads2`).
-/

namespace LM.Glue

open Metalean Metalean.StructSemantics EraseProof LM LM.LeanModel
open NaturalModel.Struct3 (snd decode_of_typ ν0)

universe w w'

variable {M : LeanModel.{w}} {N : LeanModel.{w'}}

/-! ## The relation -/

/-- An element with its code and level. -/
abbrev Raw (M : LeanModel.{w}) : Type w := Σ l : Nat, Σ c : M.U l, M.El c

/-- The relation of the elements of two codes, by recursion on their tags. -/
def RelT (NR : Raw M → Raw N → Prop) : CTag M → CTag N → Raw M → Raw N → Prop
  | .base => fun t' o o' => match t' with
    | .base => o.1 = 0 ∨ NR o o'
    | .univ => False
    | .pi _ _ _ _ _ _ => False
    | .quot _ _ _ _ => False
  | .univ => fun t' _ _ => match t' with
    | .base => False
    | .univ => True
    | .pi _ _ _ _ _ _ => False
    | .quot _ _ _ _ => False
  | .pi l₁ l₂ A B tA tB => fun t' o o' => match t' with
    | .base => False
    | .univ => False
    | .pi l₁' l₂' A' B' tA' tB' =>
      ∃ (g : ∀ x, M.El (B x)) (g' : ∀ x, N.El (B' x)),
        o = ⟨_, M.pi A B, (M.piEquiv A B).symm g⟩ ∧ o' = ⟨_, N.pi A' B', (N.piEquiv A' B').symm g'⟩ ∧
        ∀ x x', RelT NR tA tA' ⟨l₁, A, x⟩ ⟨l₁', A', x'⟩ →
          RelT NR (tB x) (tB' x') ⟨l₂, B x, g x⟩ ⟨l₂', B' x', g' x'⟩
    | .quot _ _ _ _ => False
  | .quot l A r tA => fun t' o o' => match t' with
    | .base => False
    | .univ => False
    | .pi _ _ _ _ _ _ => False
    | .quot l' A' r' tA' =>
      ∃ (x : M.El A) (x' : N.El A'),
        o = ⟨_, M.quotCodeM A r, (M.quotCodeME A r).symm (Quot.mk r x)⟩ ∧
        o' = ⟨_, N.quotCodeM A' r', (N.quotCodeME A' r').symm (Quot.mk r' x')⟩ ∧
        RelT NR tA tA' ⟨l, A, x⟩ ⟨l', A', x'⟩

variable (NR : Raw M → Raw N → Prop)

/-- The relation of the values of two semantic types. -/
def RelO (A : (ctagged M).Ty) (A' : (ctagged N).Ty) (o : (ctagged M).Obj) (o' : (ctagged N).Obj) :
    Prop :=
  A.1 = 0 ∨ ∃ (x : (ctagged M).Elt A) (x' : (ctagged N).Elt A'),
    o = (ctagged M).enc A x ∧ o' = (ctagged N).enc A' x' ∧
      RelT NR A.2.2.1 A'.2.2.1 ⟨A.1, A.2.1, x⟩ ⟨A'.1, A'.2.1, x'⟩

variable {NR}

theorem relT_zero {A : (ctagged M).Ty} {A' : (ctagged N).Ty} (h : A.1 = 0) (h' : A'.1 = 0)
    (x : (ctagged M).Elt A) (x' : (ctagged N).Elt A') :
    RelT NR A.2.2.1 A'.2.2.1 ⟨A.1, A.2.1, x⟩ ⟨A'.1, A'.2.1, x'⟩ := by
  rw [A.2.2.2.2 h, A'.2.2.2.2 h']
  exact Or.inl h

theorem relO_enc {A : (ctagged M).Ty} {A' : (ctagged N).Ty} (h : A.1 = A'.1)
    {x : (ctagged M).Elt A} {x' : (ctagged N).Elt A'} :
    RelO NR A A' ((ctagged M).enc A x) ((ctagged N).enc A' x') ↔
      RelT NR A.2.2.1 A'.2.2.1 ⟨A.1, A.2.1, x⟩ ⟨A'.1, A'.2.1, x'⟩ := by
  constructor
  · rintro (h0 | ⟨y, y', e, e', hr⟩)
    · exact relT_zero h0 (h ▸ h0) x x'
    · rwa [(ctagged M).enc_inj A e, (ctagged N).enc_inj A' e']
  · exact fun hr => Or.inr ⟨x, x', rfl, rfl, hr⟩

theorem relT_pi {l₁ l₂ l₁' l₂' : Nat} {A : M.U l₁} {B : M.El A → M.U l₂} {tA : CTag M}
    {tB : M.El A → CTag M} {A' : N.U l₁'} {B' : N.El A' → N.U l₂'} {tA' : CTag N}
    {tB' : N.El A' → CTag N} {o : Raw M} {o' : Raw N} :
    RelT NR (.pi l₁ l₂ A B tA tB) (.pi l₁' l₂' A' B' tA' tB') o o' ↔
      ∃ (g : ∀ x, M.El (B x)) (g' : ∀ x, N.El (B' x)),
        o = ⟨_, M.pi A B, (M.piEquiv A B).symm g⟩ ∧ o' = ⟨_, N.pi A' B', (N.piEquiv A' B').symm g'⟩ ∧
        ∀ x x', RelT NR tA tA' ⟨l₁, A, x⟩ ⟨l₁', A', x'⟩ →
          RelT NR (tB x) (tB' x') ⟨l₂, B x, g x⟩ ⟨l₂', B' x', g' x'⟩ := by
  rw [RelT]

theorem relT_quot {l l' : Nat} {A : M.U l} {r : M.El A → M.El A → Prop} {tA : CTag M}
    {A' : N.U l'} {r' : N.El A' → N.El A' → Prop} {tA' : CTag N} {o : Raw M} {o' : Raw N} :
    RelT NR (.quot l A r tA) (.quot l' A' r' tA') o o' ↔
      ∃ (x : M.El A) (x' : N.El A'),
        o = ⟨_, M.quotCodeM A r, (M.quotCodeME A r).symm (Quot.mk r x)⟩ ∧
        o' = ⟨_, N.quotCodeM A' r', (N.quotCodeME A' r').symm (Quot.mk r' x')⟩ ∧
        RelT NR tA tA' ⟨l, A, x⟩ ⟨l', A', x'⟩ := by
  rw [RelT]

/-- The tag of a `Π`-type that is not a proposition. -/
theorem piTy_tag (A : (ctagged M).Ty) {l : Nat} (hl : l ≠ 0)
    (B : (ctagged M).Elt A → (ctagged M).U l) : ((ctagged M).piTy A l B).2.2.1 =
      .pi A.1 l A.2.1 (fun a => (B a).1) A.2.2.1 (fun a => (B a).2.1) :=
  cpiTag_val M hl A.2 B

/-- Related functions send related arguments to related values. -/
theorem relO_app {A : (ctagged M).Ty} {A' : (ctagged N).Ty} {l : Nat} (hl : l ≠ 0)
    (hA : A.1 = A'.1) {B : (ctagged M).Elt A → (ctagged M).U l}
    {B' : (ctagged N).Elt A' → (ctagged N).U l} {f : (ctagged M).Obj} {f' : (ctagged N).Obj}
    (hf : RelO NR ((ctagged M).piTy A l B) ((ctagged N).piTy A' l B') f f')
    {x : (ctagged M).Elt A} {x' : (ctagged N).Elt A'}
    (hx : RelO NR A A' ((ctagged M).enc A x) ((ctagged N).enc A' x')) :
    RelO NR ⟨l, B x⟩ ⟨l, B' x'⟩ ((ctagged M).app f ((ctagged M).enc A x))
      ((ctagged N).app f' ((ctagged N).enc A' x')) := by
  rcases hf with h0 | ⟨y, y', rfl, rfl, hr⟩
  · exact absurd h0 ((ctagged M).piTy_ne_zero A hl B)
  rw [piTy_tag A hl B, piTy_tag A' hl B', relT_pi] at hr
  obtain ⟨g, g', e, e', h⟩ := hr
  have ey : y = (ctagged M).piElt A l B g :=
    eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).2
  have ey' : y' = (ctagged N).piElt A' l B' g' :=
    eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 e').2)).2
  rw [ey, ey', (ctagged M).app_enc A hl B g x, (ctagged N).app_enc A' hl B' g' x']
  exact (relO_enc (A := (⟨l, B x⟩ : (ctagged M).Ty)) (A' := (⟨l, B' x'⟩ : (ctagged N).Ty)) rfl).2
    (h x x' ((relO_enc hA).1 hx))

/-- Functions that send related arguments to related values are related. -/
theorem relO_lam {A : (ctagged M).Ty} {A' : (ctagged N).Ty} {l : Nat} (hl : l ≠ 0)
    (hA : A.1 = A'.1) {B : (ctagged M).Elt A → (ctagged M).U l}
    {B' : (ctagged N).Elt A' → (ctagged N).U l} {g : ∀ x, (ctagged M).El (B x)}
    {g' : ∀ x, (ctagged N).El (B' x)}
    (h : ∀ x x', RelO NR A A' ((ctagged M).enc A x) ((ctagged N).enc A' x') →
      RelO NR ⟨l, B x⟩ ⟨l, B' x'⟩ ((ctagged M).enc ⟨l, B x⟩ (g x))
        ((ctagged N).enc ⟨l, B' x'⟩ (g' x'))) :
    RelO NR ((ctagged M).piTy A l B) ((ctagged N).piTy A' l B')
      ((ctagged M).enc _ ((ctagged M).piElt A l B g))
      ((ctagged N).enc _ ((ctagged N).piElt A' l B' g')) := by
  refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
  rw [piTy_tag A hl B, piTy_tag A' hl B', relT_pi]
  exact ⟨g, g', rfl, rfl, fun x x' hx => (relO_enc (A := (⟨l, B x⟩ : (ctagged M).Ty))
    (A' := (⟨l, B' x'⟩ : (ctagged N).Ty)) rfl).1 (h x x' ((relO_enc hA).2 hx))⟩

/-- Members of a universe are related. -/
theorem relO_univ (k : Nat) {o : (ctagged M).Obj} {o' : (ctagged N).Obj}
    (h : (ctagged M).Mem o ⟨k + 1, (ctagged M).univ k⟩)
    (h' : (ctagged N).Mem o' ⟨k + 1, (ctagged N).univ k⟩) :
    RelO NR ⟨k + 1, (ctagged M).univ k⟩ ⟨k + 1, (ctagged N).univ k⟩ o o' := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨x', rfl⟩ := h'
  exact Or.inr ⟨x, x', rfl, rfl, trivial⟩

/-! ## Related valuations -/

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (ctagged M)} {H' : HeadSem ζ (ctagged N)}

variable (NR E H H') in
/-- Related valuations of a context. -/
def RCtx : {n : Nat} → Ctx ζ 0 0 n → (Fin n → (ctagged M).Obj) → (Fin n → (ctagged N).Obj) → Prop
  | _, .nil, _, _ => True
  | _, .snoc Γ t, γ, γ' => RCtx Γ (Fin.init γ) (Fin.init γ') ∧
      (ctagged M).Mem (γ (Fin.last _)) ((ctagged M).decode (den E _ H ν0 Γ t (Fin.init γ))) ∧
      (ctagged N).Mem (γ' (Fin.last _)) ((ctagged N).decode (den E _ H' ν0 Γ t (Fin.init γ'))) ∧
      RelO NR ((ctagged M).decode (den E _ H ν0 Γ t (Fin.init γ)))
        ((ctagged N).decode (den E _ H' ν0 Γ t (Fin.init γ'))) (γ (Fin.last _)) (γ' (Fin.last _))

theorem RCtx.left : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ γ'}, RCtx NR E H H' Γ γ γ' →
    CtxVal E _ H ν0 Γ γ
  | _, .nil, _, _, _ => trivial
  | _, .snoc _ _, _, _, h => by rw [RCtx] at h; exact ⟨h.1.left, h.2.1⟩

theorem RCtx.right : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ γ'}, RCtx NR E H H' Γ γ γ' →
    CtxVal E _ H' ν0 Γ γ'
  | _, .nil, _, _, _ => trivial
  | _, .snoc _ _, _, _, h => by rw [RCtx] at h; exact ⟨h.1.right, h.2.2.1⟩

theorem RCtx.snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {γ γ'} (h : RCtx NR E H H' Γ γ γ')
    {x x'} (hx : (ctagged M).Mem x ((ctagged M).decode (den E _ H ν0 Γ t γ)))
    (hx' : (ctagged N).Mem x' ((ctagged N).decode (den E _ H' ν0 Γ t γ')))
    (hr : RelO NR ((ctagged M).decode (den E _ H ν0 Γ t γ))
      ((ctagged N).decode (den E _ H' ν0 Γ t γ')) x x') :
    RCtx NR E H H' (Γ.snoc t) (Fin.snoc (α := fun _ => (ctagged M).Obj) γ x)
      (Fin.snoc (α := fun _ => (ctagged N).Obj) γ' x') := by
  rw [RCtx]
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact ⟨h, hx, hx', hr⟩

theorem RCtx.get (hE : EnvWF E) : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ok →
    ∀ {γ γ'}, RCtx NR E H H' Γ γ γ' → ∀ v : Fin n,
      RelO NR ((ctagged M).decode (den E _ H ν0 Γ (Γ.get v) γ))
        ((ctagged N).decode (den E _ H' ν0 Γ (Γ.get v) γ')) (γ v) (γ' v)
  | 0, _, _, _, _, _, v => Fin.elim0 v
  | n + 1, .snoc Γ t, hΓ, γ, γ', h, v => by
    rw [RCtx] at h
    obtain ⟨h, _, _, hr⟩ := h
    have hΓ' := hΓ.init
    obtain ⟨u, ht⟩ : E[Γ] ⊢ t typ := by cases hΓ with | snoc _ h => exact h
    have F : SubstFacts E (ctagged M) H ν0 := substFacts hE
    have F' : SubstFacts E (ctagged N) H' ν0 := substFacts hE
    cases v using Fin.lastCases with
    | last =>
      rw [Ctx.get_last]
      have e := F.wk hΓ' ⟨u, ht⟩ ht (Fin.init γ) (γ (Fin.last n))
      have e' := F'.wk hΓ' ⟨u, ht⟩ ht (Fin.init γ') (γ' (Fin.last n))
      rw [Fin.snoc_init_self] at e e'
      rw [e, e']
      exact hr
    | cast v =>
      have hrv := RCtx.get hE hΓ' h v
      obtain ⟨u', hu'⟩ := CtxWF.get v hΓ'
      rw [Γ.get_snoc t v.castSucc (Nat.ne_of_lt v.isLt)]
      simp only [Fin.castLT_castSucc]
      have e := F.wk hΓ' ⟨u, ht⟩ hu' (Fin.init γ) (γ (Fin.last n))
      have e' := F'.wk hΓ' ⟨u, ht⟩ hu' (Fin.init γ') (γ' (Fin.last n))
      rw [Fin.snoc_init_self] at e e'
      rw [e, e']
      exact hrv

/-! ## The judgement -/

variable (NR E H H') in
/-- The values of `e` at two valuations are related at the types of `T`. -/
def CRat {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → (ctagged M).Obj) (γ' : Fin n → (ctagged N).Obj)
    (e T : Expr ζ 0 n) : Prop :=
  RelO NR ((ctagged M).decode (den E _ H ν0 Γ T γ)) ((ctagged N).decode (den E _ H' ν0 Γ T γ'))
    (den E _ H ν0 Γ e γ) (den E _ H' ν0 Γ e γ')

variable (NR E H H') in
/-- **The binary judgement**: at related valuations the values of `e` are related. -/
def CR {n : Nat} (Γ : Ctx ζ 0 0 n) (e T : Expr ζ 0 n) : Prop :=
  ∀ γ γ', RCtx NR E H H' Γ γ γ' → CRat NR E H H' Γ γ γ' e T

section Cases

variable (hE : EnvWF E) (HS : HeadSound E (ctagged M) H ν0) (HS' : HeadSound E (ctagged N) H' ν0)
include hE HS HS'

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (ctagged M).Obj} {γ' : Fin n → (ctagged N).Obj}

omit HS' in
/-- Terms of propositions are related. -/
theorem crat_zero (hΓ : E[Γ] ⊢ ok) (hγ : CtxVal E _ H ν0 Γ γ) {e T : Expr ζ 0 n} {l : Level 0}
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 = 0) : CRat NR E H H' Γ γ γ' e T := by
  refine Or.inl ?_
  rw [decode_of_typ hE HS hΓ hT hγ]
  exact hl

/-- Types are related in their universe. -/
theorem crat_sort (hΓ : E[Γ] ⊢ ok) (hγ : CtxVal E _ H ν0 Γ γ) (hγ' : CtxVal E _ H' ν0 Γ γ')
    {e : Expr ζ 0 n} {l : Level 0} (he : E[Γ] ⊢ e : .sort l) :
    CRat NR E H H' Γ γ γ' e (.sort l) := by
  have hm := (snd hE HS hΓ he hγ).2
  have hm' := (snd hE HS' hΓ he hγ').2
  unfold CRat
  rw [den_sort, decode_sortVal] at hm hm'
  rw [den_sort, den_sort, decode_sortVal, decode_sortVal]
  exact relO_univ _ hm hm'

/-- Convertible terms are related at the same time. -/
theorem crat_conv_tm (hΓ : E[Γ] ⊢ ok) (hγ : CtxVal E _ H ν0 Γ γ) (hγ' : CtxVal E _ H' ν0 Γ γ')
    {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T) (h₂ : CRat NR E H H' Γ γ γ' e₂ T) :
    CRat NR E H H' Γ γ γ' e₁ T := by
  unfold CRat
  rw [(snd hE HS hΓ h hγ).1, (snd hE HS' hΓ h hγ').1]
  exact h₂

/-- Conversion of the type. -/
theorem crat_conv_ty (hΓ : E[Γ] ⊢ ok) (hγ : CtxVal E _ H ν0 Γ γ) (hγ' : CtxVal E _ H' ν0 Γ γ')
    {e T₁ T₂ : Expr ζ 0 n} {l : Level 0} (h : E[Γ] ⊢ T₁ ≡ T₂ : .sort l)
    (h₁ : CRat NR E H H' Γ γ γ' e T₁) : CRat NR E H H' Γ γ γ' e T₂ := by
  unfold CRat
  rw [← (snd hE HS hΓ h hγ).1, ← (snd hE HS' hΓ h hγ').1]
  exact h₁

/-- **Application.** -/
theorem crat_app (hΓ : E[Γ] ⊢ ok) (hγ : CtxVal E _ H ν0 Γ γ) (hγ' : CtxVal E _ H' ν0 Γ γ')
    {f a t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (ha : E[Γ] ⊢ a : t) (hti : E[Γ] ⊢ t'.inst a : .sort l₂)
    (ihf : CRat NR E H H' Γ γ γ' f (.forallE t t')) (iha : CRat NR E H H' Γ γ γ' a t) :
    CRat NR E H H' Γ γ γ' (.app f a) (t'.inst a) := by
  by_cases hl : l₂.eval ν0 = 0
  · exact crat_zero hE HS hΓ hγ hti hl
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨x, hx⟩ := (snd hE HS hΓ ha hγ).2
  obtain ⟨x', hx'⟩ := (snd hE HS' hΓ ha hγ').2
  unfold CRat at ihf iha ⊢
  rw [den_forallE_eq hE hΓt ht', den_forallE_eq hE hΓt ht', (ctagged M).decode_tyVal,
    (ctagged N).decode_tyVal] at ihf
  have hlev : ((ctagged M).decode (den E _ H ν0 Γ t γ)).1 =
      ((ctagged N).decode (den E _ H' ν0 Γ t γ')).1 := by
    rw [decode_of_typ hE HS hΓ ht hγ, decode_of_typ hE HS' hΓ ht hγ']
  rw [← hx, ← hx'] at iha
  have h := relO_app hl hlev ihf iha
  rw [den_app, den_app, (substFacts hE).inst hΓ ht' ha γ, (substFacts hE).inst hΓ ht' ha γ',
    ← hx, ← hx', decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x),
    decode_of_typ hE HS' hΓt ht' (ctxVal_snoc hγ' x')]
  exact h

/-- Application, with the typing premises from the typing of the function. -/
theorem crat_app' (hΓ : E[Γ] ⊢ ok) (hγ : CtxVal E _ H ν0 Γ γ) (hγ' : CtxVal E _ H' ν0 Γ γ')
    {f a t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} (hf : E[Γ] ⊢ f : .forallE t t')
    (ha : E[Γ] ⊢ a : t) (ihf : CRat NR E H H' Γ γ γ' f (.forallE t t'))
    (iha : CRat NR E H H' Γ γ γ' a t) :
    CRat NR E H H' Γ γ γ' (.app f a) (t'.inst a) := by
  obtain ⟨_, hP⟩ := hf.regular
  obtain ⟨l1, l2, ht, ht', -⟩ := Defeq.forallE_ty_inv hP
  exact crat_app hE HS HS' hΓ hγ hγ' ht ht' ha (ht'.inst_congr ha) ihf iha

/-- **`λ`.** -/
theorem cr_lam (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n} {e' t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (he' : E[Γ.snoc t] ⊢ e' : t')
    (ih : CR NR E H H' (Γ.snoc t) e' t') : CR NR E H H' Γ (.lam t e') (.forallE t t') := by
  intro γ γ' hr
  have hγ := hr.left
  have hγ' := hr.right
  by_cases hl : l₂.eval ν0 = 0
  · exact crat_zero hE HS hΓ hγ (Defeq.forallEDF ht ht' ht')
      (by rw [Level.eval_imax, hl, Nat.imax_zero_right])
  have hΓt := hΓ.snoc ⟨_, ht⟩
  choose g hg using body_mem hγ (fun γ hγ => snd hE HS hΓt ht' hγ)
    (fun γ hγ => snd hE HS hΓt he' hγ)
  choose g' hg' using body_mem hγ' (fun γ hγ => snd hE HS' hΓt ht' hγ)
    (fun γ hγ => snd hE HS' hΓt he' hγ)
  unfold CRat
  rw [den_lam_eq hE hΓt he' ht', den_lam_eq hE hΓt he' ht',
    (ctagged M).lam_eq _ hl _ g (fun x => (hg x).symm),
    (ctagged N).lam_eq _ hl _ g' (fun x => (hg' x).symm), den_forallE_eq hE hΓt ht',
    den_forallE_eq hE hΓt ht', (ctagged M).decode_tyVal, (ctagged N).decode_tyVal]
  refine relO_lam hl ?_ fun x x' hx => ?_
  · rw [decode_of_typ hE HS hΓ ht hγ, decode_of_typ hE HS' hΓ ht hγ']
  · have hr' := hr.snoc (t := t) ⟨x, rfl⟩ ⟨x', rfl⟩ hx
    have h := ih _ _ hr'
    unfold CRat at h
    rw [decode_of_typ hE HS hΓt ht' hr'.left, decode_of_typ hE HS' hΓt ht' hr'.right] at h
    rw [hg x, hg' x']
    exact h

end Cases

/-! ## The fundamental lemma -/

variable (NR E H H') in
/-- The motive: the left side of a judgement in a well-formed context satisfies the relation. -/
def FT2 {n : Nat} (Γ : Ctx ζ 0 0 n) (e t : Expr ζ 0 n) : Prop :=
  E[Γ] ⊢ ok → CR NR E H H' Γ e t

variable (NR E H H') in
/-- **The heads respect the relation**: constants, constructors, recursors, `Quot.mk`, `Quot.lift`,
with the premises of their rules and the induction hypotheses. -/
structure Heads2 : Prop where
  const : ∀ {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nl)}
    {ls : Fin nl → Level 0} {l : Level 0},
    E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l →
    FT2 NR E H H' Γ (.const η ls) (E.get η).constType{ls}.wkClosed
  ctor : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s c ls ps₁ fds₁ recFds₁},
    E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ :
      .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) →
    (∀ f, FT2 NR E H H' Γ (recFds₁ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) →
    FT2 NR E H H' Γ (.ctor η s c ls ps₁ fds₁ recFds₁)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
  recr : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s ls l ps ms mins is maj},
    (E.get η).block.RecAllowed l →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    (∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s) →
    (∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c) →
    (∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l →
    (∀ s c, FT2 NR E H H' Γ (mins s c) ((E.get η).block.caseFnType η ls ps ms s c)) →
    FT2 NR E H H' Γ maj (.ind η s ls ps is) →
    FT2 NR E H H' Γ (.recr η s ls l ps ms mins is maj) (Inductive.motiveResult (ms s) is maj)
  quotMk : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l α r a},
    E[Γ] ⊢ α : .sort l → E[Γ] ⊢ r : Quot.relType α → E[Γ] ⊢ a : α →
    FT2 NR E H H' Γ a α → FT2 NR E H H' Γ (.quotMk η l α r a) (.quot η l α r)
  quotLift : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l₁ l₂ α r β f h a},
    E[Γ] ⊢ α : .sort l₁ → E[Γ] ⊢ r : Quot.relType α → E[Γ] ⊢ β : .sort l₂ →
    E[Γ] ⊢ f : .forallE α β.wk →
    E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f →
    E[Γ] ⊢ a : .quot η l₁ α r →
    FT2 NR E H H' Γ f (.forallE α β.wk) → FT2 NR E H H' Γ a (.quot η l₁ α r) →
    FT2 NR E H H' Γ (.quotLift η l₁ l₂ α r β f h a) β

/-- **The fundamental lemma.** -/
theorem fundamental2 (hE : EnvWF E) (HS : HeadSound E (ctagged M) H ν0)
    (HS' : HeadSound E (ctagged N) H' ν0) (HH : Heads2 NR E H H') {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ t : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : FT2 NR E H H' Γ e₁ t := by
  have conv : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}, E[Γ] ⊢ e₁ ≡ e₂ : t →
      FT2 NR E H H' Γ e₂ t → FT2 NR E H H' Γ e₁ t := fun h h₂ hΓ γ γ' hr =>
    crat_conv_tm hE HS HS' hΓ hr.left hr.right h (h₂ hΓ γ γ' hr)
  have sort : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n} {l : Level 0}, E[Γ] ⊢ e : .sort l →
      FT2 NR E H H' Γ e (.sort l) := fun h hΓ γ γ' hr =>
    crat_sort hE HS HS' hΓ hr.left hr.right h
  have zero : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n}, E[Γ] ⊢ T : .sort .zero →
      FT2 NR E H H' Γ e T := fun h hΓ γ γ' hr => crat_zero hE HS hΓ hr.left h rfl
  induction h with
  | var _ =>
    intro hΓ γ γ' hr
    unfold CRat
    rw [den_var, den_var]
    exact hr.get hE hΓ _
  | symm h ih => exact conv h.symm ih
  | trans _ _ ih₁ _ => exact ih₁
  | sortDF => exact sort .sortDF
  | indDF hps his => exact sort (Defeq.indDF hps his).left
  | appDF ht ht' hf ha hti _ _ ihf iha _ =>
    exact fun hΓ γ γ' hr => crat_app hE HS HS' hΓ hr.left hr.right ht ht' ha.left hti.left
      (ihf hΓ γ γ' hr) (iha hΓ γ γ' hr)
  | lamDF ht ht₁ _ he₁ _ _ _ _ ihe₁ _ =>
    exact fun hΓ => cr_lam hE HS HS' hΓ ht.left ht₁ he₁.left (ihe₁ (hΓ.snoc ⟨_, ht.left⟩))
  | forallEDF ht h₁ h₂ => exact sort (Defeq.forallEDF ht h₁ h₂).left
  | defeqDF ht _ _ ihe =>
    exact fun hΓ γ γ' hr => crat_conv_ty hE HS HS' hΓ hr.left hr.right ht (ihe hΓ γ γ' hr)
  | beta ht ht' he' he hti hb _ _ _ _ _ ihb => exact conv (Defeq.beta ht ht' he' he hti hb) ihb
  | eta ht ht' htw hew he _ _ _ _ ihe => exact conv (Defeq.eta ht ht' htw hew he) ihe
  | zeta ht hv hr hb _ _ _ ihb => exact conv (Defeq.zeta ht hv hr hb) ihb
  | proofIrrel hp _ _ => exact zero hp
  | quotDF hα hr _ _ => exact sort (Defeq.quotDF hα hr).left
  | quotIndDF _ _ _ _ _ hap => exact zero hap.left
  | constDF ht _ => exact HH.const ht
  | ctorDF hps hfds hrec hfl hrl htgt _ _ ihrec _ _ _ =>
    exact HH.ctor (Defeq.ctorDF hps hfds hrec hfl hrl htgt).left ihrec
  | recrDF hal hps hms hmins his hmaj hres _ _ ihmins _ ihmaj _ =>
    exact HH.recr hal (fun p => (hps p).left) (fun s => (hms s).left) (fun s c => (hmins s c).left)
      (fun i => (his i).left) hmaj.left hres.left ihmins ihmaj
  | etaStruct _ _ _ _ _ _ ihreb => exact ihreb
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl _ => exact ihl
  | quotMkDF hα hr ha _ _ iha => exact HH.quotMk hα.left hr.left ha.left iha
  | quotLiftDF hα hr hβ hf hh ha _ _ _ ihf _ iha =>
    exact HH.quotLift hα.left hr.left hβ.left hf.left hh.left ha.left ihf iha
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl _ => exact ihl
  | delta ht _ _ _ => exact HH.const ht

end LM.Glue
