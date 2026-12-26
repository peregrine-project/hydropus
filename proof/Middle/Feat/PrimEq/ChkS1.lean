import Middle.Feat.PrimEq.Chk

/-!
# Soundness of the checker without proof terms, reduction and typing

`Sound E R`: every answer of the calls `R` is a judgement of Metalean over `E`. Here: the functions of one
level (`Chk.lean`) for reduction and typing are sound when the calls are.

The arguments are those of `SlowF.lean`, whose results carry them.

Counterpart: Metalean's `Checker/Slow/{Whnf,Infer}.lean`.
-/

open Metalean Metalean.Checker.Slow
open EraseProof.ProgModel
open Middle.FrontProg.EnvLit (allFin allFin_iff)

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ}

theorem cl_eq (e : Expr ζ ℓ 0) {n : Nat} : (cl e : Expr ζ ℓ n) = e.wkClosed := by
  unfold cl
  rw [← Expr.subst_id (Expr.rename _ e), Expr.rename_subst, Expr.subst_closed]

theorem eqL_ok {a b : Level ℓ} (h : eqL a b = true) : a = b := by
  unfold eqL at h
  exact @of_decide_eq_true _ (Level.decEqK a b) h

theorem lvTab_ok {k : Nat} {f g : Fin k → Level ℓ} (h : lvTab f g = true) : f = g := by
  simp only [lvTab, dite_true, allFin_iff] at h
  exact funext fun i => by simpa using eqL_ok (h i)

theorem eqR_ok {n : Nat} {a b : Expr ζ ℓ n} (h : eqR a b = true) : a = b := exprEqRB_sound 1000 h

/-- Induction along a finite family. -/
theorem ltFin {k : Nat} {P : Fin k → Prop} (f : ∀ i, (∀ j, j < i → P j) → P i) : ∀ i, P i := by
  intro i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | _ m ih => exact f i fun j hj => ih j.val (hi ▸ hj) j rfl

/-- **The answers of the calls are judgements.** -/
structure Sound (E : Env ζ) (R : Rc ζ ℓ) : Prop where
  whC : ∀ {n : Nat} {e e' : Expr ζ ℓ n}, R.whC e = some e' → E ⊢ e ⤳* e'
  wh : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e e' : Expr ζ ℓ n}, E[Γ] ⊢ ok → R.wh Γ e = some e' →
    ∀ {t}, E[Γ] ⊢ e : t → E[Γ] ⊢ e ≡ e' : t
  inf : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}, E[Γ] ⊢ ok → R.inf Γ e = some t → E[Γ] ⊢ e : t
  ity : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}, E[Γ] ⊢ ok → (∃ u, E[Γ] ⊢ e : u) →
    R.ity Γ e = some t → E[Γ] ⊢ e : t
  teq : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t u : Expr ζ ℓ n}, E[Γ] ⊢ ok → E[Γ] ⊢ t typ → E[Γ] ⊢ u typ →
    R.teq Γ t u = true → E[Γ] ⊢ t ≡ u typ
  deq : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t a b : Expr ζ ℓ n}, E[Γ] ⊢ ok → E[Γ] ⊢ a : t → E[Γ] ⊢ b : t →
    R.deq Γ t a b = true → E[Γ] ⊢ a ≡ b : t
  neq : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n}, E[Γ] ⊢ ok → (∃ u, E[Γ] ⊢ a : u) →
    (∃ u, E[Γ] ⊢ b : u) → R.neq Γ a b = some t → E[Γ] ⊢ a ≡ b : t

theorem Sound.bot : Sound E (Rc.bot : Rc ζ ℓ) := by
  constructor <;> simp [Rc.bot]

section
variable (hE : EnvWF E) {R : Rc ζ ℓ} (hR : Sound E R) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
include hR

theorem sortOf_ok (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} {l : Level ℓ} (h : E[Γ] ⊢ e : t)
    (hs : sortOf? R Γ t = some l) : E[Γ] ⊢ e : .sort l := by
  unfold sortOf? at hs
  split at hs
  · cases hs; exact h
  · split at hs
    · rename_i l' hw
      cases hs
      have ⟨_, hu⟩ := h.regular
      exact (TypeEq.ofDefEq (hR.wh hΓ hw hu)).conv h
    · cases hs

theorem pi_ok (hΓ : E[Γ] ⊢ ok) {e t a : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)} (h : E[Γ] ⊢ e : t)
    (hs : pi? R Γ t = some (a, b)) : E[Γ] ⊢ e : .forallE a b := by
  unfold pi? at hs
  split at hs
  · cases hs; exact h
  · split at hs
    · rename_i a' b' hw
      cases hs
      have ⟨_, hu⟩ := h.regular
      exact (TypeEq.ofDefEq (hR.wh hΓ hw hu)).conv h
    · cases hs

theorem srt_ok (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n} {l : Level ℓ} (ht : E[Γ] ⊢ t typ)
    (hs : srt R Γ t = some l) : E[Γ] ⊢ t : .sort l := by
  unfold srt at hs
  split at hs
  · rename_i u hu
    have ⟨_, h⟩ := ht
    exact sortOf_ok hR hΓ (hR.ity hΓ ⟨_, h⟩ hu) hs
  · cases hs

theorem chk_ok (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} (ht : E[Γ] ⊢ t typ) (h : chkS R Γ e t = true) :
    E[Γ] ⊢ e : t := by
  unfold chkS at h
  split at h
  · rename_i u hu
    have he := hR.inf hΓ hu
    exact (hR.teq hΓ he.regular ht h).conv he
  · cases h

theorem isTy_ok (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n} {l : Level ℓ} (h : isTy R Γ t = some l) :
    E[Γ] ⊢ t : .sort l := by
  unfold isTy at h
  split at h
  · rename_i u hu
    exact sortOf_ok hR hΓ (hR.inf hΓ hu) h
  · cases h

/-- Reduction. -/
theorem whCS_ok {st : List Nat} {e e' : Expr ζ ℓ n} (h : whCS (Tab.std E) st R e = some e') :
    E ⊢ e ⤳* e' := by
  unfold whCS at h
  split at h
  · rename_i f a
    split at h
    · rename_i t b hf
      exact (WHRedS.frame (.app a) (hR.whC hf)).trans
        ((Relation.ReflTransGen.single .beta).trans (hR.whC h))
    · rename_i f' _ hf
      cases h
      exact WHRedS.frame (.app a) (hR.whC hf)
    · cases h
  · rename_i nl η ls
    split at h
    · cases h; exact .refl
    · rw [cl_eq] at h
      exact (Relation.ReflTransGen.single .delta).trans (hR.whC h)
  · rename_i ι η s ls l ps ms mins is maj
    split at h
    · rename_i maj' hm
      have h1 := WHRedS.frame (.recr η s ls l ps ms mins is) (hR.whC hm)
      split at h
      · rename_i e₂ hi
        refine h1.trans (Relation.ReflTransGen.trans (.single ?_) (hR.whC h))
        unfold iota? at hi
        split at hi
        · split at hi
          · rename_i ι₂ η₂ s₂ c _ _ fds recFds hh
            obtain ⟨hs, he⟩ := hidx_inj _ _ hh
            injection hs with hs
            subst hs
            cases eq_of_heq he
            simp only at hi
            split at hi
            · rename_i hs
              subst hs
              cases hi
              exact .iota
            · cases hi
          · cases hi
        · cases hi
      · cases h
        exact h1
    · cases h
  · rename_i t v b
    exact (Relation.ReflTransGen.single .zeta).trans (hR.whC h)
  · cases h; exact .refl

include hE

omit hR in
theorem const_typed {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level ℓ) :
    E[Γ] ⊢ .const η ls : cl ((Tab.std E).ct η){ls} := by
  rw [cl_eq]
  have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
  exact .constDF htype

/-- Typing. -/
theorem infS_ok (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} (h : infS (Tab.std E) R Γ e = some t) :
    E[Γ] ⊢ e : t := by
  unfold infS at h
  split at h
  · cases h; exact hΓ.var _
  · cases h; exact .sortDF
  · cases h; exact const_typed hE _ _
  · rename_i ι η s ls ps is
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, allFin_iff] at hc
      have hB := (hE.entryWF η).block
      have hps := ltFin fun p hlt => chk_ok hR hΓ (Inductive.paramType_isType hB p hlt) (hc.1 p)
      have his := ltFin fun i hlt =>
        chk_ok hR hΓ (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt) (hc.2 i)
      exact .indDF hps his
    · cases h
  · rename_i ι η s c ls ps fds recFds
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, allFin_iff] at hc
      have hB := (hE.entryWF η).block
      have hps := ltFin fun p hlt => chk_ok hR hΓ (Inductive.paramType_isType hB p hlt) (hc.1 p)
      have hfds := ltFin fun f hlt => chk_ok hR hΓ
        ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps hlt).left⟩ (hc.2.1 f)
      have hrec := fun f => chk_ok hR hΓ ((hB.ctors s c).recursiveFieldExpr rfl f hΓ hps hfds) (hc.2.2 f)
      exact .ctorDF hps hfds hrec
        (fun f => (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps (fun g _ => hfds g))
        (fun f => ((hB.ctors s c).recursiveFieldExpr_congr hB.params rfl f hps hfds).choose_spec)
        ((hE.entryWF η).ctorType s c hps hfds)
    · cases h
  · rename_i ι η s ls l ps ms mins is maj
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, allFin_iff, decide_eq_true_eq] at hc
      obtain ⟨hrec, hp, hm, hmi, hi, hj⟩ := hc
      have hB := (hE.entryWF η).block
      have hps := ltFin fun p hlt => chk_ok hR hΓ (Inductive.paramType_isType hB p hlt) (hp p)
      have hms := fun t => chk_ok hR hΓ (Inductive.motiveType_congr hB hps).left (hm t)
      have hmins := fun t c => chk_ok hR hΓ (Inductive.caseFnType_congr hB hps hms).left (hmi t c)
      have his := ltFin fun i hlt =>
        chk_ok hR hΓ (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt) (hi i)
      have hmaj := chk_ok hR hΓ ⟨_, .indDF hps his⟩ hj
      exact .recrDF hrec hps hms hmins his hmaj (hB.motiveResult_congr hΓ hps hms his hmaj)
    · cases h
  · rename_i f a
    split at h
    · rename_i tf hf
      split at h
      · rename_i t t' hpi
        split at h
        · rename_i hc
          cases h
          have hp := pi_ok hR hΓ (hR.inf hΓ hf) hpi
          have ⟨_, hty⟩ := hp.regular
          have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
          have ha := chk_ok hR hΓ ⟨_, ht⟩ hc
          exact .appDF ht ht' hp ha (ht'.inst_congr ha)
        · cases h
      · cases h
    · cases h
  · rename_i t b
    split at h
    · rename_i l ht
      split at h
      · rename_i tb hb
        cases h
        have ht := isTy_ok hR hΓ ht
        have hb := hR.inf (hΓ.snoc ⟨_, ht⟩) hb
        have ⟨_, ht'⟩ := hb.regular
        exact .lamDF ht ht' ht' hb hb
      · cases h
    · cases h
  · rename_i t t'
    split at h
    · rename_i l ht
      split at h
      · rename_i l₁ ht'
        cases h
        have ht := isTy_ok hR hΓ ht
        have ht' := isTy_ok hR (hΓ.snoc ⟨_, ht⟩) ht'
        exact .forallEDF ht ht' ht'
      · cases h
    · cases h
  · rename_i t v b
    split at h
    · rename_i l ht
      split at h
      · rename_i hv
        have ht := isTy_ok hR hΓ ht
        have hv := chk_ok hR hΓ ⟨_, ht⟩ hv
        have hb := hR.inf hΓ h
        have ⟨_, hr⟩ := hb.regular
        exact (Defeq.zeta ht hv hr hb).left
      · cases h
    · cases h
  · cases h

/-- The type of a typed term. -/
theorem ityS_ok (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n} (he : ∃ u, E[Γ] ⊢ e : u)
    (h : ityS (Tab.std E) R Γ e = some t) : E[Γ] ⊢ e : t := by
  unfold ityS at h
  split at h
  · cases h; exact hΓ.var _
  · cases h; exact .sortDF
  · cases h; exact const_typed hE _ _
  · cases h; exact UniqTyFrom.typed UniqTyFrom.ind he
  · cases h; exact UniqTyFrom.typed UniqTyFrom.ctor he
  · cases h; exact UniqTyFrom.typed UniqTyFrom.recr he
  · rename_i f a
    split at h
    · rename_i tf hf
      split at h
      · rename_i t₁ t' hpi
        cases h
        have ⟨_, h⟩ := he
        have ⟨_, _, hf', ha, _⟩ := h.app_inv
        have hp := pi_ok hR hΓ (hR.ity hΓ ⟨_, hf'⟩ hf) hpi
        have ⟨hdom, _, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf' hp)
        exact UniqTyFrom.typed (UniqTyFrom.app rfl hE hΓ (fun h => Defeq.uniqTy hE hΓ hp h)
          (hdom.conv ha)) he
      · cases h
    · cases h
  · rename_i t₁ b
    split at h
    · rename_i tb hb
      cases h
      have ⟨_, h⟩ := he
      have ⟨_, ht, hb', _⟩ := h.lam_inv
      have hb := hR.ity (hΓ.snoc ht) ⟨_, hb'⟩ hb
      have ⟨_, ht⟩ := ht
      have ⟨_, htb⟩ := hb.regular
      exact .lamDF ht htb htb hb hb
    · cases h
  · rename_i t₁ t'
    split at h
    · rename_i l ht
      split at h
      · rename_i l₁ ht'
        cases h
        have ⟨_, h⟩ := he
        have ⟨_, _, h1, h2, _⟩ := h.forallE_ty_inv
        have ht := srt_ok hR hΓ ⟨_, h1⟩ ht
        have ht' := srt_ok hR (hΓ.snoc ⟨_, ht⟩) ⟨_, h2⟩ ht'
        exact .forallEDF ht ht' ht'
      · cases h
    · cases h
  · rename_i t₁ v b
    have ⟨_, h'⟩ := he
    have ⟨_, ⟨_, ht⟩, hv, hb, _⟩ := h'.letE_inv
    have hb := hR.ity hΓ ⟨_, hb⟩ h
    have ⟨_, hr⟩ := hb.regular
    exact (Defeq.zeta ht hv hr hb).left
  · cases h

end

end Middle.Prim.Eq.PF
