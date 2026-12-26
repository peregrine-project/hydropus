import NaturalModel.Norm.Norm1Fund

/-!
# The glued predicate of the core and normal forms

* `SemSub.id`: the identity substitution of a well-formed context is semantic (each variable
  is reflected at its type, whose reducibility comes from the fundamental lemma on a shorter
  context).
* `Ne.neK`: a typed syntactic neutral is neutral at every typed renaming (the arguments are
  renormalized through the fundamental lemma and reify).
* `glueCore`: the instance of `Glue E` (`R Δ T t := E[Δ] ⊢ ok ∧ Red E Δ T t`), with
  `glueCore_fundamental`; `exists_nf_core`: every typed term of a well-formed context has a
  normal form, over core environments, from the open steps `NormCoreOpen E` and `DefRed E`.
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

section
variable {E : Env ζ} (hE : EnvWF E) (hC : CoreSigs ζ) (hO : NormCoreOpen E) (hD : DefRed E)
include hE hC hO hD

/-- The identity substitution of a well-formed context is semantic. -/
theorem SemSub.id {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) : SemSub E Γ Γ Subst.id := by
  induction hΓ with
  | nil => exact ⟨.nil, fun v => v.elim0⟩
  | @snoc n Γ A hΓ' hA ih =>
    have hok : E[Γ.snoc A] ⊢ ok := hΓ'.snoc hA
    have hw := TRen.wk (E := E) (Δ := Γ) (A := A) hok
    have hs := ih.mono hw
    obtain ⟨u, hu⟩ := hA
    have hred := (fund hE hC hO hD hu _ _ hs).1
    have hAw : A.subst (Subst.id.comp (renS (Ren.wkFrom n))) = A.wk := by
      rw [← ren_subst, Expr.subst_id, ren_wkFrom]
    rw [hAw] at hred
    obtain ⟨P, hP⟩ := Red.sort_ty hE hO hred hok
    have hNe : NeK E (Γ.snoc A) A.wk (.var (Fin.last n)) := by
      have h0 : NeK E (Γ.snoc A) (Ctx.get (Fin.last n) (Γ.snoc A)) (.var (Fin.last n)) := NeK.var _
      rwa [Ctx.get_last] at h0
    have hx : Red E (Γ.snoc A) (A.subst (Subst.id.comp (renS (Ren.wkFrom n))))
        (.var (Fin.last n)) := by
      rw [hAw]
      exact ⟨_, P, hP, (Ty.reflect_reify hE _ hP hok).1 _ hNe, hNe.typed hok⟩
    have hext := hs.extend hx
    have hid : (Subst.id.comp (renS (Ren.wkFrom n))).extend (.var (Fin.last n)) =
        (Subst.id : Subst ζ 0 (n + 1) (n + 1)) := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.id]
      | cast v => simp [Subst.id, renS, Ren.wkFrom]
    rwa [hid] at hext

/-- Elements of a well-formed context's typed terms. -/
theorem red_of_typed {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t T : Expr ζ 0 n}
    (ht : E[Γ] ⊢ t : T) : Red E Γ T t := by
  have h := (fund hE hC hO hD ht Γ Subst.id (SemSub.id hE hC hO hD hΓ)).1
  simpa using h

/-- A typed syntactic neutral is neutral at every typed renaming. -/
theorem Ne.neK : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n}, Ne E Γ e T →
    E[Γ] ⊢ ok → (∃ T', E[Γ] ⊢ e : T') → NeK E Γ T e
  | _, _, _, _, .var v, _, _ => NeK.var v
  | _, _, _, _, .opaque η ls, _, _ => NeK.opaque hE η ls
  | _, Γ, _, _, .app (a := a) (A := A) hf _, hΓ, ⟨_, hT'⟩ => by
    obtain ⟨t₁, t', hf', ha', _⟩ := Defeq.app_inv hT'
    have hfK := Ne.neK hf hΓ ⟨_, hf'⟩
    have hft := hfK.typed hΓ
    obtain ⟨hdom, _, -⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf' hft)
    have haA : E[Γ] ⊢ a : A := hdom.conv ha'
    obtain ⟨K, P, hTy, hP, _⟩ := red_of_typed hE hC hO hD hΓ haA
    exact hfK.app ((Ty.reflect_reify hE _ hTy hΓ).2.1 a hP)
  | _, _, _, _, .recr (η := η) .., _, _ => (hC.not_ind η).elim
  | _, _, _, _, .proj (η := η) .., _, _ => (hC.not_ind η).elim
  | _, _, _, _, .recrP (η := η) .., _, _ => (hC.not_ind η).elim
  | _, _, _, _, .conv h hAA, hΓ, he => (Ne.neK h hΓ he).convTy (.ofDefEq hAA)

/-- The glued predicate of the core: elements of reducible types in well-formed contexts. -/
def glueCore : Glue E where
  R Δ T t := E[Δ] ⊢ ok ∧ Red E Δ T t
  typed h := h.2.typed
  sat h d := ⟨h.1, h.2.sat hE h.1 d⟩
  satTy h d := ⟨h.1, h.2.satTy hE h.1 (.ofDefEq d)⟩
  mono h hρ := ⟨hρ.wf, h.2.mono hρ⟩
  reflect hΔ hT hNe he := by
    refine ⟨hΔ, ?_⟩
    obtain ⟨P, hP⟩ := Red.sort_ty hE hO (red_of_typed hE hC hO hD hΔ hT) hΔ
    exact ⟨_, P, hP, (Ty.reflect_reify hE _ hP hΔ).1 _ (hNe.neK hE hC hO hD hΔ ⟨_, he⟩), he⟩
  reify h := by
    obtain ⟨hΔ, K, P, hTy, hP, _⟩ := h
    have := (Ty.reflect_reify hE _ hTy hΔ).2.1 _ hP _ Ren.id (TRen.id hΔ)
    simpa using this

/-- The fundamental lemma of the glued predicate of the core. -/
theorem glueCore_fundamental : (glueCore hE hC hO hD).Fundamental :=
  fun _ _ _ hΓ ht => ⟨hΓ, red_of_typed hE hC hO hD hΓ ht⟩

/-- Existence of normal forms over core environments, from the open steps. -/
theorem exists_nf_core {n : Nat} (Γ : Ctx ζ 0 0 n) (A t : Expr ζ 0 n) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ t : A) : ∃ v, Nf E Γ v A ∧ E[Γ] ⊢ t ≡ v : A :=
  (glueCore hE hC hO hD).normalize (glueCore_fundamental hE hC hO hD) hΓ ht

end

end NaturalModel.Norm
