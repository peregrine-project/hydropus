import NaturalModel.Norm.Norm2BinTy

/-!
# η for structures in the fundamental lemma

* `lam_apps_whred`: a λ over a telescope applied to arguments reduces, by β, to its body
  instantiated with the arguments (the reduction counterpart of Metalean's
  `Ctx.lam_applyFamily`).
* `projTerm_ctor_red`: a projection of a constructor reduces to the field (ι, then β).
* `eta_rel`: at a structure type, the η-expansion `rebuildTerm x` (the constructor applied to
  the projections of `x`) of an element `x` related to `x'` is related to `x'`. At a proposition
  this is `≡`; at a structure of a block of level other than `0` the projections of
  `rebuildTerm x` reduce to those of `x`, and the field relations are closed under weak-head
  expansion (`TyB2U.head`), by strong induction on the fields.
* `rebuildTerm_map_env`: `rebuildTerm` along an environment prefix map.

`etaStruct_valid` (`Norm2BinFund.lean`) lifts `eta_rel` to the validity of the rule.
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-- **β through a telescope.** -/
theorem lam_apps_whred {ℓ n k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {e : Expr ζ ℓ (n + k)}
    {xs : Fin k → Expr ζ ℓ n} :
    E ⊢ (Δ.lam e).apps xs ⤳ₓ* e.subst (Fin.append Subst.id xs) := by
  induction Δ using Tele.addInduction with
  | nil => simp; exact ReflTransGen.refl
  | snoc k Δ₀ t₁ ih =>
    rw [Expr.apps_last]
    have h1 := WHRedXS.frame (E := E) (K := .app (xs (Fin.last k))) trivial
      (ih (e := .lam t₁ e) (xs := fun i => xs i.castSucc))
    refine (show E ⊢ ((Ctx.lam e (Δ₀.snoc t₁)).apps fun i => xs i.castSucc).app (xs (Fin.last k))
      ⤳ₓ* _ from h1).trans ?_
    simp only [Frame.plug, Expr.subst]
    refine .single ?_
    have hb := WHRedX.beta (E := E) (t := t₁.subst (Fin.append Subst.id fun i => xs i.castSucc))
      (e' := e.subst (Subst.lift (Fin.append Subst.id fun i => xs i.castSucc))) (a := xs (Fin.last k))
    convert hb using 1
    simp [Expr.inst_subst_lift, Subst.extend, ← Fin.append_snoc, ← Fin.init_def]

/-- **The projection of a constructor reduces to the field** (ι, then β through the fields'
telescope). -/
theorem projTerm_ctor_red {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (hs : (E.get η).block.IsStructure s c)
    {ls ls₂ : Fin ι.nlevels → Level 0} {ps ps₂ : Fin ι.nparams → Expr ζ 0 n}
    (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n) (f : Fin (ι.ctors s c).nfields) :
    E ⊢ hs.projTerm η ls ps f (.ctor η s c ls₂ ps₂ fds hs.recursive) ⤳ₓ* fds f := by
  rw [Inductive.IsStructure.projTerm_eq_recr]
  refine (ReflTransGen.single .iota).trans ?_
  have hnr := Fin.eq_zero_of_isEmpty hs.no_recursive
  rw [Inductive.iotaRhs, hs.projectionCases_self, Expr.apps_eq_self_of_zero hnr,
    Expr.apps_eq_self_of_zero hnr]
  have := lam_apps_whred (E := E)
    (Δ := ((E.get η).block.ctors s c).ordinaryFieldTele η ls ps)
    (e := Expr.boundVars n (ι.ctors s c).nfields 0 f) (xs := fds)
  simp only [Expr.boundVars] at this
  simp at this
  exact this

/-- **η for structures in the relation**: at a structure type, the η-expansion of an element
related to `x'` is related to `x'`. -/
theorem eta_rel (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hs : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {is : Fin (ι.nindices s) → Expr ζ 0 n}
    {K : Nat} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (hT : TyB2 E K Γ (.ind η s ls ps is) P)
    {x x' : Expr ζ 0 n} (hd0 : E[Γ] ⊢ hs.rebuildTerm η ls ps x ≡ x : .ind η s ls ps is)
    (hx : P x x') : P (hs.rebuildTerm η ls ps x) x' := by
  have hx' := TyB2U.typed (by rw [TyB2_eq] at hT; exact hT) hx
  have his : is = hs.indices := hs.indices_eq is
  subst his
  have hreb := hd0.left
  have hd : E[Γ] ⊢ hs.rebuildTerm η ls ps x ≡ x' : .ind η s ls ps hs.indices := hd0.trans hx'
  rw [TyB2_eq] at hT
  cases hT with
  | prop _ hP => exact (hP _ _).2 hd
  | ne _ _ hT' he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hT'
    subst this; cases he
  | univ l' hl' _ hT' _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hT'
    cases this
  | pi PA PB _ _ hT' _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hT'
    cases this
  | ind PF hns _ _ hT' _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT'
    cases this
    exact (hns _ _ hs).elim
  | @struct _ _ _ _ _ _ c' _ _ _ _ hs' PF hps _ _ hT' hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT'
    cases this
    have hc : c' = c := hs.ctor_unique c'
    subst hc
    rw [hP] at hx ⊢
    refine ⟨hd, ?_⟩
    have ih0 : ∀ f fds, PreRel (PF Γ Ren.id) s c' fds fds f → ∀ {a b b' : Expr ζ 0 n},
        E ⊢ a ⤳ₓ* b → E[Γ] ⊢ a : fieldTy E η s c' ls ps fds f →
          PF Γ Ren.id s c' fds f b b' → PF Γ Ren.id s c' fds f a b' :=
      fun f fds pre a b b' hr ha hb => by
        have h := hF Γ Ren.id (TRen.id hΓ) f fds pre
        simp only [ren_id_eq] at h
        exact TyB2U.head hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
          (fun _ _ _ _ _ _ _ h hred ht => UnivB2.head hE h hred ht)
          (fun _ _ _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ _ _ h h' => h.trans hE h') h hΓ hr ha hb
    have hF0 : ∀ f fds, PreRel (PF Γ Ren.id) s c' fds fds f →
        TyB2U E K (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Γ (fieldTy E η s c' ls ps fds f)
          (PF Γ Ren.id s c' fds f) := fun f fds pre => by
      have := hF Γ Ren.id (TRen.id hΓ) f fds pre
      simpa only [ren_id_eq] using this
    have e := hresp Γ Ren.id (TRen.id hΓ)
    have hred : ∀ f, E ⊢ hs'.projTerm η ls ps f (hs.rebuildTerm η ls ps x) ⤳ₓ*
        hs'.projTerm η ls ps f x := fun f => projTerm_ctor_red hs' _ f
    have key : ∀ f, PF Γ Ren.id s c' (fun g => hs'.projTerm η ls ps g (hs.rebuildTerm η ls ps x)) f
          (hs'.projTerm η ls ps f (hs.rebuildTerm η ls ps x)) (hs'.projTerm η ls ps f x) ∧
        PF Γ Ren.id s c' (fun g => hs'.projTerm η ls ps g (hs.rebuildTerm η ls ps x)) f
          (hs'.projTerm η ls ps f (hs.rebuildTerm η ls ps x))
          (hs'.projTerm η ls ps f (hs.rebuildTerm η ls ps x)) := by
      refine fin_strong fun f ihf => ?_
      have pxx : PreRel (PF Γ Ren.id) s c' _ _ f := fun g hg => (ihf g hg).2
      have pxy : PreRel (PF Γ Ren.id) s c'
          (fun g => hs'.projTerm η ls ps g (hs.rebuildTerm η ls ps x))
          (fun g => hs'.projTerm η ls ps g x) f := fun g hg => (ihf g hg).1
      have hyy := (e f _ _ pxy _ _).2 (hx.2.1 f)
      have h1 := ih0 f _ pxx (hred f) (proj_facts hE hΓ hs' hps hreb f) hyy
      have hper := TyB2U.per hE (fun _ _ _ _ _ _ h => h.symm)
        (fun _ _ _ _ _ _ _ _ h h' => h.trans hE h') (hF0 f _ pxx) hΓ
      exact ⟨h1, hper.2 _ _ _ h1 (hper.1 _ _ h1)⟩
    refine ⟨fun f => (key f).2, fun f => ?_⟩
    have pxy : PreRel (PF Γ Ren.id) s c'
        (fun g => hs'.projTerm η ls ps g (hs.rebuildTerm η ls ps x))
        (fun g => hs'.projTerm η ls ps g x) f := fun g _ => (key g).1
    have pxx : PreRel (PF Γ Ren.id) s c' _ _ f := fun g _ => (key g).2
    exact ih0 f _ pxx (hred f) (proj_facts hE hΓ hs' hps hreb f)
      ((e f _ _ pxy _ _).2 (hx.2.2 f))

/-- `rebuildTerm` along an environment prefix map. -/
theorem rebuildTerm_map_env {E₁ E₂ : Σ ζ, Env ζ} (pre : E₁ ⟶ E₂) {ℓ n : Nat} {ι : IndSig}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {η : Head E₁.1 (.inductive ι)}
    (h : (E₁.2.get η).block.IsStructure s c) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr E₁.1 ℓ n) (maj : Expr E₁.1 ℓ n) :
    (h.rebuildTerm η ls ps maj).map pre.sigs =
      (Env.IsStructure.map pre h).rebuildTerm (η.map pre.sigs) ls
        (fun param => (ps param).map pre.sigs) (maj.map pre.sigs) := by
  rw [Inductive.IsStructure.rebuildTerm_map]
  generalize Env.IsStructure.map pre h = h'
  revert h'
  rw [Env.get_map, Entry.block_map]
  intro h'
  rfl

end NaturalModel.Norm
