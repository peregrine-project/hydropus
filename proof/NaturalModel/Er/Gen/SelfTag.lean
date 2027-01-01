import NaturalModel.Er.Gen.Self
import NaturalModel.Er.Gen.RecBlock
import EraseProof.BErase.CtorInv
import NaturalModel.Struct3.SK.GenDep
import NaturalModel.Norm.Norm2Flat

/-!
# A field of a matched variable is structurally smaller

`SubT.params`: the relation `SubT` at definitionally equal parameters. `Sm_field`: if the major premise of a match has
the tag `top` or `lt`, then a recursive field of the same type that is no function has the tag `lt` in the branch.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

section fields

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem wkF_subst {m n : Nat} (σ : Subst ζ 0 m n) (e : Expr ζ 0 m) :
    e.subst (fun v => wkF s c (σ v)) = wkF s c (e.subst σ) := by
  unfold wkF
  rw [subst_wkN (fun v => (σ v).wkN _), subst_wkN]

theorem wkF_eq {n : Nat} (e : Expr ζ 0 n) : wkF s c e = e.subst fun v => wkF s c (.var v) := by
  rw [wkF_subst (s := s) (c := c) (fun v => .var v)]
  exact congrArg _ (Expr.subst_id e).symm

end fields

/-! ## Telescopes of length `0` -/

theorem apps0 {ℓ n k : Nat} (hk : k = 0) (e : Expr ζ ℓ n) (ts : Fin k → Expr ζ ℓ n) : e.apps ts = e := by
  subst hk; simp

theorem substWF_tele0 {ℓ a k m : Nat} {ls : Fin ℓ → Level 0} {Γ₀ : Ctx ζ ℓ 0 a} {Θ : Ctx ζ ℓ a (a + k)} (hk : k = 0)
    {Δ : Ctx ζ 0 0 m} {σ : Subst ζ 0 a m} {ts : Fin k → Expr ζ 0 m} (h : SubstWF E Γ₀{ls} Δ σ) :
    SubstWF E (Γ₀ ++ Θ){ls} Δ (Fin.append σ ts) := by
  subst hk
  rw [show Θ = .nil from eq_of_heq (Tele.heq_nil Θ le_rfl)]
  have e : (Fin.append σ ts : Fin (a + 0) → Expr ζ 0 m) = σ := by
    funext v
    exact Fin.append_left σ ts v
  rw [e]
  exact h

section subT

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}

/-- Another greater term. -/
theorem SubT.convR {x : IxTm ζ ι n} {s : Fin ι.nsorts} {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {t t' : Expr ζ 0 n}
    (hi : ∀ i, CvG E Γ G (is' i) (is i)) (ht : CvG E Γ G t' t) (h : SubT E Γ G η ls ps x (⟨s, is⟩, t)) :
    SubT E Γ G η ls ps x (⟨s, is'⟩, t') := by
  generalize hy : ((⟨s, is⟩, t) : IxTm ζ ι n) = y at h
  induction h with
  | step c fds recFds f ts T l h1 h2 h3 h4 h5 h6 h7 =>
    subst hy
    exact .step (y := (⟨s, is'⟩, t')) c fds recFds f ts T l h1 h2 h3 (.trans ht h4) h5 h6 fun i => .trans (hi i) (h7 i)
  | conv h1 h2 _ ih => exact .conv h1 h2 (ih hy)
  | trans h1 _ _ ih₂ => exact .trans h1 (ih₂ hy)

theorem SubT.typedR {x y : IxTm ζ ι n} (h : SubT E Γ G η ls ps x y) : Typed E Γ y.2 := by
  induction h with
  | step _ _ _ _ _ _ _ _ _ _ h4 => exact h4.typed.1
  | conv _ _ _ ih => exact ih
  | trans _ _ _ ih₂ => exact ih₂

/-- **Definitionally equal parameters.** -/
theorem SubT.params (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ps' : Fin ι.nparams → Expr ζ 0 n}
    (hp : ∀ p, ∃ t, E[Γ] ⊢ ps p ≡ ps' p : t) {x y : IxTm ζ ι n} (h : SubT E Γ G η ls ps x y) (hx : Typed E Γ x.2) :
    SubT E Γ G η ls ps' x y := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  induction h with
  | @step y c fds recFds f ts T l h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨hps, hfds, hrec⟩ := Defeq.ctor_typed hE h1
    have hpe : ∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType ls ps p := fun p =>
      Defeq.retype hE hΓ (hp p).choose_spec (hps p)
    have hn := Defeq.retype hE hΓ (DCong.ctor_defeq hE hpe hfds hrec) h1
    have hpar : E[(E.get η).block.params] ⊢ ok := by
      simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
    have hord : E[(E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele] ⊢ ok :=
      TeleWF.appendCtxWF ((hB.ctors y.1.1 c).ordinaryTeleAux _ _) hpar
    have hrecT : E[(E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele ++
        (((E.get η).block.ctors y.1.1 c).recursive f).tele] ⊢ ok := SK.Block.fieldTele_ok hB y.1.1 c f
    have e5 : E[Γ] ⊢ (Fin.append ps fds) ≡ (Fin.append ps' fds) ⊣ ((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele){ls} := by
      intro v
      have hv := h5 v
      refine Fin.addCases (fun v hv => ?_) (fun v hv => ?_) v hv
      · refine Defeq.retype hE hΓ (t₁ := (hp v).choose) ?_ hv
        rw [Fin.append_left, Fin.append_left]; exact (hp v).choose_spec
      · have e : Fin.append ps' fds (Fin.natAdd _ v) = Fin.append ps fds (Fin.natAdd _ v) := by
          rw [Fin.append_right, Fin.append_right]
        rw [e]; exact hv
    have e6 : E[Γ] ⊢ (Fin.append (Fin.append ps fds) ts) ≡ (Fin.append (Fin.append ps' fds) ts) ⊣
        ((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele ++
          (((E.get η).block.ctors y.1.1 c).recursive f).tele){ls} := by
      intro v
      have hv := h6 v
      refine Fin.addCases (fun v hv => ?_) (fun v hv => ?_) v hv
      · refine Defeq.retype hE hΓ (t₁ := ((Ctx.get v (((E.get η).block.params ++
            ((E.get η).block.ctors y.1.1 c).ordinaryTele){ls})).subst (Fin.append ps fds))) ?_ hv
        rw [Fin.append_left, Fin.append_left]; exact e5 v
      · have e : Fin.append (Fin.append ps' fds) ts (Fin.natAdd _ v) = Fin.append (Fin.append ps fds) ts (Fin.natAdd _ v) := by
          rw [Fin.append_right, Fin.append_right]
        rw [e]; exact hv
    have ho5 := CtxWF.instLevel ls hord
    have ho6 := CtxWF.instLevel ls hrecT
    exact .conv (fun i => .defeq (Defeq.substitution_congr ho6 e6
        ((((hB.ctors y.1.1 c).recursive f).indices i).instLevel ls))) (.defeq hx.choose_spec)
      (.step (y := y) c fds recFds f ts T l hn.symm.left h2 h3 (.trans h4 (.defeq hn)) (SK.SubstEq.toRight ho5 e5)
        (SK.SubstEq.toRight ho6 e6) fun i => .trans (h7 i) (.defeq ((hB.ctors y.1.1 c).targetIndex_congr hB.params i hpe hfds)))  | conv h1 h2 _ ih => exact .conv h1 h2 (ih h2.typed.2)
  | trans h1 _ ih₁ ih₂ => exact .trans (ih₁ hx) (ih₂ h1.typedR)

end subT

/-- A telescope of length `0`. -/
theorem pi0 {ℓ n k : Nat} (hk : k = 0) (Θ : Ctx ζ ℓ n (n + k)) (T : Expr ζ ℓ (n + k)) (ts : Fin k → Expr ζ ℓ n) :
    Θ.pi T = T.subst (Fin.append Subst.id ts) := by
  subst hk
  rw [show Θ = .nil from eq_of_heq (Tele.heq_nil Θ le_rfl)]
  have e : (Fin.append Subst.id ts : Fin (n + 0) → Expr ζ ℓ n) = Subst.id := by
    funext v
    exact Fin.append_left _ ts v
  rw [e, Expr.subst_id]
  rfl

/-- The type of a recursive field that is no function. -/
theorem instTy0 {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (f : Fin (ι.ctors s c).nrecFields) (har : (ι.ctors s c).recursiveArity f = 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (σ : Subst ζ 0 (ι.nparams + (ι.ctors s c).nfields) n)
    (ts : Fin ((ι.ctors s c).recursiveArity f) → Expr ζ 0 n) :
    (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps σ =
      .ind η ((ι.ctors s c).recursiveTarget f) ls ps fun i =>
        (((((E.get η).block.ctors s c).recursive f).indices i){ls}).subst (Fin.append σ ts) := by
  unfold RecField.instantiatedType
  rw [pi0 har _ _ ts]
  show Expr.ind η _ ls (fun p => ((ps p).wkN _).subst _) (fun i => (RecField.instantiatedIndices _ ls σ i).subst _) = _
  congr 1
  · funext p
    rw [Expr.wkN_subst_append, Expr.subst_id]
  · funext i
    unfold RecField.instantiatedIndices
    rw [Expr.subst_subst, NaturalModel.Norm.liftN_comp_append]

/-! ## A field in a branch -/

/-- **A recursive field that is no function is smaller than the argument on which the recursion runs**, if the major
premise is not greater. The field may have another type of the inductive block. -/
theorem Sm_field (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {r : Rc ζ} {G : Guards ζ n}
    {cur : Subst ζ 0 (0 + r.K r.o) n} {g : Tag} (hg : g ≠ .no) {maj : Expr ζ 0 n} (h : r.Sm E Γ G cur g maj)
    {s : Fin r.ι.nsorts} {ls : Fin r.ι.nlevels → Level 0} {ps : Fin r.ι.nparams → Expr ζ 0 n}
    {is : Fin (r.ι.nindices s) → Expr ζ 0 n} (hmaj : E[Γ] ⊢ maj : .ind r.ηi s ls ps is)
    (hd : ∀ l, E[Γ] ⊢ .ind r.ηi s ls ps is : .sort l → l.eval ν0 ≠ 0) (c : Fin (r.ι.nctors s))
    (f : Fin (r.ι.ctors s c).nrecFields) (har : (r.ι.ctors s c).recursiveArity f = 0) :
    r.Sm E (Γ ++ ((E.get r.ηi).block.ctors s c).fieldTele r.ηi ls ps)
      ((wkF s c maj, fieldNode r.ηi s c ls ps) :: (indexGuards E r.ηi s c ls ps is ++
        G.map fun q => (wkF s c q.1, wkF s c q.2)))
      (fun a => wkF s c (cur a)) .lt ((r.ι.ctors s c).fieldRecursive f) := by
  have hB : InductiveWF E (E.get r.ηi).block := (hE.entryWF r.ηi).block
  obtain ⟨li, hli⟩ := hmaj.regular
  obtain ⟨hps, his⟩ := Defeq.ind_typed hE hli
  intro p Δ τ G' hΔ hτ hG
  let σ : Subst ζ 0 n p := fun v => (wkF s c (.var v)).subst τ
  have eσ : ∀ e : Expr ζ 0 n, (wkF s c e).subst τ = e.subst σ := fun e => by
    rw [wkF_eq, Expr.subst_subst]
  have hσ : SubstWF E Γ Δ σ := fun v => by
    have := (wk2_typed (Δ₁ := ((E.get r.ηi).block.ctors s c).ordinaryFieldTele r.ηi ls ps) (hΓ.var v)).substitution hτ
    exact (eσ _) ▸ this
  have h0 := h _ _ σ G' hΔ hσ fun q hq => by
    have := hG (wkF s c q.1, wkF s c q.2) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)))
    simpa only [eσ] using this
  have hmajΔ := hmaj.substitution hσ
  have hfo := fun x => (hB.ctors s c).fieldOrdinary (η := r.ηi) (Γ := Γ) (ls := ls) x hps
  have hpp := fun q => CtorWF.fieldParams ((E.get r.ηi).block.ctors s c) q hps
  have eapp : Subst.comp (Fin.append ((r.ι.ctors s c).fieldParams ps) (r.ι.ctors s c).fieldOrdinary) τ =
      (Fin.append (fun q => (wkF s c (ps q)).subst τ) fun x => ((r.ι.ctors s c).fieldOrdinary x).subst τ) := by
    funext v
    refine Fin.addCases (fun v => ?_) (fun v => ?_) v
    · simp only [Subst.comp, Fin.append_left]; rfl
    · simp only [Subst.comp, Fin.append_right]
  have hσ₀ : SubstWF E (((E.get r.ηi).block.params ++ ((E.get r.ηi).block.ctors s c).ordinaryTele){ls}) Δ
      (Fin.append (fun q => (wkF s c (ps q)).subst τ) fun x => ((r.ι.ctors s c).fieldOrdinary x).subst τ) := by
    intro v
    have := (Ctor.forall_ordinarySubst (motive := fun e₁ _ T =>
      E[Γ ++ ((E.get r.ηi).block.ctors s c).fieldTele r.ηi ls ps] ⊢ e₁ ≡ e₁ : T)
        (ps₂ := (r.ι.ctors s c).fieldParams ps)
        (fds₂ := (r.ι.ctors s c).fieldOrdinary) le_rfl hpp hfo v).substitution hτ
    rw [Expr.subst_subst] at this
    rw [← eapp]
    exact this
  have ts : Fin ((r.ι.ctors s c).recursiveArity f) → Expr ζ 0 p := fun a => absurd a.isLt (by omega)
  have key := (subT_field (G := G.map fun q => (wkF s c q.1, wkF s c q.2)) hE hΓ c hmaj hd hτ f ts
    (substWF_tele0 har hσ₀)).mono (G' := G') fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact hG q' hq'
  rw [apps0 har] at key
  have hfr := ((hB.ctors s c).fieldRecursive (η := r.ηi) (ls := ls) f hΓ hps).substitution hτ
  change E[Δ] ⊢ _ : (RecField.instantiatedType _ _ _ _ _).subst τ at hfr
  rw [RecField.instantiatedType_subst, instTy0 (E := E) r.ηi ls f har _ _ ts] at hfr
  rw [eapp] at hfr
  -- the sort `t` of the field and its indices
  generalize (fun i => (((((E.get r.ηi).block.ctors s c).recursive f).indices i){ls}).subst
    (Fin.append (Fin.append (fun q => (wkF s c (ps q)).subst τ) fun x => ((r.ι.ctors s c).fieldOrdinary x).subst τ) ts))
    = is₀ at key hfr
  generalize (r.ι.ctors s c).recursiveTarget f = t at is₀ key hfr
  rw [eσ] at key
  have hpq : (fun q => (wkF s c (ps q)).subst τ) = fun q => (ps q).subst σ := funext fun q => eσ _
  have hiq : (fun q => (wkF s c (is q)).subst τ) = fun q => (is q).subst σ := funext fun q => eσ _
  -- the type of the major premise is that of the argument of the recursion
  have fin : ∀ (s' : Fin r.ι.nsorts) (is' : Fin (r.ι.nindices s') → Expr ζ 0 p),
      E[Δ] ⊢ maj.subst σ : .ind r.ηi s' r.ls (fun p => (r.par r.o p).subst fun a => (cur a).subst σ) is' →
      ∃ is₁, (E[Δ] ⊢ ((r.ι.ctors s c).fieldRecursive f).subst τ :
        .ind r.ηi t r.ls (fun p => (r.par r.o p).subst fun a => (cur a).subst σ) is₁) ∧
        SubT E Δ G' r.ηi r.ls (fun p => (r.par r.o p).subst fun a => (cur a).subst σ)
          (⟨t, is₁⟩, ((r.ι.ctors s c).fieldRecursive f).subst τ) (⟨s', is'⟩, maj.subst σ) := by
    intro s' is' hT
    have hu := Defeq.uniqTy hE hΔ hmajΔ hT
    obtain ⟨-, -, hss⟩ := EraseProof.CtorInv.TypeEq.ind_model_head_eq hE hΔ hu
    obtain rfl := eq_of_heq hss
    obtain ⟨l, hl⟩ := hu.sort_uniq hE hΔ
    obtain ⟨rfl, h1, h2⟩ := Defeq.ind_model_inv hE hΔ hl
    have hfr' : E[Δ] ⊢ ((r.ι.ctors s c).fieldRecursive f).subst τ :
        .ind r.ηi t r.ls (fun q => (ps q).subst σ) is₀ := by rw [← hpq]; exact hfr
    rw [hpq, hiq] at key
    refine ⟨is₀, ?_, (key.params hE hΔ h1 ⟨_, hfr'⟩).convR (fun i => (CvG.defeq (h2 i).choose_spec).symm)
      (.defeq hT)⟩
    obtain ⟨l, hl⟩ := hfr'.regular
    obtain ⟨hp', hi'⟩ := Defeq.ind_typed hE hl
    exact (TypeEq.ofDefEq (Defeq.indDF (fun q => Defeq.retype hE hΔ (h1 q).choose_spec (hp' q)) hi')).conv hfr'
  have hcur : (fun a => (wkF s c (cur a)).subst τ) = fun a => (cur a).subst σ := funext fun q => eσ _
  rw [hcur]
  cases g with
  | no => exact absurd rfl hg
  | top =>
    obtain ⟨is', hT, hi, hm⟩ := h0
    obtain ⟨is₁, h1, h2⟩ := fin _ is' hT
    exact ⟨t, is₁, h1, h2.convR (fun i => (hi i).symm) hm.symm⟩
  | lt =>
    obtain ⟨s', is', hT, hs⟩ := h0
    obtain ⟨is₁, h1, h2⟩ := fin s' is' hT
    exact ⟨t, is₁, h1, h2.trans hs⟩

end NaturalModel.E4.Gen
