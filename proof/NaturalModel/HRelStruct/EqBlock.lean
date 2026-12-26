import NaturalModel.HRelStruct.HeadOK

/-!
# The relational rules of the `Eq` block

The relational `Eq` (`RelEqAtoms`, the identity on witnesses): at parameters
`(α, a)` and index `b` (triples: value in each model, witness), the relation of `Eq α a b` relates
the members of the two `Eq` types, with the canonical witness `∅`, exactly when the triples of `a`
and `b` coincide (`eqRelH`). The constructor `refl` has witness `∅`; the recursor has the witness
of its minor premise (`EqHeadH`).

`hindRulesAt_eq`: the relational rules of `HIndRulesAt` at an `Eq` head (formation, `refl`,
`Eq.rec`, `ι`, and `η`, vacuous), under

* `HeadSound` in each model (to read the values of the premises),
* `EqRecValid` in each model: the recursor of `Eq` at a type, a member of it and an equal index
  has the value of its minor premise (the semantic `ι` rule; `eqRecValid_of_blockOK` at
  Metalean's block interpretation),
* the value of `refl` is `none` in each model (`eqCtor_of_blockOK`),
* `PropFull M`: every relation between the members of two propositions with values in `{∅, {∅}}`
  is admissible (`parS_propFull`).

`eqValidH_of_eqHeadH`: the relational `Eq` satisfies `EqValidH`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁}
  {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M} {ν : Param ℓ → Nat}

/-! ## The relational `Eq` -/

open Classical in
/-- The relation of `Eq α a b`: the members of the two `Eq` types, related with the witness `∅`
exactly when the triples of `a` and `b` coincide. -/
noncomputable def eqRelH (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive Eq.sig)) (us : Fin 1 → Nat) (ps : Fin 2 → Trip M)
    (is : Fin 1 → Trip M) : ZFSet.{w} :=
  Aczel.lam (M.D₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    fun _ => Aczel.lam (M.D₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1)
      (fun i => (is i).2.1)))) fun _ => if ps 1 = is 0 then {∅} else ∅

variable (M H₁ H₂ HR) in
/-- The relational head semantics at an `Eq` head. -/
structure EqHeadH (η : Head ζ (.inductive Eq.sig)) : Prop where
  ind : ∀ us ps is, HR.ind η 0 us ps is = eqRelH M H₁ H₂ η us ps is
  ctor : ∀ us ps fds recFds, HR.ctor η 0 0 us ps fds recFds = ∅
  recr : ∀ us l ps ms mins is maj, HR.recr η 0 us l ps ms mins is maj = (mins 0 0).2.2

variable (H₁) in
/-- The recursor of `Eq` at a type, a member of it, and an equal index has the value of its minor
premise. -/
def EqRecValid {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Eq.sig)) :
    Prop :=
  ∀ us l ps ms mins is maj, (∃ c : N.U (us 0), ps 0 = N.tyVal ⟨us 0, c⟩) →
    N.Mem (ps 1) (N.decode (ps 0)) → ps 1 = is 0 → H.recr η 0 us l ps ms mins is maj = mins 0 0

variable (M) in
/-- Every relation between the members of two propositions with values in `{∅, {∅}}` is
admissible. -/
def PropFull : Prop :=
  ∀ (p₁ : M.M₁.U 0) (p₂ : M.M₂.U 0) (f : ZFSet.{w} → ZFSet.{w} → ZFSet.{w}),
    (∀ a₁ a₂, f a₁ a₂ ∈ truth) →
    (Aczel.lam (M.D₁ ⟨0, p₁⟩) fun a₁ => Aczel.lam (M.D₂ ⟨0, p₂⟩) fun a₂ => f a₁ a₂) ∈ M.U 0 p₁ p₂

theorem parS_propFull {T : WTower.{w}} {M₁ M₂ : StructModel.{w}} {code₁ : M₁.Obj → ZFSet.{w}}
    {code₂ : M₂.Obj → ZFSet.{w}}
    {inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y}
    {inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y} :
    PropFull (parS T M₁ M₂ code₁ code₂ inj₁ inj₂) := by
  intro p₁ p₂ f hf
  dsimp only [parS]
  unfold relSetW
  exact aczel_lam_mem_pi fun a₁ _ => aczel_lam_mem_pi fun a₂ _ => by rw [T.zero]; exact hf a₁ a₂

theorem ite_mem_truth (P : Prop) [Decidable P] : (if P then ({∅} : ZFSet.{w}) else ∅) ∈ truth := by
  split
  · exact mem_truth.2 (Or.inr rfl)
  · exact falsum_mem_truth

/-- The witnesses of the relational `Eq` at two members. -/
theorem witAt_eqRelH {η : Head ζ (.inductive Eq.sig)} {us : Fin 1 → Nat} {ps : Fin 2 → Trip M}
    {is : Fin 1 → Trip M} {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj}
    (h₁ : M.M₁.Mem x₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    (h₂ : M.M₂.Mem x₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1)))) :
    open Classical in
    M.witAt (eqRelH M H₁ H₂ η us ps is) x₁ x₂ = if ps 1 = is 0 then {∅} else ∅ := by
  rw [eqRelH, HModelS.witAt_lam _ _ _ _ _ _ (code_mem_codesOf h₁) (code_mem_codesOf h₂)]

/-! ## The rules -/

section Rules

variable {η : Head ζ (.inductive Eq.sig)} (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
  (HS₂ : HeadSound E M.M₂ H₂ ν) (heq : (E.get η).block = Eq.block) (hR : EqHeadH M H₁ H₂ HR η)

include hE HS₁ HS₂ heq hR in
/-- Formation. -/
theorem eqRule_ind (hF : PropFull M) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Eq.sig.nsorts}
    {ls : Fin Eq.sig.nlevels → Level ℓ} {ps₁ ps₂ : Fin Eq.sig.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (Eq.sig.nindices s) → Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (ihps : ∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p))
    (ihis : ∀ i, HSound E M H₁ H₂ HR ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) :
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort (E.get η).block.level{ls}) := by
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sI₁ := sound_aux hE HS₁ (Defeq.indDF hps his) hΓ γ₁ hγ₁
  have sI₂ := sound_aux hE HS₂ (Defeq.indDF hps his) hΓ γ₂ hγ₂
  refine ⟨?_, ?_⟩
  · rw [denH_ind, denH_ind]
    congr 1
    · funext p
      simp only [trip]
      rw [(sound_aux hE HS₁ (hps p) hΓ γ₁ hγ₁).1, (sound_aux hE HS₂ (hps p) hΓ γ₂ hγ₂).1,
        (ihps p γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]
    · funext i
      simp only [trip]
      rw [(sound_aux hE HS₁ (his i) hΓ γ₁ hγ₁).1, (sound_aux hE HS₂ (his i) hΓ γ₂ hγ₂).1,
        (ihis i γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]
  · have hlev : ((E.get η).block.level{ls}).eval ν = 0 := by rw [heq]; rfl
    have m₁ := sI₁.2
    have m₂ := sI₂.2
    rw [den_sort] at m₁ m₂
    have d₁ := decode_of_mem_sortVal m₁
    have d₂ := decode_of_mem_sortVal m₂
    rw [decode_sortVal] at m₁ m₂
    rw [denH_sort, HModelS.witAt_uR _ _ m₁ m₂, denH_ind, hR.ind]
    rw [den_ind] at d₁ d₂
    revert d₁ d₂
    generalize ((E.get η).block.level{ls}).eval ν = k at hlev ⊢
    subst hlev
    intro d₁ d₂
    rw [eqRelH]
    simp only [trip]
    rw [d₁, d₂, den_ind, den_ind]
    classical
    exact hF _ _ _ fun _ _ => ite_mem_truth _

theorem eq_targetIndex (heq : (E.get η).block = Eq.block) {n : Nat}
    {ls : Fin Eq.sig.nlevels → Level ℓ} (ps : Fin Eq.sig.nparams → Expr ζ ℓ n)
    (fds : Fin ((Eq.sig).ctors 0 0).nfields → Expr ζ ℓ n) :
    ((E.get η).block.ctors 0 0).targetIndex ls ps fds 0 = ps 1 := by
  rw [heq]
  rfl

include hE HS₁ HS₂ heq hR in
/-- The constructor `refl`. -/
theorem eqRule_ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Eq.sig.nsorts}
    {c : Fin (Eq.sig.nctors s)} {ls : Fin Eq.sig.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin Eq.sig.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (Eq.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (Eq.sig.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (Eq.sig.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (Eq.sig.ctors s c).nrecFields → Level ℓ} (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))
    (hrec : ∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))
    (hfl : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f))
    (hrl : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f :
        .sort (recFieldLevels f))
    (htg : E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls}) :
    HSound E M H₁ H₂ HR ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  classical
  obtain rfl := Fin.eq_zero s
  obtain rfl := Fin.eq_zero c
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sC₁ := sound_aux hE HS₁ (Defeq.ctorDF hps hfds hrec hfl hrl htg) hΓ γ₁ hγ₁
  have sC₂ := sound_aux hE HS₂ (Defeq.ctorDF hps hfds hrec hfl hrl htg) hΓ γ₂ hγ₂
  refine ⟨by rw [denH_ctor, denH_ctor, hR.ctor, hR.ctor], ?_⟩
  have m₁ := sC₁.2
  have m₂ := sC₂.2
  rw [den_ind] at m₁ m₂
  rw [denH_ctor, hR.ctor, denH_ind, hR.ind, witAt_eqRelH m₁ m₂]
  have ht : ∀ (i : Fin 1), ((E.get η).block.ctors 0 0).targetIndex ls ps₁ fds₁ i = ps₁ 1 := by
    intro i
    obtain rfl := Fin.eq_zero i
    exact eq_targetIndex heq ps₁ fds₁
  split
  · exact ZFSet.mem_singleton.2 rfl
  · next h => exact absurd (by simp only [trip, ht]) h

theorem eq_caseFnType (heq : (E.get η).block = Eq.block) {n : Nat}
    {ls : Fin Eq.sig.nlevels → Level ℓ} (ps : Fin Eq.sig.nparams → Expr ζ ℓ n)
    (ms : Fin Eq.sig.nsorts → Expr ζ ℓ n) :
    ∃ (F : Fin (Eq.sig.ctors 0 0).nfields → Expr ζ ℓ n)
      (R : Fin (Eq.sig.ctors 0 0).nrecFields → Expr ζ ℓ n),
      (E.get η).block.caseFnType η ls ps ms 0 0 =
        Inductive.motiveResult (ms 0) (fun _ : Fin 1 => ps 1) (.ctor η 0 0 ls ps F R) := by
  rw [heq]
  exact ⟨_, _, rfl⟩

theorem motiveResult_one {n : Nat} (m : Expr ζ ℓ n) (is : Fin 1 → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    Inductive.motiveResult m is maj = .app (.app m (is 0)) maj := rfl

include hE HS₁ HS₂ heq hR in
/-- The recursor `Eq.rec`: its witness is the minor premise's. -/
theorem eqRule_recr (hRec₁ : EqRecValid H₁ η) (hRec₂ : EqRecValid H₂ η)
    (hC₁ : ∀ us ps fds recFds, H₁.ctor η 0 0 us ps fds recFds = none)
    (hC₂ : ∀ us ps fds recFds, H₂.ctor η 0 0 us ps fds recFds = none)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Eq.sig.nsorts} {ls : Fin Eq.sig.nlevels → Level ℓ}
    {l : Level ℓ} {ps₁ ps₂ : Fin Eq.sig.nparams → Expr ζ ℓ n} {ms₁ ms₂ : Fin Eq.sig.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin Eq.sig.nsorts) → Fin (Eq.sig.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (Eq.sig.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁)
    (ihmins : ∀ t c, HSound E M H₁ H₂ HR ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c))
    (ihmaj : HSound E M H₁ H₂ HR ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁)) :
    HSound E M H₁ H₂ HR ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  refine ⟨?_, ?_⟩
  · rw [denH_recr, denH_recr, hR.recr, hR.recr]
    exact (ihmins 0 0 γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1
  rw [denH_recr, hR.recr]
  have hmin := (ihmins 0 0 γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  obtain ⟨F, R, hcf⟩ := eq_caseFnType heq (ls := ls) ps₁ ms₁
  rw [hcf] at hmin
  -- the major premise: a proof, related by the relational `Eq`
  have sM₁ := sound_aux hE HS₁ hmaj hΓ γ₁ hγ₁
  have sM₂ := sound_aux hE HS₂ hmaj hΓ γ₂ hγ₂
  have sI₁ := sound_aux hE HS₁ (Defeq.indDF hps his) hΓ γ₁ hγ₁
  have sI₂ := sound_aux hE HS₂ (Defeq.indDF hps his) hΓ γ₂ hγ₂
  have mm₁ := sM₁.2
  have mm₂ := sM₂.2
  rw [den_ind] at mm₁ mm₂
  have wm := (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [denH_ind, hR.ind, witAt_eqRelH mm₁ mm₂] at wm
  have htrip : trip E M H₁ H₂ ν Γ (ps₁ 1) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (ps₁ 1) γ₁ γ₂ ρ) =
      trip E M H₁ H₂ ν Γ (is₁ 0) γ₁ γ₂ (denH E M H₁ H₂ HR ν Γ (is₁ 0) γ₁ γ₂ ρ) := by
    by_contra hne
    simp only [hne, ↓reduceIte] at wm
    exact ZFSet.notMem_empty _ wm
  simp only [htrip, ↓reduceIte] at wm
  simp only [trip, Prod.mk.injEq] at htrip
  obtain ⟨e₁, e₂, eH⟩ := htrip
  -- the values of the major premise and of `refl` are proofs
  have lev : ((E.get η).block.level{ls}).eval ν = 0 := by rw [heq]; rfl
  have hj₁ : den E M.M₁ H₁ ν Γ maj₁ γ₁ = none := by
    have m := sI₁.2
    rw [den_sort] at m
    have d := decode_of_mem_sortVal m
    exact M.M₁.mem_of_zero (by rw [d]; exact lev) sM₁.2
  have hj₂ : den E M.M₂ H₂ ν Γ maj₁ γ₂ = none := by
    have m := sI₂.2
    rw [den_sort] at m
    have d := decode_of_mem_sortVal m
    exact M.M₂.mem_of_zero (by rw [d]; exact lev) sM₂.2
  have hw : denH E M H₁ H₂ HR ν Γ maj₁ γ₁ γ₂ ρ = ∅ := ZFSet.mem_singleton.1 wm
  -- the values of the recursor are the minor premise's
  -- the parameters: a type and a member of it
  have hp0 : E[Γ] ⊢ ps₁ 0 : .sort (ls 0) := by
    have := (hps 0).left; rwa [heq] at this
  have hp1 : E[Γ] ⊢ ps₁ 1 : ps₁ 0 := by
    have := (hps 1).left; rwa [heq] at this
  have pt₁ : ∃ c : M.M₁.U ((ls 0).eval ν), den E M.M₁ H₁ ν Γ (ps₁ 0) γ₁ =
      M.M₁.tyVal ⟨(ls 0).eval ν, c⟩ := by
    have m := (sound_aux hE HS₁ hp0 hΓ γ₁ hγ₁).2
    rw [den_sort] at m
    exact mem_sortVal_iff.1 m
  have pt₂ : ∃ c : M.M₂.U ((ls 0).eval ν), den E M.M₂ H₂ ν Γ (ps₁ 0) γ₂ =
      M.M₂.tyVal ⟨(ls 0).eval ν, c⟩ := by
    have m := (sound_aux hE HS₂ hp0 hΓ γ₂ hγ₂).2
    rw [den_sort] at m
    exact mem_sortVal_iff.1 m
  have pm₁ := (sound_aux hE HS₁ hp1 hΓ γ₁ hγ₁).2
  have pm₂ := (sound_aux hE HS₂ hp1 hΓ γ₂ hγ₂).2
  have r₁ : den E M.M₁ H₁ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₁ =
      den E M.M₁ H₁ ν Γ (mins₁ 0 0) γ₁ := by
    rw [den_recr]
    exact hRec₁ _ _ _ _ _ _ _ pt₁ pm₁ e₁
  have r₂ : den E M.M₂ H₂ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₂ =
      den E M.M₂ H₂ ν Γ (mins₁ 0 0) γ₂ := by
    rw [den_recr]
    exact hRec₂ _ _ _ _ _ _ _ pt₂ pm₂ e₂
  rw [r₁, r₂]
  convert hmin using 2
  rw [motiveResult_one, motiveResult_one, denH_app, denH_app, denH_app, denH_app, den_ctor,
    den_ctor, hC₁, hC₂, hj₁, hj₂, denH_ctor, hR.ctor, hw, e₁, e₂, eH]

theorem eq_iotaRhs (heq : (E.get η).block = Eq.block) {n : Nat}
    {ls : Fin Eq.sig.nlevels → Level ℓ} {u : Level ℓ} (ps : Fin Eq.sig.nparams → Expr ζ ℓ n)
    (ms : Fin Eq.sig.nsorts → Expr ζ ℓ n)
    (mins : (s : Fin Eq.sig.nsorts) → Fin (Eq.sig.nctors s) → Expr ζ ℓ n)
    (fds : Fin (Eq.sig.ctors 0 0).nfields → Expr ζ ℓ n)
    (recFds : Fin (Eq.sig.ctors 0 0).nrecFields → Expr ζ ℓ n) :
    (E.get η).block.iotaRhs η ls u ps ms mins 0 0 fds recFds = mins 0 0 := by
  rw [heq]
  rfl

include hE HS₁ HS₂ heq hR in
/-- `ι`. -/
theorem eqRule_iota {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Eq.sig.nsorts}
    {c : Fin (Eq.sig.nctors s)} {ls : Fin Eq.sig.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin Eq.sig.nparams → Expr ζ ℓ n} {ms : Fin Eq.sig.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin Eq.sig.nsorts) → Fin (Eq.sig.nctors s) → Expr ζ ℓ n}
    {fds : Fin (Eq.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (Eq.sig.ctors s c).nrecFields → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hra : (E.get η).block.LargeElim)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hmins : ∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c)
    (hfds : ∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
    (hrec : ∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))
    (hty : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u)
    (hl : E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds)
    (hr : E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds)
    (ihr : HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)) :
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) := by
  obtain rfl := Fin.eq_zero s
  obtain rfl := Fin.eq_zero c
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hd := Defeq.iota hra hps hms hmins hfds hrec hty hl hr
  have s₁ := sound_aux hE HS₁ hd hΓ γ₁ hγ₁
  have s₂ := sound_aux hE HS₂ hd hΓ γ₂ hγ₂
  have heqH : denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins 0 0 fds recFds)
      γ₁ γ₂ ρ = denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins 0 0 fds recFds)
      γ₁ γ₂ ρ := by
    rw [eq_iotaRhs heq]
    show denH E M H₁ H₂ HR ν Γ (.recr η 0 ls u ps ms mins _ _) γ₁ γ₂ ρ = _
    rw [denH_recr, hR.recr]
  refine ⟨heqH, ?_⟩
  rw [heqH, s₁.1, s₂.1]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

end Rules

/-- **The relational rules of the `Eq` block** (`Eq`). -/
theorem hindRulesAt_eq {η : Head ζ (.inductive Eq.sig)} (hE : EnvWF E)
    (HS₁ : HeadSound E M.M₁ H₁ ν) (HS₂ : HeadSound E M.M₂ H₂ ν)
    (heq : (E.get η).block = Eq.block) (hR : EqHeadH M H₁ H₂ HR η) (hF : PropFull M)
    (hRec₁ : EqRecValid H₁ η) (hRec₂ : EqRecValid H₂ η)
    (hC₁ : ∀ us ps fds recFds, H₁.ctor η 0 0 us ps fds recFds = none)
    (hC₂ : ∀ us ps fds recFds, H₂.ctor η 0 0 us ps fds recFds = none) :
    HIndRulesAt E M H₁ H₂ HR ν η where
  ind hΓ hps his ihps ihis := eqRule_ind hE HS₁ HS₂ heq hR hF hΓ hps his ihps ihis
  ctor hΓ hps hfds hrec hfl hrl htg _ _ _ _ :=
    eqRule_ctor hE HS₁ HS₂ heq hR hΓ hps hfds hrec hfl hrl htg
  recr hΓ _ hps _ _ his hmaj _ _ _ ihmins _ ihmaj _ :=
    eqRule_recr hE HS₁ HS₂ heq hR hRec₁ hRec₂ hC₁ hC₂ hΓ hps his hmaj ihmins ihmaj
  etaStruct := by
    intro n Γ s c ls ps is maj h
    rw [heq] at h
    exact (h.no_indices.false (0 : Fin 1)).elim
  iota hΓ hra hps hms hmins hfds hrec hty hl hr _ _ _ _ _ _ ihr :=
    eqRule_iota hE HS₁ HS₂ heq hR hΓ hra hps hms hmins hfds hrec hty hl hr ihr

/-- **`EqValidH`** holds for the relational `Eq`. -/
theorem eqValidH_of_eqHeadH {η : Head ζ (.inductive Eq.sig)} (hR : EqHeadH M H₁ H₂ HR η) :
    EqValidH H₁ H₂ HR η := by
  classical
  intro us ps is h₁ h₂ h
  rw [hR.ind, witAt_eqRelH h₁ h₂]
  refine ⟨∅, ?_⟩
  simp only [h, ↓reduceIte]
  exact ZFSet.mem_singleton.2 rfl

/-- **The relational rule of `propext`** with the relational `Eq` block: `EqValidH` discharged by
`EqHeadH`; the relational `Iff` (`IffValidH`) and `PropDet` remain hypotheses. -/
theorem hsound_propext_eqH (hE : EnvWF E) {ηeq : Head ζ (.inductive Eq.sig)}
    {ηiff : Head ζ (.inductive Iff.sig)} (heq : (E.get ηeq).block = Eq.block)
    (hiff : (E.get ηiff).block = Iff.block) (hEq₁ : EqValid H₁ ηeq) (hIff₁ : IffValid H₁ ηiff)
    (hEq₂ : EqValid H₂ ηeq) (hIff₂ : IffValid H₂ ηiff) (hD : PropDet M)
    (hR : EqHeadH M H₁ H₂ HR ηeq) (hIffR : IffValidH HR ηiff)
    {ηp : Head ζ (.const .axiom 0)} (hty : (E.get ηp).constType = ClassicalEnv.propextType ηeq ηiff)
    (h₁ : ∀ us, H₁.const ηp us = none) (h₂ : ∀ us, H₂.const ηp us = none)
    (hRp : ∀ us, HR.const ηp us = ∅) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (ls : Fin 0 → Level ℓ) :
    HSound E M H₁ H₂ HR ν Γ (.const ηp ls) (.const ηp ls) (E.get ηp).constType{ls}.wkClosed :=
  hsound_propext hE heq hiff hEq₁ hIff₁ hEq₂ hIff₂ hD (eqValidH_of_eqHeadH hR) hIffR hty h₁ h₂
    hRp hΓ ls

end NaturalModel.HRelStruct
