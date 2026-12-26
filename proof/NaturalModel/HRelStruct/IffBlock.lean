import NaturalModel.HRelStruct.EqBlock

/-!
# The relational rules of the `Iff` block

The relational `Iff`: at parameters `a`, `b` (propositions, with witnesses `R_a`, `R_b`), the
relation of `Iff a b` relates the members of the two `Iff` types, with the canonical witness `∅`,
exactly when `R_a` and `R_b` hold of the pair of proofs together (`iffRelH`). The constructor
`intro` has witness `∅`; the recursor applies the minor premise's witness to the proofs `none` with
the witness `∅` (`IffHeadH`).

`iffValidH_of_iffHeadH`: the relational `Iff` satisfies `IffValidH`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁}
  {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M} {ν : Param ℓ → Nat}

open Classical in
/-- The relation of `Iff a b`. -/
noncomputable def iffRelH (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive Iff.sig)) (us : Fin 0 → Nat) (ps : Fin 2 → Trip M)
    (is : Fin 0 → Trip M) : ZFSet.{w} :=
  Aczel.lam (M.D₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    fun _ => Aczel.lam (M.D₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1)
      (fun i => (is i).2.1)))) fun _ =>
        if ((∃ z, z ∈ M.witAt (ps 0).2.2 none none) ↔ (∃ z, z ∈ M.witAt (ps 1).2.2 none none))
        then {∅} else ∅

variable (M H₁ H₂ HR) in
/-- The relational head semantics at an `Iff` head. -/
structure IffHeadH (η : Head ζ (.inductive Iff.sig)) : Prop where
  ind : ∀ us ps is, HR.ind η 0 us ps is = iffRelH M H₁ H₂ η us ps is
  ctor : ∀ us ps fds recFds, HR.ctor η 0 0 us ps fds recFds = ∅
  recr : ∀ us l ps ms mins is maj, HR.recr η 0 us l ps ms mins is maj =
    Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (mins 0 0).2.2
      (M.code₁ none)) (M.code₂ none)) ∅) (M.code₁ none)) (M.code₂ none)) ∅

/-- The recursor of `Iff` at a proof has the value of its minor premise at the proofs `none` (the
semantic `ι` rule of a structure with propositional fields, in one model). -/
def IffRecValid {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Iff.sig)) : Prop :=
  ∀ us l ps ms mins is maj, (∃ c : N.U 0, ps 0 = N.tyVal ⟨0, c⟩) →
    (∃ c : N.U 0, ps 1 = N.tyVal ⟨0, c⟩) → N.Mem maj (N.decode (H.ind η 0 us ps is)) →
    H.recr η 0 us l ps ms mins is maj = N.app (N.app (mins 0 0) none) none

theorem aczel_app_lam_not_mem {a x : ZFSet.{w}} {f : ZFSet.{w} → ZFSet.{w}} (hx : x ∉ a) :
    Aczel.app (Aczel.lam a f) x = ∅ := by
  refine (ZFSet.eq_empty _).2 fun z hz => ?_
  obtain ⟨p, hp, hfst, -⟩ := Aczel.mem_app.1 hz
  obtain ⟨x', hx', y, -, rfl⟩ := Aczel.mem_lam.1 hp
  rw [ZFSet.fst_pair] at hfst
  exact hx (hfst ▸ hx')

theorem mem_witAt_lam {D₁ D₂ : ZFSet.{w}} {G : ZFSet.{w} → ZFSet.{w} → ZFSet.{w}}
    {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj} {z : ZFSet.{w}}
    (h : z ∈ M.witAt (Aczel.lam D₁ fun a₁ => Aczel.lam D₂ fun a₂ => G a₁ a₂) x₁ x₂) :
    M.code₁ x₁ ∈ D₁ ∧ M.code₂ x₂ ∈ D₂ ∧ z ∈ G (M.code₁ x₁) (M.code₂ x₂) := by
  unfold HModelS.witAt at h
  by_cases h₁ : M.code₁ x₁ ∈ D₁
  · rw [Aczel.app_lam h₁] at h
    by_cases h₂ : M.code₂ x₂ ∈ D₂
    · rw [Aczel.app_lam h₂] at h
      exact ⟨h₁, h₂, h⟩
    · rw [aczel_app_lam_not_mem h₂] at h
      exact absurd h (ZFSet.notMem_empty z)
  · rw [aczel_app_lam_not_mem h₁, Aczel.app_empty] at h
    exact absurd h (ZFSet.notMem_empty z)

/-- **`IffValidH`** holds for the relational `Iff`. -/
theorem iffValidH_of_iffHeadH {η : Head ζ (.inductive Iff.sig)} (hR : IffHeadH M H₁ H₂ HR η) :
    IffValidH HR η := by
  classical
  intro us ps is ⟨z, hz⟩
  rw [hR.ind, iffRelH] at hz
  obtain ⟨-, -, hz⟩ := mem_witAt_lam hz
  by_contra hne
  simp only [hne, ↓reduceIte] at hz
  exact ZFSet.notMem_empty z hz

/-- **The relational rule of `propext`** with the relational `Eq` and `Iff` heads: `EqValidH` and
`IffValidH` discharged by `EqHeadH` and `IffHeadH`. -/
theorem hsound_propext_heads (hE : EnvWF E) {ηeq : Head ζ (.inductive Eq.sig)}
    {ηiff : Head ζ (.inductive Iff.sig)} (heq : (E.get ηeq).block = Eq.block)
    (hiff : (E.get ηiff).block = Iff.block) (hEq₁ : EqValid H₁ ηeq) (hIff₁ : IffValid H₁ ηiff)
    (hEq₂ : EqValid H₂ ηeq) (hIff₂ : IffValid H₂ ηiff) (hD : PropDet M)
    (hR : EqHeadH M H₁ H₂ HR ηeq) (hRi : IffHeadH M H₁ H₂ HR ηiff)
    {ηp : Head ζ (.const .axiom 0)} (hty : (E.get ηp).constType = ClassicalEnv.propextType ηeq ηiff)
    (h₁ : ∀ us, H₁.const ηp us = none) (h₂ : ∀ us, H₂.const ηp us = none)
    (hRp : ∀ us, HR.const ηp us = ∅) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (ls : Fin 0 → Level ℓ) :
    HSound E M H₁ H₂ HR ν Γ (.const ηp ls) (.const ηp ls) (E.get ηp).constType{ls}.wkClosed :=
  hsound_propext_eqH hE heq hiff hEq₁ hIff₁ hEq₂ hIff₂ hD hR (iffValidH_of_iffHeadH hRi) hty h₁ h₂
    hRp hΓ ls

section Syntax

variable {η : Head ζ (.inductive Iff.sig)}

theorem iff_paramType (heq : (E.get η).block = Iff.block) {n : Nat} {ls : Fin 0 → Level ℓ}
    (ps : Fin 2 → Expr ζ ℓ n) (p : Fin 2) : (E.get η).block.paramType ls ps p = .prop := by
  rw [heq]
  fin_cases p <;> rfl

theorem iff_field0 (heq : (E.get η).block = Iff.block) {n : Nat} {ls : Fin 0 → Level ℓ}
    (ps : Fin 2 → Expr ζ ℓ n) (fds : Fin 2 → Expr ζ ℓ n) :
    (((E.get η).block.ctors 0 0).ordinary 0).type{ls}.subst
      (Fin.append ps fun previous : Fin (0 : Fin 2).val => fds (previous.castLE (by decide))) =
      .forallE (ps 0) (ps 1).wk := by
  rw [heq]
  rfl

theorem iff_field1 (heq : (E.get η).block = Iff.block) {n : Nat} {ls : Fin 0 → Level ℓ}
    (ps : Fin 2 → Expr ζ ℓ n) (fds : Fin 2 → Expr ζ ℓ n) :
    (((E.get η).block.ctors 0 0).ordinary 1).type{ls}.subst
      (Fin.append ps fun previous : Fin (1 : Fin 2).val => fds (previous.castLE (by decide))) =
      .forallE (ps 1) (ps 0).wk := by
  rw [heq]
  rfl

theorem iff_iotaRhs (heq : (E.get η).block = Iff.block) {n : Nat}
    {ls : Fin 0 → Level ℓ} {u : Level ℓ} (ps : Fin 2 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n)
    (mins : (s : Fin Iff.sig.nsorts) → Fin (Iff.sig.nctors s) → Expr ζ ℓ n)
    (fds : Fin (Iff.sig.ctors 0 0).nfields → Expr ζ ℓ n)
    (recFds : Fin (Iff.sig.ctors 0 0).nrecFields → Expr ζ ℓ n) :
    (E.get η).block.iotaRhs η ls u ps ms mins 0 0 fds recFds =
      .app (.app (mins 0 0) (fds 0)) (fds 1) := by
  rw [heq]
  rfl

theorem iff_caseFnType (heq : (E.get η).block = Iff.block) {n : Nat}
    {ls : Fin 0 → Level ℓ} (ps : Fin 2 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n) :
    ∃ (T₀ : Expr ζ ℓ n) (T₁ : Expr ζ ℓ (n + 1)) (m : Expr ζ ℓ (n + 2))
      (P : Fin 2 → Expr ζ ℓ (n + 2)) (F : Fin 2 → Expr ζ ℓ (n + 2)) (R : Fin 0 → Expr ζ ℓ (n + 2)),
      (E.get η).block.caseFnType η ls ps ms 0 0 =
        .forallE T₀ (.forallE T₁ (.app m (.ctor η 0 0 ls P F R))) ∧
      T₀ = .forallE (ps 0) (ps 1).wk ∧ T₁ = (Expr.forallE (ps 1) (ps 0).wk).wk ∧
      m = (ms 0).wk.wk := by
  rw [heq]
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, ?_⟩
  · simp! [Subst.lift]
  · simp! [Subst.lift, Expr.wk, Expr.wkFrom]
    congr 1
    funext v
    simp [Ren.comp, Ren.wkFrom, v.isLt, Nat.lt_succ_of_lt v.isLt]
  · simp!

end Syntax

variable (M) in
/-- Admissible relations at propositions relate members only. -/
def PropDom : Prop :=
  ∀ (p₁ : M.M₁.U 0) (p₂ : M.M₂.U 0) (R : ZFSet.{w}), R ∈ M.U 0 p₁ p₂ →
    ∀ x₁ x₂, ∀ z ∈ M.witAt R x₁ x₂, M.code₁ x₁ ∈ M.D₁ ⟨0, p₁⟩ ∧ M.code₂ x₂ ∈ M.D₂ ⟨0, p₂⟩

theorem parS_propDom {T : WTower.{w}} {M₁ M₂ : StructModel.{w}} {code₁ : M₁.Obj → ZFSet.{w}}
    {code₂ : M₂.Obj → ZFSet.{w}}
    {inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y}
    {inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y} :
    PropDom (parS T M₁ M₂ code₁ code₂ inj₁ inj₂) := by
  intro p₁ p₂ R hR x₁ x₂ z hz
  dsimp only [parS] at hR
  unfold relSetW at hR
  change z ∈ Aczel.app (Aczel.app R (code₁ x₁)) (code₂ x₂) at hz
  by_cases h₁ : code₁ x₁ ∈ codesOf M₁ code₁ ⟨0, p₁⟩
  · refine ⟨h₁, ?_⟩
    have k : Aczel.app R (code₁ x₁) ∈ Aczel.pi (codesOf M₂ code₂ ⟨0, p₂⟩) (fun _ => T.W 0) :=
      aczel_app_mem_pi hR h₁
    show code₂ x₂ ∈ codesOf M₂ code₂ ⟨0, p₂⟩
    by_contra h₂
    rw [aczel_app_not_mem k h₂] at hz
    exact ZFSet.notMem_empty z hz
  · rw [aczel_app_not_mem hR h₁, Aczel.app_empty] at hz
    exact absurd hz (ZFSet.notMem_empty z)

/-- A proposition's relation holds of the proofs only at members. -/
theorem none_mem_of_wit (hP : PropDom M) {p₁ : M.M₁.U 0} {p₂ : M.M₂.U 0} {R : ZFSet.{w}}
    (hR : R ∈ M.U 0 p₁ p₂) {z : ZFSet.{w}} (hz : z ∈ M.witAt R none none) :
    M.code₁ none ∈ M.D₁ ⟨0, p₁⟩ ∧ M.code₂ none ∈ M.D₂ ⟨0, p₂⟩ :=
  hP p₁ p₂ R hR none none z hz

/-- A related proof of `A → B` sends `A`'s relation at the proofs to `B`'s. -/
theorem wit_imp_of_fun (hP : PropDom M) (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
    (HS₂ : HeadSound E M.M₂ H₂ ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {A A' B f f' : Expr ζ ℓ n} (hAA : E[Γ] ⊢ A ≡ A' : .prop) (hB : E[Γ] ⊢ B : .prop)
    (hf : E[Γ] ⊢ f ≡ f' : .forallE A B.wk) (ihA : HSound E M H₁ H₂ HR ν Γ A A' .prop)
    (ihf : HSound E M H₁ H₂ HR ν Γ f f' (.forallE A B.wk)) {γ₁ : Fin n → M.M₁.Obj}
    {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}} (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁)
    (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂) (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ)
    (hz : ∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ A γ₁ γ₂ ρ) none none) :
    ∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ B γ₁ γ₂ ρ) none none := by
  classical
  have hA : E[Γ] ⊢ A : .prop := hAA.left
  obtain ⟨z, hz⟩ := hz
  have hB' : E[Γ.snoc A] ⊢ B.wk : .sort .zero := Defeq.wk A hB
  have sf₁ := sound_aux hE HS₁ hf hΓ γ₁ hγ₁
  have sf₂ := sound_aux hE HS₂ hf hΓ γ₂ hγ₂
  have w := (ihf γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [witAt_forallE hE hΓ hA hB' sf₁.2 sf₂.2] at w
  simp only [Level.eval_zero, ↓reduceIte] at w
  obtain ⟨-, g, hg⟩ := mem_trunc.1 w
  -- `none` is a member of `A` in both models
  have sA₁ := sound_aux hE HS₁ hAA hΓ
  have sA₂ := sound_aux hE HS₂ hAA hΓ
  have hn := hP _ _ _ (adm_of_hsound ihA sA₁ sA₂ hγ₁ hγ₂ hρ) none none z hz
  have mA₁ := (sA₁ γ₁ hγ₁).2
  have mA₂ := (sA₂ γ₂ hγ₂).2
  rw [den_sort] at mA₁ mA₂
  have dA₁ := decode_of_mem_sortVal mA₁
  have dA₂ := decode_of_mem_sortVal mA₂
  rw [Level.eval_zero] at dA₁ dA₂
  have hn₁ : M.code₁ none ∈ M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ A γ₁)) := by
    rw [dA₁]; exact hn.1
  have hn₂ : M.code₂ none ∈ M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ A γ₂)) := by
    rw [dA₂]; exact hn.2
  have nA₁ : M.M₁.Mem none (M.M₁.decode (den E M.M₁ H₁ ν Γ A γ₁)) := by
    obtain ⟨x, -⟩ := mem_codesOf.1 hn₁
    exact ⟨x, M.M₁.enc_zero (by rw [dA₁]) x⟩
  have nA₂ : M.M₂.Mem none (M.M₂.decode (den E M.M₂ H₂ ν Γ A γ₂)) := by
    obtain ⟨x, -⟩ := mem_codesOf.1 hn₂
    exact ⟨x, M.M₂.enc_zero (by rw [dA₂]) x⟩
  have hz' : z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ A γ₁ γ₂ ρ)
      (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ A γ₁)) (M.code₁ none))
      (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ A γ₂)) (M.code₂ none)) := by
    rw [M.d₁_code nA₁, M.d₂_code nA₂]; exact hz
  have k1 := aczel_app_mem_pi hg hn₁
  have k2 := aczel_app_mem_pi k1 hn₂
  have k3 := aczel_app_mem_pi k2 hz'
  simp only [M.d₁_code nA₁, M.d₂_code nA₂] at k3
  rw [denH_wk hE hΓ ⟨_, hA⟩ hB] at k3
  -- the values of `f` are proofs
  have f₁ := M.M₁.mem_of_zero (by
    rw [den_forallE_eq hE (hΓ.snoc ⟨_, hA⟩) hB', M.M₁.decode_tyVal]
    rfl) sf₁.2
  have f₂ := M.M₂.mem_of_zero (by
    rw [den_forallE_eq hE (hΓ.snoc ⟨_, hA⟩) hB', M.M₂.decode_tyVal]
    rfl) sf₂.2
  rw [f₁, f₂, M.M₁.app_none, M.M₂.app_none] at k3
  exact ⟨_, k3⟩

/-- The witnesses of the relational `Iff` at two members. -/
theorem witAt_iffRelH {η : Head ζ (.inductive Iff.sig)} {us : Fin 0 → Nat} {ps : Fin 2 → Trip M}
    {is : Fin 0 → Trip M} {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj}
    (h₁ : M.M₁.Mem x₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    (h₂ : M.M₂.Mem x₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1)))) :
    open Classical in
    M.witAt (iffRelH M H₁ H₂ η us ps is) x₁ x₂ =
      if ((∃ z, z ∈ M.witAt (ps 0).2.2 none none) ↔ (∃ z, z ∈ M.witAt (ps 1).2.2 none none))
      then {∅} else ∅ := by
  rw [iffRelH, HModelS.witAt_lam _ _ _ _ _ _ (code_mem_codesOf h₁) (code_mem_codesOf h₂)]

/-- The witnesses of the relational `Iff` are `∅`. -/
theorem eq_empty_of_mem_iffRelH {η : Head ζ (.inductive Iff.sig)} {us : Fin 0 → Nat}
    {ps : Fin 2 → Trip M} {is : Fin 0 → Trip M} {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj} {z : ZFSet.{w}}
    (hz : z ∈ M.witAt (iffRelH M H₁ H₂ η us ps is) x₁ x₂) : z = ∅ := by
  classical
  rw [iffRelH] at hz
  obtain ⟨-, -, hz⟩ := mem_witAt_lam hz
  split at hz
  · exact ZFSet.mem_singleton.1 hz
  · exact absurd hz (ZFSet.notMem_empty z)

section Rules

variable {η : Head ζ (.inductive Iff.sig)} (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
  (HS₂ : HeadSound E M.M₂ H₂ ν) (heq : (E.get η).block = Iff.block) (hR : IffHeadH M H₁ H₂ HR η)

include hE HS₁ HS₂ heq hR in
/-- Formation. -/
theorem iffRule_ind (hF : PropFull M) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Iff.sig.nsorts}
    {ls : Fin Iff.sig.nlevels → Level ℓ} {ps₁ ps₂ : Fin Iff.sig.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (Iff.sig.nindices s) → Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (ihps : ∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p))
    (ihis : ∀ i, HSound E M H₁ H₂ HR ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) :
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort (E.get η).block.level{ls}) := by
  classical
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
      exact i.elim0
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
    rw [iffRelH, d₁, d₂, den_ind, den_ind]
    exact hF _ _ _ fun _ _ => ite_mem_truth _

include hE HS₁ HS₂ hR in
/-- `η` for the structure `Iff`. -/
theorem iffRule_etaStruct {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Iff.sig.nsorts}
    {c : Fin (Iff.sig.nctors s)} {ls : Fin Iff.sig.nlevels → Level ℓ}
    {ps : Fin Iff.sig.nparams → Expr ζ ℓ n} {is : Fin (Iff.sig.nindices s) → Expr ζ ℓ n}
    {maj : Expr ζ ℓ n} (h : (E.get η).block.IsStructure s c) (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hr : E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is)
    (ihmaj : HSound E M H₁ H₂ HR ν Γ maj maj (.ind η s ls ps is)) :
    HSound E M H₁ H₂ HR ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  obtain rfl := Fin.eq_zero s
  obtain rfl := Fin.eq_zero c
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hd := Defeq.etaStruct h hps hmaj hr
  have s₁ := sound_aux hE HS₁ hd hΓ γ₁ hγ₁
  have s₂ := sound_aux hE HS₂ hd hΓ γ₂ hγ₂
  have wm := (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [denH_ind, hR.ind] at wm
  have hw := eq_empty_of_mem_iffRelH wm
  have heqH : denH E M H₁ H₂ HR ν Γ (h.rebuildTerm η ls ps maj) γ₁ γ₂ ρ =
      denH E M H₁ H₂ HR ν Γ maj γ₁ γ₂ ρ := by
    rw [hw]
    show denH E M H₁ H₂ HR ν Γ (.ctor η 0 0 ls ps _ _) γ₁ γ₂ ρ = ∅
    rw [denH_ctor, hR.ctor]
  refine ⟨heqH, ?_⟩
  rw [heqH, s₁.1, s₂.1]
  exact (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

include hE HS₁ HS₂ heq hR in
/-- The constructor `intro`. -/
theorem iffRule_ctor (hP : PropDom M) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Iff.sig.nsorts}
    {c : Fin (Iff.sig.nctors s)} {ls : Fin Iff.sig.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin Iff.sig.nparams → Expr ζ ℓ n}
    {fds₁ fds₂ : Fin (Iff.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (Iff.sig.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (Iff.sig.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (Iff.sig.ctors s c).nrecFields → Level ℓ} (hΓ : E[Γ] ⊢ ok)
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
        .sort (E.get η).block.level{ls})
    (ihps : ∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p))
    (ihfds : ∀ f, HSound E M H₁ H₂ HR ν Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) :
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
  rw [denH_ctor, hR.ctor, denH_ind, hR.ind, witAt_iffRelH m₁ m₂]
  -- the premises, at the parameters' and fields' types
  have hp : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : .prop := fun p => by
    have := hps p; rwa [iff_paramType heq] at this
  have ihp : ∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) .prop := fun p => by
    have := ihps p; rwa [iff_paramType heq] at this
  have hf0 : E[Γ] ⊢ fds₁ 0 ≡ fds₂ 0 : .forallE (ps₁ 0) (ps₁ 1).wk := by
    have := hfds 0; rwa [iff_field0 heq] at this
  have hf1 : E[Γ] ⊢ fds₁ 1 ≡ fds₂ 1 : .forallE (ps₁ 1) (ps₁ 0).wk := by
    have := hfds 1; rwa [iff_field1 heq] at this
  have ihf0 : HSound E M H₁ H₂ HR ν Γ (fds₁ 0) (fds₂ 0) (.forallE (ps₁ 0) (ps₁ 1).wk) := by
    have := ihfds 0; rwa [iff_field0 heq] at this
  have ihf1 : HSound E M H₁ H₂ HR ν Γ (fds₁ 1) (fds₂ 1) (.forallE (ps₁ 1) (ps₁ 0).wk) := by
    have := ihfds 1; rwa [iff_field1 heq] at this
  have hcond : (∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (ps₁ 0) γ₁ γ₂ ρ) none none) ↔
      (∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (ps₁ 1) γ₁ γ₂ ρ) none none) :=
    ⟨wit_imp_of_fun hP hE HS₁ HS₂ hΓ (hp 0) (hp 1).left hf0 (ihp 0) ihf0 hγ₁ hγ₂ hρ,
      wit_imp_of_fun hP hE HS₁ HS₂ hΓ (hp 1) (hp 0).left hf1 (ihp 1) ihf1 hγ₁ hγ₂ hρ⟩
  simp only [hcond, ↓reduceIte]
  exact ZFSet.mem_singleton.2 rfl

include hE HS₁ HS₂ in
/-- A related proof of `A → B` has the values `none` and the witness `∅`. -/
theorem fun_proof_vals {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {A B f : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .prop) (hB : E[Γ] ⊢ B : .prop) (hf : E[Γ] ⊢ f : .forallE A B.wk)
    (ihf : HSound E M H₁ H₂ HR ν Γ f f (.forallE A B.wk)) {γ₁ : Fin n → M.M₁.Obj}
    {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}} (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁)
    (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂) (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ) :
    den E M.M₁ H₁ ν Γ f γ₁ = none ∧ den E M.M₂ H₂ ν Γ f γ₂ = none ∧
      denH E M H₁ H₂ HR ν Γ f γ₁ γ₂ ρ = ∅ := by
  classical
  have hB' : E[Γ.snoc A] ⊢ B.wk : .sort .zero := Defeq.wk A hB
  have sf₁ := sound_aux hE HS₁ hf hΓ γ₁ hγ₁
  have sf₂ := sound_aux hE HS₂ hf hΓ γ₂ hγ₂
  have w := (ihf γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [witAt_forallE hE hΓ hA hB' sf₁.2 sf₂.2] at w
  simp only [Level.eval_zero, ↓reduceIte] at w
  refine ⟨M.M₁.mem_of_zero ?_ sf₁.2, M.M₂.mem_of_zero ?_ sf₂.2, (mem_trunc.1 w).1⟩
  · rw [den_forallE_eq hE (hΓ.snoc ⟨_, hA⟩) hB', M.M₁.decode_tyVal]
    rfl
  · rw [den_forallE_eq hE (hΓ.snoc ⟨_, hA⟩) hB', M.M₂.decode_tyVal]
    rfl

include hE HS₁ HS₂ heq hR in
/-- `ι`. -/
theorem iffRule_iota {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Iff.sig.nsorts}
    {c : Fin (Iff.sig.nctors s)} {ls : Fin Iff.sig.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin Iff.sig.nparams → Expr ζ ℓ n} {ms : Fin Iff.sig.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin Iff.sig.nsorts) → Fin (Iff.sig.nctors s) → Expr ζ ℓ n}
    {fds : Fin (Iff.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (Iff.sig.ctors s c).nrecFields → Expr ζ ℓ n}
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
    (ihfds : ∀ f, HSound E M H₁ H₂ HR ν Γ (fds f) (fds f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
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
  have hp : ∀ p, E[Γ] ⊢ ps p : .prop := fun p => by
    have := hps p; rwa [iff_paramType heq] at this
  have hf0 : E[Γ] ⊢ fds 0 : .forallE (ps 0) (ps 1).wk := by
    have := hfds 0; rwa [iff_field0 heq] at this
  have hf1 : E[Γ] ⊢ fds 1 : .forallE (ps 1) (ps 0).wk := by
    have := hfds 1; rwa [iff_field1 heq] at this
  have ihf0 : HSound E M H₁ H₂ HR ν Γ (fds 0) (fds 0) (.forallE (ps 0) (ps 1).wk) := by
    have := ihfds 0; rwa [iff_field0 heq] at this
  have ihf1 : HSound E M H₁ H₂ HR ν Γ (fds 1) (fds 1) (.forallE (ps 1) (ps 0).wk) := by
    have := ihfds 1; rwa [iff_field1 heq] at this
  obtain ⟨a₁, a₂, aH⟩ := fun_proof_vals hE HS₁ HS₂ hΓ (hp 0) (hp 1) hf0 ihf0 hγ₁ hγ₂ hρ
  obtain ⟨b₁, b₂, bH⟩ := fun_proof_vals hE HS₁ HS₂ hΓ (hp 1) (hp 0) hf1 ihf1 hγ₁ hγ₂ hρ
  have heqH : denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins 0 0 fds recFds)
      γ₁ γ₂ ρ = denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins 0 0 fds recFds)
      γ₁ γ₂ ρ := by
    rw [iff_iotaRhs heq]
    show denH E M H₁ H₂ HR ν Γ (.recr η 0 ls u ps ms mins _ _) γ₁ γ₂ ρ = _
    rw [denH_recr, hR.recr, denH_app, denH_app, a₁, a₂, aH, b₁, b₂, bH]
  refine ⟨heqH, ?_⟩
  rw [heqH, s₁.1, s₂.1]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

/-! ### The recursor -/

/-- One application of a related function at a `Π`: the relation of the codomain holds of the
values at the arguments, and of the applied witness when the codomain is not a proposition; at a
proposition the witness of the function is `∅`. -/
theorem wit_step (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj}
    {ρ : Fin n → ZFSet.{w}} {f₁ : M.M₁.Obj} {f₂ : M.M₂.Obj} {F : ZFSet.{w}}
    (hf₁ : M.M₁.Mem f₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁)))
    (hf₂ : M.M₂.Mem f₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂)))
    (hF : F ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (.forallE t t') γ₁ γ₂ ρ) f₁ f₂)
    {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj} {r : ZFSet.{w}}
    (hx₁ : M.M₁.Mem x₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)))
    (hx₂ : M.M₂.Mem x₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)))
    (hr : r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ) x₁ x₂) :
    (∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
        (M.M₁.app f₁ x₁) (M.M₂.app f₂ x₂)) ∧
    (l₂.eval ν ≠ 0 → Aczel.app (Aczel.app (Aczel.app F (M.code₁ x₁)) (M.code₂ x₂)) r ∈
      M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
        (M.M₁.app f₁ x₁) (M.M₂.app f₂ x₂)) ∧
    (l₂.eval ν = 0 → F = ∅) := by
  classical
  rw [witAt_forallE hE hΓ ht ht' hf₁ hf₂] at hF
  have hr' : r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ)
      (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) (M.code₁ x₁))
      (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) (M.code₂ x₂)) := by
    rw [M.d₁_code hx₁, M.d₂_code hx₂]
    exact hr
  by_cases hl : l₂.eval ν = 0
  · simp only [hl, ite_true] at hF
    obtain ⟨rfl, g, hg⟩ := mem_trunc.1 hF
    have k1 := aczel_app_mem_pi hg (code_mem_codesOf hx₁)
    have k2 := aczel_app_mem_pi k1 (code_mem_codesOf hx₂)
    have k3 := aczel_app_mem_pi k2 hr'
    simp only [M.d₁_code hx₁, M.d₂_code hx₂] at k3
    exact ⟨⟨_, k3⟩, fun h => absurd hl h, fun _ => rfl⟩
  · simp only [hl, ite_false, id] at hF
    have k1 := aczel_app_mem_pi hF (code_mem_codesOf hx₁)
    have k2 := aczel_app_mem_pi k1 (code_mem_codesOf hx₂)
    have k3 := aczel_app_mem_pi k2 hr'
    simp only [M.d₁_code hx₁, M.d₂_code hx₂] at k3
    exact ⟨⟨_, k3⟩, fun _ => k3, fun h => absurd h hl⟩

/-- The level of the value of a type is the level of its sort (in one model). -/
theorem decode_level {N : StructModel.{w}} {HN : HeadSem ζ N} (hE : EnvWF E)
    (HSN : HeadSound E N HN ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {T : Expr ζ ℓ n}
    {k : Level ℓ} (hT : E[Γ] ⊢ T : .sort k) {γ : Fin n → N.Obj} (hγ : CtxVal E N HN ν Γ γ) :
    (N.decode (den E N HN ν Γ T γ)).1 = k.eval ν := by
  have m := (sound_aux hE HSN hT hΓ γ hγ).2
  rw [den_sort] at m
  rw [decode_of_mem_sortVal m]

/-- The level of the value of a `Π`-type (in one model). -/
theorem decode_level_forallE {N : StructModel.{w}} {HN : HeadSem ζ N} (hE : EnvWF E)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {k : Level ℓ}
    (hΓt : E[Γ.snoc t] ⊢ ok) (ht' : E[Γ.snoc t] ⊢ t' : .sort k) (γ : Fin n → N.Obj) :
    (N.decode (den E N HN ν Γ (.forallE t t') γ)).1 =
      Nat.imax (N.decode (den E N HN ν Γ t γ)).1 (k.eval ν) := by
  rw [den_forallE_eq hE hΓt ht', N.decode_tyVal]
  rfl

theorem imax_eq_zero_iff {a b : Nat} : Nat.imax a b = 0 ↔ b = 0 := by
  unfold Nat.imax
  split
  · omega
  · show max a b = 0 ↔ b = 0
    have := Nat.le_max_right a b
    omega

/-- A proof of `A → B` exists when `A` and `B` have equal values (in one model). -/
theorem mem_none_imp {N : StructModel.{w}} {HN : HeadSem ζ N} (hE : EnvWF E)
    (HSN : HeadSound E N HN ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {A B : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .prop) (hB : E[Γ] ⊢ B : .prop) {γ : Fin n → N.Obj}
    (hγ : CtxVal E N HN ν Γ γ) (hAB : den E N HN ν Γ A γ = den E N HN ν Γ B γ) :
    N.Mem none (N.decode (den E N HN ν Γ (.forallE A B.wk) γ)) := by
  have hB' : E[Γ.snoc A] ⊢ B.wk : .sort .zero := Defeq.wk A hB
  refine (isTrue_forallE hE (hΓ.snoc ⟨_, hA⟩) hB' rfl γ fun x => ?_).mem_none
  rw [den_wk hE hΓ ⟨_, hA⟩ hB]
  have mB := (sound_aux hE HSN hB hΓ γ hγ).2
  rw [den_sort] at mB
  obtain ⟨c, hc⟩ := mem_sortVal_iff.1 mB
  refine ⟨c, hc, ?_⟩
  have x' := x
  rw [hAB, hc, N.decode_tyVal] at x'
  exact ⟨x'⟩

/-- The canonical witness relates the proofs of `A → B` when `A`'s relation at the proofs implies
`B`'s. -/
theorem empty_mem_witAt_imp (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {A B : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .prop) (hB : E[Γ] ⊢ B : .prop)
    (HS₁ : HeadSound E M.M₁ H₁ ν) (HS₂ : HeadSound E M.M₂ H₂ ν)
    {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}}
    (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁) (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂)
    (hn₁ : M.M₁.Mem none (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE A B.wk) γ₁)))
    (hn₂ : M.M₂.Mem none (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE A B.wk) γ₂)))
    (himp : (∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ A γ₁ γ₂ ρ) none none) →
      ∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ B γ₁ γ₂ ρ) none none) :
    ∅ ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (.forallE A B.wk) γ₁ γ₂ ρ) none none := by
  have hB' : E[Γ.snoc A] ⊢ B.wk : .sort .zero := Defeq.wk A hB
  refine empty_mem_witAt_forallE hE hΓ hA hB' rfl hn₁ hn₂ ?_
  intro a₁ ha₁ a₂ ha₂ r hr
  have mA₁ := (sound_aux hE HS₁ hA hΓ γ₁ hγ₁).2
  have mA₂ := (sound_aux hE HS₂ hA hΓ γ₂ hγ₂).2
  rw [den_sort] at mA₁ mA₂
  have dA₁ := decode_of_mem_sortVal mA₁
  have dA₂ := decode_of_mem_sortVal mA₂
  have e₁ : M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ A γ₁)) a₁ = none :=
    M.M₁.mem_of_zero (by rw [dA₁]; rfl) (decIn_mem ha₁).1
  have e₂ : M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ A γ₂)) a₂ = none :=
    M.M₂.mem_of_zero (by rw [dA₂]; rfl) (decIn_mem ha₂).1
  rw [e₁, e₂] at hr ⊢
  rw [denH_wk hE hΓ ⟨_, hA⟩ hB, M.M₁.app_none, M.M₂.app_none]
  exact himp ⟨r, hr⟩

/-- A member of a `Π`-type applied to a member of its domain (in one model). -/
theorem mem_app_of_mem {N : StructModel.{w}} {HN : HeadSem ζ N} (hE : EnvWF E)
    (HSN : HeadSound E N HN ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {k : Level ℓ} (hΓt : E[Γ.snoc t] ⊢ ok)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort k) {γ : Fin n → N.Obj} (hγ : CtxVal E N HN ν Γ γ)
    {f x : N.Obj} (hf : N.Mem f (N.decode (den E N HN ν Γ (.forallE t t') γ)))
    (hx : N.Mem x (N.decode (den E N HN ν Γ t γ))) :
    N.Mem (N.app f x) (N.decode (den E N HN ν (Γ.snoc t) t' (Fin.snoc (α := fun _ => N.Obj) γ x))) := by
  have hγ' := ctxVal_init.2 ⟨hγ, hx⟩
  obtain ⟨y, rfl⟩ := hx
  have h := mem_app_forallE hE hΓt ht' hf rfl y
  have m := (sound_aux hE HSN ht' hΓt _ hγ').2
  rw [den_sort] at m
  rw [decode_of_mem_sortVal m]
  exact h

include hE HS₁ HS₂ heq hR in
/-- The recursor `Iff.rec`: its witness is the minor premise's at the proofs `none` with the
witness `∅`. -/
theorem iffRule_recr (L : HLawsS M) (hIff₁ : IffValid H₁ η) (hIff₂ : IffValid H₂ η)
    (hRec₁ : IffRecValid H₁ η) (hRec₂ : IffRecValid H₂ η)
    (hC₁ : ∀ us ps fds recFds, H₁.ctor η 0 0 us ps fds recFds = none)
    (hC₂ : ∀ us ps fds recFds, H₂.ctor η 0 0 us ps fds recFds = none)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Iff.sig.nsorts} {ls : Fin Iff.sig.nlevels → Level ℓ}
    {l : Level ℓ} {ps₁ ps₂ : Fin Iff.sig.nparams → Expr ζ ℓ n}
    {ms₁ ms₂ : Fin Iff.sig.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin Iff.sig.nsorts) → Fin (Iff.sig.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (Iff.sig.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hms : ∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t)
    (hmins : ∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁)
    (hmr : E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l)
    (ihmins : ∀ t c, HSound E M H₁ H₂ HR ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c))
    (ihmaj : HSound E M H₁ H₂ HR ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihmr : HSound E M H₁ H₂ HR ν Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    HSound E M H₁ H₂ HR ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have emins := (ihmins 0 0 γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1
  refine ⟨?_, ?_⟩
  · rw [denH_recr, denH_recr, hR.recr, hR.recr, emins]
  rw [denH_recr, hR.recr]
  have hp : ∀ p, E[Γ] ⊢ ps₁ p : .prop := fun p => by
    have := (hps p).left; rwa [iff_paramType heq] at this
  -- the major premise: a proof, related by the relational `Iff`
  have sM₁ := sound_aux hE HS₁ hmaj hΓ γ₁ hγ₁
  have sM₂ := sound_aux hE HS₂ hmaj hΓ γ₂ hγ₂
  have sI₁ := sound_aux hE HS₁ (Defeq.indDF hps his) hΓ γ₁ hγ₁
  have sI₂ := sound_aux hE HS₂ (Defeq.indDF hps his) hΓ γ₂ hγ₂
  have mm₁ := sM₁.2
  have mm₂ := sM₂.2
  rw [den_ind] at mm₁ mm₂
  have wm := (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [denH_ind, hR.ind] at wm
  have hw : denH E M H₁ H₂ HR ν Γ maj₁ γ₁ γ₂ ρ = ∅ := eq_empty_of_mem_iffRelH wm
  rw [witAt_iffRelH mm₁ mm₂] at wm
  have hcond : (∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (ps₁ 0) γ₁ γ₂ ρ) none none) ↔
      (∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (ps₁ 1) γ₁ γ₂ ρ) none none) := by
    by_contra hne
    simp only [hne, ↓reduceIte] at wm
    exact ZFSet.notMem_empty _ wm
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
  -- equal truth values of the parameters in each model
  have pc₁ : ∀ p, ∃ c : M.M₁.U 0, den E M.M₁ H₁ ν Γ (ps₁ p) γ₁ = M.M₁.tyVal ⟨0, c⟩ := fun p => by
    have m := (sound_aux hE HS₁ (hp p) hΓ γ₁ hγ₁).2
    rw [den_sort] at m
    exact mem_sortVal_iff.1 m
  have pc₂ : ∀ p, ∃ c : M.M₂.U 0, den E M.M₂ H₂ ν Γ (ps₁ p) γ₂ = M.M₂.tyVal ⟨0, c⟩ := fun p => by
    have m := (sound_aux hE HS₂ (hp p) hΓ γ₂ hγ₂).2
    rw [den_sort] at m
    exact mem_sortVal_iff.1 m
  have eab₁ : den E M.M₁ H₁ ν Γ (ps₁ 0) γ₁ = den E M.M₁ H₁ ν Γ (ps₁ 1) γ₁ :=
    eq_of_iff_mem hIff₁ _ _ _ (pc₁ 0) (pc₁ 1) mm₁
  have eab₂ : den E M.M₂ H₂ ν Γ (ps₁ 0) γ₂ = den E M.M₂ H₂ ν Γ (ps₁ 1) γ₂ :=
    eq_of_iff_mem hIff₂ _ _ _ (pc₂ 0) (pc₂ 1) mm₂
  -- the minor premise and its type
  obtain ⟨T₀, T₁, m, P, F, R, hcf, e₀, e₁, em⟩ := iff_caseFnType heq (ls := ls) ps₁ ms₁
  subst e₀ e₁ em
  have hmin := (ihmins 0 0 γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  have smin₁ := (sound_aux hE HS₁ (hmins 0 0).left hΓ γ₁ hγ₁).2
  have smin₂ := (sound_aux hE HS₂ (hmins 0 0).left hΓ γ₂ hγ₂).2
  have tmin := (hmins 0 0).left
  rw [hcf] at hmin smin₁ smin₂ tmin
  obtain ⟨k, hk⟩ := Defeq.regular tmin
  obtain ⟨l₁, l₂, hT₀, hB₀, -⟩ := Defeq.forallE_ty_inv hk
  obtain ⟨l₃, l₄, hT₁, hbody, -⟩ := Defeq.forallE_ty_inv hB₀
  have hΓ₀ : E[Γ.snoc (.forallE (ps₁ 0) (ps₁ 1).wk)] ⊢ ok := hΓ.snoc ⟨_, hT₀⟩
  have hΓ₁ := hΓ₀.snoc ⟨_, hT₁⟩
  have hT₁Γ : E[Γ] ⊢ Expr.forallE (ps₁ 1) (ps₁ 0).wk : .sort (.imax .zero .zero) :=
    Defeq.forallEDF (hp 1) (Defeq.wk _ (hp 0)) (Defeq.wk _ (hp 0))
  -- the first argument: `none : a → b`, related by `∅`
  have n₀₁ := mem_none_imp hE HS₁ hΓ (hp 0) (hp 1) hγ₁ eab₁
  have n₀₂ := mem_none_imp hE HS₂ hΓ (hp 0) (hp 1) hγ₂ eab₂
  have r₀ := empty_mem_witAt_imp (HR := HR) (ρ := ρ) hE hΓ (hp 0) (hp 1) HS₁ HS₂ hγ₁ hγ₂ n₀₁ n₀₂
    hcond.1
  obtain ⟨⟨z₁, hz₁⟩, hne₁, hzero₁⟩ := wit_step hE hΓ hT₀ hB₀ smin₁ smin₂ hmin n₀₁ n₀₂ r₀
  have hγ₁' := ctxVal_init.2 ⟨hγ₁, n₀₁⟩
  have hγ₂' := ctxVal_init.2 ⟨hγ₂, n₀₂⟩
  -- the second argument: `none : b → a`, related by `∅`
  have n₁₁ : M.M₁.Mem none (M.M₁.decode (den E M.M₁ H₁ ν (Γ.snoc (.forallE (ps₁ 0) (ps₁ 1).wk))
      (Expr.forallE (ps₁ 1) (ps₁ 0).wk).wk (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ none))) := by
    rw [den_wk hE hΓ ⟨_, hT₀⟩ hT₁Γ]
    exact mem_none_imp hE HS₁ hΓ (hp 1) (hp 0) hγ₁ eab₁.symm
  have n₁₂ : M.M₂.Mem none (M.M₂.decode (den E M.M₂ H₂ ν (Γ.snoc (.forallE (ps₁ 0) (ps₁ 1).wk))
      (Expr.forallE (ps₁ 1) (ps₁ 0).wk).wk (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ none))) := by
    rw [den_wk hE hΓ ⟨_, hT₀⟩ hT₁Γ]
    exact mem_none_imp hE HS₂ hΓ (hp 1) (hp 0) hγ₂ eab₂.symm
  have r₁ : ∅ ∈ M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc (.forallE (ps₁ 0) (ps₁ 1).wk))
      (Expr.forallE (ps₁ 1) (ps₁ 0).wk).wk (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ none)
      (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ none) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ ∅))
      none none := by
    rw [denH_wk hE hΓ ⟨_, hT₀⟩ hT₁Γ]
    exact empty_mem_witAt_imp hE hΓ (hp 1) (hp 0) HS₁ HS₂ hγ₁ hγ₂
      (mem_none_imp hE HS₁ hΓ (hp 1) (hp 0) hγ₁ eab₁.symm)
      (mem_none_imp hE HS₂ hΓ (hp 1) (hp 0) hγ₂ eab₂.symm) hcond.2
  have sf₁ := mem_app_of_mem hE HS₁ hΓ₀ hB₀ hγ₁ smin₁ n₀₁
  have sf₂ := mem_app_of_mem hE HS₂ hΓ₀ hB₀ hγ₂ smin₂ n₀₂
  -- the values of the recursor
  have v₁ : den E M.M₁ H₁ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₁ =
      M.M₁.app (M.M₁.app (den E M.M₁ H₁ ν Γ (mins₁ 0 0) γ₁) none) none := by
    rw [den_recr]
    exact hRec₁ _ _ _ _ _ _ _ (pc₁ 0) (pc₁ 1) mm₁
  have v₂ : den E M.M₂ H₂ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₂ =
      M.M₂.app (M.M₂.app (den E M.M₂ H₂ ν Γ (mins₁ 0 0) γ₂) none) none := by
    rw [den_recr]
    exact hRec₂ _ _ _ _ _ _ _ (pc₂ 0) (pc₂ 1) mm₂
  rw [v₁, v₂]
  -- the body of the case-function type at the proofs is the motive at the major premise
  have mr : Inductive.motiveResult (ms₁ 0) is₁ maj₁ = .app (ms₁ 0) maj₁ := rfl
  have hms0 := (hms 0).left
  have hms0' := Defeq.wk (Expr.forallE (ps₁ 0) (ps₁ 1).wk) hms0
  have hb : denH E M H₁ H₂ HR ν ((Γ.snoc (.forallE (ps₁ 0) (ps₁ 1).wk)).snoc
        (Expr.forallE (ps₁ 1) (ps₁ 0).wk).wk) (.app (ms₁ 0).wk.wk (.ctor η 0 0 ls P F R))
        (Fin.snoc (α := fun _ => M.M₁.Obj) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ none) none)
        (Fin.snoc (α := fun _ => M.M₂.Obj) (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ none) none)
        (Fin.snoc (α := fun _ => ZFSet.{w}) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ ∅) ∅) =
      denH E M H₁ H₂ HR ν Γ (Inductive.motiveResult (ms₁ 0) is₁ maj₁) γ₁ γ₂ ρ := by
    rw [mr, denH_app, denH_app, den_ctor, den_ctor, hC₁, hC₂, hj₁, hj₂, denH_ctor, hR.ctor, hw,
      denH_wk hE hΓ₀ ⟨_, hT₁⟩ hms0', denH_wk hE hΓ ⟨_, hT₀⟩ hms0]
  have hd : den E M.M₁ H₁ ν ((Γ.snoc (.forallE (ps₁ 0) (ps₁ 1).wk)).snoc
        (Expr.forallE (ps₁ 1) (ps₁ 0).wk).wk) (.app (ms₁ 0).wk.wk (.ctor η 0 0 ls P F R))
        (Fin.snoc (α := fun _ => M.M₁.Obj) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ none) none) =
      den E M.M₁ H₁ ν Γ (Inductive.motiveResult (ms₁ 0) is₁ maj₁) γ₁ := by
    rw [mr, den_app, den_app, den_ctor, hC₁, hj₁, den_wk hE hΓ₀ ⟨_, hT₁⟩ hms0',
      den_wk hE hΓ ⟨_, hT₀⟩ hms0]
  -- the levels
  have hγ₁'' := ctxVal_init.2 ⟨hγ₁', n₁₁⟩
  have L4 := decode_level hE HS₁ hΓ₁ hbody hγ₁''
  have Lm := decode_level hE HS₁ hΓ hmr.left hγ₁
  have e4l : l₄.eval ν = l.eval ν := by rw [← L4, ← Lm, hd]
  have L2 := decode_level hE HS₁ hΓ₀ hB₀ hγ₁'
  have LF := decode_level_forallE (N := M.M₁) (HN := H₁) (ν := ν) hE hΓ₁ hbody
    (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ none)
  by_cases h4 : l₄.eval ν = 0
  · have h2 : l₂.eval ν = 0 := by rw [← L2, LF]; exact imax_eq_zero_iff.2 h4
    have hl : l.eval ν = 0 := by rw [← e4l]; exact h4
    rw [hzero₁ h2]
    simp only [Aczel.app_empty]
    obtain ⟨⟨z₂, hz₂⟩, -, -⟩ := wit_step hE hΓ₀ hT₁ hbody sf₁ sf₂ hz₁ n₁₁ n₁₂ r₁
    rw [hb] at hz₂
    have h0 := wit_prop L hl ihmr (sound_aux hE HS₁ hmr hΓ) (sound_aux hE HS₂ hmr hΓ) hγ₁ hγ₂ hρ
      hz₂
    rwa [h0] at hz₂
  · have h2 : l₂.eval ν ≠ 0 := fun h => h4 (imax_eq_zero_iff.1 (by rw [← LF, L2]; exact h))
    obtain ⟨-, hne₂, -⟩ := wit_step hE hΓ₀ hT₁ hbody sf₁ sf₂ (hne₁ h2) n₁₁ n₁₂ r₁
    have h := hne₂ h4
    rw [hb] at h
    exact h

end Rules

/-- **The relational rules of the `Iff` block** (`Iff`). -/
theorem hindRulesAt_iff {η : Head ζ (.inductive Iff.sig)} (hE : EnvWF E)
    (HS₁ : HeadSound E M.M₁ H₁ ν) (HS₂ : HeadSound E M.M₂ H₂ ν)
    (heq : (E.get η).block = Iff.block) (hR : IffHeadH M H₁ H₂ HR η) (L : HLawsS M)
    (hF : PropFull M) (hP : PropDom M) (hIff₁ : IffValid H₁ η) (hIff₂ : IffValid H₂ η)
    (hRec₁ : IffRecValid H₁ η) (hRec₂ : IffRecValid H₂ η)
    (hC₁ : ∀ us ps fds recFds, H₁.ctor η 0 0 us ps fds recFds = none)
    (hC₂ : ∀ us ps fds recFds, H₂.ctor η 0 0 us ps fds recFds = none) :
    HIndRulesAt E M H₁ H₂ HR ν η where
  ind hΓ hps his ihps ihis := iffRule_ind hE HS₁ HS₂ heq hR hF hΓ hps his ihps ihis
  ctor hΓ hps hfds hrec hfl hrl htg ihps ihfds _ _ :=
    iffRule_ctor hE HS₁ HS₂ heq hR hP hΓ hps hfds hrec hfl hrl htg ihps ihfds
  recr hΓ _ hps hms hmins his hmaj hmr _ _ ihmins _ ihmaj ihmr :=
    iffRule_recr hE HS₁ HS₂ heq hR L hIff₁ hIff₂ hRec₁ hRec₂ hC₁ hC₂ hΓ hps hms hmins his hmaj hmr
      ihmins ihmaj ihmr
  etaStruct h hΓ hps hmaj hr _ ihmaj _ := iffRule_etaStruct hE HS₁ HS₂ hR h hΓ hps hmaj hr ihmaj
  iota hΓ hra hps hms hmins hfds hrec hty hl hr _ _ _ ihfds _ _ ihr :=
    iffRule_iota hE HS₁ HS₂ heq hR hΓ hra hps hms hmins hfds hrec hty hl hr ihfds ihr

end NaturalModel.HRelStruct
