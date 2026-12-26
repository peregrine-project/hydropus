import NaturalModel.HRelStruct.Propext
import MetaleanExt.StructSemantics.Axioms

/-!
# `propext` is relationally valid

Metalean proves `propext` valid in a `StructModel` from the validity of the heads `Eq` and `Iff`
(`propext_valid`, `EqValid`, `IffValid`). The relational counterpart:

* `EqValidH H₁ H₂ HR ηeq`: the relational `Eq` holds of the pair of proofs at identical triples
  (value, value, witness) — the identity on witnesses, which `Eq.rec` needs;
  `eqValidH_of_eqHeadH` (`EqBlock.lean`) derives it from the relational `Eq` block;
* `IffValidH HR ηiff`: the relational `Iff` holds of the pair of proofs only if the two
  propositional relations hold of the pair of proofs together;
* `PropDet M`: admissible relations at propositions are determined by whether they hold of the
  pair of proofs (`parS_propDet`, from `parS_rel_prop_eq`).

`propext_hvalid`: under these and Metalean's `EqValid`, `IffValid` in each model, the canonical
witness `∅` relates the two values of `propext` (both `none`) at the relation of its type.
`hsound_propext`: the relational head rule of a `propext` constant (`HHeadSound.const` at it).
`EqValidH`, `IffValidH` are the obligations of the relational `Eq` and `Iff` blocks.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet ClassicalEnv

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

variable {ζ : Sigs} {E : Env ζ}

/-! ## Truth of the body of a true `∀` into propositions -/

theorem isTrue_body {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat} {ν : Param ℓ → Nat}
    (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    {k : Level ℓ} (hΓt : E[Γ.snoc t] ⊢ ok) (ht' : E[Γ.snoc t] ⊢ t' : .sort k)
    (hk : k.eval ν = 0) {γ : Fin n → M.Obj} (h : IsTrue M (den E M H ν Γ (.forallE t t') γ))
    (x : M.Elt (M.decode (den E M H ν Γ t γ)))
    (hc : ∃ A : M.Ty, den E M H ν (Γ.snoc t) t'
      (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x)) =
        M.tyVal A ∧ A.1 = 0) :
    IsTrue M (den E M H ν (Γ.snoc t) t'
      (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x))) := by
  obtain ⟨⟨k', c⟩, hc, hk'⟩ := hc
  dsimp only at hk'
  subst hk'
  have hm := h.mem_none
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at hm
  have ha := M.app_mem x hm
  rw [M.app_none] at ha
  revert ha
  generalize_proofs
  generalize hK : k.eval ν = K at *
  subst hk
  intro ha
  rw [hc, M.decodeAt_tyVal'] at ha
  exact ⟨c, hc, (M.mem_zero.1 ha).2⟩

/-! ## The relational heads `Eq`, `Iff` and the law `PropDet` -/

variable {M : HModelS.{w}}

/-- The relational `Eq` holds of the pair of proofs at identical triples, when the two `Eq` types
are inhabited. -/
def EqValidH (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂) (HR : HeadSemH ζ M)
    (ηeq : Head ζ (.inductive Eq.sig)) : Prop :=
  ∀ (us : Fin 1 → Nat) (ps : Fin 2 → Trip M) (is : Fin 1 → Trip M),
    M.M₁.Mem none (M.M₁.decode (H₁.ind ηeq 0 us (fun p => (ps p).1) (fun i => (is i).1))) →
    M.M₂.Mem none (M.M₂.decode (H₂.ind ηeq 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1))) →
    ps 1 = is 0 → ∃ z, z ∈ M.witAt (HR.ind ηeq 0 us ps is) none none

/-- The relational `Iff` holds of the pair of proofs only if the two propositional relations hold
of the pair of proofs together. -/
def IffValidH (HR : HeadSemH ζ M) (ηiff : Head ζ (.inductive Iff.sig)) : Prop :=
  ∀ (us : Fin 0 → Nat) (ps : Fin 2 → Trip M) (is : Fin 0 → Trip M),
    (∃ z, z ∈ M.witAt (HR.ind ηiff 0 us ps is) none none) →
      ((∃ z, z ∈ M.witAt (ps 0).2.2 none none) ↔ (∃ z, z ∈ M.witAt (ps 1).2.2 none none))

variable (M) in
/-- Admissible relations at propositions are determined by whether they hold of the proofs. -/
def PropDet : Prop :=
  ∀ (p₁ : M.M₁.U 0) (p₂ : M.M₂.U 0) (R R' : ZFSet.{w}), R ∈ M.U 0 p₁ p₂ → R' ∈ M.U 0 p₁ p₂ →
    ((∃ z, z ∈ M.witAt R none none) ↔ (∃ z, z ∈ M.witAt R' none none)) → R = R'

theorem parS_propDet {T : WTower.{w}} {M₁ M₂ : StructModel.{w}} {code₁ : M₁.Obj → ZFSet.{w}}
    {code₂ : M₂.Obj → ZFSet.{w}}
    {inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y}
    {inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y} :
    PropDet (parS T M₁ M₂ code₁ code₂ inj₁ inj₂) :=
  fun _ _ _ _ hR hR' h => parS_rel_prop_eq hR hR' h

/-! ## `∀` into propositions -/

theorem empty_mem_witAt_forallE {H₁ : HeadSem ζ M.M₁} {H₂ : HeadSem ζ M.M₂}
    {HR : HeadSemH ζ M} {ℓ : Nat} {ν : Param ℓ → Nat} (hE : EnvWF E) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    {l₁ l₂ : Level ℓ} (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (hl : l₂.eval ν = 0) {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj}
    {ρ : Fin n → ZFSet.{w}} {f₁ : M.M₁.Obj} {f₂ : M.M₂.Obj}
    (hf₁ : M.M₁.Mem f₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁)))
    (hf₂ : M.M₂.Mem f₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂)))
    (h : ∀ a₁ ∈ M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)),
      ∀ a₂ ∈ M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)),
      ∀ r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ)
          (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁)
          (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂),
        ∃ z, z ∈ M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc t) t'
            (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁
              (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
            (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂
              (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))
            (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
          (M.M₁.app f₁ (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
          (M.M₂.app f₂ (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))) :
    ∅ ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (.forallE t t') γ₁ γ₂ ρ) f₁ f₂ := by
  rw [witAt_forallE hE hΓ ht ht' hf₁ hf₂]
  simp only [hl, ite_true]
  exact mem_trunc.2 ⟨rfl, aczel_pi_nonempty fun a₁ ha₁ => aczel_pi_nonempty fun a₂ ha₂ =>
    aczel_pi_nonempty fun r hr => h a₁ ha₁ a₂ ha₂ r hr⟩

/-! ## `propext` -/

section Propext

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}

theorem snoc3_zero {α : Sort _} (a b c : α) (h : 0 < 3) :
    (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) a) b) c : Fin 3 → α) ⟨0, h⟩ = a := rfl

theorem snoc3_one {α : Sort _} (a b c : α) (h : 1 < 3) :
    (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) a) b) c : Fin 3 → α) ⟨1, h⟩ = b := rfl

theorem snoc2_zero {α : Sort _} (a b : α) (h : 0 < 2) :
    (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) a) b : Fin 2 → α) ⟨0, h⟩ = a := rfl

theorem snoc2_one {α : Sort _} (a b : α) (h : 1 < 2) :
    (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) a) b : Fin 2 → α) ⟨1, h⟩ = b := rfl

/-- A member of a level-`0` type is a proof, `none`. -/
theorem eq_none_of_mem_prop {N : StructModel.{w}} {o : N.Obj} {A : N.Ty} (hA : A.1 = 0)
    (h : N.Mem o A) : o = none := N.mem_of_zero hA h

/-- An element of `Prop` is the value of a proposition. -/
theorem exists_prop_code {N : StructModel.{w}} {o : N.Obj}
    (h : N.Mem o (N.decode (N.tyVal ⟨1, N.univ 0⟩))) : ∃ c : N.U 0, o = N.tyVal ⟨0, c⟩ := by
  rw [N.decode_tyVal] at h
  exact N.mem_univ_iff.1 h

/-- The type `Iff a b` is a proposition (in one model). -/
theorem iff_decode_level {N : StructModel.{w}} {HN : HeadSem ζ N} (hIff : IffValid HN ηiff)
    (us : Fin 0 → Nat) (ps : Fin 2 → N.Obj) (is : Fin 0 → N.Obj)
    (ha : ∃ c : N.U 0, ps 0 = N.tyVal ⟨0, c⟩) (hb : ∃ c : N.U 0, ps 1 = N.tyVal ⟨0, c⟩) :
    (N.decode (HN.ind ηiff 0 us ps is)).1 = 0 := by
  obtain ⟨ci, hci, -⟩ := hIff us ps is ha hb
  rw [hci, N.decode_tyVal]

/-- Equal truth values from a proof of `Iff` (in one model). -/
theorem eq_of_iff_mem {N : StructModel.{w}} {HN : HeadSem ζ N} (hIff : IffValid HN ηiff)
    (us : Fin 0 → Nat) (ps : Fin 2 → N.Obj) (is : Fin 0 → N.Obj)
    (ha : ∃ c : N.U 0, ps 0 = N.tyVal ⟨0, c⟩) (hb : ∃ c : N.U 0, ps 1 = N.tyVal ⟨0, c⟩) {o : N.Obj}
    (ho : N.Mem o (N.decode (HN.ind ηiff 0 us ps is))) : ps 0 = ps 1 := by
  obtain ⟨ci, hci, hiffc⟩ := hIff us ps is ha hb
  rw [hci, N.decode_tyVal] at ho
  obtain ⟨y, -⟩ := ho
  have hab := hiffc.1 ⟨y⟩
  obtain ⟨ca, ea⟩ := ha
  obtain ⟨cb, eb⟩ := hb
  rw [ea, eb, N.decodeAt_tyVal', N.decodeAt_tyVal'] at hab
  rw [ea, eb, N.prop_ext hab]

/-- The type `Eq a b` is a proposition (in one model). -/
theorem eq_type_tyVal {N : StructModel.{w}} {HN : HeadSem ζ N} (hEq : EqValid HN ηeq)
    (us : Fin 1 → Nat) (ps : Fin 2 → N.Obj) (is : Fin 1 → N.Obj)
    (h0 : ∃ c : N.U (us 0), ps 0 = N.tyVal ⟨us 0, c⟩) (h1 : N.Mem (ps 1) (N.decode (ps 0)))
    (h2 : N.Mem (is 0) (N.decode (ps 0))) :
    ∃ A : N.Ty, HN.ind ηeq 0 us ps is = N.tyVal A ∧ A.1 = 0 := by
  obtain ⟨c, hc, -⟩ := hEq us ps is h0 h1 h2
  exact ⟨_, hc, rfl⟩

/-- **`propext` is relationally valid**: the canonical witness `∅` relates the two values of
`propext` (both `none`) at the relation of its type. -/
theorem propext_hvalid {H₁ : HeadSem ζ M.M₁} {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M}
    (hE : EnvWF E) (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block)
    (hEq₁ : EqValid H₁ ηeq) (hIff₁ : IffValid H₁ ηiff) (hEq₂ : EqValid H₂ ηeq)
    (hIff₂ : IffValid H₂ ηiff) (hD : PropDet M) (hEqR : EqValidH H₁ H₂ HR ηeq)
    (hIffR : IffValidH HR ηiff) (us : Param 0 → Nat) :
    ∅ ∈ M.witAt (denH E M H₁ H₂ HR us .nil (propextType ηeq ηiff) Fin.elim0 Fin.elim0
      Fin.elim0) none none := by
  -- typings, as in Metalean's `propext_valid`
  have hΓ₀ : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hΓ₀' : E[(Ctx.nil : Ctx ζ 0 0 0).snoc .prop] ⊢ ok := hΓ₀.snoc ⟨_, .sortDF⟩
  let Γ₁ : Ctx ζ 0 0 2 := ((Ctx.nil : Ctx ζ 0 0 0).snoc .prop).snoc .prop
  have hΓ₁ : E[Γ₁] ⊢ ok := hΓ₀'.snoc ⟨_, .sortDF⟩
  have hi : E[Γ₁] ⊢ .ind ηiff 0 ![] ![#0, #1] ![] : .prop := by
    suffices h : E[Γ₁] ⊢ .ind ηiff 0 ![] ![#0, #1] ![] :
        .sort (E.get ηiff).block.level{(![] : Fin 0 → Level 0)} by
      simpa [hiff, Iff.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [hiff]
        exact .var .sortDF
      · rw [hiff]
        exact .var .sortDF
    · exact fun i => Fin.elim0 i
  let Γ₂ := Γ₁.snoc (.ind ηiff 0 ![] ![#0, #1] ![])
  have hΓ₂ : E[Γ₂] ⊢ ok := hΓ₁.snoc ⟨_, hi⟩
  have he : E[Γ₂] ⊢ .ind ηeq 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] : .prop := by
    suffices h : E[Γ₂] ⊢ .ind ηeq 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] :
        .sort (E.get ηeq).block.level{fun _ : Fin 1 => (Level.succ .zero : Level 0)} by
      simpa [heq, Eq.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [heq]
        exact .sortDF
      · rw [heq]
        exact .var .sortDF
    · intro i
      fin_cases i
      rw [heq]
      exact .var .sortDF
  have h₃ := Defeq.forallEDF hi he he
  have h₂ := Defeq.forallEDF (.sortDF (l := .zero)) h₃ h₃
  have top₁ := propext_valid (M := M.M₁) (H := H₁) hE heq hiff hEq₁ hIff₁ us
  have top₂ := propext_valid (M := M.M₂) (H := H₂) hE heq hiff hEq₂ hIff₂ us
  -- `∀ a : Prop`
  refine empty_mem_witAt_forallE hE hΓ₀ .sortDF h₂ (by simp) top₁.mem_none top₂.mem_none ?_
  intro a₁ ha₁ a₂ ha₂ ra hra
  obtain ⟨ya₁, hya₁⟩ := (decIn_mem ha₁).1
  obtain ⟨ya₂, hya₂⟩ := (decIn_mem ha₂).1
  have t2₁ := isTrue_body hE hΓ₀' h₂ (by simp) top₁ ya₁
    ⟨_, den_forallE_eq hE hΓ₁ h₃ _, by simp [ModelCore.piTy, Nat.imax]⟩
  have t2₂ := isTrue_body hE hΓ₀' h₂ (by simp) top₂ ya₂
    ⟨_, den_forallE_eq hE hΓ₁ h₃ _, by simp [ModelCore.piTy, Nat.imax]⟩
  simp only [HModelS.d₁, HModelS.d₂] at hra ⊢
  rw [← hya₁, ← hya₂] at hra ⊢
  rw [M.M₁.app_none, M.M₂.app_none]
  -- `∀ b : Prop`
  refine ⟨∅, empty_mem_witAt_forallE hE hΓ₀' .sortDF h₃ (by simp) t2₁.mem_none t2₂.mem_none ?_⟩
  intro b₁ hb₁ b₂ hb₂ rb hrb
  obtain ⟨yb₁, hyb₁⟩ := (decIn_mem hb₁).1
  obtain ⟨yb₂, hyb₂⟩ := (decIn_mem hb₂).1
  have t3₁ := isTrue_body hE hΓ₁ h₃ (by simp) t2₁ yb₁
    ⟨_, den_forallE_eq hE hΓ₂ he _, by simp [ModelCore.piTy, Nat.imax]⟩
  have t3₂ := isTrue_body hE hΓ₁ h₃ (by simp) t2₂ yb₂
    ⟨_, den_forallE_eq hE hΓ₂ he _, by simp [ModelCore.piTy, Nat.imax]⟩
  simp only [HModelS.d₁, HModelS.d₂] at hrb ⊢
  rw [← hyb₁, ← hyb₂] at hrb ⊢
  rw [M.M₁.app_none, M.M₂.app_none]
  -- `Iff a b → Eq a b`
  refine ⟨∅, empty_mem_witAt_forallE hE hΓ₁ hi he (by simp) t3₁.mem_none t3₂.mem_none ?_⟩
  intro h₁ hh₁ h₂' hh₂ rh hrh
  rw [M.M₁.app_none, M.M₂.app_none, denH_ind]
  have hxa₁ : M.M₁.Mem (M.M₁.enc _ ya₁) (M.univ₁ 0) := by
    have h := (⟨ya₁, rfl⟩ : M.M₁.Mem (M.M₁.enc _ ya₁) _)
    generalize M.M₁.enc _ ya₁ = o at h
    rw [den_sort, decode_sortVal] at h
    exact h
  have hxa₂ : M.M₂.Mem (M.M₂.enc _ ya₂) (M.univ₂ 0) := by
    have h := (⟨ya₂, rfl⟩ : M.M₂.Mem (M.M₂.enc _ ya₂) _)
    generalize M.M₂.enc _ ya₂ = o at h
    rw [den_sort, decode_sortVal] at h
    exact h
  have hxb₁ : M.M₁.Mem (M.M₁.enc _ yb₁) (M.univ₁ 0) := by
    have h := (⟨yb₁, rfl⟩ : M.M₁.Mem (M.M₁.enc _ yb₁) _)
    generalize M.M₁.enc _ yb₁ = o at h
    rw [den_sort, decode_sortVal] at h
    exact h
  have hxb₂ : M.M₂.Mem (M.M₂.enc _ yb₂) (M.univ₂ 0) := by
    have h := (⟨yb₂, rfl⟩ : M.M₂.Mem (M.M₂.enc _ yb₂) _)
    generalize M.M₂.enc _ yb₂ = o at h
    rw [den_sort, decode_sortVal] at h
    exact h
  -- the two `Eq` types are inhabited: `Iff a b` is inhabited in each model
  obtain ⟨yh₁, hyh₁⟩ := (decIn_mem hh₁).1
  obtain ⟨yh₂, hyh₂⟩ := (decIn_mem hh₂).1
  have t4₁ := isTrue_body hE hΓ₂ he (by simp) t3₁ yh₁ (by
    rw [den_ind]
    refine eq_type_tyVal hEq₁ _ _ _ ⟨M.M₁.univ 0, ?_⟩ ?_ ?_
    · simp only [Matrix.cons_val_zero, den_sort, sortVal]
      rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, den_var, snoc3_zero, den_sort,
        decode_sortVal]
      exact hxa₁
    · simp only [Matrix.cons_val_zero, den_var, snoc3_one, den_sort, decode_sortVal]
      exact hxb₁)
  have t4₂ := isTrue_body hE hΓ₂ he (by simp) t3₂ yh₂ (by
    rw [den_ind]
    refine eq_type_tyVal hEq₂ _ _ _ ⟨M.M₂.univ 0, ?_⟩ ?_ ?_
    · simp only [Matrix.cons_val_zero, den_sort, sortVal]
      rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, den_var, snoc3_zero, den_sort,
        decode_sortVal]
      exact hxa₂
    · simp only [Matrix.cons_val_zero, den_var, snoc3_one, den_sort, decode_sortVal]
      exact hxb₂)
  have n₁ := t4₁.mem_none
  have n₂ := t4₂.mem_none
  rw [den_ind] at n₁ n₂
  simp only [HModelS.d₁, HModelS.d₂] at hrh ⊢
  rw [← hyh₁, ← hyh₂] at hrh ⊢
  apply hEqR _ _ _ n₁ n₂
  simp only [trip, Matrix.cons_val_one, Matrix.cons_val_zero, den_var, denH_var, snoc3_zero,
    snoc3_one]
  -- the values and witnesses of `a` and `b`
  -- `a₁ = b₁`, `a₂ = b₂` from the proofs of `Iff` in each model
  have m₁ := (decIn_mem hh₁).1
  have m₂ := (decIn_mem hh₂).1
  rw [den_ind] at m₁ m₂
  have pa₁ := M.M₁.mem_univ_iff.1 hxa₁
  have pa₂ := M.M₂.mem_univ_iff.1 hxa₂
  have pb₁ := M.M₁.mem_univ_iff.1 hxb₁
  have pb₂ := M.M₂.mem_univ_iff.1 hxb₂
  have ha₁ : ∃ c : M.M₁.U 0, (fun q => den E M.M₁ H₁ us Γ₁ ((![#0, #1] : Fin 2 → Expr ζ 0 2) q)
      (Fin.snoc (α := fun _ => M.M₁.Obj) (Fin.snoc (α := fun _ => M.M₁.Obj) Fin.elim0
        (M.M₁.enc _ ya₁)) (M.M₁.enc _ yb₁))) 0 = M.M₁.tyVal ⟨0, c⟩ := by
    simpa only [Matrix.cons_val_zero, den_var, snoc2_zero] using pa₁
  have hb₁ : ∃ c : M.M₁.U 0, (fun q => den E M.M₁ H₁ us Γ₁ ((![#0, #1] : Fin 2 → Expr ζ 0 2) q)
      (Fin.snoc (α := fun _ => M.M₁.Obj) (Fin.snoc (α := fun _ => M.M₁.Obj) Fin.elim0
        (M.M₁.enc _ ya₁)) (M.M₁.enc _ yb₁))) 1 = M.M₁.tyVal ⟨0, c⟩ := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, den_var, snoc2_one] using pb₁
  have ha₂ : ∃ c : M.M₂.U 0, (fun q => den E M.M₂ H₂ us Γ₁ ((![#0, #1] : Fin 2 → Expr ζ 0 2) q)
      (Fin.snoc (α := fun _ => M.M₂.Obj) (Fin.snoc (α := fun _ => M.M₂.Obj) Fin.elim0
        (M.M₂.enc _ ya₂)) (M.M₂.enc _ yb₂))) 0 = M.M₂.tyVal ⟨0, c⟩ := by
    simpa only [Matrix.cons_val_zero, den_var, snoc2_zero] using pa₂
  have hb₂ : ∃ c : M.M₂.U 0, (fun q => den E M.M₂ H₂ us Γ₁ ((![#0, #1] : Fin 2 → Expr ζ 0 2) q)
      (Fin.snoc (α := fun _ => M.M₂.Obj) (Fin.snoc (α := fun _ => M.M₂.Obj) Fin.elim0
        (M.M₂.enc _ ya₂)) (M.M₂.enc _ yb₂))) 1 = M.M₂.tyVal ⟨0, c⟩ := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, den_var, snoc2_one] using pb₂
  have eab₁ := eq_of_iff_mem hIff₁ _ _ _ ha₁ hb₁ m₁
  have eab₂ := eq_of_iff_mem hIff₂ _ _ _ ha₂ hb₂ m₂
  have hn₁ := eq_none_of_mem_prop (iff_decode_level hIff₁ _ _ _ ha₁ hb₁) m₁
  have hn₂ := eq_none_of_mem_prop (iff_decode_level hIff₂ _ _ _ ha₂ hb₂) m₂
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, den_var, snoc2_zero, snoc2_one]
    at eab₁ eab₂
  -- `R_a = R_b` from the relational `Iff` and `PropDet`
  rw [denH_ind, hyh₁, hyh₂] at hrh
  simp only [den_ind] at hrh
  rw [hn₁, hn₂] at hrh
  have hiffR := hIffR _ _ _ ⟨rh, hrh⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, denH_var, snoc2_zero,
    snoc2_one] at hiffR
  have hra' := hra
  rw [denH_sort, Level.eval_zero, HModelS.witAt_uR _ 0 hxa₁ hxa₂] at hra'
  have hrb' := hrb
  rw [denH_sort, Level.eval_zero, HModelS.witAt_uR _ 0 hxb₁ hxb₂, ← eab₁, ← eab₂] at hrb'
  exact Prod.ext eab₁ (Prod.ext eab₂ (hD _ _ _ _ hra' hrb' hiffR))

end Propext

end NaturalModel.HRelStruct
