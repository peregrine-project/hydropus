import NaturalModel.HRelStruct.Subst
import MetaleanExt.StructSemantics.Soundness

/-!
# The abstraction theorem for `denH`

`hrelSoundnessS`: for a pair of `StructModel`s whose admissible relations satisfy `HLawsS`, every
derivable `E[Γ] ⊢ e₁ ≡ e₂ : t`, valuations `γ₁`, `γ₂` of `Γ` in the two models (`CtxVal`) and
witnesses `ρ` for them (`HRelCtx`) give `HSound`:

  `denH e₁ = denH e₂ ∧ denH e₁ ∈ witAt (denH t) (den₁ e₁) (den₂ e₁)`.

The structure is that of `hrelSoundness` (`NaturalModel/HRelSound.lean`), one lemma per rule
(`hcaseS_var`, `hcaseS_symm` and so on), with Metalean's `soundness_env` in each model (`HeadSound` of each head semantics)
in place of `zsoundness`. The rules with a head are the hypotheses `HHeadSound` (Metalean's
`HeadSound` with `HSound`).

The laws `HLawsS` of the admissible relations:
* `sort`: the universe is admissible at the next level;
* `prop`: an admissible relation at a proposition has witness sets `⊆ {∅}`;
* `pi`: admissible relations are closed under `Π` (`HModelS.piWS`, the clause of `denH` at `∀`).
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

/-! ## Aczel functions -/

theorem aczel_app_mem_pi {a x f : ZFSet.{w}} {F : ZFSet.{w} → ZFSet.{w}} (hf : f ∈ Aczel.pi a F)
    (hx : x ∈ a) : Aczel.app f x ∈ F x := by
  have h := Aczel.app_mem hf hx
  exact h

theorem aczel_lam_mem_pi {a : ZFSet.{w}} {g F : ZFSet.{w} → ZFSet.{w}}
    (h : ∀ x ∈ a, g x ∈ F x) : Aczel.lam a g ∈ Aczel.pi a F :=
  Aczel.lam_mem_pi fun x hx => h x hx

theorem aczel_lam_app_pi {a f : ZFSet.{w}} {F : ZFSet.{w} → ZFSet.{w}} (hf : f ∈ Aczel.pi a F) :
    Aczel.lam a (Aczel.app f) = f := Aczel.lam_app hf

theorem aczel_pi_nonempty {a : ZFSet.{w}} {F : ZFSet.{w} → ZFSet.{w}}
    (h : ∀ x ∈ a, ∃ y, y ∈ F x) : ∃ g, g ∈ Aczel.pi a F := by
  classical
  refine ⟨Aczel.lam a fun x => if hx : ∃ y, y ∈ F x then hx.choose else ∅, ?_⟩
  refine aczel_lam_mem_pi fun x hx => ?_
  split
  next h' => exact h'.choose_spec
  next h' => exact absurd (h x hx) h'

theorem trunc_of_mem {S w : ZFSet.{w}} (hw : w ∈ S) : trunc S = {∅} := by
  classical
  unfold trunc
  split
  next h => exact absurd (h ▸ hw) (ZFSet.notMem_empty _)
  next => rfl

theorem mem_trunc {S z : ZFSet.{w}} : z ∈ trunc S ↔ z = ∅ ∧ ∃ w, w ∈ S := by
  classical
  by_cases h : ∃ w, w ∈ S
  · obtain ⟨w, hw⟩ := h
    rw [trunc_of_mem hw, ZFSet.mem_singleton]
    exact ⟨fun hz => ⟨hz, w, hw⟩, fun hz => hz.1⟩
  · have hS : S = ∅ := (ZFSet.eq_empty S).2 fun w hw => h ⟨w, hw⟩
    simp only [trunc, hS, ite_true, ZFSet.notMem_empty, false_iff, not_and]
    intro _ ⟨_, hw⟩
    exact hw

/-! ## Pairs of models: witnesses at codes -/

namespace HModelS

variable (M : HModelS.{w})

theorem witAt_lam (D₁ D₂ : ZFSet.{w}) (G : ZFSet.{w} → ZFSet.{w} → ZFSet.{w}) (x₁ : M.M₁.Obj)
    (x₂ : M.M₂.Obj) (h₁ : M.code₁ x₁ ∈ D₁) (h₂ : M.code₂ x₂ ∈ D₂) :
    M.witAt (Aczel.lam D₁ fun a₁ => Aczel.lam D₂ fun a₂ => G a₁ a₂) x₁ x₂ =
      G (M.code₁ x₁) (M.code₂ x₂) := by
  rw [witAt, Aczel.app_lam h₁, Aczel.app_lam h₂]

theorem d₁_code {A : M.M₁.Ty} {o : M.M₁.Obj} (h : M.M₁.Mem o A) : M.d₁ A (M.code₁ o) = o :=
  decIn_code (M.code₁_inj A) h

theorem d₂_code {A : M.M₂.Ty} {o : M.M₂.Obj} (h : M.M₂.Mem o A) : M.d₂ A (M.code₂ o) = o :=
  decIn_code (M.code₂_inj A) h

theorem witAt_uR (l : Nat) {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj} (h₁ : M.M₁.Mem x₁ (M.univ₁ l))
    (h₂ : M.M₂.Mem x₂ (M.univ₂ l)) :
    M.witAt (M.uR l) x₁ x₂ = M.U l (M.M₁.decodeAt l x₁) (M.M₂.decodeAt l x₂) := by
  rw [uR, witAt_lam _ _ _ _ x₁ x₂ (code_mem_codesOf h₁) (code_mem_codesOf h₂), M.d₁_code h₁,
    M.d₂_code h₂]

/-- The witness of `Π` at codes `A₁`, `A₂` of level `l₁`, families `B₁`, `B₂` of level `l₂`, the
witness `RA` of the domain and the witnesses `RF` of the family: the clause of `denH` at `∀`. -/
noncomputable def piWS (l₁ l₂ : Nat) (A₁ : M.M₁.U l₁) (A₂ : M.M₂.U l₁)
    (B₁ : M.M₁.El A₁ → M.M₁.U l₂) (B₂ : M.M₂.El A₂ → M.M₂.U l₂) (RA : ZFSet.{w})
    (RF : M.M₁.Obj → M.M₂.Obj → ZFSet.{w} → ZFSet.{w}) : ZFSet.{w} :=
  open Classical in
  Aczel.lam (M.D₁ (M.M₁.piTy ⟨l₁, A₁⟩ l₂ B₁)) fun f₁ =>
    Aczel.lam (M.D₂ (M.M₂.piTy ⟨l₁, A₂⟩ l₂ B₂)) fun f₂ =>
      (if l₂ = 0 then trunc else id) <|
      Aczel.pi (M.D₁ ⟨l₁, A₁⟩) fun a₁ => Aczel.pi (M.D₂ ⟨l₁, A₂⟩) fun a₂ =>
        Aczel.pi (M.witAt RA (M.d₁ ⟨l₁, A₁⟩ a₁) (M.d₂ ⟨l₁, A₂⟩ a₂)) fun r =>
          M.witAt (RF (M.d₁ ⟨l₁, A₁⟩ a₁) (M.d₂ ⟨l₁, A₂⟩ a₂) r)
            (M.M₁.app (M.d₁ (M.M₁.piTy ⟨l₁, A₁⟩ l₂ B₁) f₁) (M.d₁ ⟨l₁, A₁⟩ a₁))
            (M.M₂.app (M.d₂ (M.M₂.piTy ⟨l₁, A₂⟩ l₂ B₂) f₂) (M.d₂ ⟨l₁, A₂⟩ a₂))

end HModelS

/-- **Laws of the admissible relations** of a pair of `StructModel`s. -/
structure HLawsS (M : HModelS.{w}) : Prop where
  /-- The universe is an admissible relation at the next level. -/
  sort : ∀ l, M.uR l ∈ M.U (l + 1) (M.M₁.univ l) (M.M₂.univ l)
  /-- Admissible relations between propositions are proof-irrelevant: witness sets `⊆ {∅}`. -/
  prop : ∀ (p₁ : M.M₁.U 0) (p₂ : M.M₂.U 0) (R : ZFSet.{w}), R ∈ M.U 0 p₁ p₂ →
    ∀ x₁ x₂, ∀ z ∈ M.witAt R x₁ x₂, z = ∅
  /-- Admissible relations are closed under `Π`. -/
  pi : ∀ (l₁ l₂ : Nat) (A₁ : M.M₁.U l₁) (A₂ : M.M₂.U l₁) (B₁ : M.M₁.El A₁ → M.M₁.U l₂)
    (B₂ : M.M₂.El A₂ → M.M₂.U l₂) (RA : ZFSet.{w})
    (RF : M.M₁.Obj → M.M₂.Obj → ZFSet.{w} → ZFSet.{w}), RA ∈ M.U l₁ A₁ A₂ →
    (∀ (y₁ : M.M₁.El A₁) (y₂ : M.M₂.El A₂),
      ∀ r ∈ M.witAt RA (M.M₁.enc ⟨l₁, A₁⟩ y₁) (M.M₂.enc ⟨l₁, A₂⟩ y₂),
        RF (M.M₁.enc ⟨l₁, A₁⟩ y₁) (M.M₂.enc ⟨l₁, A₂⟩ y₂) r ∈ M.U l₂ (B₁ y₁) (B₂ y₂)) →
    M.piWS l₁ l₂ A₁ A₂ B₁ B₂ RA RF ∈ M.U (Nat.imax l₁ l₂) (M.M₁.pi A₁ B₁) (M.M₂.pi A₂ B₂)

/-- The `Π` law at semantic types given by equations (for the clause of `denH`, whose domain is
`decode` of a value). -/
theorem piWS_mem' {M : HModelS.{w}} (L : HLawsS M) {k₁ k₂ : Nat} {c₁ : M.M₁.U k₁}
    {c₂ : M.M₂.U k₁} (D₁ : M.M₁.Ty) (D₂ : M.M₂.Ty) (hD₁ : D₁ = ⟨k₁, c₁⟩) (hD₂ : D₂ = ⟨k₁, c₂⟩)
    (B₁ : M.M₁.Elt D₁ → M.M₁.U k₂) (B₂ : M.M₂.Elt D₂ → M.M₂.U k₂) (RA : ZFSet.{w})
    (RF : M.M₁.Obj → M.M₂.Obj → ZFSet.{w} → ZFSet.{w}) (hRA : RA ∈ M.U k₁ c₁ c₂)
    (hRF : ∀ (y₁ : M.M₁.Elt D₁) (y₂ : M.M₂.Elt D₂),
      ∀ r ∈ M.witAt RA (M.M₁.enc D₁ y₁) (M.M₂.enc D₂ y₂),
        RF (M.M₁.enc D₁ y₁) (M.M₂.enc D₂ y₂) r ∈ M.U k₂ (B₁ y₁) (B₂ y₂)) :
    open Classical in
    (Aczel.lam (M.D₁ (M.M₁.decode (M.M₁.tyVal (M.M₁.piTy D₁ k₂ B₁)))) fun f₁ =>
      Aczel.lam (M.D₂ (M.M₂.decode (M.M₂.tyVal (M.M₂.piTy D₂ k₂ B₂)))) fun f₂ =>
        (if k₂ = 0 then trunc else id) <|
        Aczel.pi (M.D₁ D₁) fun a₁ => Aczel.pi (M.D₂ D₂) fun a₂ =>
          Aczel.pi (M.witAt RA (M.d₁ D₁ a₁) (M.d₂ D₂ a₂)) fun r =>
            M.witAt (RF (M.d₁ D₁ a₁) (M.d₂ D₂ a₂) r)
              (M.M₁.app (M.d₁ (M.M₁.decode (M.M₁.tyVal (M.M₁.piTy D₁ k₂ B₁))) f₁) (M.d₁ D₁ a₁))
              (M.M₂.app (M.d₂ (M.M₂.decode (M.M₂.tyVal (M.M₂.piTy D₂ k₂ B₂))) f₂)
                (M.d₂ D₂ a₂))) ∈
      M.U (Nat.imax k₁ k₂) (M.M₁.decodeAt _ (M.M₁.tyVal (M.M₁.piTy D₁ k₂ B₁)))
        (M.M₂.decodeAt _ (M.M₂.tyVal (M.M₂.piTy D₂ k₂ B₂))) := by
  subst hD₁
  subst hD₂
  have e₁ : M.M₁.decodeAt (Nat.imax k₁ k₂) (M.M₁.tyVal (M.M₁.piTy ⟨k₁, c₁⟩ k₂ B₁)) =
      M.M₁.pi c₁ B₁ := M.M₁.decodeAt_tyVal (M.M₁.piTy ⟨k₁, c₁⟩ k₂ B₁)
  have e₂ : M.M₂.decodeAt (Nat.imax k₁ k₂) (M.M₂.tyVal (M.M₂.piTy ⟨k₁, c₂⟩ k₂ B₂)) =
      M.M₂.pi c₂ B₂ := M.M₂.decodeAt_tyVal (M.M₂.piTy ⟨k₁, c₂⟩ k₂ B₂)
  rw [e₁, e₂, M.M₁.decode_tyVal, M.M₂.decode_tyVal]
  exact L.pi k₁ k₂ c₁ c₂ B₁ B₂ RA RF hRA hRF

/-! ## The judgement -/

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat} (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁)
  (H₂ : HeadSem ζ M.M₂) (HR : HeadSemH ζ M) (ν : Param ℓ → Nat)

/-- Relational valuations of a context: a witness for each variable, at the relation of its type. -/
def HRelCtx : {n : Nat} → Ctx ζ ℓ 0 n → (Fin n → M.M₁.Obj) → (Fin n → M.M₂.Obj) →
    (Fin n → ZFSet.{w}) → Prop
  | _, .nil, _, _, _ => True
  | _, .snoc Γ t, γ₁, γ₂, ρ =>
      HRelCtx Γ (Fin.init γ₁) (Fin.init γ₂) (Fin.init ρ) ∧
        ρ (Fin.last _) ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t (Fin.init γ₁) (Fin.init γ₂)
          (Fin.init ρ)) (γ₁ (Fin.last _)) (γ₂ (Fin.last _))

/-- **The relational judgement**: equal relational denotations, and the relational denotation of
`e₁` is a witness at `t` between the values of `e₁`. -/
def HSound {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e₁ e₂ t : Expr ζ ℓ n) : Prop :=
  ∀ (γ₁ : Fin n → M.M₁.Obj) (γ₂ : Fin n → M.M₂.Obj) (ρ : Fin n → ZFSet.{w}),
    CtxVal E M.M₁ H₁ ν Γ γ₁ → CtxVal E M.M₂ H₂ ν Γ γ₂ → HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ →
    denH E M H₁ H₂ HR ν Γ e₁ γ₁ γ₂ ρ = denH E M H₁ H₂ HR ν Γ e₂ γ₁ γ₂ ρ ∧
      denH E M H₁ H₂ HR ν Γ e₁ γ₁ γ₂ ρ ∈
        M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ) (den E M.M₁ H₁ ν Γ e₁ γ₁)
          (den E M.M₂ H₂ ν Γ e₁ γ₂)

variable {E M H₁ H₂ HR ν}

theorem hrelCtx_snoc {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {γ₁ : Fin n → M.M₁.Obj}
    {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}} {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj}
    {r : ZFSet.{w}} :
    HRelCtx E M H₁ H₂ HR ν (Γ.snoc t) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r) ↔
      HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ ∧
        r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ) x₁ x₂ := by
  simp [HRelCtx]

/-! ## Context lookup, conversion, admissibility at types -/

theorem hrelCtx_get (hE : EnvWF E) : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok →
    ∀ {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}},
    HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ →
    ∀ v, ρ v ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (Γ.get v) γ₁ γ₂ ρ) (γ₁ v) (γ₂ v)
  | 0, _, _, _, _, _, _, v => Fin.elim0 v
  | n + 1, .snoc Γ t, hΓ, γ₁, γ₂, ρ, hρ, v => by
    have hΓ' := hΓ.init
    obtain ⟨u, ht⟩ : E[Γ] ⊢ t typ := by cases hΓ with | snoc _ h => exact h
    rw [← Fin.snoc_init_self γ₁, ← Fin.snoc_init_self γ₂, ← Fin.snoc_init_self ρ] at hρ ⊢
    obtain ⟨hρ', hr⟩ := hrelCtx_snoc.1 hρ
    cases v using Fin.lastCases with
    | last =>
      rw [Ctx.get_last, denH_wk hE hΓ' ⟨u, ht⟩ ht]
      simpa using hr
    | cast v =>
      obtain ⟨u', hv⟩ := CtxWF.get v hΓ'
      rw [Γ.get_snoc t v.castSucc (Nat.ne_of_lt v.isLt)]
      simp only [Fin.castLT_castSucc]
      rw [denH_wk hE hΓ' ⟨u, ht⟩ hv]
      simpa using hrelCtx_get hE hΓ' hρ' v

/-- The relational denotation of a typed term does not change under conversion of the last type. -/
theorem denH_conv (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {t₁ t₂ : Expr ζ ℓ n} {l : Level ℓ} (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l) {e T : Expr ζ ℓ (n + 1)}
    (he : E[Γ.snoc t₁] ⊢ e : T) (δ₁ : Fin (n + 1) → M.M₁.Obj) (δ₂ : Fin (n + 1) → M.M₂.Obj)
    (ρ : Fin (n + 1) → ZFSet.{w}) :
    denH E M H₁ H₂ HR ν (Γ.snoc t₂) e δ₁ δ₂ ρ = denH E M H₁ H₂ HR ν (Γ.snoc t₁) e δ₁ δ₂ ρ := by
  have hΓ₁ : E[Γ.snoc t₁] ⊢ ok := hΓ.snoc ⟨l, ht.left⟩
  have hΓ₂ : E[Γ.snoc t₂] ⊢ ok := hΓ.snoc ⟨l, ht.right⟩
  have h := denH_subst (M := M) (H₁ := H₁) (H₂ := H₂) (HR := HR) (ν := ν) hE hΓ₁ hΓ₂
    (substWF_conv ht hΓ₂) he δ₁ δ₂ ρ
  rw [Expr.subst_id] at h
  rw [h]
  congr 1 <;> funext v <;> simp [Subst.id]

/-- The witness of a type is an admissible relation at its level. -/
theorem adm_of_hsound {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t t₂ : Expr ζ ℓ n} {l : Level ℓ}
    (ih : HSound E M H₁ H₂ HR ν Γ t t₂ (.sort l)) (s₁ : Sound E M.M₁ H₁ ν Γ t t₂ (.sort l))
    (s₂ : Sound E M.M₂ H₂ ν Γ t t₂ (.sort l)) {γ₁ : Fin n → M.M₁.Obj}
    {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}} (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁)
    (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂) (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ) :
    denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ ∈ M.U (l.eval ν)
      (M.M₁.decodeAt _ (den E M.M₁ H₁ ν Γ t γ₁)) (M.M₂.decodeAt _ (den E M.M₂ H₂ ν Γ t γ₂)) := by
  have h := (ih γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  have m₁ := (s₁ γ₁ hγ₁).2
  have m₂ := (s₂ γ₂ hγ₂).2
  rw [den_sort, decode_sortVal] at m₁ m₂
  rwa [denH_sort, HModelS.witAt_uR _ _ m₁ m₂] at h

/-- Related proofs have the canonical witness `∅`. -/
theorem wit_prop (L : HLawsS M) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {p p₂ : Expr ζ ℓ n} {l : Level ℓ}
    (hl : l.eval ν = 0) (ih : HSound E M H₁ H₂ HR ν Γ p p₂ (.sort l))
    (s₁ : Sound E M.M₁ H₁ ν Γ p p₂ (.sort l)) (s₂ : Sound E M.M₂ H₂ ν Γ p p₂ (.sort l))
    {γ₁ : Fin n → M.M₁.Obj}
    {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}} (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁)
    (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂) (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ) {x₁ : M.M₁.Obj}
    {x₂ : M.M₂.Obj} {z : ZFSet.{w}}
    (hz : z ∈ M.witAt (denH E M H₁ H₂ HR ν Γ p γ₁ γ₂ ρ) x₁ x₂) : z = ∅ := by
  have h := adm_of_hsound ih s₁ s₂ hγ₁ hγ₂ hρ
  revert h
  generalize l.eval ν = k at hl
  subst hl
  intro h
  exact L.prop _ _ _ h x₁ x₂ z hz

/-! ## The rules without heads -/

section Cases

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- `var`. -/
theorem hcaseS_var (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (v : Var n) :
    HSound E M H₁ H₂ HR ν Γ (.var v) (.var v) (Γ.get v) := fun _ _ _ _ _ hρ =>
  ⟨rfl, by simpa using hrelCtx_get hE hΓ hρ v⟩

/-- `symm`. -/
theorem hcaseS_symm {e₁ e₂ t : Expr ζ ℓ n} (s₁ : Sound E M.M₁ H₁ ν Γ e₁ e₂ t)
    (s₂ : Sound E M.M₂ H₂ ν Γ e₁ e₂ t) (ih : HSound E M H₁ H₂ HR ν Γ e₁ e₂ t) :
    HSound E M H₁ H₂ HR ν Γ e₂ e₁ t := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he, hm⟩ := ih γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [← (s₁ γ₁ hγ₁).1, ← (s₂ γ₂ hγ₂).1, ← he]
  exact ⟨rfl, hm⟩

/-- `trans`. -/
theorem hcaseS_trans {e₁ e₂ e₃ t : Expr ζ ℓ n} (ih₁ : HSound E M H₁ H₂ HR ν Γ e₁ e₂ t)
    (ih₂ : HSound E M H₁ H₂ HR ν Γ e₂ e₃ t) : HSound E M H₁ H₂ HR ν Γ e₁ e₃ t := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he₁, hm⟩ := ih₁ γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  exact ⟨he₁.trans (ih₂ γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1, hm⟩

/-- `sortDF`. -/
theorem hcaseS_sort (L : HLawsS M) (l : Level ℓ) :
    HSound E M H₁ H₂ HR ν Γ (.sort l) (.sort l) (.sort l.succ) := by
  intro γ₁ γ₂ ρ _ _ _
  refine ⟨rfl, ?_⟩
  have h₁ : M.M₁.Mem (den E M.M₁ H₁ ν Γ (.sort l) γ₁) (M.univ₁ (l.succ.eval ν)) := by
    rw [den_sort, Level.eval_succ]
    exact M.M₁.mem_univ_iff.2 ⟨_, rfl⟩
  have h₂ : M.M₂.Mem (den E M.M₂ H₂ ν Γ (.sort l) γ₂) (M.univ₂ (l.succ.eval ν)) := by
    rw [den_sort, Level.eval_succ]
    exact M.M₂.mem_univ_iff.2 ⟨_, rfl⟩
  rw [denH_sort, denH_sort, HModelS.witAt_uR _ _ h₁ h₂, den_sort, den_sort, sortVal, sortVal,
    Level.eval_succ, M.M₁.decodeAt_tyVal', M.M₂.decodeAt_tyVal']
  exact L.sort _

/-- `defeqDF`. -/
theorem hcaseS_defeq {e₁ e₂ t₁ t₂ : Expr ζ ℓ n} {l : Level ℓ}
    (iht : HSound E M H₁ H₂ HR ν Γ t₁ t₂ (.sort l)) (ihe : HSound E M H₁ H₂ HR ν Γ e₁ e₂ t₁) :
    HSound E M H₁ H₂ HR ν Γ e₁ e₂ t₂ := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he, hm⟩ := ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  refine ⟨he, ?_⟩
  rwa [← (iht γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]

/-- `zeta`. -/
theorem hcaseS_zeta {t v r : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (ihb : HSound E M H₁ H₂ HR ν Γ (e'.inst v) (e'.inst v) r) :
    HSound E M H₁ H₂ HR ν Γ (.letE t v e') (e'.inst v) r := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [denH_letE, den_letE, den_letE]
  exact ⟨rfl, (ihb γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2⟩

/-- `proofIrrel`. -/
theorem hcaseS_proofIrrel (L : HLawsS M) {p h₁ h₂ : Expr ζ ℓ n}
    (sp₁ : Sound E M.M₁ H₁ ν Γ p p .prop) (sp₂ : Sound E M.M₂ H₂ ν Γ p p .prop)
    (ihp : HSound E M H₁ H₂ HR ν Γ p p .prop) (ih₁ : HSound E M H₁ H₂ HR ν Γ h₁ h₁ p)
    (ih₂ : HSound E M H₁ H₂ HR ν Γ h₂ h₂ p) : HSound E M H₁ H₂ HR ν Γ h₁ h₂ p := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have m₁ := (ih₁ γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  have m₂ := (ih₂ γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  refine ⟨?_, m₁⟩
  rw [wit_prop L (Level.eval_zero ν) ihp sp₁ sp₂ hγ₁ hγ₂ hρ m₁,
    wit_prop L (Level.eval_zero ν) ihp sp₁ sp₂ hγ₁ hγ₂ hρ m₂]

/-- The relation at a `∀` type between two members, unfolded. -/
theorem witAt_forallE (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj}
    {ρ : Fin n → ZFSet.{w}} {f₁ : M.M₁.Obj} {f₂ : M.M₂.Obj}
    (hf₁ : M.M₁.Mem f₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁)))
    (hf₂ : M.M₂.Mem f₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂))) :
    open Classical in
    M.witAt (denH E M H₁ H₂ HR ν Γ (.forallE t t') γ₁ γ₂ ρ) f₁ f₂ =
      (if l₂.eval ν = 0 then trunc else id)
        (Aczel.pi (M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁))) fun a₁ =>
          Aczel.pi (M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂))) fun a₂ =>
          Aczel.pi (M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ)
              (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁)
              (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂)) fun r =>
            M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc t) t'
                (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁
                  (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
                (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂
                  (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))
                (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
              (M.M₁.app f₁ (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
              (M.M₂.app f₂ (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))) := by
  rw [denH_forallE, HModelS.witAt_lam _ _ _ _ _ _ (code_mem_codesOf hf₁) (code_mem_codesOf hf₂),
    tyLevel_eq hE (hΓ.snoc ⟨_, ht⟩) ht', M.d₁_code hf₁, M.d₂_code hf₂]

/-- Instances of a member of a `∀` relation at related arguments. -/
theorem wit_app_of_forallE (L : HLawsS M) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (stt₁ : Sound E M.M₁ H₁ ν (Γ.snoc t) t' t' (.sort l₂))
    (stt₂ : Sound E M.M₂ H₂ ν (Γ.snoc t) t' t' (.sort l₂))
    (iht' : HSound E M H₁ H₂ HR ν (Γ.snoc t) t' t' (.sort l₂))
    {γ₁ : Fin n → M.M₁.Obj} {γ₂ : Fin n → M.M₂.Obj} {ρ : Fin n → ZFSet.{w}}
    {f₁ : M.M₁.Obj} {f₂ : M.M₂.Obj} {F : ZFSet.{w}}
    (hf₁ : M.M₁.Mem f₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁)))
    (hf₂ : M.M₂.Mem f₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂)))
    (hF : F ∈ M.witAt (denH E M H₁ H₂ HR ν Γ (.forallE t t') γ₁ γ₂ ρ) f₁ f₂)
    {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj} {r : ZFSet.{w}}
    (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁) (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂)
    (hx₁ : M.M₁.Mem x₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)))
    (hx₂ : M.M₂.Mem x₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)))
    (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ)
    (hr : r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ) x₁ x₂) :
    Aczel.app (Aczel.app (Aczel.app F (M.code₁ x₁)) (M.code₂ x₂)) r ∈
      M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
        (M.M₁.app f₁ x₁) (M.M₂.app f₂ x₂) := by
  classical
  rw [witAt_forallE hE hΓ ht ht' hf₁ hf₂] at hF
  have hr' : r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ)
      (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) (M.code₁ x₁))
      (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) (M.code₂ x₂)) := by
    rw [M.d₁_code hx₁, M.d₂_code hx₂]
    exact hr
  have hγ₁' := ctxVal_init.2 ⟨hγ₁, hx₁⟩
  have hγ₂' := ctxVal_init.2 ⟨hγ₂, hx₂⟩
  by_cases hl : l₂.eval ν = 0
  · simp only [hl, ite_true] at hF
    obtain ⟨rfl, g, hg⟩ := mem_trunc.1 hF
    have k1 := aczel_app_mem_pi hg (code_mem_codesOf hx₁)
    have k2 := aczel_app_mem_pi k1 (code_mem_codesOf hx₂)
    have k3 := aczel_app_mem_pi k2 hr'
    simp only [M.d₁_code hx₁, M.d₂_code hx₂] at k3
    rw [Aczel.app_empty, Aczel.app_empty, Aczel.app_empty]
    have h0 := wit_prop L hl iht' stt₁ stt₂ hγ₁' hγ₂' (hrelCtx_snoc.2 ⟨hρ, hr⟩) k3
    rwa [h0] at k3
  · simp only [hl, ite_false, id] at hF
    have k1 := aczel_app_mem_pi hF (code_mem_codesOf hx₁)
    have k2 := aczel_app_mem_pi k1 (code_mem_codesOf hx₂)
    have k3 := aczel_app_mem_pi k2 hr'
    simpa only [M.d₁_code hx₁, M.d₂_code hx₂] using k3

/-- `appDF`. -/
theorem hcaseS_app (L : HLawsS M) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {f₁ f₂ a₁ a₂ t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (ha : E[Γ] ⊢ a₁ ≡ a₂ : t)
    (stt₁ : Sound E M.M₁ H₁ ν (Γ.snoc t) t' t' (.sort l₂))
    (stt₂ : Sound E M.M₂ H₂ ν (Γ.snoc t) t' t' (.sort l₂))
    (sf₁ : Sound E M.M₁ H₁ ν Γ f₁ f₂ (.forallE t t'))
    (sf₂ : Sound E M.M₂ H₂ ν Γ f₁ f₂ (.forallE t t'))
    (sa₁ : Sound E M.M₁ H₁ ν Γ a₁ a₂ t) (sa₂ : Sound E M.M₂ H₂ ν Γ a₁ a₂ t)
    (iht' : HSound E M H₁ H₂ HR ν (Γ.snoc t) t' t' (.sort l₂))
    (ihf : HSound E M H₁ H₂ HR ν Γ f₁ f₂ (.forallE t t')) (iha : HSound E M H₁ H₂ HR ν Γ a₁ a₂ t) :
    HSound E M H₁ H₂ HR ν Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨ef, mf⟩ := ihf γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨ea, ma⟩ := iha γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  refine ⟨by rw [denH_app, denH_app, ef, ea, (sa₁ γ₁ hγ₁).1, (sa₂ γ₂ hγ₂).1], ?_⟩
  rw [denH_app, denH_inst hE hΓ ht' ha.left, den_app, den_app]
  exact wit_app_of_forallE L hE hΓ ht ht' stt₁ stt₂ iht' (sf₁ γ₁ hγ₁).2 (sf₂ γ₂ hγ₂).2 mf
    hγ₁ hγ₂ (sa₁ γ₁ hγ₁).2 (sa₂ γ₂ hγ₂).2 hρ ma

/-- `beta`. -/
theorem hcaseS_beta (L : HLawsS M) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {e t : Expr ζ ℓ n} {e' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (he' : E[Γ.snoc t] ⊢ e' : t') (he : E[Γ] ⊢ e : t)
    (se₁ : Sound E M.M₁ H₁ ν Γ e e t) (se₂ : Sound E M.M₂ H₂ ν Γ e e t)
    (sti₁ : Sound E M.M₁ H₁ ν Γ (t'.inst e) (t'.inst e) (.sort l₂))
    (sti₂ : Sound E M.M₂ H₂ ν Γ (t'.inst e) (t'.inst e) (.sort l₂))
    (sb₁ : Sound E M.M₁ H₁ ν Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e))
    (sb₂ : Sound E M.M₂ H₂ ν Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e))
    (ihe : HSound E M H₁ H₂ HR ν Γ e e t)
    (ihti : HSound E M H₁ H₂ HR ν Γ (t'.inst e) (t'.inst e) (.sort l₂))
    (ihb : HSound E M H₁ H₂ HR ν Γ (e'.inst e) (e'.inst e) (t'.inst e)) :
    HSound E M H₁ H₂ HR ν Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨_, mb⟩ := ihb γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hv₁ := (se₁ γ₁ hγ₁).2
  have hv₂ := (se₂ γ₂ hγ₂).2
  have heq : denH E M H₁ H₂ HR ν Γ (.app (.lam t e') e) γ₁ γ₂ ρ =
      denH E M H₁ H₂ HR ν Γ (e'.inst e) γ₁ γ₂ ρ := by
    rw [denH_app, denH_lam, bodyLevel_eq hE hΓt he' ht']
    by_cases hl : l₂.eval ν = 0
    · simp only [hl, ite_true]
      rw [Aczel.app_empty, Aczel.app_empty, Aczel.app_empty]
      exact (wit_prop L hl ihti sti₁ sti₂ hγ₁ hγ₂ hρ mb).symm
    · simp only [hl, ite_false]
      rw [Aczel.app_lam (code_mem_codesOf hv₁), Aczel.app_lam (code_mem_codesOf hv₂)]
      simp only [M.d₁_code hv₁, M.d₂_code hv₂]
      rw [Aczel.app_lam (ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2, denH_inst hE hΓ he' he]
  refine ⟨heq, ?_⟩
  rw [heq, (sb₁ γ₁ hγ₁).1, (sb₂ γ₂ hγ₂).1]
  exact mb

/-- `lamDF`. -/
theorem hcaseS_lam (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {t₁ t₂ : Expr ζ ℓ n} {e₁' e₂' t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁) (ht₁ : E[Γ.snoc t₁] ⊢ t' : .sort l₂)
    (ht₂ : E[Γ.snoc t₂] ⊢ t' : .sort l₂) (he₁ : E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t')
    (he₂ : E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t')
    (st₁ : Sound E M.M₁ H₁ ν Γ t₁ t₂ (.sort l₁)) (st₂ : Sound E M.M₂ H₂ ν Γ t₁ t₂ (.sort l₁))
    (stt₁ : Sound E M.M₁ H₁ ν (Γ.snoc t₁) t' t' (.sort l₂))
    (stt₂ : Sound E M.M₂ H₂ ν (Γ.snoc t₁) t' t' (.sort l₂))
    (se₁ : Sound E M.M₁ H₁ ν (Γ.snoc t₁) e₁' e₂' t')
    (se₂ : Sound E M.M₂ H₂ ν (Γ.snoc t₁) e₁' e₂' t')
    (sl₁ : Sound E M.M₁ H₁ ν Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t'))
    (sl₂ : Sound E M.M₂ H₂ ν Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t'))
    (iht : HSound E M H₁ H₂ HR ν Γ t₁ t₂ (.sort l₁))
    (ihe₁ : HSound E M H₁ H₂ HR ν (Γ.snoc t₁) e₁' e₂' t') :
    HSound E M H₁ H₂ HR ν Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t') := by
  classical
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
  have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
  obtain ⟨et, _⟩ := iht γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  -- the body at related arguments
  have key : ∀ (x₁ : M.M₁.Obj) (x₂ : M.M₂.Obj) (r : ZFSet.{w}),
      M.M₁.Mem x₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t₁ γ₁)) →
      M.M₂.Mem x₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t₁ γ₂)) →
      r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t₁ γ₁ γ₂ ρ) x₁ x₂ →
      CtxVal E M.M₁ H₁ ν (Γ.snoc t₁) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁) ∧
      CtxVal E M.M₂ H₂ ν (Γ.snoc t₁) (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) ∧
      HRelCtx E M H₁ H₂ HR ν (Γ.snoc t₁) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r) :=
    fun _ _ _ hm₁ hm₂ hr =>
      ⟨ctxVal_init.2 ⟨hγ₁, hm₁⟩, ctxVal_init.2 ⟨hγ₂, hm₂⟩, hrelCtx_snoc.2 ⟨hρ, hr⟩⟩
  have happ : ∀ (x₁ : M.M₁.Obj) (x₂ : M.M₂.Obj) (r : ZFSet.{w}),
      M.M₁.Mem x₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t₁ γ₁)) →
      M.M₂.Mem x₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t₁ γ₂)) →
      r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t₁ γ₁ γ₂ ρ) x₁ x₂ →
      denH E M H₁ H₂ HR ν (Γ.snoc t₁) e₁' (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
          (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r) ∈
        M.witAt (denH E M H₁ H₂ HR ν (Γ.snoc t₁) t' (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
          (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
          (M.M₁.app (den E M.M₁ H₁ ν Γ (.lam t₁ e₁') γ₁) x₁)
          (M.M₂.app (den E M.M₂ H₂ ν Γ (.lam t₁ e₁') γ₂) x₂) := by
    intro x₁ x₂ r hm₁ hm₂ hr
    obtain ⟨h₁, h₂, h₃⟩ := key x₁ x₂ r hm₁ hm₂ hr
    obtain ⟨y₁, rfl⟩ := hm₁
    obtain ⟨y₂, rfl⟩ := hm₂
    rw [den_lam_eq hE hΓ₁ he₁.left ht₁, den_lam_eq hE hΓ₁ he₁.left ht₁,
      M.M₁.beta _ _ y₁ (body_mem hγ₁ stt₁ se₁), M.M₂.beta _ _ y₂ (body_mem hγ₂ stt₂ se₂)]
    exact (ihe₁ _ _ _ h₁ h₂ h₃).2
  refine ⟨?_, ?_⟩
  · rw [denH_lam, denH_lam, bodyLevel_eq hE hΓ₁ he₁.left ht₁, bodyLevel_eq hE hΓ₂ he₂.right ht₂,
      ← et, ← (st₁ γ₁ hγ₁).1, ← (st₂ γ₂ hγ₂).1]
    refine if_congr Iff.rfl rfl ?_
    refine Aczel.lam_congr fun a₁ ha₁ => Aczel.lam_congr fun a₂ ha₂ =>
      Aczel.lam_congr fun r hr => ?_
    obtain ⟨h₁, h₂, h₃⟩ := key _ _ r (decIn_mem ha₁).1 (decIn_mem ha₂).1 hr
    rw [denH_conv hE hΓ ht he₁.right]
    exact (ihe₁ _ _ _ h₁ h₂ h₃).1
  · rw [witAt_forallE hE hΓ ht.left ht₁ (sl₁ γ₁ hγ₁).2 (sl₂ γ₂ hγ₂).2, denH_lam,
      bodyLevel_eq hE hΓ₁ he₁.left ht₁]
    by_cases hl : l₂.eval ν = 0
    · simp only [hl, ite_true]
      refine mem_trunc.2 ⟨rfl, ?_⟩
      exact aczel_pi_nonempty fun a₁ ha₁ => aczel_pi_nonempty fun a₂ ha₂ =>
        aczel_pi_nonempty fun r hr => ⟨_, happ _ _ r (decIn_mem ha₁).1 (decIn_mem ha₂).1 hr⟩
    · simp only [hl, ite_false, id]
      exact aczel_lam_mem_pi fun a₁ ha₁ => aczel_lam_mem_pi fun a₂ ha₂ =>
        aczel_lam_mem_pi fun r hr => happ _ _ r (decIn_mem ha₁).1 (decIn_mem ha₂).1 hr

/-- `forallEDF`. -/
theorem hcaseS_forallE (L : HLawsS M) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁) (h₁ : E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂)
    (h₂ : E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' : .sort l₂)
    (st₁ : Sound E M.M₁ H₁ ν Γ t₁ t₂ (.sort l₁)) (st₂ : Sound E M.M₂ H₂ ν Γ t₁ t₂ (.sort l₁))
    (s'₁ : Sound E M.M₁ H₁ ν (Γ.snoc t₁) t₁' t₂' (.sort l₂))
    (s'₂ : Sound E M.M₂ H₂ ν (Γ.snoc t₁) t₁' t₂' (.sort l₂))
    (sf₁ : Sound E M.M₁ H₁ ν Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (l₁.imax l₂)))
    (sf₂ : Sound E M.M₂ H₂ ν Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (l₁.imax l₂)))
    (iht : HSound E M H₁ H₂ HR ν Γ t₁ t₂ (.sort l₁))
    (ih₁ : HSound E M H₁ H₂ HR ν (Γ.snoc t₁) t₁' t₂' (.sort l₂)) :
    HSound E M H₁ H₂ HR ν Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (l₁.imax l₂)) := by
  classical
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
  have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
  obtain ⟨et, _⟩ := iht γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have key : ∀ (x₁ : M.M₁.Obj) (x₂ : M.M₂.Obj) (r : ZFSet.{w}),
      M.M₁.Mem x₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t₁ γ₁)) →
      M.M₂.Mem x₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t₁ γ₂)) →
      r ∈ M.witAt (denH E M H₁ H₂ HR ν Γ t₁ γ₁ γ₂ ρ) x₁ x₂ →
      CtxVal E M.M₁ H₁ ν (Γ.snoc t₁) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁) ∧
      CtxVal E M.M₂ H₂ ν (Γ.snoc t₁) (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) ∧
      HRelCtx E M H₁ H₂ HR ν (Γ.snoc t₁) (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r) :=
    fun _ _ _ hm₁ hm₂ hr =>
      ⟨ctxVal_init.2 ⟨hγ₁, hm₁⟩, ctxVal_init.2 ⟨hγ₂, hm₂⟩, hrelCtx_snoc.2 ⟨hρ, hr⟩⟩
  refine ⟨?_, ?_⟩
  · rw [denH_forallE, denH_forallE, ← (sf₁ γ₁ hγ₁).1, ← (sf₂ γ₂ hγ₂).1,
      tyLevel_eq hE hΓ₁ h₁.left, tyLevel_eq hE hΓ₂ h₂.right, ← et, ← (st₁ γ₁ hγ₁).1,
      ← (st₂ γ₂ hγ₂).1]
    refine congrArg _ (funext fun f₁ => congrArg _ (funext fun f₂ => congrArg _ ?_))
    refine Aczel.pi_congr fun a₁ ha₁ => Aczel.pi_congr fun a₂ ha₂ =>
      Aczel.pi_congr fun r hr => ?_
    obtain ⟨k₁, k₂, k₃⟩ := key _ _ r (decIn_mem ha₁).1 (decIn_mem ha₂).1 hr
    rw [denH_conv hE hΓ ht h₁.right, (ih₁ _ _ _ k₁ k₂ k₃).1]
  · have hm₁ := (st₁ γ₁ hγ₁).2
    have hm₂ := (st₂ γ₂ hγ₂).2
    rw [den_sort] at hm₁ hm₂
    have hF₁ := (sf₁ γ₁ hγ₁).2
    have hF₂ := (sf₂ γ₂ hγ₂).2
    rw [den_sort, decode_sortVal] at hF₁ hF₂
    rw [denH_sort, HModelS.witAt_uR _ _ hF₁ hF₂, Level.eval_imax, denH_forallE,
      tyLevel_eq hE hΓ₁ h₁.left, den_forallE_eq hE hΓ₁ h₁.left γ₁,
      den_forallE_eq hE hΓ₁ h₁.left γ₂]
    refine piWS_mem' L _ _ (decode_of_mem_sortVal hm₁) (decode_of_mem_sortVal hm₂) _ _ _
      (fun x₁ x₂ r => denH E M H₁ H₂ HR ν (Γ.snoc t₁) t₁' (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ x₁)
        (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ x₂) (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
      (adm_of_hsound iht st₁ st₂ hγ₁ hγ₂ hρ) fun y₁ y₂ r hr => ?_
    obtain ⟨k₁, k₂, k₃⟩ := key _ _ r ⟨y₁, rfl⟩ ⟨y₂, rfl⟩ hr
    exact adm_of_hsound ih₁ s'₁ s'₂ k₁ k₂ k₃

/-- `eta`. -/
theorem hcaseS_eta (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {e t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {l₁ l₂ : Level ℓ}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂)
    (htw : E[Γ.snoc t] ⊢ t.wk : .sort l₁)
    (hew : E[Γ.snoc t] ⊢ e.wk : .forallE t.wk (t'.wkFrom n)) (he : E[Γ] ⊢ e : .forallE t t')
    (se₁ : Sound E M.M₁ H₁ ν Γ e e (.forallE t t')) (se₂ : Sound E M.M₂ H₂ ν Γ e e (.forallE t t'))
    (sη₁ : Sound E M.M₁ H₁ ν Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t'))
    (sη₂ : Sound E M.M₂ H₂ ν Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t'))
    (ihe : HSound E M H₁ H₂ HR ν Γ e e (.forallE t t')) :
    HSound E M H₁ H₂ HR ν Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t') := by
  classical
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hΓt : E[Γ.snoc t] ⊢ ok := hΓ.snoc ⟨_, ht⟩
  have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
    have hvar := hΓt.var (Fin.last n)
    rwa [Ctx.get_last] at hvar
  have htwk' := ht'.wkFrom Γ #t[t] t
  have hbody : E[Γ.snoc t] ⊢ .app e.wk (.var (Fin.last n)) : t' := by
    have hb := Defeq.appDF htw htwk' hew hvar (by rw [Expr.inst_wkFrom_last]; exact ht')
    rwa [Expr.inst_wkFrom_last] at hb
  obtain ⟨_, me⟩ := ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [witAt_forallE hE hΓ ht ht' (se₁ γ₁ hγ₁).2 (se₂ γ₂ hγ₂).2] at me
  have heq : denH E M H₁ H₂ HR ν Γ (.lam t (.app e.wk (.var (Fin.last n)))) γ₁ γ₂ ρ =
      denH E M H₁ H₂ HR ν Γ e γ₁ γ₂ ρ := by
    rw [denH_lam, bodyLevel_eq hE hΓt hbody ht']
    by_cases hl : l₂.eval ν = 0
    · simp only [hl, ite_true] at me ⊢
      exact (mem_trunc.1 me).1.symm
    · simp only [hl, ite_false, id] at me ⊢
      conv_rhs => rw [← aczel_lam_app_pi me]
      refine Aczel.lam_congr fun a₁ ha₁ => ?_
      have k1 := aczel_app_mem_pi me ha₁
      conv_rhs => rw [← aczel_lam_app_pi k1]
      refine Aczel.lam_congr fun a₂ ha₂ => ?_
      have k2 := aczel_app_mem_pi k1 ha₂
      conv_rhs => rw [← aczel_lam_app_pi k2]
      refine Aczel.lam_congr fun r _ => ?_
      rw [denH_app, denH_wk hE hΓ ⟨_, ht⟩ he, den_var, Fin.snoc_last, den_var, Fin.snoc_last,
        denH_var, Fin.snoc_last, (decIn_mem ha₁).2, (decIn_mem ha₂).2]
  refine ⟨heq, ?_⟩
  rw [heq, (sη₁ γ₁ hγ₁).1, (sη₂ γ₂ hγ₂).1, witAt_forallE hE hΓ ht ht' (se₁ γ₁ hγ₁).2
    (se₂ γ₂ hγ₂).2]
  exact me

end Cases

/-! ## The head rules

`HHeadSound` is Metalean's `HeadSound` with the relational judgement `HSound`: for each rule of
`Defeq` whose conclusion has a head, the rule is sound for `denH` when its premises are. It is the
only hypothesis on the relational head semantics `HR` (compare `HRelAtomRulesS`). Its
constructor rule also takes the typing derivation of the constructor's target (premise of
`Defeq.ctorDF`, absent from Metalean's `HeadSound.ctor`), so that the values of a constructor in
the two models can be read off Metalean's soundness. -/

variable (E M H₁ H₂ HR ν) in
/-- The relational soundness of the head rules, from the relational soundness of their premises. -/
structure HHeadSound : Prop where
  const : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {kind : ConstKind} {nl : Nat}
    {η : Head ζ (.const kind nl)} {ls : Fin nl → Level ℓ} {l : Level ℓ},
    E[Γ] ⊢ ok → E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l →
    HSound E M H₁ H₂ HR ν Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    HSound E M H₁ H₂ HR ν Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed
  ind : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ i, HSound E M H₁ H₂ HR ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E.get η).block.level{ls})
  ctor : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level ℓ},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f :
        .sort (recFieldLevels f)) →
    E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls} →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (recFds₁ f) (recFds₂ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) →
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
      (.ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂))
      (.sort (E.get η).block.level{ls}) →
    HSound E M H₁ H₂ HR ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
  recr : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.RecAllowed l →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t) →
    (∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ t, HSound E M H₁ H₂ HR ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t)) →
    (∀ t c, HSound E M H₁ H₂ HR ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c)) →
    (∀ i, HSound E M H₁ H₂ HR ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    HSound E M H₁ H₂ HR ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    HSound E M H₁ H₂ HR ν Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
    HSound E M H₁ H₂ HR ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  etaStruct : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (h : (E.get η).block.IsStructure s c),
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    HSound E M H₁ H₂ HR ν Γ maj maj (.ind η s ls ps is) →
    HSound E M H₁ H₂ HR ν Γ (h.rebuildTerm η ls ps maj) (h.rebuildTerm η ls ps maj) (.ind η s ls ps is) →
    HSound E M H₁ H₂ HR ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is)
  iota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.LargeElim →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t) →
    (∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c) →
    (∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)) →
    E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u →
    E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    (∀ p, HSound E M H₁ H₂ HR ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ t, HSound E M H₁ H₂ HR ν Γ (ms t) (ms t) ((E.get η).block.motiveType η ls ps u t)) →
    (∀ t c, HSound E M H₁ H₂ HR ν Γ (mins t c) (mins t c) ((E.get η).block.caseFnType η ls ps ms t c)) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, HSound E M H₁ H₂ HR ν Γ (recFds f) (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)
  quot : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂) (.sort (.max .one l))
  quotMk : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ}
    {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : α₁ →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ a₁ a₂ α₁ →
    HSound E M H₁ H₂ HR ν Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁)
  quotLift : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂ : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ → E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l₁) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ β₁ β₂ (.sort l₂) → HSound E M H₁ H₂ HR ν Γ f₁ f₂ (.forallE α₁ β₁.wk) →
    HSound E M H₁ H₂ HR ν Γ h₁ h₂ (Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁) →
    HSound E M H₁ H₂ HR ν Γ a₁ a₂ (.quot η l₁ α₁ r₁) →
    HSound E M H₁ H₂ HR ν Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁
  quotInd : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ → E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁ → E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop →
    HSound E M H₁ H₂ HR ν Γ α₁ α₂ (.sort l) → HSound E M H₁ H₂ HR ν Γ r₁ r₂ (Quot.relType α₁) →
    HSound E M H₁ H₂ HR ν Γ β₁ β₂ (Quot.motiveType η l α₁ r₁) →
    HSound E M H₁ H₂ HR ν Γ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁) →
    HSound E M H₁ H₂ HR ν Γ a₁ a₂ (.quot η l α₁ r₁) → HSound E M H₁ H₂ HR ν Γ (.app β₁ a₁) (.app β₂ a₂) .prop →
    HSound E M H₁ H₂ HR ν Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁)
  quotIota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l₁ l₂ : Level ℓ}
    {α r β f h a : Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ α : .sort l₁ → E[Γ] ⊢ r : Quot.relType α → E[Γ] ⊢ β : .sort l₂ →
    E[Γ] ⊢ f : .forallE α β.wk → E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f →
    E[Γ] ⊢ a : α →
    HSound E M H₁ H₂ HR ν Γ α α (.sort l₁) → HSound E M H₁ H₂ HR ν Γ r r (Quot.relType α) →
    HSound E M H₁ H₂ HR ν Γ β β (.sort l₂) → HSound E M H₁ H₂ HR ν Γ f f (.forallE α β.wk) →
    HSound E M H₁ H₂ HR ν Γ h h (Quot.compatType (E.get η).eqHead l₂ α r β f) →
    HSound E M H₁ H₂ HR ν Γ a a α →
    HSound E M H₁ H₂ HR ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β →
    HSound E M H₁ H₂ HR ν Γ (.app f a) (.app f a) β →
    HSound E M H₁ H₂ HR ν Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a) β
  delta : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {nl : Nat} {η : Head ζ (.const .def nl)}
    {ls : Fin nl → Level ℓ} {u : Level ℓ},
    E[Γ] ⊢ ok → E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u →
    E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed →
    HSound E M H₁ H₂ HR ν Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort u) →
    HSound E M H₁ H₂ HR ν Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed →
    HSound E M H₁ H₂ HR ν Γ (.const η ls) (E.get η).defValue{ls}.wkClosed (E.get η).constType{ls}.wkClosed

/-! ## The induction -/

theorem hrelSound_aux (L : HLawsS M) (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
    (HS₂ : HeadSound E M.M₂ H₂ ν) (HH : HHeadSound E M H₁ H₂ HR ν) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Γ] ⊢ ok → HSound E M H₁ H₂ HR ν Γ e₁ e₂ t := by
  induction h with
  | @var n Γ v l _ _ => exact fun hΓ => hcaseS_var hE hΓ v
  | symm h ih =>
    exact fun hΓ => hcaseS_symm (sound_aux hE HS₁ h hΓ) (sound_aux hE HS₂ h hΓ) (ih hΓ)
  | trans _ _ ih₁ ih₂ => exact fun hΓ => hcaseS_trans (ih₁ hΓ) (ih₂ hΓ)
  | sortDF => exact fun _ => hcaseS_sort L _
  | constDF ht iht => exact fun hΓ => HH.const hΓ ht (iht hΓ)
  | indDF hps his ihps ihis => exact fun hΓ => HH.ind hΓ hps his (ihps · hΓ) (ihis · hΓ)
  | ctorDF hps hfds hrec hfl hrl htg ihps ihfds ihrec _ _ ihtg =>
    exact fun hΓ => HH.ctor hΓ hps hfds hrec hfl hrl htg (ihps · hΓ) (ihfds · hΓ) (ihrec · hΓ)
      (ihtg hΓ)
  | recrDF hra hps hms hmins his hmaj hmr ihps ihms ihmins ihis ihmaj ihmr =>
    exact fun hΓ => HH.recr hΓ hra hps hms hmins his hmaj hmr (ihps · hΓ) (ihms · hΓ)
      (fun t c => ihmins t c hΓ) (ihis · hΓ) (ihmaj hΓ) (ihmr hΓ)
  | appDF ht ht' hf ha _ _ iht' ihf iha _ =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht⟩
    exact hcaseS_app L hE hΓ ht ht' ha (sound_aux hE HS₁ ht' hΓt) (sound_aux hE HS₂ ht' hΓt)
      (sound_aux hE HS₁ hf hΓ) (sound_aux hE HS₂ hf hΓ)
      (sound_aux hE HS₁ ha hΓ) (sound_aux hE HS₂ ha hΓ) (iht' (hΓ.snoc ⟨_, ht⟩)) (ihf hΓ)
      (iha hΓ)
  | lamDF ht ht₁ ht₂ he₁ he₂ iht _ _ ihe₁ _ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    exact hcaseS_lam hE hΓ ht ht₁ ht₂ he₁ he₂ (sound_aux hE HS₁ ht hΓ)
      (sound_aux hE HS₂ ht hΓ) (sound_aux hE HS₁ ht₁ hΓ₁) (sound_aux hE HS₂ ht₁ hΓ₁)
      (sound_aux hE HS₁ he₁ hΓ₁) (sound_aux hE HS₂ he₁ hΓ₁)
      (sound_aux hE HS₁ (.lamDF ht ht₁ ht₂ he₁ he₂) hΓ)
      (sound_aux hE HS₂ (.lamDF ht ht₁ ht₂ he₁ he₂) hΓ) (iht hΓ) (ihe₁ hΓ₁)
  | forallEDF ht h₁ h₂ iht ih₁ _ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    exact hcaseS_forallE L hE hΓ ht h₁ h₂ (sound_aux hE HS₁ ht hΓ) (sound_aux hE HS₂ ht hΓ)
      (sound_aux hE HS₁ h₁ hΓ₁) (sound_aux hE HS₂ h₁ hΓ₁)
      (sound_aux hE HS₁ (.forallEDF ht h₁ h₂) hΓ) (sound_aux hE HS₂ (.forallEDF ht h₁ h₂) hΓ)
      (iht hΓ) (ih₁ (hΓ.snoc ⟨_, ht.left⟩))
  | defeqDF _ _ iht ihe => exact fun hΓ => hcaseS_defeq (iht hΓ) (ihe hΓ)
  | beta ht ht' he' he hti hb _ _ _ ihe ihti ihb =>
    intro hΓ
    exact hcaseS_beta L hE hΓ ht ht' he' he (sound_aux hE HS₁ he hΓ) (sound_aux hE HS₂ he hΓ)
      (sound_aux hE HS₁ hti hΓ) (sound_aux hE HS₂ hti hΓ)
      (sound_aux hE HS₁ (.beta ht ht' he' he hti hb) hΓ)
      (sound_aux hE HS₂ (.beta ht ht' he' he hti hb) hΓ) (ihe hΓ) (ihti hΓ) (ihb hΓ)
  | zeta _ _ _ _ _ _ _ ihb => exact fun hΓ => hcaseS_zeta (ihb hΓ)
  | eta ht ht' htw hew he _ _ _ _ ihe =>
    intro hΓ
    exact hcaseS_eta hE hΓ ht ht' htw hew he (sound_aux hE HS₁ he hΓ) (sound_aux hE HS₂ he hΓ)
      (sound_aux hE HS₁ (.eta ht ht' htw hew he) hΓ) (sound_aux hE HS₂ (.eta ht ht' htw hew he) hΓ)
      (ihe hΓ)
  | etaStruct hs hps hmaj hr ihps ihmaj ihr =>
    exact fun hΓ => HH.etaStruct hs hΓ hps hmaj hr (ihps · hΓ) (ihmaj hΓ) (ihr hΓ)
  | proofIrrel hp _ _ ihp ih₁ ih₂ =>
    exact fun hΓ => hcaseS_proofIrrel L (sound_aux hE HS₁ hp hΓ) (sound_aux hE HS₂ hp hΓ)
      (ihp hΓ) (ih₁ hΓ) (ih₂ hΓ)
  | iota hra hps hms hmins hfds hrec hty hl hr ihps ihms ihmins ihfds ihrec _ ihl ihr =>
    exact fun hΓ => HH.iota hΓ hra hps hms hmins hfds hrec hty hl hr (ihps · hΓ) (ihms · hΓ)
      (fun t c => ihmins t c hΓ) (ihfds · hΓ) (ihrec · hΓ) (ihl hΓ) (ihr hΓ)
  | quotDF hα hr ihα ihr => exact fun hΓ => HH.quot hΓ hα hr (ihα hΓ) (ihr hΓ)
  | quotMkDF hα hr ha ihα ihr iha =>
    exact fun hΓ => HH.quotMk hΓ hα hr ha (ihα hΓ) (ihr hΓ) (iha hΓ)
  | quotLiftDF hα hr hβ hf hh ha ihα ihr ihβ ihf ihh iha =>
    exact fun hΓ => HH.quotLift hΓ hα hr hβ hf hh ha (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ)
      (ihh hΓ) (iha hΓ)
  | quotIndDF hα hr hβ hf ha hβa ihα ihr ihβ ihf iha ihβa =>
    exact fun hΓ => HH.quotInd hΓ hα hr hβ hf ha hβa (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ)
      (iha hΓ) (ihβa hΓ)
  | quotIota hα hr hβ hf hh ha _ _ ihα ihr ihβ ihf ihh iha ihl ihr' =>
    exact fun hΓ => HH.quotIota hΓ hα hr hβ hf hh ha (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ)
      (ihh hΓ) (iha hΓ) (ihl hΓ) (ihr' hΓ)
  | delta ht hv iht ihv => exact fun hΓ => HH.delta hΓ ht hv (iht hΓ) (ihv hΓ)

/-- **The abstraction theorem** for two `StructModel`s: in a well-formed environment whose head
rules are sound in each model (`HeadSound`) and relationally (`HHeadSound`), for admissible
relations satisfying `HLawsS`, every derivable judgement relates the two denotations of its
terms. -/
theorem hrelSoundnessS (L : HLawsS M) (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
    (HS₂ : HeadSound E M.M₂ H₂ ν) (HH : HHeadSound E M H₁ H₂ HR ν) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E[Γ] ⊢ ok)
    (γ₁ : Fin n → M.M₁.Obj) (γ₂ : Fin n → M.M₂.Obj) (ρ : Fin n → ZFSet.{w})
    (hγ₁ : CtxVal E M.M₁ H₁ ν Γ γ₁) (hγ₂ : CtxVal E M.M₂ H₂ ν Γ γ₂)
    (hρ : HRelCtx E M H₁ H₂ HR ν Γ γ₁ γ₂ ρ) :
    denH E M H₁ H₂ HR ν Γ e₁ γ₁ γ₂ ρ = denH E M H₁ H₂ HR ν Γ e₂ γ₁ γ₂ ρ ∧
      denH E M H₁ H₂ HR ν Γ e₁ γ₁ γ₂ ρ ∈
        M.witAt (denH E M H₁ H₂ HR ν Γ t γ₁ γ₂ ρ) (den E M.M₁ H₁ ν Γ e₁ γ₁)
          (den E M.M₂ H₂ ν Γ e₁ γ₂) :=
  hrelSound_aux L hE HS₁ HS₂ HH h hΓ γ₁ γ₂ ρ hγ₁ hγ₂ hρ

end NaturalModel.HRelStruct
