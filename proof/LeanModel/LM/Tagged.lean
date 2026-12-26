import LM.Soundness

/-!
# Every `LeanModel` interprets Metalean's syntax, without `PiMono`

Metalean's untyped interpretation needs `Π`-codes that are injective in their data (`pi_inj` of
`StructModel`). A `LeanModel` need not have them (in the set model, two `Π`-sets with an empty
fibre coincide). `M.tagged` is a `StructModel` with the same elements as `M` whose codes are the
codes of `M` with a tag recording their `Π`-construction:

* `Tag M`: trees whose nodes are `Π`-constructions (`pi l₁ l₂ A B tA tB`: the levels, the domain
  and codomain codes of `M`, the tags of the domain and of the codomain family) and whose leaves
  are `base`;
* `TagAt M k`: the tags whose levels are bounded by `k`, and only `base` at level `0` (so
  propositions stay the truth values of `Ω`);
* the codes of level `ℓ` of `M.tagged` are pairs `(A, t)` of a code of `M` and a tag at `ℓ`,
  decoding to `M.El A`. The universe of level `k` is the code of these pairs: they are small at
  `k`, because the tags at `k` inject into an indexed W-type of the model's universe chain
  (`small_tagAt`, from `small_iw`).

`Π` of `M.tagged` is `Π` of `M` with the tag `pi …`, so `Π`-codes are injective by injectivity
of the tag constructor (`tagged_pi_inj`). With `M.taggedSmall` and `M.taggedQuot`, every theorem
of Metalean's structural semantics applies to every `LeanModel`: `soundness_tagged`,
`soundness_tagged_blocks` (inductive blocks from the model's chain, `blocksT`, with Metalean's
proofs of the rules of blocks), `soundness_tagged_nil`, `closed_section_tagged`,
`consistency_tagged`; every well-formed environment without axioms beyond those of
`ClassicalEnv.E` has a model in every `LeanModel` (`models_of_extension_tagged`,
`models_of_classical_extension_tagged`, `soundness_of_extension_tagged`).

The values of `M.tagged` are elements of `M` (`El (A, t) = El A`) with a tagged code; forgetting
the tag gives the code in `M` (`forgetTy`).
-/

namespace LM

open Metalean Metalean.StructSemantics

universe w

namespace LeanModel

variable (M : LeanModel.{w})

/-! ## Tags -/

/-- Trees of `Π`-constructions over the codes of `M`. -/
inductive Tag : Type w
  | base : Tag
  | pi (l₁ l₂ : Nat) (A : M.U l₁) (B : M.El A → M.U l₂) (tA : Tag) (tB : M.El A → Tag) : Tag

variable {M}

/-- The levels of a tag are bounded by `k`. -/
def Tag.Bnd (k : Nat) : Tag M → Prop
  | .base => True
  | .pi l₁ l₂ _ _ tA tB => l₁ ≤ k ∧ l₂ ≤ k ∧ tA.Bnd k ∧ ∀ a, (tB a).Bnd k

theorem Tag.Bnd.mono {k k' : Nat} (h : k ≤ k') : ∀ {t : Tag M}, t.Bnd k → t.Bnd k'
  | .base, _ => trivial
  | .pi _ _ _ _ _ _, ⟨h1, h2, hA, hB⟩ =>
    ⟨le_trans h1 h, le_trans h2 h, Tag.Bnd.mono h hA, fun a => Tag.Bnd.mono h (hB a)⟩

variable (M)

/-- The tags at level `k`: bounded by `k`, and `base` at level `0`. -/
def TagAt (k : Nat) : Type w := {t : Tag M // t.Bnd k ∧ (k = 0 → t = .base)}

/-- The `base` tag at every level. -/
def TagAt.base (k : Nat) : TagAt M k := ⟨.base, trivial, fun _ => rfl⟩

instance (k : Nat) : Inhabited (TagAt M k) := ⟨TagAt.base M k⟩

theorem tagAt_zero_subsingleton : Subsingleton (TagAt M 0) :=
  ⟨fun a b => Subtype.ext ((a.2.2 rfl).trans (b.2.2 rfl).symm)⟩

/-! ## Smallness of tags: an injection into an indexed W-type -/

/-- `Option` as a `Σ` over `Fin 2`. -/
def optFam (X : Type w) : ULift.{w} (Fin 2) → Type w
  | ⟨0⟩ => PUnit
  | ⟨1⟩ => X

def optEmb (X : Type w) : Option X → Σ b, optFam X b
  | none => ⟨⟨0⟩, PUnit.unit⟩
  | some x => ⟨⟨1⟩, x⟩

theorem optEmb_injective (X : Type w) : Function.Injective (optEmb X) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have := congrArg (fun p => p.1) h
    simp [optEmb] at this
  · have := congrArg (fun p => p.1) h
    simp [optEmb] at this
  · exact congrArg some (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem small_option {k : Nat} {X : Type w} (hX : M.Small k X) : M.Small k (Option X) := by
  refine M.small_ofInjective _ (optEmb_injective X) (M.small_sigma (M.small_fin k 2) fun b => ?_)
  rcases b with ⟨b⟩
  match b with
  | 0 => exact M.small_punit k
  | 1 => exact hX

theorem small_pempty (k : Nat) : M.Small k PEmpty.{w + 1} :=
  M.small_ofInjective (fun _ => PUnit.unit) (fun a => a.elim) (M.small_punit k)

theorem small_subsingleton (k : Nat) (X : Type w) [Subsingleton X] : M.Small k X :=
  M.small_ofInjective (fun _ => PUnit.unit) (fun a b _ => Subsingleton.elim a b) (M.small_punit k)

/-- The codes of level `ℓ ≤ k` are small at `k`. -/
theorem small_U {ℓ k : Nat} (h : ℓ ≤ k) : M.Small k (M.U ℓ) :=
  M.small_of_equiv (M.univEquiv ℓ).symm (M.small_el (Nat.succ_le_succ h) (M.univ ℓ))

/-- The data of a `Π`-node bounded by `k`. -/
def PiShape (k : Nat) : Type w :=
  Σ (l : ULift.{w} (Fin (k + 1) × Fin (k + 1))), Σ (A : M.U l.down.1), M.El A → M.U l.down.2

theorem small_piShape (k : Nat) : M.Small k (PiShape M k) := by
  refine M.small_sigma ?_ fun l => M.small_sigma (M.small_U (Nat.le_of_lt_succ l.down.1.2))
    fun A => M.small_pi (M.small_el (le_trans (Nat.le_of_lt_succ l.down.1.2) (Nat.le_succ k)) A)
      fun _ => M.small_U (Nat.le_of_lt_succ l.down.2.2)
  have e : ULift.{w} (Fin (k + 1) × Fin (k + 1)) ≃
      Σ (_ : ULift.{w} (Fin (k + 1))), ULift.{w} (Fin (k + 1)) :=
    { toFun := fun l => ⟨⟨l.down.1⟩, ⟨l.down.2⟩⟩
      invFun := fun p => ⟨(p.1.down, p.2.down)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact M.small_of_equiv e (M.small_sigma (M.small_fin k (k + 1)) fun _ => M.small_fin k (k + 1))

/-- The positions of a node: none for `base`; the domain tag and one codomain tag per argument
for a `Π`-node. -/
def Pos (k : Nat) : Option (PiShape M k) → Type w
  | none => PEmpty
  | some s => Option (M.El s.2.1)

/-- The tree type into which the tags bounded by `k` inject. -/
abbrev TagW (k : Nat) : Type w :=
  IW (X := PUnit.{w + 1}) (fun _ => Option (PiShape M k)) (fun _ s => Pos M k s)
    (fun _ _ _ => PUnit.unit) PUnit.unit

/-- The injection of the tags bounded by `k` into `TagW k`. -/
def toW (k : Nat) : (t : Tag M) → t.Bnd k → TagW M k
  | .base, _ => .sup PUnit.unit none PEmpty.elim
  | .pi l₁ l₂ A B tA tB, h =>
    .sup PUnit.unit (some ⟨⟨(⟨l₁, Nat.lt_succ_of_le h.1⟩, ⟨l₂, Nat.lt_succ_of_le h.2.1⟩)⟩, A, B⟩)
      fun p => match p with
        | none => toW k tA h.2.2.1
        | some a => toW k (tB a) (h.2.2.2 a)

theorem toW_injective (k : Nat) :
    ∀ (t : Tag M) (ht : t.Bnd k) (t' : Tag M) (ht' : t'.Bnd k), toW M k t ht = toW M k t' ht' →
      t = t'
  | .base, _, .base, _, _ => rfl
  | .base, _, .pi _ _ _ _ _ _, _, h => by
    simp only [toW] at h
    injection h with _ h2
    cases h2
  | .pi _ _ _ _ _ _, _, .base, _, h => by
    simp only [toW] at h
    injection h with _ h2
    cases h2
  | .pi l₁ l₂ A B tA tB, hb, .pi l₁' l₂' A' B' tA' tB', hb', h => by
    simp only [toW] at h
    injection h with _ hs hf
    have hs' := Option.some.inj hs
    have e1 : l₁ = l₁' := congrArg (fun s : PiShape M k => s.1.down.1.val) hs'
    have e2 : l₂ = l₂' := congrArg (fun s : PiShape M k => s.1.down.2.val) hs'
    subst e1 e2
    have hs2 := (Sigma.mk.inj_iff.mp hs').2
    obtain ⟨rfl, hB⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hs2)
    obtain rfl := eq_of_heq hB
    have hf' := eq_of_heq hf
    have eA : tA = tA' := toW_injective k tA hb.2.2.1 tA' hb'.2.2.1 (congrFun hf' none)
    have eB : tB = tB' := funext fun a =>
      toW_injective k (tB a) (hb.2.2.2 a) (tB' a) (hb'.2.2.2 a) (congrFun hf' (some a))
    rw [eA, eB]

theorem small_tagAt (k : Nat) : M.Small k (TagAt M k) := by
  refine M.small_ofInjective (fun t => toW M k t.1 t.2.1) ?_ ?_
  · intro a b h
    exact Subtype.ext (toW_injective M k a.1 a.2.1 b.1 b.2.1 h)
  · refine M.small_iw (fun _ => small_option M (small_piShape M k)) (fun _ s => ?_) PUnit.unit
    cases s with
    | none => exact small_pempty M k
    | some s =>
      exact small_option M (M.small_el (le_trans (Nat.le_of_lt_succ s.1.down.1.2)
        (Nat.le_succ k)) s.2.1)

/-! ## The tagged model -/

/-- The tagged codes. -/
abbrev TU (ℓ : Nat) : Type w := M.U ℓ × TagAt M ℓ

theorem small_TU (k : Nat) : M.Small k (TU M k) := by
  have e : TU M k ≃ Σ (_ : M.U k), TagAt M k :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.1, p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact M.small_of_equiv e (M.small_sigma (small_U M le_rfl) fun _ => small_tagAt M k)

theorem imax_le_left {l₁ l₂ : Nat} (h : l₂ ≠ 0) : l₁ ≤ Nat.imax l₁ l₂ := by
  rw [Nat.imax_eq_max h]; exact le_max_left _ _

theorem imax_le_right (l₁ l₂ : Nat) : l₂ ≤ Nat.imax l₁ l₂ := by
  by_cases h : l₂ = 0
  · subst h; exact Nat.zero_le _
  · rw [Nat.imax_eq_max h]; exact le_max_right _ _

open Classical in
/-- The tag of a `Π`-code. -/
noncomputable def piTag {l₁ l₂ : Nat} (A : TU M l₁) (B : M.El A.1 → TU M l₂) :
    TagAt M (Nat.imax l₁ l₂) :=
  if h : l₂ = 0 then TagAt.base M _ else
    ⟨.pi l₁ l₂ A.1 (fun a => (B a).1) A.2.1 (fun a => (B a).2.1),
      ⟨imax_le_left h, imax_le_right l₁ l₂, A.2.2.1.mono (imax_le_left h),
        fun a => (B a).2.2.1.mono (imax_le_right l₁ l₂)⟩,
      fun h0 => absurd h0 (ModelCore.imax_ne_zero h)⟩

theorem piTag_val {l₁ l₂ : Nat} (h : l₂ ≠ 0) (A : TU M l₁) (B : M.El A.1 → TU M l₂) :
    (piTag M A B).1 = .pi l₁ l₂ A.1 (fun a => (B a).1) A.2.1 (fun a => (B a).2.1) := by
  simp [piTag, h]

/-- **The tagged model**: the codes of `M` with their `Π`-construction. -/
noncomputable def tagged : StructModel.{w} where
  U := TU M
  El A := M.El A.1
  univ k := (M.code (small_TU M k), TagAt.base M _)
  univEquiv k := M.codeEquiv (small_TU M k)
  pi A B := (M.pi A.1 fun a => (B a).1, piTag M A B)
  piEquiv A B := M.piEquiv A.1 _
  prop_subsingleton p := M.prop_subsingleton p.1
  propEquiv :=
    { toFun := fun p => M.omega p.1
      invFun := fun q => (M.omega.symm q, TagAt.base M 0)
      left_inv := fun p => Prod.ext (M.omega.symm_apply_apply p.1)
        ((tagAt_zero_subsingleton M).elim _ _)
      right_inv := fun q => M.omega.apply_symm_apply q }
  prop_nonempty_iff p := M.omega_spec p.1
  pi_inj := by
    rintro ⟨l₁, l₂, ⟨A, tA⟩, B⟩ ⟨l₁', l₂', ⟨A', tA'⟩, B'⟩ h₁ h₂ e
    have et : (piTag M (A, tA) B).1 = (piTag M (A', tA') B').1 :=
      congrArg (fun p : Σ n, TU M n => (p.2.2.1 : Tag M)) e
    rw [piTag_val M h₁, piTag_val M h₂] at et
    simp only [Tag.pi.injEq] at et
    obtain ⟨rfl, rfl, hA, hB, htA, htB⟩ := et
    obtain rfl := eq_of_heq hA
    obtain rfl : tA = tA' := Subtype.ext htA
    have eB : B = B' := funext fun a => Prod.ext (congrFun (eq_of_heq hB) a)
      (Subtype.ext (congrFun (eq_of_heq htB) a))
    subst eB
    rfl

/-- Forgetting the tag of a semantic type of `M.tagged`. -/
def forgetTy (T : (tagged M).Ty) : Σ ℓ, M.U ℓ := ⟨T.1, T.2.1⟩

/-- The elements of a type of `M.tagged` are the elements of its code in `M`. -/
theorem tagged_Elt (T : (tagged M).Ty) : (tagged M).Elt T = M.El (forgetTy M T).2 := rfl

/-- Forgetting tags commutes with `Π`: the `Π`-code of the interpretation is the interface's. -/
theorem forget_pi {l₁ l₂ : Nat} (A : (tagged M).U l₁) (B : (tagged M).El A → (tagged M).U l₂) :
    ((tagged M).pi A B).1 = M.pi A.1 fun a => (B a).1 := rfl

/-- The universe of the interpretation decodes to the tagged codes; forgetting the tag is a
retraction onto the codes of `M` (`forget_retract`). -/
noncomputable def univEquivT (k : Nat) : (tagged M).El ((tagged M).univ k) ≃ TU M k :=
  M.codeEquiv (small_TU M k)

theorem forget_retract {ℓ : Nat} (A : M.U ℓ) : ((A, TagAt.base M ℓ) : TU M ℓ).1 = A := rfl

/-- `M.tagged` has injective `Π`-codes, for every `LeanModel` `M`. -/
theorem tagged_pi_inj : ∀ d₁ d₂ : PiData (tagged M).U (tagged M).El, d₁.l₂ ≠ 0 → d₂.l₂ ≠ 0 →
    (⟨_, (tagged M).pi d₁.A d₁.B⟩ : Σ n, (tagged M).U n) = ⟨_, (tagged M).pi d₂.A d₂.B⟩ →
      d₁ = d₂ :=
  (tagged M).pi_inj

/-- The universe chain of `M`, for the tagged model. -/
noncomputable def taggedSmall : SmallModel (tagged M) where
  Small := M.Small
  el h A := M.small_el h A.1
  ofInjective := M.small_ofInjective
  sigma := M.small_sigma
  punit := M.small_punit
  fin := M.small_fin
  iw := M.small_iw
  code h := (M.code h, TagAt.base M _)
  codeEquiv h := M.codeEquiv h

/-- The quotients of `M`, for the tagged model. -/
noncomputable def taggedQuot : QuotModel (tagged M) where
  quot A r := (M.quot A.1 fun a b => M.propCode (r a b), TagAt.base M _)
  quotEquiv A r := (M.quotEquiv A.1 _).trans (Equiv.cast (congrArg Quot (M.rel_omega r)))
  quotM A r := (M.quotCodeM A.1 r, TagAt.base M _)
  quotEquivM A r := M.quotCodeME A.1 r

/-- Forgetting tags commutes with quotients. -/
theorem forget_quot {ℓ : Nat} (A : (tagged M).U ℓ) (r : (tagged M).El A → (tagged M).El A → Prop) :
    ((taggedQuot M).quot A r).1 = M.quot A.1 fun a b => M.propCode (r a b) := rfl

/-- The rules of blocks for the recursor values of the chain (Metalean's proofs, generic in the
`SmallModel`). -/
theorem blockRulesT : BlockRules (taggedSmall M) (recrVal (taggedSmall M)) :=
  blockRules_of_etaIota _ (etaIotaOpen_of_iota _ (iotaOpen_of_indep _ (recIndep _)))

/-- **The interpretation of inductive blocks of every `LeanModel`**, from its universe chain. -/
noncomputable def blocksT : IndInterp (tagged M) :=
  blockInterp (taggedSmall M) (recrVal _) (blockRulesT M)

theorem blocksT_classical : ClassicalInterp (blocksT M) :=
  blockInterp_classical _ _ (blockRulesT M)

end LeanModel

variable {ζ : Sigs} {ℓ : Nat}

open LeanModel

/-- **Soundness in every `LeanModel`**, through its tagged model, for every interpretation of
inductive blocks and every model `H` of a well-formed environment: definitional equality goes to
equality of values, typing to membership. -/
theorem soundness_tagged (M : LeanModel.{w}) (Ind : IndInterp M.tagged)
    {E : Env ζ} {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot Ind E H)
    (hE : EnvWF E) (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E[Γ] ⊢ ok) (γ : Fin n → M.tagged.Obj)
    (hγ : CtxVal E M.tagged H ν Γ γ) :
    den E M.tagged H ν Γ e₁ γ = den E M.tagged H ν Γ e₂ γ ∧
      M.tagged.Mem (den E M.tagged H ν Γ e₁ γ) (M.tagged.decode (den E M.tagged H ν Γ t γ)) :=
  hM.soundness hE ν h hΓ γ hγ

/-- **Soundness with the inductive blocks of the model's universe chain.** -/
theorem soundness_tagged_blocks (M : LeanModel.{w})
    {E : Env ζ} {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot M.blocksT E H)
    (hE : EnvWF E) (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E[Γ] ⊢ ok) (γ : Fin n → M.tagged.Obj)
    (hγ : CtxVal E M.tagged H ν Γ γ) :
    den E M.tagged H ν Γ e₁ γ = den E M.tagged H ν Γ e₂ γ ∧
      M.tagged.Mem (den E M.tagged H ν Γ e₁ γ) (M.tagged.decode (den E M.tagged H ν Γ t γ)) :=
  soundness_tagged M _ hM hE ν h hΓ γ hγ

/-- **Soundness for the empty environment in every `LeanModel`**, with no hypothesis. -/
theorem soundness_tagged_nil (M : LeanModel.{w}) (ν : Param ℓ → Nat) {n : Nat}
    {Γ : Ctx .nil ℓ 0 n} {e₁ e₂ t : Expr .nil ℓ n} (h : E₀[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E₀[Γ] ⊢ ok)
    (γ : Fin n → M.tagged.Obj) (hγ : CtxVal E₀ M.tagged (HeadSem.trivial .nil _) ν Γ γ) :
    den E₀ M.tagged (HeadSem.trivial .nil _) ν Γ e₁ γ =
        den E₀ M.tagged (HeadSem.trivial .nil _) ν Γ e₂ γ ∧
      M.tagged.Mem (den E₀ M.tagged (HeadSem.trivial .nil _) ν Γ e₁ γ)
        (M.tagged.decode (den E₀ M.tagged (HeadSem.trivial .nil _) ν Γ t γ)) :=
  Metalean.StructSemantics.soundness _ _ ν h hΓ γ hγ

/-- **Typing goes to sections, in every `LeanModel`**: a closed term of type `T` denotes an
element of `M` in the decoding of the code of `T`, and definitionally equal closed terms denote
the same element. -/
theorem closed_section_tagged (M : LeanModel.{w}) (Ind : IndInterp M.tagged)
    {E : Env ζ} {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot Ind E H)
    (hE : EnvWF E) (ν : Param ℓ → Nat) {e₁ e₂ T : Expr ζ ℓ 0} (h : E[.nil] ⊢ e₁ ≡ e₂ : T) :
    ∃ x : M.El (M.forgetTy (M.tagged.decode (den E M.tagged H ν .nil T Fin.elim0))).2,
      M.tagged.enc _ x = den E M.tagged H ν .nil e₁ Fin.elim0 ∧
      M.tagged.enc _ x = den E M.tagged H ν .nil e₂ Fin.elim0 := by
  obtain ⟨heq, x, hx⟩ := soundness_tagged M Ind hM hE ν h .nil Fin.elim0 trivial
  exact ⟨x, hx, hx.trans heq⟩

/-- **Every well-formed axiom-free environment has a model in every `LeanModel`.** -/
theorem models_of_extension_tagged (M : LeanModel.{w}) {E : Env ζ} (pre : E₀.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H, Models M.taggedQuot M.blocksT E H :=
  (Models.nil (Q := M.taggedQuot) (Ind := M.blocksT)).extend pre hax hE

/-- **Every well-formed extension of `ClassicalEnv.E` (the built-in environment with `Quot.sound`,
`propext` and `Classical.choice`) without further axioms has a model in every `LeanModel`.** -/
theorem models_of_classical_extension_tagged (M : LeanModel.{w}) {E : Env ζ}
    (pre : ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    (hE : EnvWF E) : ∃ H, Models M.taggedQuot M.blocksT E H := by
  obtain ⟨H₀, hM⟩ := classical_model (Q := M.taggedQuot) (M.blocksT_classical)
  exact hM.extend pre hax hE

/-- **Soundness for every well-formed axiom-free environment, in every `LeanModel`**, with no
hypothesis. -/
theorem soundness_of_extension_tagged (M : LeanModel.{w}) {E : Env ζ} (pre : E₀.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H : HeadSem ζ M.tagged, ∀ {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat}
      {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}, E[Γ] ⊢ e₁ ≡ e₂ : t → E[Γ] ⊢ ok →
      ∀ γ, CtxVal E M.tagged H ν Γ γ →
        den E M.tagged H ν Γ e₁ γ = den E M.tagged H ν Γ e₂ γ ∧
        M.tagged.Mem (den E M.tagged H ν Γ e₁ γ) (M.tagged.decode (den E M.tagged H ν Γ t γ)) := by
  obtain ⟨H, hM⟩ := models_of_extension_tagged M pre hax hE
  exact ⟨H, fun ν _ _ _ _ _ h hΓ γ hγ => hM.soundness hE ν h hΓ γ hγ⟩

/-- **Consistency** in every `LeanModel`. -/
theorem consistency_tagged (M : LeanModel.{w}) (e : Expr .nil ℓ 0) :
    ¬ E₀[(Γ₀ : Ctx .nil ℓ 0 0)] ⊢ e : .falseTy :=
  Metalean.StructSemantics.consistency M.tagged e

end LM
