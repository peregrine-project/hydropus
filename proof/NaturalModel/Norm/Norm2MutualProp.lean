import NaturalModel.Norm.Norm2Main

/-!
# Mutual blocks of propositions and Lean's rule

`twoEnv` has one block: two mutual propositions `A`, `B`, each with one constructor without
fields. It is an enumeration block of NF-A (`nfaEnv_twoEnv`: no indices, no fields, at most one
constructor per sort). Lean's kernel eliminates a mutual block of propositions only into `Prop`,
and Metalean's `Subsingleton` requires at most one sort (`Subsingleton.nsorts_le_one`): the block
is not a subsingleton (`twoBlock_not_subsingleton`), its recursor into `Type` is not allowed
(`not_recAllowedT`), and `twoEnv` is `EtaCover` (`etaCover_twoEnv`).

Over NF-A every subsingleton that can be a proposition is then a structure: the propositions of
NF-A are enumeration blocks and `PBlockW`s, without indices and recursive fields
(`NFAEnv.propFlat`), and a subsingleton has one sort (`NFAEnv.etaCover`). `NormNFAStatement`
follows from the open steps (`normNFA_of_steps`), and from the three steps of
`NormNFAEtaSteps` (`normNFA_of_etaSteps`; the field `recrDFProp` of `IndRecrValid` holds over
`EtaCover` environments, `recrDFProp_of_etaCover`). `NormNFAEtaStatement`, the statement restricted to `EtaCover`
environments, is equivalent to it (`normNFAEta_iff`).
-/

namespace NaturalModel.Norm

open Metalean

/-- A constructor without fields, in a block of two sorts. -/
abbrev csig2 : CtorSig 2 :=
  { nfields := 0, nrecFields := 0, recursiveArity := fun _ => 0, recursiveTarget := fun _ => 0 }

/-- Two sorts, one constructor each, without fields or indices. -/
abbrev twoSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 2, nindices := fun _ => 0, nctors := fun _ => 1,
    ctors := fun _ _ => csig2 }

/-- `mutual inductive A : Prop | mk, inductive B : Prop | mk`. -/
@[reducible] def twoBlock {ζ : Sigs} : Inductive ζ twoSig where
  params := .nil
  indices _ := .nil
  level := .zero
  ctors _ _ := { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                 targetIndices := fun i => i.elim0 }

/-- The signatures of `twoEnv`. -/
abbrev ζT : Sigs := Sigs.nil.snoc (.inductive twoSig)

/-- `[mutual A B]`. -/
abbrev twoEnv : Env ζT := Env.nil.snoc (.inductive twoBlock)

/-- The head of the block. -/
abbrev ηT : Head ζT (.inductive twoSig) := .here

theorem twoEnv_block : (twoEnv.get ηT).block = twoBlock := by
  show ((Entry.inductive _).map _).block = _
  rw [Entry.block_map]
  simp only [Entry.block, Inductive.map]
  unfold twoBlock
  congr 1
  funext s c
  simp only [Ctor.map]
  congr 1 <;> funext i <;> exact i.elim0

theorem twoBlock_wf : InductiveWF Env.nil (twoBlock : Inductive Sigs.nil twoSig) :=
  ⟨.nil, fun _ => .nil, fun _ _ => ⟨fun f => f.elim0, fun f => f.elim0, fun i => i.elim0⟩⟩

theorem twoEnv_wf : EnvWF twoEnv := .snoc .nil (.inductive twoBlock_wf)

/-- `twoEnv` is an environment of NF-A: an enumeration block. -/
theorem nfaEnv_twoEnv : NFAEnv twoEnv :=
  .enum (eq_sig_of_noIdx fun _ => rfl)
    { noIdx := fun _ => rfl, noFields := fun _ _ => rfl, noRec := fun _ _ => rfl,
      large := fun _ => .inr fun _ => le_rfl } .nil

/-- **The block is not a subsingleton**: it has two sorts. -/
theorem twoBlock_not_subsingleton : ¬ (twoEnv.get ηT).block.Subsingleton := fun h => by
  have := h.single
  simp at this

/-- The block is not a structure: it has two sorts. -/
theorem twoBlock_not_structure (s : Fin 2) (c : Fin 1) :
    ¬ (twoEnv.get ηT).block.IsStructure s c := fun h => by
  have h0 := h.sort_unique 0
  have h1 := h.sort_unique 1
  have := congrArg Fin.val (h0.trans h1.symm)
  simp at this

theorem twoBlock_level : (twoEnv.get ηT).block.level{ls0} = .zero := by
  rw [twoEnv_block]; rfl

/-- `twoEnv` is `EtaCover`: its block is not a subsingleton. -/
theorem etaCover_twoEnv : EtaCover twoEnv := fun η _ _ hs _ => by
  cases η with
  | here => exact (twoBlock_not_subsingleton hs).elim
  | there η => cases η

/-- The recursor of the block into `Type` is not allowed. -/
theorem not_recAllowedT :
    ¬ (twoEnv.get ηT).block.RecAllowed (.succ (.succ .zero) : Level 0) := by
  rintro ((h | h) | h)
  · exact twoBlock_not_subsingleton h
  · -- `1 ≤ level` contradicts `level{ls0} = 0`
    have h3 := congrArg (Level.eval (fun i : Param 0 => i.elim0)) twoBlock_level
    rw [Level.eval_inst] at h3
    have h2 := h (Level.eval (fun i : Param 0 => i.elim0) ∘ ls0)
    simp only [Level.eval_one] at h2 h3
    simp only [Level.eval_zero] at h3
    omega
  · exact absurd (congrArg (Level.eval (fun i : Param 0 => i.elim0)) h) (by simp)

/-! ## Lean's rule

The blocks of NF-A that can be propositions are enumeration blocks and `PBlockW`s (`FBlock`,
`GBlock` and `IBlock` have a level other than `0` at every instantiation), which have no indices
and no recursive fields (`NFAEnv.propFlat`), so such a block that is a subsingleton, which has one
sort, is a structure (`NFAEnv.etaCover`). -/

/-- A block that is a proposition at some instantiation of its universe parameters has no
indices and no recursive fields. -/
def PropFlat {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  (∃ ls : Fin ι.nlevels → Level 0, (I.level{ls}).eval ![] = 0) →
    (∀ s, ι.nindices s = 0) ∧ ∀ s c, (ι.ctors s c).nrecFields = 0

theorem PropFlat.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : PropFlat I)
    (pre : ζ₁ ⟶ ζ₂) : PropFlat (I.map pre) := h

/-- The blocks of an NF-A environment are `PropFlat`. -/
theorem NFAEnv.propFlat {ζ : Sigs} {E : Env ζ} (h : NFAEnv E) :
    ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), PropFlat (E.get η).block := by
  induction h with
  | nil => intro ι η; cases η
  | «def» _ ih =>
    intro ι η
    cases η with
    | there η =>
      show PropFlat ((_ : Entry _ _).map _).block
      rw [Entry.block_map]; exact (ih η).map _
  | «opaque» _ ih =>
    intro ι η
    cases η with
    | there η =>
      show PropFlat ((_ : Entry _ _).map _).block
      rw [Entry.block_map]; exact (ih η).map _
  | enum _ hEn _ ih =>
    intro ι η
    cases η with
    | here =>
      show PropFlat ((Entry.inductive _).map _).block
      rw [Entry.block_map]; exact PropFlat.map (fun _ => ⟨hEn.noIdx, hEn.noRec⟩) _
    | there η =>
      show PropFlat ((_ : Entry _ _).map _).block
      rw [Entry.block_map]; exact (ih η).map _
  | fblock _ hF _ _ ih =>
    intro ι η
    cases η with
    | here =>
      show PropFlat ((Entry.inductive _).map _).block
      rw [Entry.block_map]
      exact PropFlat.map (fun ⟨ls, h0⟩ => absurd h0 (hF.large ls)) _
    | there η =>
      show PropFlat ((_ : Entry _ _).map _).block
      rw [Entry.block_map]; exact (ih η).map _
  | gblock _ hG _ _ ih =>
    intro ι η
    cases η with
    | here =>
      show PropFlat ((Entry.inductive _).map _).block
      rw [Entry.block_map]
      exact PropFlat.map (fun ⟨ls, h0⟩ => absurd h0 (hG.large ls)) _
    | there η =>
      show PropFlat ((_ : Entry _ _).map _).block
      rw [Entry.block_map]; exact (ih η).map _
  | pblock _ hP _ ih =>
    intro ι η
    cases η with
    | here =>
      show PropFlat ((Entry.inductive _).map _).block
      rw [Entry.block_map]; exact PropFlat.map (fun _ => ⟨hP.noIdx, hP.noRec⟩) _
    | there η =>
      show PropFlat ((_ : Entry _ _).map _).block
      rw [Entry.block_map]; exact (ih η).map _
  | iblock _ hI _ _ _ ih =>
    intro ι η
    cases η with
    | here =>
      show PropFlat ((Entry.inductive _).map _).block
      rw [Entry.block_map]
      exact PropFlat.map (fun ⟨ls, h0⟩ => absurd h0 (hI.large ls)) _
    | there η =>
      show PropFlat ((_ : Entry _ _).map _).block
      rw [Entry.block_map]; exact (ih η).map _

/-- **NF-A environments are `EtaCover`.** -/
theorem NFAEnv.etaCover {ζ : Sigs} {E : Env ζ} (h : NFAEnv E) : EtaCover E := by
  intro ι η s c hs hz
  obtain ⟨hi, hr⟩ := h.propFlat η hz
  have hn := hs.single
  exact ⟨fun s' => Fin.ext (by have := s'.isLt; have := s.isLt; omega),
    fun c' => hs.unique s c' c, ⟨fun i => (Fin.cast (hi s) i).elim0⟩,
    ⟨fun f => (Fin.cast (hr s c) f).elim0⟩, .inl hs⟩

/-- **Over NF-A, Lean's rule gives `EtaCover`**: if every subsingleton block that can be a
proposition has one sort, the environment is `EtaCover`. -/
theorem NFAEnv.etaCover_of_oneSort {ζ : Sigs} {E : Env ζ} (h : NFAEnv E)
    (h1 : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), (E.get η).block.Subsingleton →
      (∃ ls : Fin ι.nlevels → Level 0, ((E.get η).block.level{ls}).eval ![] = 0) →
      ι.nsorts = 1) :
    EtaCover E := by
  intro ι η s c hs hz
  obtain ⟨hi, hr⟩ := h.propFlat η hz
  have hn := h1 η hs hz
  exact ⟨fun s' => Fin.ext (by have := s'.isLt; have := s.isLt; omega),
    fun c' => hs.unique s c' c, ⟨fun i => (Fin.cast (hi s) i).elim0⟩,
    ⟨fun f => (Fin.cast (hr s c) f).elim0⟩, .inl hs⟩

/-! ## The restricted statement -/

/-- **NormNFAEtaStatement**: normalization over the NF-A environments that are `EtaCover`; all
NF-A environments are (`NFAEnv.etaCover`, `normNFAEta_iff`). -/
def NormNFAEtaStatement : Prop :=
  ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EtaCover E → EnvWF E → NormResult E

/-- The restricted statement from the open steps over the same environments. -/
theorem normNFAEta_of_steps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EtaCover E → EnvWF E → NormNFASteps E) :
    NormNFAEtaStatement :=
  fun E hN hF hE => normNFA_etaCover_of_steps h E hN hF hE

/-- The restricted statement implies `NormCoreStatement` (core environments are `EtaCover`). -/
theorem normCore_of_normNFAEta (h : NormNFAEtaStatement) : NormCoreStatement :=
  fun E hC hE => h E hC.toNFA hC.sigs.etaCover hE

/-! ## The field `recrDFProp` of `IndRecrValid` over `EtaCover` environments -/

/-- **Over `EtaCover` environments the open step, the field `recrDFProp` of `IndRecrValid`, holds**: its hypotheses make the
block a subsingleton proposition with a constructor that is not a structure. -/
theorem recrDFProp_of_etaCover {E : Env ζ} (hF : EtaCover E) :
    ∀ {ζ₀ : Sigs} {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as), DefRelP2 E p →
      ∀ {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
        {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
        {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
        {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
        {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n},
        (E₀.get η).block.RecAllowed l → l ≠ .zero → (E₀.get η).block.level{ls} = .zero →
        0 < ι.nctors s → ¬ (∀ c, (E₀.get η).block.IsStructure s c) →
        E₀[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
          Inductive.motiveResult (ms₁ s) is₁ maj₁ →
        (∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q)) →
        (∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s)) →
        (∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
          ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
        (∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) →
        ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
        ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
          (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
        ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
          (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  intro ζ₀ E₀ p _ n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hl hlev _ hns
  exfalso
  apply hns
  intro c
  have hb : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hsub : (E₀.get η).block.Subsingleton := by
    rcases hal with (h | h1) | hl0
    · exact h
    · -- `1 ≤ level` contradicts `level{ls} = 0`
      exfalso
      have h3 := congrArg (Level.eval (fun i : Param 0 => i.elim0)) hlev
      rw [Level.eval_inst] at h3
      have h2 := h1 (Level.eval (fun i : Param 0 => i.elim0) ∘ ls)
      simp only [Level.eval_one] at h2 h3
      simp only [Level.eval_zero] at h3
      omega
    · exact (hl hl0).elim
  have hsubm : (E.get (η.map p.sigs)).block.Subsingleton := by
    rw [hb]; exact (Inductive.subsingleton_map _ _).mpr hsub
  have hz : ∃ ls' : Fin ι.nlevels → Level 0,
      ((E.get (η.map p.sigs)).block.level{ls'}).eval ![] = 0 := by
    refine ⟨ls, ?_⟩
    have h0 : (E.get (η.map p.sigs)).block.level{ls} = .zero := by
      rw [hb]; exact hlev
    rw [h0]; rfl
  have hst := hF (η.map p.sigs) s c hsubm hz
  rw [hb] at hst
  exact ⟨hst.sort_unique, hst.ctor_unique, hst.no_indices, hst.no_recursive,
    (Inductive.largeElim_map _ _).mp hst.largeElim⟩

/-- The open steps over `EtaCover` environments: `recrDF`, `reify`, `uniq` (the field `recrDFProp`
of `IndRecrValid` holds there, `recrDFProp_of_etaCover`; the inductive types are valid by `indRulesValid_of_recr`). -/
structure NormNFAEtaSteps (E : Env ζ) : Prop where
  /-- As `IndRecrValid.recrDF`. -/
  recrDF : ∀ {ζ₀ : Sigs} {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as), DefRelP2 E p →
      ∀ {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
        {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
        {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
        {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
        {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n},
        (E₀.get η).block.RecAllowed l → l ≠ .zero → (E₀.get η).block.level{ls} ≠ .zero →
        0 < ι.nctors s → ¬ NullarySort ι s → ¬ FlatSort (E₀.get η).block s →
        ¬ (∀ c, (E₀.get η).block.IsStructure s c) → ¬ RecSort (E₀.get η).block →
        E₀[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
          Inductive.motiveResult (ms₁ s) is₁ maj₁ →
        (∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q)) →
        (∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s)) →
        (∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
          ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
        (∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) →
        ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
        ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
          (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
        ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
          (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  /-- As `NormNFASteps.reify`. -/
  reify : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) (T : Expr ζ 0 n)
    (P : Expr ζ 0 n → Expr ζ 0 n → Prop), E[Γ] ⊢ ok → TyB2 E K Γ T P → ∀ t, P t t →
      ∃ v, Nf E Γ v T ∧ E[Γ] ⊢ t ≡ v : T
  /-- As `NormNFASteps.uniq`. -/
  uniq : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) (T : Expr ζ 0 n)
    (P : Expr ζ 0 n → Expr ζ 0 n → Prop) (v w : Expr ζ 0 n), E[Γ] ⊢ ok → TyB2 E K Γ T P →
      Nf E Γ v T → Nf E Γ w T → P v w → v = w

theorem NormNFAEtaSteps.toNormNFASteps {E : Env ζ} (hF : EtaCover E) (h : NormNFAEtaSteps E) :
    NormNFASteps E :=
  { toIndRecrValid := ⟨h.recrDF, recrDFProp_of_etaCover hF⟩, reify := h.reify,
    uniq := h.uniq }

/-- **`NormNFAEtaStatement` from three open steps**: `recrDF`, `reify`, `uniq` over the
NF-A environments that are `EtaCover`. -/
theorem normNFAEta_of_etaSteps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EtaCover E → EnvWF E → NormNFAEtaSteps E) :
    NormNFAEtaStatement :=
  normNFAEta_of_steps fun E hN hF hE => (h E hN hF hE).toNormNFASteps hF

/-- **Normalization over the NF-A environments that follow Lean's rule, from the open steps.** -/
theorem normNFA_oneSort_of_steps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EtaCover E → EnvWF E → NormNFASteps E)
    {ζ : Sigs} (E : Env ζ) (hN : NFAEnv E)
    (h1 : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), (E.get η).block.Subsingleton →
      (∃ ls : Fin ι.nlevels → Level 0, ((E.get η).block.level{ls}).eval ![] = 0) →
      ι.nsorts = 1)
    (hE : EnvWF E) : NormResult E :=
  normNFA_etaCover_of_steps h E hN (hN.etaCover_of_oneSort h1) hE

/-- **`NormNFAStatement` from the open steps.** -/
theorem normNFA_of_steps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EtaCover E → EnvWF E → NormNFASteps E) :
    NormNFAStatement :=
  fun E hN hE => normNFA_etaCover_of_steps h E hN hN.etaCover hE

/-- **`NormNFAStatement` from three open steps**: `recrDF`, `reify`, `uniq` over NF-A. -/
theorem normNFA_of_etaSteps
    (h : ∀ {ζ : Sigs} (E : Env ζ), NFAEnv E → EnvWF E → NormNFAEtaSteps E) :
    NormNFAStatement :=
  normNFA_of_steps fun E hN hF hE => (h E hN hE).toNormNFASteps hF

theorem normNFAEta_iff : NormNFAEtaStatement ↔ NormNFAStatement :=
  ⟨fun h {_} E hN hE => h E hN hN.etaCover hE, fun h {_} E hN _ hE => h E hN hE⟩

end NaturalModel.Norm
