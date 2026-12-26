module

public import MetaleanExt.StructSemantics.IndCtor
public import MetaleanExt.StructSemantics.IWBound

/-!
# The interpretation of inductive blocks, assembled

`blockInterp S R BR : IndInterp M` from the small types `S`, the values of the recursors `R` and
the rules for constructors, recursors, `η` for structures and `ι` (`BlockRules S R`, the open
hypotheses of this construction). The formation rule (`BlockOK.sound_ind`), the constructor rule
(`BlockOK.sound_ctor`), the stability of
validity, `Eq`, `Iff` and `Nonempty` are proved. `consistency_of_tower_blocks` is the statement of
`Metalean.consistency` from a strictly increasing sequence of inaccessibles, the W-type bound and
`BlockRules`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {ℓ : Nat}

variable (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) (ν : Param ℓ → Nat) in
/-- The rules of `Defeq` for recursors, `η` for structures and `ι`. -/
structure RecrRules : Prop where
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
    (∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ t, Sound E M H ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t)) →
    (∀ t c, Sound E M H ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c)) →
    (∀ i, Sound E M H ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    Sound E M H ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    Sound E M H ν Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
    Sound E M H ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  etaStruct : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (h : (E.get η).block.IsStructure s c),
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is →
    (∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    Sound E M H ν Γ maj maj (.ind η s ls ps is) →
    Sound E M H ν Γ (h.rebuildTerm η ls ps maj) (h.rebuildTerm η ls ps maj) (.ind η s ls ps is) →
    Sound E M H ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is)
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
    (∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ t, Sound E M H ν Γ (ms t) (ms t) ((E.get η).block.motiveType η ls ps u t)) →
    (∀ t c, Sound E M H ν Γ (mins t c) (mins t c) ((E.get η).block.caseFnType η ls ps ms t c)) →
    (∀ f, Sound E M H ν Γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, Sound E M H ν Γ (recFds f) (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    Sound E M H ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)

variable {M : StructModel.{w}} (S : SmallModel M) (R : RecrSem M)

/-- **The open hypotheses**: the rules for recursors, `η` and `ι` hold for valid blocks. -/
def BlockRules : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}, EnvWF E →
    (∀ {ι : IndSig} (η : Head ζ (.inductive ι)), BlockOK S R E H η) →
    ∀ {ℓ : Nat} (ν : Param ℓ → Nat), RecrRules E M H ν

/-- **The interpretation of inductive blocks.** -/
noncomputable def blockInterp (BR : BlockRules S R) : IndInterp M where
  sem E H _ I := blockSem S R E H I
  OK := BlockOK S R
  sound := fun {_ _ _} hE hok {_} ν =>
    have C := BR hE hok ν
    ⟨fun _ _ _ ihps ihis => (hok _).sound_ind ihps ihis,
      fun hΓ hps hfds hrec _ _ ihps ihfds ihrec _ =>
        BlockOK.sound_ctor hE (hok _) hΓ hps hfds hrec ihps ihfds ihrec,
      C.recr, C.etaStruct, C.iota⟩
  there := fun _ X _ _ h => BlockOK.there S R X h
  here hE HS := BlockOK.here S R hE HS
  eqValid η hE hok heq := eqValid_of_blockOK S R hE hok heq

theorem blockInterp_classical (BR : BlockRules S R) : ClassicalInterp (blockInterp S R BR) where
  iffValid η hE hok hiff :=
    iffValid_of_blockOK S R hE (show BlockOK S R _ _ η from hok) hiff
  nonemptyValid η hE hok hne :=
    nonemptyValid_of_blockOK S R hE (show BlockOK S R _ _ η from hok) hne

/-- **Consistency** (the statement of `Metalean.consistency`) from a strictly increasing sequence of
inaccessibles, the bound for indexed W-types below each of them, and the rules for recursors, `η`
and `ι` of the interpretation of blocks. -/
theorem consistency_of_tower_blocks (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hW : ∀ n, IWBound (κ n))
    (R : RecrSem (towerModel κ hm hi)) (BR : BlockRules (towerSmall κ hm hi hW) R) : Con :=
  consistency_of_interp (towerQuot κ hm hi) (blockInterp _ R BR) (blockInterp_classical _ R BR)

/-- The small types of the model of a tower (the W-type bound is `iwBound`). -/
noncomputable def towerSmallI (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) : SmallModel (towerModel κ hm hi) :=
  towerSmall κ hm hi fun n => iwBound (hi n)

/-- **Consistency** (the statement of `Metalean.consistency`) from a strictly increasing sequence of
inaccessibles and the rules for recursors, `η` and `ι` of the interpretation of blocks in its
model. -/
theorem consistency_of_inaccessibles_blocks (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible)
    (hR : ∃ R : RecrSem (towerModel κ hm hi), BlockRules (towerSmallI κ hm hi) R) : Con := by
  obtain ⟨R, BR⟩ := hR
  exact consistency_of_interp (towerQuot κ hm hi) (blockInterp _ R BR) (blockInterp_classical _ R BR)

end Metalean.StructSemantics
