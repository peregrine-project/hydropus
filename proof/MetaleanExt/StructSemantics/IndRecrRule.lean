module

public import MetaleanExt.StructSemantics.BlockInterp
public import MetaleanExt.StructSemantics.IndRecr

/-!
# The recursor rule

`BlockOK.sound_recr`: the rule `recrDF` for a valid block whose recursors take the values
`recrVal`, from the semantic typing of the minor premises (`CaseOK`) at the values of well-typed
minor premises. `CaseRule S` states the latter for all valid blocks; with `EtaIotaRules` (the rules
`etaStruct` and `iota`) it gives `BlockRules S (recrVal S)`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {ℓ : Nat}

/-- **The value of an iterated application.** -/
theorem den_apps {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ν : Param ℓ → Nat} {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (f : Expr ζ ℓ n) : ∀ {k : Nat} (args : Fin k → Expr ζ ℓ n) (γ : Fin n → M.Obj),
    den E M H ν Γ (f.apps args) γ = appChain (den E M H ν Γ f γ) fun i => den E M H ν Γ (args i) γ
  | 0, _, _ => rfl
  | k + 1, args, γ => by
    rw [Expr.apps_last, den_app, den_apps f (fun i => args i.castSucc) γ]
    rfl

variable (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) (ν : Param ℓ → Nat) in
/-- The rules of `Defeq` for `η` for structures and `ι`. -/
structure EtaIotaRules : Prop where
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

variable {M : StructModel.{w}} (S : SmallModel M)

/-- The motive family of the values of the motives. -/
noncomputable abbrev motiveFam {ι : IndSig} (u : Nat) (mv : Fin ι.nsorts → M.Obj) :
    IdxSet M ι → M.Obj → M.U u := fun x o => M.decodeAt u (M.app (appChain (mv x.1) x.2) o)

/-- **The semantic typing of well-typed minor premises** (open): for a valid block, at a valuation
of the context, the values of well-typed minor premises satisfy `CaseOK` for the motive family of
the values of the motives. -/
def CaseRule : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {H₀ : HeadSem ζ₀ M} {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as),
    (H₀.snoc (sig := .inductive ι) (blockSem S (recrVal S) E₀ H₀ I₀)).ExtendsP pre.sigs H →
    EnvWF E → EnvWF (E₀.snoc (.inductive I₀)) → (∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν) →
    ∀ {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ι.nlevels → Level ℓ}
      {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
      {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t) →
    (∀ t c, E[Γ] ⊢ mins t c : (E.get (Head.here.map pre.sigs)).block.caseFnType
      (Head.here.map pre.sigs) ls ps ms t c) →
    (∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p)) →
    (∀ t, Sound E M H ν Γ (ms t) (ms t)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps l t)) →
    (∀ t c, Sound E M H ν Γ (mins t c) (mins t c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms t c)) →
    ∀ γ, CtxVal E M H ν Γ γ →
      Block.CaseOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
        (motiveFam (l.eval ν) fun t => den E M H ν Γ (ms t) γ)
        (fun t c => den E M H ν Γ (mins t c) γ)

/-- **The recursor rule** of a valid block, from `CaseRule`. -/
theorem BlockOK.sound_recr (hC : CaseRule S) {E : Env ζ} {H : HeadSem ζ M}
    {ν : Param ℓ → Nat} (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hok : BlockOK S (recrVal S) E H η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hms : ∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t)
    (hmins : ∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c)
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p))
    (ihms : ∀ t, Sound E M H ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t))
    (ihmins : ∀ t c, Sound E M H ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c))
    (ihis : ∀ i, Sound E M H ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i))
    (ihmaj : Sound E M H ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihres : Sound E M H ν Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    Sound E M H ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  intro γ hγ
  have hrecrH : H.recr (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).recr :=
    hX.recr Head.here
  have hindH : H.ind (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ind :=
    hX.ind Head.here
  have e1 : (fun p => den E M H ν Γ (ps₁ p) γ) = fun p => den E M H ν Γ (ps₂ p) γ :=
    funext fun p => (ihps p γ hγ).1
  have e2 : (fun t => den E M H ν Γ (ms₁ t) γ) = fun t => den E M H ν Γ (ms₂ t) γ :=
    funext fun t => (ihms t γ hγ).1
  have e3 : (fun t c => den E M H ν Γ (mins₁ t c) γ) = fun t c => den E M H ν Γ (mins₂ t c) γ :=
    funext fun t => funext fun c => (ihmins t c γ hγ).1
  have e4 : (fun i => den E M H ν Γ (is₁ i) γ) = fun i => den E M H ν Γ (is₂ i) γ :=
    funext fun i => (ihis i γ hγ).1
  simp only [den_recr, hrecrH]
  refine ⟨by rw [e1, e2, e3, e4, (ihmaj γ hγ).1], ?_⟩
  rw [decode_of_sound_sort ihres hγ]
  unfold Inductive.motiveResult
  rw [den_app, den_apps]
  have hmaj := (ihmaj γ hγ).2
  rw [den_ind, hindH] at hmaj
  have hcase := hC pre hX hE hE₀ HS ν hΓ (fun p => (hps p).left) (fun t => (hms t).left)
    (fun t c => (hmins t c).left) (fun p γ' hγ' => ⟨rfl, (ihps p γ' hγ').2⟩)
    (fun t γ' hγ' => ⟨rfl, (ihms t γ' hγ').2⟩) (fun t c γ' hγ' => ⟨rfl, (ihmins t c γ' hγ').2⟩) γ hγ
  exact recrVal_mem S (envWF_of_snoc hE₀) (inductiveWF_of_snoc hE₀) (HS _)
    (fun t => den E M H ν Γ (ms₁ t) γ) hcase s _ hmaj

/-- **The rules `η` and `ι`** (open) for valid blocks whose recursors take the values `recrVal`. -/
def EtaIotaOpen : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}, EnvWF E →
    (∀ {ι : IndSig} (η : Head ζ (.inductive ι)), BlockOK S (recrVal S) E H η) →
    ∀ {ℓ : Nat} (ν : Param ℓ → Nat), EtaIotaRules E M H ν

/-- The rules for blocks from `CaseRule` and `EtaIotaOpen`. -/
theorem blockRules_of (hC : CaseRule S) (hEI : EtaIotaOpen S) : BlockRules S (recrVal S) :=
  fun hE hok _ ν =>
    ⟨fun hΓ _ hps hms hmins _ _ _ ihps ihms ihmins ihis ihmaj ihres =>
      BlockOK.sound_recr S hC hE (hok _) hΓ hps hms hmins ihps ihms ihmins ihis ihmaj ihres,
      (hEI hE hok ν).etaStruct, (hEI hE hok ν).iota⟩

/-- **Consistency** (the statement of `Metalean.consistency`) from a strictly increasing sequence of
inaccessibles, the semantic typing of minor premises and the rules `η`, `ι` in its model. -/
theorem consistency_of_inaccessibles_cases (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hC : CaseRule (towerSmallI κ hm hi))
    (hEI : EtaIotaOpen (towerSmallI κ hm hi)) : Con :=
  consistency_of_inaccessibles_blocks κ hm hi ⟨_, blockRules_of _ hC hEI⟩

end Metalean.StructSemantics
