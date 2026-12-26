module

public import MetaleanExt.StructSemantics.IndCaseRule
public import Metalean.Syntax.Structure.Projection

/-!
# The rule `η` for structures

`BlockOK.sound_etaStruct`: for a valid block whose recursors take the values `recrVal`, the
constructor applied to the projections of a major premise has the value of the major premise. At
block level `k + 1` the projections are the fields of the tree of the major premise (the minor
premise of a projection is an abstraction of a field variable, `projectionCases_self`); at level
`0` both values are proofs.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

theorem appChain_of_eq_zero {M : StructModel.{w}} : ∀ {k : Nat} (g : M.Obj) (v : Fin k → M.Obj),
    k = 0 → appChain g v = g
  | 0, _, _, _ => rfl

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ι : IndSig} (S : SmallModel M)

/-- **The rule `η` for structures** of a valid block. -/
theorem BlockOK.sound_etaStruct (hE : EnvWF E) {η : Head ζ (.inductive ι)}
    (hok : BlockOK S (recrVal S) E H η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (h : (E.get η).block.IsStructure s c) (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (ihmaj : Sound E M H ν Γ maj maj (.ind η s ls ps is))
    (ihreb : Sound E M H ν Γ (h.rebuildTerm η ls ps maj) (h.rebuildTerm η ls ps maj)
      (.ind η s ls ps is)) :
    Sound E M H ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  intro γ hγ
  refine ⟨?_, (ihreb γ hγ).2⟩
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hI₀ := inductiveWF_of_snoc hE₀
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  have hmaj := (ihmaj γ hγ).2
  rw [den_ind, hX.ind Head.here] at hmaj
  change M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν)
    (fun p => den E M H ν Γ (ps p) γ) S s fun i => den E M H ν Γ (is i) γ)) at hmaj
  rw [show (fun i => den E M H ν Γ (is i) γ) = fun i => den E M H ν Γ (h.indices i) γ from
    funext fun i => h.no_indices.elim i] at hmaj
  unfold Inductive.IsStructure.rebuildTerm
  rw [den_ctor, hX.ctor Head.here]
  have hproj : ∀ f, den E M H ν Γ (h.projTerm (Head.here.map pre.sigs) ls ps f maj) γ =
      recrVal S ζ₀ E₀ H₀ ι I₀ s (fun i => (ls i).eval ν)
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).level{ls}.eval ν)
        (fun p => den E M H ν Γ (ps p) γ)
        (fun t => den E M H ν Γ (h.projectionMotives (Head.here.map pre.sigs) ls ps f t) γ)
        (fun t c' => den E M H ν Γ (h.projectionCases (Head.here.map pre.sigs) ls ps f
          (h.projectionMotives (Head.here.map pre.sigs) ls ps f) t c') γ)
        (fun i => den E M H ν Γ (h.indices i) γ) (den E M H ν Γ maj γ) := by
    intro f
    rw [Inductive.IsStructure.projTerm_eq_recr, den_recr, hX.recr Head.here]
    rfl
  rw [show (fun f => den E M H ν Γ (h.projTerm (Head.here.map pre.sigs) ls ps f maj) γ) = _ from
    funext hproj]
  change Block.ctorVal E₀ M H₀ I₀ _ _ S s c _ _ = _
  generalize den E M H ν Γ maj γ = majv at hmaj ⊢
  have hS : ∀ k, I₀.level.eval (fun i => (ls i).eval ν) = k + 1 → ∀ x,
      S.Small k (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) x) :=
    fun k hk x => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ x
  unfold Block.indVal at hmaj
  unfold recrVal
  generalize hL : I₀.level.eval (fun i => (ls i).eval ν) = L at hS hmaj ⊢
  cases L with
  | zero =>
    rw [M.decode_tyVal, M.mem_zero] at hmaj
    rw [hmaj.1]
    unfold Block.ctorVal
    simp only [hL]
  | succ k =>
    have hs := hS k rfl
    simp only [dif_pos (hs _)] at hmaj
    rw [M.decode_tyVal] at hmaj
    simp only [dif_pos hs, dif_pos hmaj]
    have hmajv : majv = Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
        ⟨s, fun i => den E M H ν Γ (h.indices i) γ⟩ ((S.codeEquiv (hs _)) (M.toElt hmaj)) := by
      unfold Block.treeVal
      simp only [hL, dif_pos hs, Equiv.symm_apply_apply, M.enc_toElt]
    refine Eq.trans ?_ hmajv.symm
    generalize (S.codeEquiv (hs _)) (M.toElt hmaj) = t
    cases t with
    | sup x a ch =>
      obtain ⟨c', fv, hF, htgt⟩ := a
      have hc : c = c' := (h.ctor_unique c').symm
      subst hc
      -- the projections are the fields
      refine Eq.trans (congrArg (fun g => Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν)
        (fun p => den E M H ν Γ (ps p) γ) S s c g fun f => den E M H ν Γ (h.recursive f) γ)
        (?_ : _ = fv)) ?_
      · funext f
        change appChain (den E M H ν Γ (h.projectionCases (Head.here.map pre.sigs) ls ps f
          (h.projectionMotives (Head.here.map pre.sigs) ls ps f) s c) γ)
          (Fin.append (Fin.append fv _) _) = fv f
        rw [appChain_append, appChain_append]
        rw [appChain_of_eq_zero _ _ (Fin.eq_zero_of_isEmpty h.no_recursive),
          appChain_of_eq_zero _ _ (Fin.eq_zero_of_isEmpty h.no_recursive)]
        change appChain (den E M H ν Γ (h.projectionCases (Head.here.map pre.sigs) ls ps f
          (h.projectionMotives (Head.here.map pre.sigs) ls ps f) s c) γ) fv = fv f
        rw [h.projectionCases_self]
        exact appChain_den_lam_var hE _ hΓ₁
          (semTele_ordinaryFieldTele pre hX hE hE₀ HS hΓ hps ihps) f γ fv
          ((ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF)
      · have hS' : ∀ k', I₀.level.eval (fun i => (ls i).eval ν) = k' + 1 → ∀ x, S.Small k'
            (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) x) :=
          fun k' hk' x => small_tree_of_wf S hE₀' hI₀ (HS _) hk' _ x
        have hc := Block.ctorVal_recFieldVals (S := S) hS' ⟨s, fun i => den E M H ν Γ (h.indices i) γ⟩
          ⟨c, fv, hF, htgt⟩ ch (fun b => (h.no_recursive.false b.1).elim)
        rw [show (fun f => den E M H ν Γ (h.recursive f) γ) = Block.recFieldVals E₀ M H₀ I₀
          (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
          ⟨s, fun i => den E M H ν Γ (h.indices i) γ⟩ ⟨c, fv, hF, htgt⟩ ch from
          funext fun f => h.no_recursive.elim f]
        exact hc


variable (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) (ν : Param ℓ → Nat) in
/-- The rule `ι` of `Defeq`. -/
structure IotaRule : Prop where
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

/-- **The rule `ι`** (open) for valid blocks whose recursors take the values `recrVal`. -/
def IotaOpen : Prop :=
  ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}, EnvWF E →
    (∀ {ι : IndSig} (η : Head ζ (.inductive ι)), BlockOK S (recrVal S) E H η) →
    ∀ {ℓ : Nat} (ν : Param ℓ → Nat), IotaRule E M H ν

theorem etaIotaOpen_of_iota (hI : IotaOpen S) : EtaIotaOpen S :=
  fun hE hok _ ν =>
    ⟨fun h hΓ hps _ _ ihps ihmaj ihreb =>
      BlockOK.sound_etaStruct S hE (hok _) h hΓ hps ihps ihmaj ihreb,
      (hI hE hok ν).iota⟩

/-- **Consistency** (the statement of `Metalean.consistency`) from a strictly increasing sequence of
inaccessibles and the rule `ι` in its model. -/
theorem consistency_of_inaccessibles_iota (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hI : IotaOpen (towerSmallI κ hm hi)) : Con :=
  consistency_of_inaccessibles_etaIota κ hm hi (etaIotaOpen_of_iota _ hI)

end Metalean.StructSemantics
