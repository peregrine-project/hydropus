import LM.Metalean.SetReadBack
import MetaleanExt.Compat.Typing.Inversion

open Metalean.OldSet

/-!
# The material and the structural denotation agree on closed first-order terms

`FOPair m M H a b`: `a` and `b` are closed constructor terms of the same sort without indices,
outside `Prop`, at parameters of equal denotations in both readings, whose recursive fields have
arity `0`, whose structural denotations are not proofs, and whose fields and recursive fields are
again such pairs whenever the constructors agree: two closed first-order values of the same
first-order type, as constructor terms. `TrM.ctor_inv` translates a saturated constructor spine
to a constructor term (`berase_readBack`); that the translations of the arguments of a
`FirstOrderValue` meet the side conditions of `FOPair` is not proved here (the numerals meet them,
`LM/Metalean/NatExample.lean`).

`fo_agree`: for such a pair, the material denotations are equal exactly when the structural
denotations are equal. With soundness in both readings, `fo_agree_defeq` transfers this to closed
terms whose normal forms are such a pair: on closed first-order terms, Metalean's `Expr.denote`
in a set model with the block atoms (Metalean's own model of `consistency`, `CaseTrees.model_exact`)
and `den` over the tagged model of a `LeanModel` (in particular `metaleanModel C`) identify the
same terms. The sets themselves differ (Metalean's packing against the chain's code of the tree
type); the agreement is of the kernels, by induction on the normal forms, using no confusion in
both readings (`ctorResult_inj`, `ctorResult_inj_rec`, `ReadBack.ctor_inj_noIdx`,
`ReadBack.ctor_inj_rec_noIdx`).
-/

namespace LM.SetInst

open Lean Erasure EraseProof Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u w

variable {ζ : Sigs}

/-! ## No confusion of the atoms -/

theorem atoms_ctor_inj {E : Env ζ} (m : Env.Model.{u} E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (hex : CaseTrees.IndAtomsExact E m.atoms η ls)
    (hl : ((E.get η).block.level{ls}).eval ![] ≠ 0) {s : Fin ι.nsorts}
    {vps : Slots ι.nparams} {c c' : Fin (ι.nctors s)}
    {vfds : Slots (ι.ctors s c).nfields} {vrec : Slots (ι.ctors s c).nrecFields}
    {vfds' : Slots (ι.ctors s c').nfields} {vrec' : Slots (ι.ctors s c').nrecFields}
    (h : m.atoms (.ctor η s c ls vps vfds vrec) = m.atoms (.ctor η s c' ls vps vfds' vrec')) :
    c = c' ∧ HEq vfds vfds' := by
  obtain ⟨ζ₁, E₁, ε₁, I, model, pre, -, hblock, -, hctor⟩ := hex
  rw [hctor, hctor] at h
  have hl' : model.toModel.level ≠ 0 := by
    rw [hblock] at hl
    exact hl
  exact ctorResult_inj model hl' h

theorem atoms_ctor_inj_rec {E : Env ζ} (m : Env.Model.{u} E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (hex : CaseTrees.IndAtomsExact E m.atoms η ls)
    (hl : ((E.get η).block.level{ls}).eval ![] ≠ 0) {s : Fin ι.nsorts}
    {vps : Slots ι.nparams} {c : Fin (ι.nctors s)}
    {vfds vfds' : Slots (ι.ctors s c).nfields} {vrec vrec' : Slots (ι.ctors s c).nrecFields}
    (h : m.atoms (.ctor η s c ls vps vfds vrec) = m.atoms (.ctor η s c ls vps vfds' vrec')) :
    vfds = vfds' ∧ ∀ f, (ι.ctors s c).recursiveArity f = 0 → vrec f = vrec' f := by
  obtain ⟨ζ₁, E₁, ε₁, I, model, pre, -, hblock, -, hctor⟩ := hex
  rw [hctor, hctor] at h
  have hl' : model.toModel.level ≠ 0 := by
    rw [hblock] at hl
    exact hl
  exact ctorResult_inj_rec model hl' h

/-! ## First-order pairs -/

/-- Two closed first-order values of the same first-order type, as constructor terms: a node of a
sort without indices outside `Prop`, two proofs (proof fields, as in `Fin`), or the same term (a
type parameter, an equal leaf). -/
inductive FOPair {E : Env ζ} (m : Env.Model.{u} E) (M : LeanModel.{w}) (H : HeadSem ζ M.tagged) :
    Metalean.Expr ζ 0 0 → Metalean.Expr ζ 0 0 → Prop
  | ctor {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Metalean.Expr ζ 0 0}
      {c c' : Fin (ι.nctors s)}
      {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0}
      {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0}
      {fds' : Fin (ι.ctors s c').nfields → Metalean.Expr ζ 0 0}
      {recFds' : Fin (ι.ctors s c').nrecFields → Metalean.Expr ζ 0 0} :
      ι.nindices s = 0 →
      CaseTrees.IndAtomsExact E m.atoms η ls →
      ((E.get η).block.level{ls}).eval ![] ≠ 0 →
      (∀ f, (ι.ctors s c).recursiveArity f = 0) →
      (∀ p, setDen m (ps p) = setDen m (ps' p)) →
      (∀ p, denC M E H (ps p) = denC M E H (ps' p)) →
      denC M E H (.ctor η s c ls ps fds recFds) ≠ none →
      denC M E H (.ctor η s c' ls ps' fds' recFds') ≠ none →
      (∀ (hc : c = c') f, FOPair m M H (fds f) (fds' (hc ▸ f))) →
      (∀ (hc : c = c') f, FOPair m M H (recFds f) (recFds' (hc ▸ f))) →
      FOPair m M H (.ctor η s c ls ps fds recFds) (.ctor η s c' ls ps' fds' recFds')
  | proof {a b P Q : Metalean.Expr ζ 0 0} : E[.nil] ⊢ a : P → E[.nil] ⊢ P : .sort .zero →
      E[.nil] ⊢ b : Q → E[.nil] ⊢ Q : .sort .zero → FOPair m M H a b
  | same {a : Metalean.Expr ζ 0 0} : FOPair m M H a a

theorem setDen_ctor {E : Env ζ} (m : Env.Model.{u} E) {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Metalean.Expr ζ 0 0)
    (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0)
    (recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0) :
    setDen m (.ctor η s c ls ps fds recFds) = m.atoms (.ctor η s c ls (fun p => setDen m (ps p))
      (fun f => setDen m (fds f)) (fun f => setDen m (recFds f))) := by
  rw [setDen, Metalean.OldSet.Expr.denote]

theorem denC_ctor (M : LeanModel.{w}) (E : Env ζ) (H : HeadSem ζ M.tagged) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Metalean.Expr ζ 0 0)
    (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0)
    (recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0) :
    denC M E H (.ctor η s c ls ps fds recFds) = H.ctor η s c (fun i => (ls i).eval fun _ => 0)
      (fun p => denC M E H (ps p)) (fun f => denC M E H (fds f))
      (fun f => denC M E H (recFds f)) := by
  rw [denC, den]

/-- A closed term whose type lies in a sort above `Prop` does not denote a proof: the side
condition of `FOPair` on structural denotations follows from typing. -/
theorem denC_ne_none_of_typed {E : Env ζ} (hE : EnvWF E) (M : LeanModel.{w})
    {Ind : IndInterp M.tagged} {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot Ind E H)
    {a T : Metalean.Expr ζ 0 0} {l : Level 0} (ha : E[.nil] ⊢ a : T)
    (hT : E[.nil] ⊢ T : .sort l) (hl : l.eval (fun _ => 0) ≠ 0) : denC M E H a ≠ none := by
  have sT := (soundness_tagged M Ind hM hE (fun _ => 0) hT .nil Fin.elim0 trivial).2
  have sa := (soundness_tagged M Ind hM hE (fun _ => 0) ha .nil Fin.elim0 trivial).2
  rw [den_sort, sortVal, M.tagged.decode_tyVal] at sT
  obtain ⟨B, hB⟩ := M.tagged.mem_univ_iff.mp sT
  change M.tagged.Mem (denC M E H a) (M.tagged.decode (denC M E H T)) at sa
  rw [show denC M E H T = _ from hB, M.tagged.decode_tyVal] at sa
  obtain ⟨y, hy⟩ := sa
  rw [← hy, M.tagged.enc_ne_zero hl]
  exact Option.some_ne_none _

/-- A closed proof denotes the proof `∅` in a set model. -/
theorem setDen_proof {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) {a P : Metalean.Expr ζ 0 0}
    (ha : E[.nil] ⊢ a : P) (hP : E[.nil] ⊢ P : .sort .zero) : setDen m a = proof := by
  have hm := (defeq_set hE ha m).2
  have hP' : setDen m P ∈ truth := (defeq_set hE hP m).2
  have hv := eq_verum_of_mem hP' hm
  rw [hv] at hm
  exact mem_verum.mp hm

/-- A closed proof denotes `none` in the tagged model. -/
theorem denC_proof {E : Env ζ} (hE : EnvWF E) (M : LeanModel.{w})
    {Ind : IndInterp M.tagged} {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot Ind E H)
    {a P : Metalean.Expr ζ 0 0} (ha : E[.nil] ⊢ a : P) (hP : E[.nil] ⊢ P : .sort .zero) :
    denC M E H a = none := by
  have sP := (soundness_tagged M Ind hM hE (fun _ => 0) hP .nil Fin.elim0 trivial).2
  have sa := (soundness_tagged M Ind hM hE (fun _ => 0) ha .nil Fin.elim0 trivial).2
  rw [den_sort, sortVal, M.tagged.decode_tyVal] at sP
  obtain ⟨B, hB⟩ := M.tagged.mem_univ_iff.mp sP
  change M.tagged.Mem (denC M E H a) (M.tagged.decode (denC M E H P)) at sa
  rw [show denC M E H P = _ from hB, M.tagged.decode_tyVal] at sa
  exact M.tagged.mem_of_zero rfl sa

/-- **The two readings agree on closed first-order values.** -/
theorem fo_agree {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) (M : LeanModel.{w})
    {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot M.blocksT E H)
    {a b : Metalean.Expr ζ 0 0} (h : FOPair m M H a b) :
    setDen m a = setDen m b ↔ denC M E H a = denC M E H b := by
  induction h with
  | @ctor ι η s ls ps ps' c c' fds recFds fds' recFds' hs0 hex hl har hps hps' hne hne' _ _
      ihf ihr =>
    have eps : (fun p => setDen m (ps' p)) = fun p => setDen m (ps p) :=
      funext fun p => (hps p).symm
    have eps' : (fun p => denC M E H (ps' p)) = fun p => denC M E H (ps p) :=
      funext fun p => (hps' p).symm
    rw [setDen_ctor, setDen_ctor, denC_ctor, denC_ctor, eps, eps']
    rw [denC_ctor] at hne
    constructor
    · intro heq
      obtain ⟨hc, -⟩ := atoms_ctor_inj m hex hl heq
      subst hc
      obtain ⟨hfv, hrv⟩ := atoms_ctor_inj_rec m hex hl heq
      have e1 : (fun f => denC M E H (fds f)) = fun f => denC M E H (fds' f) :=
        funext fun f => (ihf rfl f).mp (congrFun hfv f)
      have e2 : (fun f => denC M E H (recFds f)) = fun f => denC M E H (recFds' f) :=
        funext fun f => (ihr rfl f).mp (hrv f (har f))
      rw [e1, e2]
    · intro heq
      obtain ⟨hc, -⟩ := ReadBack.ctor_inj_noIdx M hM hE η hs0 heq hne
      subst hc
      obtain ⟨hfv, hrv⟩ := ReadBack.ctor_inj_rec_noIdx M hM hE η hs0 heq hne
      have e1 : (fun f => setDen m (fds f)) = fun f => setDen m (fds' f) :=
        funext fun f => (ihf rfl f).mpr (congrFun hfv f)
      have e2 : (fun f => setDen m (recFds f)) = fun f => setDen m (recFds' f) :=
        funext fun f => (ihr rfl f).mpr (hrv f (har f))
      rw [e1, e2]
  | proof ha hP hb hQ =>
    rw [setDen_proof hE m ha hP, setDen_proof hE m hb hQ, denC_proof hE M hM ha hP,
      denC_proof hE M hM hb hQ]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | same => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The two readings agree on closed terms with first-order normal forms**: for closed terms
`t`, `t'` definitionally equal to a first-order pair, the material denotations are equal exactly
when the structural denotations are. -/
theorem fo_agree_defeq {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) (M : LeanModel.{w})
    {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot M.blocksT E H)
    {t t' a b T T' : Metalean.Expr ζ 0 0} (ht : E[.nil] ⊢ t ≡ a : T)
    (ht' : E[.nil] ⊢ t' ≡ b : T') (h : FOPair m M H a b) :
    setDen m t = setDen m t' ↔ denC M E H t = denC M E H t' := by
  have s1 := (defeq_set hE ht m).1
  have s2 := (defeq_set hE ht' m).1
  have d1 : denC M E H t = denC M E H a :=
    (soundness_tagged M M.blocksT hM hE (fun _ => 0) ht .nil Fin.elim0 trivial).1
  have d2 : denC M E H t' = denC M E H b :=
    (soundness_tagged M M.blocksT hM hE (fun _ => 0) ht' .nil Fin.elim0 trivial).1
  rw [s1, s2, d1, d2]
  exact fo_agree hE m M hM h

/-- **At Metalean's set model**: in Metalean's model of `consistency` (exact block atoms) and a
model of `E` in `metaleanModel C` for the block interpretation, the material denotation
`Expr.denote` and the structural denotation `den` identify the same closed terms with
first-order normal forms. -/
theorem fo_agree_metalean (C : SetChain.{u}) {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.OldSet.IsAxiom entry) (hE : EnvWF E)
    {H : HeadSem ζ (metaleanModel C).tagged}
    (hM : Models (metaleanModel C).taggedQuot (metaleanModel C).blocksT E H)
    {t t' a b T T' : Metalean.Expr ζ 0 0} (ht : E[.nil] ⊢ t ≡ a : T)
    (ht' : E[.nil] ⊢ t' ≡ b : T')
    (h : FOPair ((Env.Model.classical.{u}).extend pre hax hE) (metaleanModel C) H a b) :
    setDen ((Env.Model.classical.{u}).extend pre hax hE) t =
        setDen ((Env.Model.classical.{u}).extend pre hax hE) t' ↔
      denC (metaleanModel C) E H t = denC (metaleanModel C) E H t' :=
  fo_agree_defeq hE _ (metaleanModel C) hM ht ht' h

/-- The block atoms hypothesis of `FOPair` holds for Metalean's model of `consistency`. -/
theorem indAtomsExact_classical {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.OldSet.IsAxiom entry) (hE : EnvWF E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) :
    CaseTrees.IndAtomsExact E ((Env.Model.classical.{u}).extend pre hax hE).atoms η ls :=
  CaseTrees.model_exact pre hax hE η ls

/-- **Erasure correctness and the agreement of the two readings.** Under the hypotheses of
`berase_correct_defeq`, the value's translation `tv'` is such that, for every closed term `t₂`
with normal form `b`, if `tv'` and `b` form a first-order pair then the input `t` and `t₂` have
equal material denotations exactly when they have equal structural denotations. -/
theorem berase_fo_agree {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v')
    (m : Env.Model.{u} E) (M : LeanModel.{w}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv' : Metalean.Expr ζ 0 0, TrM0 E' B v' tv' ∧
        ∀ {t₂ b T₂ : Metalean.Expr ζ 0 0}, E[.nil] ⊢ t₂ ≡ b : T₂ → FOPair m M H tv' b →
          (setDen m t = setDen m t₂ ↔ denC M E H t = denC M E H t₂) := by
  obtain ⟨lenv, tb, hp, hlb, tv, tv', -, htv', ht, -, -, -⟩ :=
    berase_correct_readings.{u, w} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he'
      hty' hfrag' hrun' hev hev' hfo'
  exact ⟨lenv, tb, hp, hlb, tv', htv', fun ht₂ hpair => fo_agree_defeq hwf m M hM ht ht₂ hpair⟩

end LM.SetInst
