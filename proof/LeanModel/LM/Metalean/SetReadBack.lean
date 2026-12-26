import LM.Metalean.Readings
import CaseTrees.Cover

open Metalean.OldSet

/-!
# First-order read-back in the material reading, and the two readings compared

In Metalean's set model of an inductive block (`StrongInductiveModel`), a constructor denotes
`ctorResult`: outside `Prop`, the pair of the numeral of the constructor's tag (`tagOf`, injective
on sorts and constructors) and the packing of its parameter, field and recursive-field values,
from which the field values are recovered (`CtorCode.values_pack`). `ctorResult_inj`: equal
constructor results of the same sort and parameters, outside `Prop`, have the same constructor
and the same field values.

`setDen_ctor_inj`: in a set model whose inductive atoms are those of the block model
(`CaseTrees.IndAtomsExact`, which holds for the model of Metalean's `consistency` theorem,
`CaseTrees.model_exact`), two closed constructor terms of the same sort at the same parameters,
outside `Prop`, with the same material denotation, have the same constructor and fields of the
same material denotation.

`fo_layer`: for two closed terms with constructor normal forms of a sort without indices, at the
same parameters, the material and the structural reading each determine the constructor and the
denotations of the fields from the denotation of the term. The constructor is the same in both
readings (`fo_ctor_agree`): equal material denotations and equal structural denotations give the
same normal-form constructor, so the two readings agree on which constructor a closed first-order
term denotes.
-/

namespace LM.SetInst

open Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u w

variable {ζ ζ₁ : Sigs}

/-- **No confusion in Metalean's set model of a block.** -/
theorem ctorResult_inj {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ι : IndSig}
    {I : Inductive ζ₁ ι} {ls : Fin ι.nlevels → Level 0} (model : StrongInductiveModel E₁ ε₁ I ls)
    (hl : model.toModel.level ≠ 0) {s : Fin ι.nsorts} {c c' : Fin (ι.nctors s)}
    {vps : Slots ι.nparams} {vfds : Slots (ι.ctors s c).nfields}
    {vrec : Slots (ι.ctors s c).nrecFields} {vfds' : Slots (ι.ctors s c').nfields}
    {vrec' : Slots (ι.ctors s c').nrecFields}
    (h : model.ctorResult s c vps vfds vrec = model.ctorResult s c' vps vfds' vrec') :
    c = c' ∧ HEq vfds vfds' := by
  unfold StrongInductiveModel.ctorResult propVal at h
  simp only [hl, ↓reduceIte] at h
  rw [entryValue, entryValue, pair_inj] at h
  obtain ⟨h1, h2⟩ := h
  have ht := tagOf_injective (nctors := ι.nctors) (numeral_injective h1)
  have hc : c = c' := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
  subst hc
  refine ⟨rfl, heq_of_eq ?_⟩
  have hv := congrArg ((model.codeOf s c).ordinary.values vps) h2
  unfold StrongInductiveModel.ctorArgs at hv
  rw [CtorCode.values_pack, CtorCode.values_pack] at hv
  funext f
  have := congrFun hv (Fin.natAdd _ f)
  simpa only [Fin.append_right] using this

/-- An empty telescope recovers a recursive field outside `Prop` as itself. -/
theorem recoverRecField_zero {b k : Nat} (Δ : SemTele b (b + k)) (hk : k = 0)
    (index : Dom (b + k)) (block : ZFSet.{u}) {level : Nat} (hl : level ≠ 0) (γ : Slots b)
    (value : ZFSet.{u}) : recoverRecField Δ index block level γ value = value := by
  subst hk
  obtain rfl : Δ = .nil := eq_of_heq (Tele.heq_nil Δ (by omega))
  exact propGet_of_ne_zero hl _ _

theorem tuple_injective {count : Nat} {v w : Fin count → ZFSet.{u}} (h : tuple v = tuple w) :
    v = w := by
  have := congrArg (tupleValues count) h
  rwa [tupleValues_tuple, tupleValues_tuple] at this

/-- **No confusion for the fields and the recursive fields of arity `0`** in Metalean's set model
of a block, for the same constructor. -/
theorem ctorResult_inj_rec {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ι : IndSig}
    {I : Inductive ζ₁ ι} {ls : Fin ι.nlevels → Level 0} (model : StrongInductiveModel E₁ ε₁ I ls)
    (hl : model.toModel.level ≠ 0) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {vps : Slots ι.nparams} {vfds vfds' : Slots (ι.ctors s c).nfields}
    {vrec vrec' : Slots (ι.ctors s c).nrecFields}
    (h : model.ctorResult s c vps vfds vrec = model.ctorResult s c vps vfds' vrec') :
    vfds = vfds' ∧ ∀ f, (ι.ctors s c).recursiveArity f = 0 → vrec f = vrec' f := by
  obtain ⟨-, hv⟩ := ctorResult_inj model hl h
  have hfv : vfds = vfds' := eq_of_heq hv
  subst hfv
  refine ⟨rfl, fun f hf => ?_⟩
  unfold StrongInductiveModel.ctorResult propVal at h
  simp only [hl, ↓reduceIte] at h
  rw [entryValue, entryValue, pair_inj] at h
  have h2 := h.2
  unfold StrongInductiveModel.ctorArgs CtorCode.pack at h2
  have ht := congrArg (fun x => SemTele.tail x (model.codeOf s c).ordinary) h2
  simp only [SemTele.tail_pack] at ht
  have hf' := congrFun (tuple_injective ht) f
  rwa [recoverRecField_zero _ hf _ _ hl, recoverRecField_zero _ hf _ _ hl] at hf'

/-- **First-order read-back in the material reading, one layer.** -/
theorem setDen_ctor_inj {E : Env ζ} (m : Env.Model.{u} E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (hex : CaseTrees.IndAtomsExact E m.atoms η ls)
    (hl : ((E.get η).block.level{ls}).eval ![] ≠ 0) {s : Fin ι.nsorts}
    {ps : Fin ι.nparams → Metalean.Expr ζ 0 0} {c c' : Fin (ι.nctors s)}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0}
    {fds' : Fin (ι.ctors s c').nfields → Metalean.Expr ζ 0 0}
    {recFds' : Fin (ι.ctors s c').nrecFields → Metalean.Expr ζ 0 0}
    (h : setDen m (.ctor η s c ls ps fds recFds) = setDen m (.ctor η s c' ls ps fds' recFds')) :
    ∃ hc : c = c', ∀ f, setDen m (fds f) = setDen m (fds' (hc ▸ f)) := by
  obtain ⟨ζ₁, E₁, ε₁, I, model, pre, -, hblock, -, hctor⟩ := hex
  rw [setDen, setDen, Metalean.OldSet.Expr.denote, Metalean.OldSet.Expr.denote, hctor, hctor] at h
  have hl' : model.toModel.level ≠ 0 := by
    rw [hblock] at hl
    exact hl
  obtain ⟨hc, hv⟩ := ctorResult_inj model hl' h
  subst hc
  exact ⟨rfl, fun f => congrFun (eq_of_heq hv) f⟩

/-- **The two readings of a closed first-order term, one layer.** For closed terms `t`, `t'`
with constructor normal forms of a sort without indices at the same parameters, outside `Prop`:
equal material denotations (in a set model with the block atoms) give the same constructor and
fields of equal material denotations; equal structural denotations (in a model for the block
interpretation of a `LeanModel`, not a proof) give the same constructor and fields of equal
structural denotations. -/
theorem fo_layer {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) (M : LeanModel.{w})
    {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot M.blocksT E H)
    {t t' T T' : Metalean.Expr ζ 0 0} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0) {ls : Fin ι.nlevels → Level 0}
    (hex : CaseTrees.IndAtomsExact E m.atoms η ls)
    (hl : ((E.get η).block.level{ls}).eval ![] ≠ 0)
    {ps : Fin ι.nparams → Metalean.Expr ζ 0 0} {c c' : Fin (ι.nctors s)}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0}
    {fds' : Fin (ι.ctors s c').nfields → Metalean.Expr ζ 0 0}
    {recFds' : Fin (ι.ctors s c').nrecFields → Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ t ≡ .ctor η s c ls ps fds recFds : T)
    (h' : E[.nil] ⊢ t' ≡ .ctor η s c' ls ps fds' recFds' : T') :
    (setDen m t = setDen m t' →
      ∃ hc : c = c', ∀ f, setDen m (fds f) = setDen m (fds' (hc ▸ f))) ∧
    (denC M E H t = denC M E H t' → denC M E H t ≠ none →
      ∃ hc : c = c', ∀ f, denC M E H (fds f) = denC M E H (fds' (hc ▸ f))) := by
  refine ⟨fun heq => ?_, fun heq hne => fo_readBack hE M hM hs0 h h' heq hne⟩
  have e1 := (defeq_set hE h m).1
  have e2 := (defeq_set hE h' m).1
  rw [e1, e2] at heq
  exact setDen_ctor_inj m hex hl heq

/-- **The two readings name the same constructor.** If two closed terms with constructor normal
forms (sort without indices, same parameters, outside `Prop`) have equal material denotations and
equal structural denotations (not a proof), their normal forms have the same constructor; if
their constructors differ, both their material and their structural denotations differ. -/
theorem fo_ctor_agree {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) (M : LeanModel.{w})
    {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot M.blocksT E H)
    {t t' T T' : Metalean.Expr ζ 0 0} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0) {ls : Fin ι.nlevels → Level 0}
    (hex : CaseTrees.IndAtomsExact E m.atoms η ls)
    (hl : ((E.get η).block.level{ls}).eval ![] ≠ 0)
    {ps : Fin ι.nparams → Metalean.Expr ζ 0 0} {c c' : Fin (ι.nctors s)}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ 0 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ 0 0}
    {fds' : Fin (ι.ctors s c').nfields → Metalean.Expr ζ 0 0}
    {recFds' : Fin (ι.ctors s c').nrecFields → Metalean.Expr ζ 0 0}
    (h : E[.nil] ⊢ t ≡ .ctor η s c ls ps fds recFds : T)
    (h' : E[.nil] ⊢ t' ≡ .ctor η s c' ls ps fds' recFds' : T') (hcc : c ≠ c')
    (hne : denC M E H t ≠ none) :
    setDen m t ≠ setDen m t' ∧ denC M E H t ≠ denC M E H t' := by
  obtain ⟨hs, hd⟩ := fo_layer hE m M hM hs0 hex hl h h'
  exact ⟨fun heq => hcc (hs heq).1, fun heq => hcc (hd heq hne).1⟩

end LM.SetInst
