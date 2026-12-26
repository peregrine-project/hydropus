import NaturalModel.CanIndOpen

open Metalean.OldSet

/-!
# Canonicity at first-order types (from the glued relation)

* `FOCode`: the first-order glued codes: glued codes of a block (at some parameter values) all of
  whose ordinary field codes, at every sort, constructor and field values, are again first-order.
* `HCanon T t`: hereditary constructor form: `t ≡ c ps₀ fds₀ rfds₀ : T`, `T ≡ I ps₀ (target)`,
  with all fields again in hereditary constructor form at their types.
* `rel_hcanon`: a realizer of a first-order code is in hereditary constructor form.
* `can_closed_firstorder`: for a closed `t : A` with `⟦A⟧` first-order (under `COpen` and the
  rules), `HCanon A t`. `can_closed_firstorder_glue`: the same with `COpen` replaced by `GOpen`
  and glued atoms (`copen_of_glue`).
* `foCode_of_noFields`: the atoms of a glued block without ordinary fields (`Nat`, `Bool`,
  enumerations, mutual blocks of such) are first-order codes.
* `can_empty`: no closed term of a sort of a glued block without constructors (`False`, `Empty`).
* `can_head`: a closed term of a sort of a glued block is `≡` to a constructor (`Bool`: `true`
  or `false`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u})

/-- **First-order glued codes.** -/
inductive FOCode : ZFSet.{u} → Prop
  | mk {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
      (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (C : ZFSet.{u})
      (hf : ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (vfds : Fin (ι.ctors s' c).nfields → ZFSet.{u})
        (f : Fin (ι.ctors s' c).nfields), FOCode (fcode E ε η ls s' c vps vfds f)) :
      FOCode (gcode E ε η ls vps s C)

/-- **Hereditary constructor forms.** -/
inductive HCanon : Expr ζ 0 0 → Expr ζ 0 0 → Prop
  | mk {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level 0) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0) (T t : Expr ζ 0 0)
      (hT : E[.nil] ⊢ T ≡ .ind η s ls ps₀ (((E.get η).block.ctors s c).targetIndex ls ps₀ fds₀) typ)
      (ht : E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : T)
      (hf : ∀ f, HCanon (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₀ fds₀ f) (fds₀ f))
      (hr : ∀ f, HCanon (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₀ fds₀ f) (rfds₀ f)) :
      HCanon T t

variable {E ε}

/-- **A realizer of a first-order code is in hereditary constructor form.** -/
theorem rel_hcanon {K : ZFSet.{u}} (hK : FOCode E ε K) :
    ∀ {z : ZFSet.{u}} {T t : Expr ζ 0 0}, RelC K z (T, t) → HCanon E T t := by
  induction hK with
  | mk η ls vps s C hf ih =>
    intro z T t hr
    rw [relC_gcode] at hr
    have key : ∀ s z r, GRel E ε η ls vps s z r → HCanon E r.1 r.2 := by
      intro s z r h
      induction h with
      | mk s c vfds vrec T t ps₀ fds₀ rfds₀ _ hT ht _ hf' _ _ ihr =>
        exact .mk η s c ls ps₀ fds₀ rfds₀ T t hT ht (fun f => ih s c vfds f (hf' f)) ihr
    exact key s z (T, t) hr.2

/-- The atoms of a glued block whose constructors have no ordinary fields are first-order codes. -/
theorem foCode_of_noFields {ι : IndSig} {η : Head ζ (.inductive ι)} (hG : GlueAtoms E ε ι η)
    (hnf : ∀ s c, (ι.ctors s c).nfields = 0) (ls : Fin ι.nlevels → Level 0) (s : Fin ι.nsorts)
    (vps : Fin ι.nparams → ZFSet.{u}) (vis : Fin (ι.nindices s) → ZFSet.{u}) :
    FOCode E ε (ε (.ind η s ls vps vis)) := by
  rw [hG]
  exact .mk η ls vps s _ fun s' c _ f => absurd (f.isLt.trans_eq (hnf s' c)) (Nat.not_lt_zero _)

/-- Inversion of the glued relation: the realizer is `≡` to a constructor. -/
theorem grel_ctor {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {vps : Fin ι.nparams → ZFSet.{u}} {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : GRel E ε η ls vps s z r) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ r.2 ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : r.1 := by
  cases h with
  | mk s c _ _ _ _ ps₀ fds₀ rfds₀ _ _ ht' _ _ _ _ => exact ⟨c, ps₀, fds₀, rfds₀, ht'⟩

section Closed

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **Canonicity at first-order types**, under the open conditions `COpen`. -/
theorem can_closed_firstorder (O : COpen E ε) {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A)
    (hA : FOCode E ε (cden E ε ![] A)) : HCanon E A t :=
  rel_hcanon hA (can_closed hrule hE O ht)

/-- **Canonicity at first-order types** for glued blocks with recursive fields of arity `0`,
under the remaining open conditions `GOpen`. -/
theorem can_closed_firstorder_glue (G : GOpen E ε)
    (hG : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), GlueAtoms E ε ι η)
    (h0 : ∀ {ι : IndSig} (_ : Head ζ (.inductive ι)) s c f, (ι.ctors s c).recursiveArity f = 0)
    {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A) (hA : FOCode E ε (cden E ε ![] A)) :
    HCanon E A t :=
  can_closed_firstorder hrule hE (copen_of_glue hrule hE G hG h0) ht hA

/-- **No closed term of an empty glued block.** -/
theorem can_empty (O : COpen E ε) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hG : GlueAtoms E ε ι η) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  have r := can_closed hrule hE O ht
  change RelC (ε (.ind η s ls _ _)) _ _ at r
  rw [hG, relC_gcode] at r
  obtain ⟨c, -⟩ := grel_ctor r.2
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

/-- **Head canonicity**: a closed term of a sort of a glued block is `≡` to a constructor
(for an enumeration such as `Bool`, to one of its constructors). -/
theorem can_head (O : COpen E ε) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hG : GlueAtoms E ε ι η) {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 0}
    {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  have r := can_closed hrule hE O ht
  change RelC (ε (.ind η s ls _ _)) _ _ at r
  rw [hG, relC_gcode] at r
  exact grel_ctor r.2

end Closed

end NaturalModel.Can
