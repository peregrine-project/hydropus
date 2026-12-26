import NaturalModel.CanEnvL
import NaturalModel.Norm.MetaleanCompatTele

open Metalean.OldSet

/-!
# Semantic contexts of constructor telescopes in the glued model

Building blocks for using the soundness of a prefix during the construction of the
interpretation: a valuation whose values lie in the carriers of
the entries of a context satisfies it (`czctx_of_entries`), and the parameter and ordinary-field
values of a constructor satisfy the context `params ++ ordinaryTele` (`czctx_ordinaryTele`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

universe u

variable {ζ : Sigs} {E : Env ζ} {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}

/-- A valuation whose values lie in the carriers of the entries of a context satisfies it. -/
theorem czctx_of_entries : ∀ {n : Nat} (Γ : Ctx ζ₁ 0 0 n) (δ : Fin n → ZFSet.{u}),
    (∀ p : Fin n, δ p ∈ fst (zden (canZ E) ε₁ ![] (fun j : Fin p.val => δ (j.castLE (by omega)))
      (Γ.entry (Nat.zero_le p.val) p.isLt))) → ZCtx (canZ E) ε₁ ![] δ Γ
  | 0, .nil, _, _ => fun v => v.elim0
  | n + 1, .snoc Γ t, δ, h => by
    have h1 : ZCtx (canZ E) ε₁ ![] (Fin.init δ) Γ := czctx_of_entries Γ (Fin.init δ) fun p => by
      have := h p.castSucc
      rw [Ctx.entry_snoc_of_lt _ _ _ _ p.isLt] at this
      exact this
    have h2 : δ (Fin.last n) ∈ (canZ E).car (zden (canZ E) ε₁ ![] (Fin.init δ) t) := by
      have := h (Fin.last n)
      rw [Ctx.entry_snoc_self] at this
      exact this
    have := ZCtx.snoc h1 h2
    rwa [Fin.snoc_init_self] at this

theorem append_castLE_left' {α : Type _} {a b a' : Nat} (xs : Fin a → α) (ys : Fin b → α) (j : Fin a')
    (h : a' ≤ a + b) (h' : a' ≤ a) : Fin.append xs ys (j.castLE h) = xs (j.castLE h') := by
  have : j.castLE h = Fin.castAdd b (j.castLE h') := Fin.ext rfl
  rw [this, Fin.append_left]

variable {ι : IndSig}

/-- **The parameter and ordinary-field values of a constructor satisfy its field context.** -/
theorem czctx_ordinaryTele {I : Inductive ζ₁ ι} {ls : Fin ι.nlevels → Level 0} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {vps : Fin ι.nparams → ZFSet.{u}}
    {vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}}
    (hps : ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε₁ ![]
      (fun j : Fin p.val => vps (j.castLE (by omega))) ((I.params.entry (Nat.zero_le p.val) p.isLt){ls})))
    (hfds : ∀ f, vfds f ∈ fst (KofB E I ε₁ ls vps s c vfds f)) :
    ZCtx (canZ E) ε₁ ![] (Fin.append vps vfds) (I.params ++ (I.ctors s c).ordinaryTele){ls} := by
  refine czctx_of_entries _ _ fun p => ?_
  rw [← Ctx.entry_instL]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · rw [Ctx.entry_append_left _ _ _ i.isLt]
    have e1 : Fin.append vps vfds (Fin.castAdd _ i) = vps i := Fin.append_left _ _ _
    rw [e1]
    convert hps i using 3
    all_goals first | rfl | (funext j; exact append_castLE_left' vps _ j _ _)
  · rw [Ctx.entry_append_right _ _ _ (by simp) (by simp)]
    have hent := Ctor.ordinaryTeleAux_entry (I.ctors s c) (ι.ctors s c).nfields le_rfl j
    have e1 : Fin.append vps vfds (Fin.natAdd ι.nparams j) = vfds j := Fin.append_right _ _ _
    rw [e1]
    convert hfds j using 2
    have hent' : ((I.ctors s c).ordinaryTeleAux (ι.ctors s c).nfields le_rfl).entry
        (p := (Fin.natAdd ι.nparams j).val) (by simp) (by simp) =
        ((I.ctors s c).ordinary (j.castLE le_rfl)).type := hent
    rw [hent']
    have e2 := NaturalModel.Asm.IndB.append_castLE_prefix vps vfds j
    unfold KofB
    exact congrArg₂ (fun X Y => zden (canZ E) ε₁ ![] X Y) e2 rfl

/-- **The field codes are codes of the field's sort**, under the rules of an environment whose
block `I` is well formed (soundness of the field typing `FieldWF.typeExact`). -/
theorem field_code_mem_sort {E₁ : Env ζ₁} {I : Inductive ζ₁ ι}
    (hrule : ZRules (canZ E) E₁ ε₁ ![]) (hE : EnvWF E₁) (hI : InductiveWF E₁ I)
    (ls : Fin ι.nlevels → Level 0) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Fin ι.nparams → ZFSet.{u}) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (hps : ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε₁ ![]
      (fun j : Fin p.val => vps (j.castLE (by omega))) ((I.params.entry (Nat.zero_le p.val) p.isLt){ls})))
    (f : Fin (ι.ctors s c).nfields)
    (hfds : ∀ g : Fin (ι.ctors s c).nfields, g.val < f.val → vfds g ∈ fst (KofB E I ε₁ ls vps s c vfds g)) :
    KofB E I ε₁ ls vps s c vfds f ∈ fst (csort E (((I.ctors s c).ordinary f).level{ls}.eval ![])) := by
  have FW := (hI.ctors s c).ordinary f
  have ht := Defeq.instLevel ls FW.typeExact
  have hctx : ZCtx (canZ E) ε₁ ![] (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
      (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega)){ls} := by
    refine czctx_of_entries _ _ fun p => ?_
    rw [← Ctx.entry_instL]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · rw [Ctx.entry_append_left _ _ _ i.isLt]
      have e1 : Fin.append vps (fun j : Fin f.val => vfds (j.castLE f.isLt.le)) (Fin.castAdd f.val i) =
          vps i := Fin.append_left _ _ _
      rw [e1]
      convert hps i using 3
      all_goals first | rfl | (funext j; exact append_castLE_left' vps _ j _ _)
    · rw [Ctx.entry_append_right _ _ _ (by simp) (by simp)]
      have hent := Ctor.ordinaryTeleAux_entry (I.ctors s c) f.val (by omega) j
      have e1 : Fin.append vps (fun j : Fin f.val => vfds (j.castLE f.isLt.le)) (Fin.natAdd ι.nparams j) =
          vfds (j.castLE f.isLt.le) := Fin.append_right _ _ _
      rw [e1]
      convert hfds (j.castLE f.isLt.le) (by simp) using 2
      have hent' : ((I.ctors s c).ordinaryTeleAux f.val (by omega)).entry
          (p := (Fin.natAdd ι.nparams j).val) (by simp) (by simp) =
          ((I.ctors s c).ordinary (j.castLE (by omega))).type := hent
      rw [hent']
      have e2 := NaturalModel.Asm.IndB.append_castLE_prefix vps
        (fun j : Fin f.val => vfds (j.castLE f.isLt.le)) j
      unfold KofB
      exact congrArg₂ (fun X Y => zden (canZ E) ε₁ ![] X Y) e2 rfl
  have hz := (zsoundness (canZ E) hrule hE ht _ hctx).mem
  exact hz

end NaturalModel.Can
