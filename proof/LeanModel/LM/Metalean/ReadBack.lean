import LM.Metalean.Instance
import LM.Tagged

/-!
# Constructor values and first-order read-back

The interpretation of inductive blocks of a `LeanModel` (`M.blocksT`, Metalean's `blockInterp` over
the model's chain) gives a constructor the value `Block.ctorVal`: the code of the trees of the block
at the target index, applied to the encoding of the tree node whose shape is the constructor with its
field values and whose children are the values of the recursive fields (Metalean's `Block.Tree`, an indexed
W-type of the chain).

* `ctorVal_spec`: a value of `ctorVal` that is not `none` (not a proof) is that encoded node.
* `ctorVal_inj`: **no confusion at a fixed index**. Two constructor values of the same sort and
  the same target index that are equal and not `none` have the same constructor, the same field
  values and the same recursive-field values on every valid telescope valuation. The target index
  is a hypothesis: the chain's `code` need not be injective, so codes of trees at two indices may
  coincide. For a sort without indices it holds trivially
  (`ctorVal_inj_noIdx`).
* `ctor_eq_ctorVal`: in a model `H` of a well-formed environment for `M.blocksT`, the value of
  every constructor head is `Block.ctorVal` of its block, over the prefix where the block was
  added (`BlockOK`).
* `den_ctor_inj`: for closed constructor terms of a sort without indices, equal denotations that
  are not `none` have the same constructor and fields of equal denotations.
* `ctor_inj_rec_noIdx`: for a sort without indices, equal values of the same constructor head that
  are not `none` have the same field values and the same values of the recursive fields of arity
  `0`.
-/

namespace LM.ReadBack

open Metalean Metalean.StructSemantics

universe w

/-! ## Two transport lemmas -/

theorem enc_code_heq {M : StructModel.{w}} (S : SmallModel M) {X : Type w} {T : X → Type w}
    {k : Nat} (hs : ∀ x, S.Small k (T x)) {i i' : X} (hi : i = i') {t : T i} {t' : T i'}
    (h : M.enc ⟨k + 1, S.code (hs i)⟩ ((S.codeEquiv (hs i)).symm t) =
      M.enc ⟨k + 1, S.code (hs i')⟩ ((S.codeEquiv (hs i')).symm t')) : HEq t t' := by
  subst hi
  exact heq_of_eq ((S.codeEquiv _).symm.injective (M.enc_inj _ h))

theorem iw_sup_heq {X : Type w} {A : X → Type w} {B : (x : X) → A x → Type w}
    {src : (x : X) → (a : A x) → B x a → X} {i i' : X} (hi : i = i') {a : A i} {a' : A i'}
    {f : (b : B i a) → IW A B src (src i a b)} {f' : (b : B i' a') → IW A B src (src i' a' b)}
    (h : HEq (IW.sup i a f) (IW.sup i' a' f')) : HEq a a' ∧ HEq f f' := by
  subst hi
  have h' := eq_of_heq h
  injection h' with _ h2 h3
  exact ⟨heq_of_eq h2, h3⟩

/-! ## Constructor values -/

section Block

variable {M : StructModel.{w}} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig}
  {I : Inductive ζ ι} {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj}
  {S : SmallModel M}

open Block

/-- **A constructor value that is not `none` is the encoded tree node.** -/
theorem ctorVal_spec {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fv : Fin (ι.ctors s c).nfields → M.Obj} {rv : Fin (ι.ctors s c).nrecFields → M.Obj}
    (hne : ctorVal E M H I us pv S s c fv rv ≠ none) :
    ∃ (k : Nat) (_ : I.level.eval us = k + 1) (hs : ∀ x, S.Small k (Tree E M H I us pv x))
      (h : FieldsOK E M H I us pv s c fv ∧ RecOK E M H I us pv S k hs s c fv rv),
      ctorVal E M H I us pv S s c fv rv =
        M.enc ⟨k + 1, S.code (hs ⟨s, tgt E M H I us pv s c fv⟩)⟩ ((S.codeEquiv _).symm
          (@IW.sup _ (Shape E M H I us pv) (Pos E M H I us pv) (src E M H I us pv)
            ⟨s, tgt E M H I us pv s c fv⟩ ⟨c, fv, h.1, rfl⟩ fun b =>
              (S.codeEquiv _) (M.toElt (h.2 b.1 b.2.1 b.2.2)))) := by
  unfold ctorVal at hne ⊢
  split
  · rename_i hl
    rw [hl] at hne
    exact absurd rfl hne
  · rename_i k hl
    rw [hl] at hne
    simp only at hne
    by_cases hs : ∀ x, S.Small k (Tree E M H I us pv x)
    · rw [dite_eq_left_of_eq_true (eq_true hs)] at hne ⊢
      by_cases h : FieldsOK E M H I us pv s c fv ∧ RecOK E M H I us pv S k hs s c fv rv
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        exact ⟨k, hl, hs, h, rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false h)] at hne
        exact absurd rfl hne
    · rw [dite_eq_right_of_eq_false (eq_false hs)] at hne
      exact absurd rfl hne

/-- The shapes of two equal tree nodes at equal indices are equal. -/
theorem shape_heq {x x' : IdxSet M ι} (hx : x = x') {a : Shape E M H I us pv x}
    {a' : Shape E M H I us pv x'} (haa : HEq a a') : HEq a.1 a'.1 ∧ HEq a.2.1 a'.2.1 := by
  subst hx
  cases eq_of_heq haa
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- **No confusion at a fixed index.** Equal constructor values of the same sort and target index,
not `none`, have the same constructor and the same field values. -/
theorem ctorVal_inj {s : Fin ι.nsorts} {c c' : Fin (ι.nctors s)}
    {fv : Fin (ι.ctors s c).nfields → M.Obj} {rv : Fin (ι.ctors s c).nrecFields → M.Obj}
    {fv' : Fin (ι.ctors s c').nfields → M.Obj} {rv' : Fin (ι.ctors s c').nrecFields → M.Obj}
    (h : ctorVal E M H I us pv S s c fv rv = ctorVal E M H I us pv S s c' fv' rv')
    (hne : ctorVal E M H I us pv S s c fv rv ≠ none)
    (htgt : tgt E M H I us pv s c fv = tgt E M H I us pv s c' fv') :
    c = c' ∧ HEq fv fv' := by
  obtain ⟨k, hl, hs, hok, he⟩ := ctorVal_spec hne
  have hne' : ctorVal E M H I us pv S s c' fv' rv' ≠ none := h ▸ hne
  obtain ⟨k', hl', hs', hok', he'⟩ := ctorVal_spec hne'
  have hk : k' = k := by omega
  subst hk
  rw [he, he'] at h
  have hidx : (⟨s, tgt E M H I us pv s c fv⟩ : IdxSet M ι) = ⟨s, tgt E M H I us pv s c' fv'⟩ := by
    rw [htgt]
  have ht := enc_code_heq S hs hidx h
  obtain ⟨ha, -⟩ := iw_sup_heq hidx ht
  obtain ⟨h1, h2⟩ := shape_heq hidx ha
  exact ⟨eq_of_heq h1, h2⟩

/-- **No confusion for the recursive fields.** Equal constructor values of the same constructor
and target index, not `none`, have equal fields and equal values of the recursive fields on every
valid valuation of their telescopes. -/
theorem ctorVal_inj_rec {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fv fv' : Fin (ι.ctors s c).nfields → M.Obj} {rv rv' : Fin (ι.ctors s c).nrecFields → M.Obj}
    (h : ctorVal E M H I us pv S s c fv rv = ctorVal E M H I us pv S s c fv' rv')
    (hne : ctorVal E M H I us pv S s c fv rv ≠ none)
    (htgt : tgt E M H I us pv s c fv = tgt E M H I us pv s c fv') :
    fv = fv' ∧ ∀ (f : Fin (ι.ctors s c).nrecFields) tv,
      CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTele ++
        ((I.ctors s c).recursive f).tele) (Fin.append (Fin.append pv fv) tv) →
      appChain (rv f) tv = appChain (rv' f) tv := by
  obtain ⟨k, hl, hs, hok, he⟩ := ctorVal_spec hne
  have hne' : ctorVal E M H I us pv S s c fv' rv' ≠ none := h ▸ hne
  obtain ⟨k', hl', hs', hok', he'⟩ := ctorVal_spec hne'
  have hk : k' = k := by omega
  subst hk
  rw [he, he'] at h
  have hidx : (⟨s, tgt E M H I us pv s c fv⟩ : IdxSet M ι) = ⟨s, tgt E M H I us pv s c fv'⟩ := by
    rw [htgt]
  have ht := enc_code_heq S hs hidx h
  obtain ⟨ha, hf⟩ := iw_sup_heq hidx ht
  obtain ⟨-, h2⟩ := shape_heq hidx ha
  have hfv : fv = fv' := eq_of_heq h2
  subst hfv
  refine ⟨rfl, fun f tv htv => ?_⟩
  have hb := congrFun (eq_of_heq hf) ⟨f, tv, htv⟩
  have hb' := (S.codeEquiv _).injective hb
  have := congrArg (M.enc _) hb'
  rw [M.enc_toElt, M.enc_toElt] at this
  exact this

theorem tgt_noIdx {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0) {c c' : Fin (ι.nctors s)}
    (fv : Fin (ι.ctors s c).nfields → M.Obj) (fv' : Fin (ι.ctors s c').nfields → M.Obj) :
    tgt E M H I us pv s c fv = tgt E M H I us pv s c' fv' :=
  funext fun i => (Fin.cast hs0 i).elim0

/-- No confusion for a sort without indices. -/
theorem ctorVal_inj_noIdx {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0) {c c' : Fin (ι.nctors s)}
    {fv : Fin (ι.ctors s c).nfields → M.Obj} {rv : Fin (ι.ctors s c).nrecFields → M.Obj}
    {fv' : Fin (ι.ctors s c').nfields → M.Obj} {rv' : Fin (ι.ctors s c').nrecFields → M.Obj}
    (h : ctorVal E M H I us pv S s c fv rv = ctorVal E M H I us pv S s c' fv' rv')
    (hne : ctorVal E M H I us pv S s c fv rv ≠ none) :
    c = c' ∧ HEq fv fv' :=
  ctorVal_inj h hne (tgt_noIdx hs0 fv fv')

end Block

/-! ## Constructor heads in a model of an environment -/

section Models

variable {ζ : Sigs} {ℓ : Nat}

/-- **The value of a constructor head is `Block.ctorVal` of its block.** In a model of a
well-formed environment for the block interpretation of a `LeanModel`, every inductive head
was added with a block `I₀` over a prefix `E₀` with head semantics `H₀`, and its constructor
values are those of `Block.ctorVal` there. -/
theorem ctor_eq_ctorVal (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M.tagged) (I₀ : Inductive ζ₀ ι),
      ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
        Block.ctorVal E₀ M.tagged H₀ I₀ us pv M.taggedSmall s c fv rv := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, hη, hX, -, -⟩ := (hM.ok hE).ind η
  refine ⟨ζ₀, E₀, H₀, I₀, fun s c us pv fv rv => ?_⟩
  subst hη
  rw [hX.ctor Head.here]
  rfl

/-- **No confusion of constructor values in a model of an environment**, at a sort without
indices. -/
theorem ctor_inj_noIdx (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0)
    {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.tagged.Obj} {c c' : Fin (ι.nctors s)}
    {fv : Fin (ι.ctors s c).nfields → M.tagged.Obj}
    {rv : Fin (ι.ctors s c).nrecFields → M.tagged.Obj}
    {fv' : Fin (ι.ctors s c').nfields → M.tagged.Obj}
    {rv' : Fin (ι.ctors s c').nrecFields → M.tagged.Obj}
    (h : H.ctor η s c us pv fv rv = H.ctor η s c' us pv fv' rv')
    (hne : H.ctor η s c us pv fv rv ≠ none) :
    c = c' ∧ HEq fv fv' := by
  obtain ⟨ζ₀, E₀, H₀, I₀, hH⟩ := ctor_eq_ctorVal M hM hE η
  rw [hH, hH] at h
  rw [hH] at hne
  exact ctorVal_inj_noIdx hs0 h hne

/-- **First-order read-back, one layer.** Two closed constructor terms of a sort without indices,
at the same parameters and levels, whose denotations are equal and not `none`, have the same
constructor and fields of equal denotations. -/
theorem den_ctor_inj (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) (ν : Param ℓ → Nat) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ 0)
    {c c' : Fin (ι.nctors s)}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ ℓ 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ ℓ 0}
    {fds' : Fin (ι.ctors s c').nfields → Metalean.Expr ζ ℓ 0}
    {recFds' : Fin (ι.ctors s c').nrecFields → Metalean.Expr ζ ℓ 0}
    (h : den E M.tagged H ν .nil (.ctor η s c ls ps fds recFds) Fin.elim0 =
      den E M.tagged H ν .nil (.ctor η s c' ls ps fds' recFds') Fin.elim0)
    (hne : den E M.tagged H ν .nil (.ctor η s c ls ps fds recFds) Fin.elim0 ≠ none) :
    ∃ hc : c = c', ∀ f, den E M.tagged H ν .nil (fds f) Fin.elim0 =
      den E M.tagged H ν .nil (fds' (hc ▸ f)) Fin.elim0 := by
  rw [den] at h hne
  rw [den] at h
  obtain ⟨hc, hfv⟩ := ctor_inj_noIdx M hM hE η hs0 h hne
  subst hc
  exact ⟨rfl, fun f => congrFun (eq_of_heq hfv) f⟩

/-! ## Recursive fields of arity `0` -/

theorem appChain_zero {M : StructModel.{w}} {m : Nat} (hm : m = 0) (g : M.Obj)
    (tv : Fin m → M.Obj) : appChain g tv = g := by
  subst hm
  rfl

/-- A valuation of a context extended by an empty telescope. -/
theorem ctxVal_append_zero {M : StructModel.{w}} {E : Env ζ} {H : HeadSem ζ M} {ν : Param ℓ → Nat}
    {b k : Nat} {Γ : Ctx ζ ℓ 0 b} (Δ : Ctx ζ ℓ b (b + k)) (hk : k = 0) {δ : Fin b → M.Obj}
    (tv : Fin k → M.Obj) (h : CtxVal E M H ν Γ δ) : CtxVal E M H ν (Γ ++ Δ) (Fin.append δ tv) := by
  subst hk
  obtain rfl : Δ = .nil := eq_of_heq (Tele.heq_nil Δ (by omega))
  have e : Fin.append δ tv = δ := funext fun i => Fin.append_left δ tv i
  rw [e]
  exact h

/-- **No confusion for the fields and the recursive fields of arity `0`**, for the same
constructor of a sort without indices. -/
theorem ctor_inj_rec_noIdx (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts} (hs0 : ι.nindices s = 0)
    {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.tagged.Obj} {c : Fin (ι.nctors s)}
    {fv fv' : Fin (ι.ctors s c).nfields → M.tagged.Obj}
    {rv rv' : Fin (ι.ctors s c).nrecFields → M.tagged.Obj}
    (h : H.ctor η s c us pv fv rv = H.ctor η s c us pv fv' rv')
    (hne : H.ctor η s c us pv fv rv ≠ none) :
    fv = fv' ∧ ∀ f, (ι.ctors s c).recursiveArity f = 0 → rv f = rv' f := by
  obtain ⟨ζ₀, E₀, H₀, I₀, hH⟩ := ctor_eq_ctorVal M hM hE η
  rw [hH, hH] at h
  rw [hH] at hne
  obtain ⟨_, _, _, hok, _⟩ := ctorVal_spec hne
  obtain ⟨hfv, hrv⟩ := ctorVal_inj_rec h hne (tgt_noIdx hs0 fv fv')
  refine ⟨hfv, fun f hf => ?_⟩
  let tv : Fin ((ι.ctors s c).recursiveArity f) → M.tagged.Obj := fun i => (Fin.cast hf i).elim0
  have := hrv f tv (ctxVal_append_zero _ hf tv hok.1)
  rwa [appChain_zero hf, appChain_zero hf] at this

end Models

end LM.ReadBack
