import LM.Metalean.ReadBack
import LM.Metalean.FirstOrder
import LM.ConLeche.NatW
import EraseProof.Oracle.Infer

/-!
# The numerals read back in every `LeanModel`, by initiality

The interpretation of an inductive block in a `LeanModel` `M` (Metalean's `blockSem` over the
chain of `M`, `M.blocksT`) gives the trees of the block, Metalean's `Block.Tree`, an indexed W-type of the
metatheory, coded by the chain. For a block of `Nat`'s signature (`EraseProof.natSig`: one sort,
no parameters, no indices, `zero` and `succ` with one recursive field of arity `0`) the trees
form an algebra of the polynomial `1 + X`: every tree is a `zero` node or a `succ` node
(`tree_cases`). The interface's W-type `M.natW` is the initial algebra of the same polynomial
(`sup_good`), and the algebra map from the trees to it is a bijection (`treeEquiv`) and the only
map that commutes with `zero` and `succ` (`treeEquiv_unique`).

`denC_natLitM` (the read-back): in every model of a well-formed environment in every
`LeanModel`, the closed numeral `natLitM ηN n` denotes the encoded tree that the algebra
isomorphism sends to the interface's numeral `numW n`. The block of `ηN` is any block of `Nat`'s
signature at a level above `Prop`; no other property of the block is used.
-/

noncomputable section

namespace LM.Init

open Metalean Metalean.StructSemantics

universe w

/-! ## The signature of `Nat` -/

section Sig

open EraseProof (natSig)

theorem nfields_natSig (s : Fin natSig.nsorts) (c : Fin (natSig.nctors s)) :
    (natSig.ctors s c).nfields = 0 := by
  obtain ⟨c, hc⟩ := c
  match c, hc with
  | 0, _ => rfl
  | 1, _ => rfl

theorem nrecFields_natSig_zero (s : Fin natSig.nsorts) :
    (natSig.ctors s 0).nrecFields = 0 := rfl

theorem nrecFields_natSig_succ (s : Fin natSig.nsorts) :
    (natSig.ctors s 1).nrecFields = 1 := rfl

theorem arity_natSig (s : Fin natSig.nsorts) (c : Fin (natSig.nctors s))
    (f : Fin (natSig.ctors s c).nrecFields) : (natSig.ctors s c).recursiveArity f = 0 := by
  obtain ⟨c, hc⟩ := c
  match c, hc, f with
  | 0, _, f => exact f.elim0
  | 1, _, ⟨0, _⟩ => rfl

theorem fin_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  obtain ⟨c, hc⟩ := c
  match c, hc with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

end Sig

/-! ## Valuations of empty contexts -/

theorem ctxVal_len_zero {M : StructModel.{w}} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
    {ℓ : Nat} {ν : Param ℓ → Nat} {n : Nat} (Γ : Ctx ζ ℓ 0 n) (hn : n = 0) (γ : Fin n → M.Obj) :
    CtxVal E M H ν Γ γ := by
  subst hn
  obtain rfl : Γ = .nil := eq_of_heq (Tele.heq_nil Γ le_rfl)
  trivial

/-! ## The trees of a block of `Nat`'s signature -/

section Trees

open EraseProof (natSig)
open Block

theorem nrecFields_natSig_of_ne (s : Fin natSig.nsorts) {c : Fin (natSig.nctors s)} (h : c ≠ 0) :
    (natSig.ctors s c).nrecFields = 1 := by
  rcases fin_two_cases c with rfl | rfl
  · exact absurd rfl h
  · rfl

variable {M : LeanModel.{w}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M.tagged}
  {I₀ : Inductive ζ₀ natSig} {us : Fin natSig.nlevels → Nat} {pv : Fin natSig.nparams → M.tagged.Obj}

variable (E₀ H₀ I₀ us pv) in
/-- The trees of the block. -/
abbrev NT : IdxSet M.tagged natSig → Type w := Tree E₀ M.tagged H₀ I₀ us pv

variable (M) in
/-- The only index: the sort, no indices. -/
def nidx : IdxSet M.tagged natSig := ⟨0, Fin.elim0⟩

theorem idx_eq (x : IdxSet M.tagged natSig) : x = nidx M := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  have : iv = Fin.elim0 := funext fun i => i.elim0
  subst this
  rfl

/-- Transport of trees along equal indices. -/
def castT {x y : IdxSet M.tagged natSig} (h : x = y) (t : NT E₀ H₀ I₀ us pv x) :
    NT E₀ H₀ I₀ us pv y := h ▸ t

theorem castT_castT {x y : IdxSet M.tagged natSig} (h : x = y) (h' : y = x)
    (t : NT E₀ H₀ I₀ us pv x) : castT h' (castT h t) = t := by
  subst h
  rfl

theorem castT_trans {x y z : IdxSet M.tagged natSig} (h : x = y) (h' : y = z)
    (t : NT E₀ H₀ I₀ us pv x) : castT h' (castT h t) = castT (h.trans h') t := by
  subst h h'
  rfl

theorem castT_three {x y z : IdxSet M.tagged natSig} (h₁ : x = y) (h₂ : y = z) (h₃ : z = x)
    (t : NT E₀ H₀ I₀ us pv x) : castT h₃ (castT h₂ (castT h₁ t)) = t := by
  subst h₁ h₂
  rfl

theorem castT_self {x : IdxSet M.tagged natSig} (h : x = x) (t : NT E₀ H₀ I₀ us pv x) :
    castT h t = t := rfl

theorem castT_inj {x y : IdxSet M.tagged natSig} (h : x = y) {t t' : NT E₀ H₀ I₀ us pv x}
    (ht : castT h t = castT h t') : t = t' := by
  subst h
  exact ht

/-- A shape at `x` with constructor `c`: no fields, so the shape is the constructor. -/
def shapeOf (x : IdxSet M.tagged natSig) (c : Fin 2) : Shape E₀ M.tagged H₀ I₀ us pv x :=
  ⟨c, fun f => (Fin.cast (nfields_natSig _ _) f).elim0,
    ctxVal_len_zero _ (by rw [nfields_natSig]) _, funext fun i => i.elim0⟩

theorem shape_eq (x : IdxSet M.tagged natSig) (a : Shape E₀ M.tagged H₀ I₀ us pv x) :
    a = shapeOf x a.1 := by
  obtain ⟨c, fv, h⟩ := a
  have : fv = fun f => (Fin.cast (nfields_natSig _ _) f).elim0 :=
    funext fun f => (Fin.cast (nfields_natSig _ _) f).elim0
  subst this
  rfl

/-- The position of a shape whose constructor is `succ`. -/
def posOf (x : IdxSet M.tagged natSig) (a : Shape E₀ M.tagged H₀ I₀ us pv x) (h : a.1 ≠ 0) :
    Pos E₀ M.tagged H₀ I₀ us pv x a :=
  ⟨Fin.cast (nrecFields_natSig_of_ne x.1 h).symm 0,
    fun i => (Fin.cast (arity_natSig _ _ _) i).elim0,
    ctxVal_len_zero _ (by
      rw [nfields_natSig, arity_natSig]) _⟩

theorem pos_eq (x : IdxSet M.tagged natSig) (a : Shape E₀ M.tagged H₀ I₀ us pv x) (h : a.1 ≠ 0)
    (b : Pos E₀ M.tagged H₀ I₀ us pv x a) : b = posOf x a h := by
  obtain ⟨f, tv, htv⟩ := b
  have hf : f = Fin.cast (nrecFields_natSig_of_ne x.1 h).symm 0 := by
    apply Fin.ext
    have h1 := nrecFields_natSig_of_ne x.1 h
    have := f.2
    simp only [Fin.val_cast, Fin.val_zero]
    omega
  subst hf
  have : tv = fun i => (Fin.cast (arity_natSig _ _ _) i).elim0 :=
    funext fun i => (Fin.cast (arity_natSig _ _ _) i).elim0
  subst this
  rfl

theorem isEmpty_pos_zero (x : IdxSet M.tagged natSig) :
    IsEmpty (Pos E₀ M.tagged H₀ I₀ us pv x (shapeOf x 0)) :=
  ⟨fun b => b.1.elim0⟩

variable (E₀ H₀ I₀ us pv) in
/-- The node `zero`. -/
def zeroNode (x : IdxSet M.tagged natSig) : NT E₀ H₀ I₀ us pv x :=
  IW.sup x (shapeOf x 0) fun b => ((isEmpty_pos_zero x).false b).elim

/-- The node `succ`. -/
def succNode (x : IdxSet M.tagged natSig) (t : NT E₀ H₀ I₀ us pv x) : NT E₀ H₀ I₀ us pv x :=
  IW.sup x (shapeOf x 1) fun _ => castT ((idx_eq x).trans (idx_eq _).symm) t

/-- **Lambek's lemma for the block**: every tree is a `zero` node or a `succ` node. -/
theorem tree_cases {x : IdxSet M.tagged natSig} (t : NT E₀ H₀ I₀ us pv x) :
    t = zeroNode E₀ H₀ I₀ us pv x ∨
      ∃ (a : Shape E₀ M.tagged H₀ I₀ us pv x) (f : (b : Pos E₀ M.tagged H₀ I₀ us pv x a) →
        NT E₀ H₀ I₀ us pv (src E₀ M.tagged H₀ I₀ us pv x a b)) (h : a.1 ≠ 0),
        t = IW.sup x a f ∧ t = succNode x (castT (idx_eq _ |>.trans (idx_eq x).symm) (f (posOf x a h))) := by
  obtain ⟨x, a, f⟩ := t
  rcases fin_two_cases a.1 with h0 | h1
  · left
    have ha : a = shapeOf x 0 := by rw [shape_eq x a, h0]
    subst ha
    unfold zeroNode
    congr 1
    funext b
    exact ((isEmpty_pos_zero x).false b).elim
  · right
    have hne : a.1 ≠ 0 := by rw [h1]; exact (by decide : (1 : Fin 2) ≠ 0)
    refine ⟨a, f, hne, rfl, ?_⟩
    have ha : a = shapeOf x 1 := by rw [shape_eq x a, h1]
    subst ha
    unfold succNode
    congr 1
    funext b
    obtain rfl := pos_eq x _ hne b
    rw [castT_castT]

theorem sup_eq_zeroNode {x : IdxSet M.tagged natSig} (a : Shape E₀ M.tagged H₀ I₀ us pv x)
    (f : (b : Pos E₀ M.tagged H₀ I₀ us pv x a) → NT E₀ H₀ I₀ us pv (src E₀ M.tagged H₀ I₀ us pv x a b))
    (h : a.1 = 0) : IW.sup x a f = zeroNode E₀ H₀ I₀ us pv x := by
  rcases tree_cases (IW.sup x a f) with h' | ⟨a', f', h', e, -⟩
  · exact h'
  · injection e with _ ha
    subst ha
    exact absurd h h'

theorem sup_eq_succNode {x : IdxSet M.tagged natSig} (a : Shape E₀ M.tagged H₀ I₀ us pv x)
    (f : (b : Pos E₀ M.tagged H₀ I₀ us pv x a) → NT E₀ H₀ I₀ us pv (src E₀ M.tagged H₀ I₀ us pv x a b))
    (h : a.1 ≠ 0) :
    IW.sup x a f = succNode x (castT (idx_eq _ |>.trans (idx_eq x).symm) (f (posOf x a h))) := by
  rcases tree_cases (IW.sup x a f) with h' | ⟨a', f', h', e, e'⟩
  · unfold zeroNode at h'
    injection h' with _ ha
    rw [ha] at h
    exact absurd rfl h
  · injection e with _ ha hf
    subst ha
    obtain rfl := eq_of_heq hf
    exact e'

end Trees

/-! ## The read-back: the trees are the initial algebra `M.natW` -/

section Read

open EraseProof (natSig)
open Block

variable {M : LeanModel.{w}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M.tagged}
  {I₀ : Inductive ζ₀ natSig} {us : Fin natSig.nlevels → Nat} {pv : Fin natSig.nparams → M.tagged.Obj}

theorem zeroW_ne_succW (y : M.El M.natW) : M.zeroW ≠ M.succW y := fun h =>
  M.zeroA_ne_succA ((M.sup_good M.natPoly).inj h).1

theorem succW_injective : Function.Injective M.succW := fun _ _ h =>
  congrFun (eq_of_heq ((M.sup_good M.natPoly).inj h).2) M.succPos

/-- **The read-back**: the fold of the trees into the interface's natural numbers. -/
def readT : {x : IdxSet M.tagged natSig} → NT E₀ H₀ I₀ us pv x → M.El M.natW
  | _, IW.sup x a f => if h : a.1 = 0 then M.zeroW else M.succW (readT (f (posOf x a h)))

theorem readT_castT {x y : IdxSet M.tagged natSig} (h : x = y) (t : NT E₀ H₀ I₀ us pv x) :
    readT (castT h t) = readT t := by
  subst h
  rfl

theorem readT_zeroNode (x : IdxSet M.tagged natSig) :
    readT (zeroNode E₀ H₀ I₀ us pv x) = M.zeroW := by
  rw [zeroNode, readT]; rfl

theorem readT_succNode (x : IdxSet M.tagged natSig) (t : NT E₀ H₀ I₀ us pv x) :
    readT (succNode x t) = M.succW (readT t) := by
  rw [succNode, readT, dite_eq_right_of_eq_false (eq_false (by exact (by decide : (1 : Fin 2) ≠ 0))),
    readT_castT]

theorem tree_cases' {x : IdxSet M.tagged natSig} (t : NT E₀ H₀ I₀ us pv x) :
    t = zeroNode E₀ H₀ I₀ us pv x ∨ ∃ u, t = succNode x u := by
  rcases tree_cases t with h | ⟨_, _, _, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, h⟩

theorem readT_injective : ∀ {x : IdxSet M.tagged natSig} (t t' : NT E₀ H₀ I₀ us pv x),
    readT t = readT t' → t = t' := by
  intro x t
  induction t with
  | sup x a f ih =>
    intro t' ht
    by_cases h : a.1 = 0
    · rw [sup_eq_zeroNode a f h] at ht ⊢
      rcases tree_cases' t' with rfl | ⟨u, rfl⟩
      · rfl
      · rw [readT_zeroNode, readT_succNode] at ht
        exact absurd ht (zeroW_ne_succW _)
    · rw [sup_eq_succNode a f h] at ht ⊢
      rcases tree_cases' t' with rfl | ⟨u, rfl⟩
      · rw [readT_zeroNode, readT_succNode] at ht
        exact absurd ht.symm (zeroW_ne_succW _)
      · rw [readT_succNode, readT_succNode, readT_castT] at ht
        have hu := ih (posOf x a h) (castT ((idx_eq x).trans (idx_eq _).symm) u)
          (by rw [readT_castT]; exact succW_injective ht)
        rw [hu, castT_castT]

variable (E₀ H₀ I₀ us pv) in
/-- The tree that a numeral names. -/
def ofNat : Nat → NT E₀ H₀ I₀ us pv (nidx M)
  | 0 => zeroNode E₀ H₀ I₀ us pv (nidx M)
  | n + 1 => succNode (nidx M) (ofNat n)

theorem readT_ofNat (n : Nat) : readT (ofNat E₀ H₀ I₀ us pv n) = M.numW n := by
  induction n with
  | zero => exact readT_zeroNode _
  | succ n ih => rw [ofNat, readT_succNode, ih]; rfl

theorem readT_surjective : Function.Surjective (readT (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) (us := us)
    (pv := pv) (x := nidx M)) := fun y => by
  obtain ⟨n, rfl⟩ := M.numW_surjective y
  exact ⟨_, readT_ofNat n⟩

variable (E₀ H₀ I₀ us pv) in
/-- **The trees of the block are the interface's natural numbers**, as algebras of `1 + X`:
the read-back is a bijection (`readT_injective`, `readT_surjective`) commuting with the
constructors (`treeEquiv_zero`, `treeEquiv_succ`). -/
def treeEquiv : NT E₀ H₀ I₀ us pv (nidx M) ≃ M.El M.natW :=
  Equiv.ofBijective readT ⟨fun _ _ => readT_injective _ _, readT_surjective⟩

theorem treeEquiv_zero : treeEquiv E₀ H₀ I₀ us pv (zeroNode E₀ H₀ I₀ us pv (nidx M)) = M.zeroW :=
  readT_zeroNode _

theorem treeEquiv_succ (t : NT E₀ H₀ I₀ us pv (nidx M)) :
    treeEquiv E₀ H₀ I₀ us pv (succNode (nidx M) t) = M.succW (treeEquiv E₀ H₀ I₀ us pv t) :=
  readT_succNode _ _

theorem treeEquiv_ofNat (n : Nat) : treeEquiv E₀ H₀ I₀ us pv (ofNat E₀ H₀ I₀ us pv n) = M.numW n :=
  readT_ofNat n

theorem eq_ofNat (t : NT E₀ H₀ I₀ us pv (nidx M)) : ∃ n, t = ofNat E₀ H₀ I₀ us pv n := by
  obtain ⟨n, hn⟩ := M.numW_surjective (readT t)
  exact ⟨n, readT_injective _ _ (by rw [readT_ofNat, hn])⟩

/-- **Uniqueness of the algebra map** (initiality): a map of the trees into the interface's
natural numbers that commutes with `zero` and `succ` is the read-back. -/
theorem treeEquiv_unique (g : NT E₀ H₀ I₀ us pv (nidx M) → M.El M.natW)
    (h0 : g (zeroNode E₀ H₀ I₀ us pv (nidx M)) = M.zeroW)
    (hs : ∀ t, g (succNode (nidx M) t) = M.succW (g t)) (t : NT E₀ H₀ I₀ us pv (nidx M)) :
    g t = treeEquiv E₀ H₀ I₀ us pv t := by
  obtain ⟨n, rfl⟩ := eq_ofNat t
  rw [treeEquiv_ofNat]
  induction n with
  | zero => exact h0
  | succ n ih => rw [ofNat, hs, ih]; rfl

end Read

/-! ## The denotations of the numerals -/

section Den

open EraseProof (natSig natLitM)
open Block

variable {M : LeanModel.{w}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M.tagged}
  {I₀ : Inductive ζ₀ natSig} {us : Fin natSig.nlevels → Nat} {pv : Fin natSig.nparams → M.tagged.Obj}
  {k : Nat}

variable (E₀ H₀ I₀ us pv) in
/-- A tree at an index, encoded in the chain's code of the trees at that index. -/
def encAt (k : Nat) (hs : ∀ x, M.taggedSmall.Small k (NT E₀ H₀ I₀ us pv x))
    (x : IdxSet M.tagged natSig) (t : NT E₀ H₀ I₀ us pv x) : M.tagged.Obj :=
  M.tagged.enc ⟨k + 1, M.taggedSmall.code (hs x)⟩ ((M.taggedSmall.codeEquiv (hs x)).symm t)

theorem encAt_castT (hs : ∀ x, M.taggedSmall.Small k (NT E₀ H₀ I₀ us pv x))
    {x y : IdxSet M.tagged natSig} (h : x = y) (t : NT E₀ H₀ I₀ us pv x) :
    encAt E₀ H₀ I₀ us pv k hs y (castT h t) = encAt E₀ H₀ I₀ us pv k hs x t := by
  subst h
  rfl

theorem codeEquiv_toElt (hs : ∀ x, M.taggedSmall.Small k (NT E₀ H₀ I₀ us pv x))
    {x y : IdxSet M.tagged natSig} (hxy : y = x) (t : NT E₀ H₀ I₀ us pv y) {o : M.tagged.Obj}
    (ho : o = encAt E₀ H₀ I₀ us pv k hs y t)
    (hm : M.tagged.Mem o ⟨k + 1, M.taggedSmall.code (hs x)⟩) :
    M.taggedSmall.codeEquiv (hs x) (M.tagged.toElt hm) = castT hxy t := by
  subst hxy ho
  exact (congrArg _ (M.tagged.toElt_enc _ hm)).trans (Equiv.apply_symm_apply _ _)

theorem castT_zeroNode {x y : IdxSet M.tagged natSig} (h : x = y) :
    castT h (zeroNode E₀ H₀ I₀ us pv x) = zeroNode E₀ H₀ I₀ us pv y := by
  subst h
  rfl

theorem castT_succNode {x y : IdxSet M.tagged natSig} (h : x = y) (t : NT E₀ H₀ I₀ us pv x) :
    castT h (succNode x t) = succNode y (castT h t) := by
  subst h
  rfl

end Den

/-! ## The read-back in a model of an environment -/

section Model

open EraseProof (natSig natLitM)
open Block

variable {ζ : Sigs}

/-- In a model of a well-formed environment for the block interpretation of a `LeanModel`, the
type former and the constructors of an inductive head are those of one block (`blockSem`). -/
theorem heads_eq_blockSem (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M.tagged) (I₀ : Inductive ζ₀ ι),
      (∀ s us pv iv, H.ind η s us pv iv = Block.indVal E₀ M.tagged H₀ I₀ us pv M.taggedSmall s iv) ∧
      ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
        Block.ctorVal E₀ M.tagged H₀ I₀ us pv M.taggedSmall s c fv rv := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, hη, hX, -, -⟩ := (hM.ok hE).ind η
  subst hη
  refine ⟨ζ₀, E₀, H₀, I₀, fun s us pv iv => ?_, fun s c us pv fv rv => ?_⟩
  · rw [hX.ind Head.here]
    rfl
  · rw [hX.ctor Head.here]
    rfl

variable {M : LeanModel.{w}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M.tagged}
  {I₀ : Inductive ζ₀ natSig} {us : Fin natSig.nlevels → Nat} {pv : Fin natSig.nparams → M.tagged.Obj}
  {k : Nat}

/-- A constructor value that is not a proof is the encoded tree node. -/
theorem ctorVal_eq_encAt (hl : I₀.level.eval us = k + 1)
    (hs : ∀ x, M.taggedSmall.Small k (NT E₀ H₀ I₀ us pv x)) {c : Fin (natSig.nctors 0)}
    {fv : Fin (natSig.ctors 0 c).nfields → M.tagged.Obj}
    {rv : Fin (natSig.ctors 0 c).nrecFields → M.tagged.Obj}
    (hne : ctorVal E₀ M.tagged H₀ I₀ us pv M.taggedSmall 0 c fv rv ≠ none) :
    ∃ h : FieldsOK E₀ M.tagged H₀ I₀ us pv 0 c fv ∧
        RecOK E₀ M.tagged H₀ I₀ us pv M.taggedSmall k hs 0 c fv rv,
      ctorVal E₀ M.tagged H₀ I₀ us pv M.taggedSmall 0 c fv rv =
        encAt E₀ H₀ I₀ us pv k hs ⟨0, tgt E₀ M.tagged H₀ I₀ us pv 0 c fv⟩
          (IW.sup _ ⟨c, fv, h.1, rfl⟩ fun b =>
            (M.taggedSmall.codeEquiv _) (M.tagged.toElt (h.2 b.1 b.2.1 b.2.2))) := by
  obtain ⟨k', hl', hs', h, he⟩ := ReadBack.ctorVal_spec hne
  obtain rfl : k' = k := by omega
  exact ⟨h, he⟩

theorem tyVal_code_congr {M : LeanModel.{w}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M.tagged}
    {I₀ : Inductive ζ₀ natSig} {us : Fin natSig.nlevels → Nat}
    {pv : Fin natSig.nparams → M.tagged.Obj} {k : Nat}
    (hs : ∀ x, M.taggedSmall.Small k (NT E₀ H₀ I₀ us pv x)) {x y : IdxSet M.tagged natSig}
    (h : x = y) : M.tagged.tyVal ⟨k + 1, M.taggedSmall.code (hs x)⟩ =
      M.tagged.tyVal ⟨k + 1, M.taggedSmall.code (hs y)⟩ := by
  subst h
  rfl

/-- The type former of `Nat`'s head, closed. -/
abbrev natTyM (ηN : Head ζ (.inductive natSig)) : Metalean.Expr ζ 0 0 := .ind ηN 0 ![] ![] ![]

/-- **The numerals read back in every model.** In a model of a well-formed
environment in a `LeanModel` `M`, for a head `ηN` of `Nat`'s signature whose block lies above
`Prop`: the type former denotes the chain's code of the trees of the block, and the numeral
`natLitM ηN n` denotes the encoding of the tree `ofNat n`, which the algebra isomorphism with
the interface's natural numbers (`treeEquiv`) sends to `numW n`. -/
theorem denC_natLitM (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) (ηN : Head ζ (.inductive natSig))
    (hlev : ((E.get ηN).block.level{(![] : Fin 0 → Level 0)}).eval ![] ≠ 0) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M.tagged) (I₀ : Inductive ζ₀ natSig)
      (us : Fin natSig.nlevels → Nat) (pv : Fin natSig.nparams → M.tagged.Obj) (k : Nat)
      (hs : ∀ x, M.taggedSmall.Small k (NT E₀ H₀ I₀ us pv x)),
      denC M E H (natTyM ηN) = M.tagged.tyVal ⟨k + 1, M.taggedSmall.code (hs (nidx M))⟩ ∧
      ∀ n, denC M E H (natLitM ηN n) =
        encAt E₀ H₀ I₀ us pv k hs (nidx M) (ofNat E₀ H₀ I₀ us pv n) := by
  obtain ⟨ζ₀, E₀, H₀, I₀, hind, hctor⟩ := heads_eq_blockSem M hM hE ηN
  have hT : E[.nil] ⊢ natTyM ηN : .sort ((E.get ηN).block.level{(![] : Fin 0 → Level 0)}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  have hne : ∀ n, denC M E H (natLitM ηN n) ≠ none := fun n =>
    LM.SetInst.denC_ne_none_of_typed hE M hM (EraseProof.OracleInfer.natLitM_typed (lps := []) ηN n)
      hT (by rwa [show (fun _ => 0 : Fin 0 → Nat) = ![] from funext fun i => i.elim0])
  have h0 := hne 0
  rw [natLitM, LM.SetInst.denC_ctor, hctor] at h0
  obtain ⟨k, hl, hs, -, -⟩ := ReadBack.ctorVal_spec h0
  refine ⟨ζ₀, E₀, H₀, I₀, _, _, k, hs, ?_, ?_⟩
  · rw [natTyM, denC, den, hind]
    unfold Block.indVal
    split
    next h => omega
    next k' h =>
      obtain rfl : k' = k := by omega
      rw [dite_eq_left_of_eq_true (eq_true (hs _))]
      exact tyVal_code_congr hs (idx_eq _)
  · intro n
    induction n with
    | zero =>
      have hz := hne 0
      rw [natLitM, LM.SetInst.denC_ctor, hctor] at hz ⊢
      obtain ⟨h, he⟩ := ctorVal_eq_encAt hl hs hz
      rw [he]
      exact (encAt_castT hs (idx_eq _) _).symm.trans (congrArg _
        ((congrArg (castT (idx_eq _)) (sup_eq_zeroNode _ _ rfl)).trans (castT_zeroNode _)))
    | succ n ih =>
      have hz := hne (n + 1)
      rw [natLitM, LM.SetInst.denC_ctor, hctor] at hz ⊢
      obtain ⟨h, he⟩ := ctorVal_eq_encAt hl hs hz
      rw [he]
      refine (encAt_castT hs (idx_eq _) _).symm.trans (congrArg _
        ((congrArg (castT (idx_eq _)) (sup_eq_succNode _ _ (by exact (by decide : (1 : Fin 2) ≠ 0)))).trans
          ((castT_succNode _ _).trans ?_)))
      exact congrArg (succNode _) ((congrArg (castT _) (congrArg (castT _)
        (codeEquiv_toElt hs ((idx_eq _).trans (idx_eq _).symm) (ofNat _ _ _ _ _ n)
          (by rw [ReadBack.appChain_zero (arity_natSig _ _ _)]; exact ih) _))).trans
        (castT_three _ _ _ _))

/-- **The numerals, stated against the interface.** In every model of a well-formed environment
in every `LeanModel` `M`, for a head `ηN` of `Nat`'s signature above `Prop`, the type former
denotes a code `A` and there is an isomorphism `e` of the decoding of `A` with the interface's
natural numbers `M.natW` (the algebra isomorphism of the initial algebras, `treeEquiv`) such that
the numeral `natLitM ηN n` denotes the element `e.symm (numW n)`. -/
theorem denC_natLitM_numW (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) (ηN : Head ζ (.inductive natSig))
    (hlev : ((E.get ηN).block.level{(![] : Fin 0 → Level 0)}).eval ![] ≠ 0) :
    ∃ (k : Nat) (A : M.tagged.U (k + 1)) (e : M.tagged.El A ≃ M.El M.natW),
      denC M E H (natTyM ηN) = M.tagged.tyVal ⟨k + 1, A⟩ ∧
      (∀ n, denC M E H (natLitM ηN n) = M.tagged.enc ⟨k + 1, A⟩ (e.symm (M.numW n))) ∧
      ∀ x : M.tagged.El A, ∃ n, M.tagged.enc ⟨k + 1, A⟩ x = denC M E H (natLitM ηN n) := by
  obtain ⟨ζ₀, E₀, H₀, I₀, us, pv, k, hs, hty, hn⟩ := denC_natLitM M hM hE ηN hlev
  have key : ∀ n, (treeEquiv E₀ H₀ I₀ us pv).symm (M.numW n) = ofNat E₀ H₀ I₀ us pv n := fun n =>
    ((treeEquiv E₀ H₀ I₀ us pv).symm_apply_eq.mpr (treeEquiv_ofNat n).symm)
  refine ⟨k, M.taggedSmall.code (hs (nidx M)),
    (M.taggedSmall.codeEquiv (hs (nidx M))).trans (treeEquiv E₀ H₀ I₀ us pv), hty, fun n => ?_,
    fun x => ?_⟩
  · rw [hn n, encAt, Equiv.symm_trans_apply, key]
  · obtain ⟨n, hx⟩ := eq_ofNat (M.taggedSmall.codeEquiv (hs (nidx M)) x)
    refine ⟨n, ?_⟩
    rw [hn n, encAt, ← hx, Equiv.symm_apply_apply]

/-- **No junk, hence uniqueness**: an isomorphism with the properties of `denC_natLitM_numW` is
determined by them, since every element of the code is named by a numeral. -/
theorem natIso_unique {M : LeanModel.{w}} {k : Nat} {A : M.tagged.U (k + 1)}
    {E : Env ζ} {H : HeadSem ζ M.tagged} {ηN : Head ζ (.inductive natSig)}
    (hall : ∀ x : M.tagged.El A, ∃ n, M.tagged.enc ⟨k + 1, A⟩ x = denC M E H (natLitM ηN n))
    (e e' : M.tagged.El A ≃ M.El M.natW)
    (he : ∀ n, denC M E H (natLitM ηN n) = M.tagged.enc ⟨k + 1, A⟩ (e.symm (M.numW n)))
    (he' : ∀ n, denC M E H (natLitM ηN n) = M.tagged.enc ⟨k + 1, A⟩ (e'.symm (M.numW n))) :
    e = e' := by
  ext x
  obtain ⟨n, hx⟩ := hall x
  have h1 := M.tagged.enc_inj _ (hx.trans (he n))
  have h2 := M.tagged.enc_inj _ (hx.trans (he' n))
  calc e x = M.numW n := by rw [h1, Equiv.apply_symm_apply]
    _ = e' x := by rw [h2, Equiv.apply_symm_apply]

end Model

end LM.Init

end
