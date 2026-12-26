import NaturalModel.HRelStruct.EnumMeta
import NaturalModel.HRelStruct.NatWitness

/-!
# `NatValid` at Metalean's block interpretation

At a block of signature `Nat.sig` of level `k + 1` interpreted by Metalean's `blockSem` with the
recursor `recrVal`: the numerals `bnum` (constructor values) are members of the type of trees
(`bnum_mem`, the recursive field's condition `RecOK` by induction), the recursor's equations at
`zero` and `succ` hold (`brec_zero`, `brec_succ`: `Block.recrVal_ctorVal`, then the value of the
recursive field and of the induction hypothesis through `Block.treeVal_child` and
`Block.recrVal_treeVal`), and the numerals are injective (`bnum_inj`: `zero` and `succ` are
separated by the recursor, `succ` is injective through the tree of its value).
`natValid_of_blockOK` transfers these to the head semantics of an environment (`BlockOK`).
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics

universe w

variable {M : StructModel.{w}} (S : SmallModel M) {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ Nat.sig} (us : Fin 0 → Nat)

/-- The numerals of the block interpretation. -/
noncomputable def bnum : Nat → M.Obj
  | 0 => Block.ctorVal E₀ M H₀ I₀ us (fun _ => none) S 0 0 (fun _ => none) (fun _ => none)
  | k + 1 => Block.ctorVal E₀ M H₀ I₀ us (fun _ => none) S 0 1 (fun _ => none)
      (fun _ => bnum k)

variable {S us}

theorem nat_params_nil : I₀.params = .nil := tele_self_eq_nil _

theorem nat_ord_nil₀ : (I₀.ctors 0 0).ordinaryTele = .nil := tele_self_eq_nil _

theorem nat_ord_nil₁ : (I₀.ctors 0 1).ordinaryTele = .nil := tele_self_eq_nil _

theorem nat_fieldsOK₀ (fv : Fin (Nat.sig.ctors 0 0).nfields → M.Obj) :
    Block.FieldsOK E₀ M H₀ I₀ us (fun _ => none) 0 0 fv := by
  unfold Block.FieldsOK
  rw [nat_params_nil, nat_ord_nil₀]
  trivial

theorem nat_fieldsOK₁ (fv : Fin (Nat.sig.ctors 0 1).nfields → M.Obj) :
    Block.FieldsOK E₀ M H₀ I₀ us (fun _ => none) 0 1 fv := by
  unfold Block.FieldsOK
  rw [nat_params_nil, nat_ord_nil₁]
  trivial

theorem idx_eq (x : IdxSet M Nat.sig) : x = ⟨0, fun i => i.elim0⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl := Fin.eq_zero s
  congr
  funext i
  exact i.elim0

theorem bnum_mem {k' : Nat} (hk' : I₀.level.eval us = k' + 1)
    (hs : ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x)) (k : Nat)
    (x : IdxSet M Nat.sig) :
    M.Mem (bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us k) ⟨k' + 1, S.code (hs x)⟩ := by
  classical
  induction k generalizing x with
  | zero =>
    have hRec : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 0 (fun _ => none)
        (fun _ => none) := fun f => f.elim0
    obtain rfl : x = ⟨0, Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 0 (fun _ => none)⟩ :=
      (idx_eq x).trans (idx_eq _).symm
    unfold bnum Block.ctorVal
    simp only [hk', dite_eq_left hs, dite_eq_left (And.intro (nat_fieldsOK₀ _) hRec)]
    exact ⟨_, rfl⟩
  | succ k ih =>
    have hRec : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 1 (fun _ => none)
        (fun _ => bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us k) := by
      intro f tv _
      obtain rfl := Fin.eq_zero f
      exact ih _
    obtain rfl : x = ⟨0, Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 1 (fun _ => none)⟩ :=
      (idx_eq x).trans (idx_eq _).symm
    unfold bnum Block.ctorVal
    simp only [hk', dite_eq_left hs, dite_eq_left (And.intro (nat_fieldsOK₁ _) hRec)]
    exact ⟨_, rfl⟩

theorem lamLv_zero {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat}
    (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + 0)) (u : Nat) (γ : Fin n → M.Obj)
    (B : (Fin 0 → M.Obj) → M.Obj) :
    lamLv E M H ν Γ (k := 0) Δ u γ B = B Fin.elim0 := by
  rw [tele_self_eq_nil Δ]
  rfl

theorem appChain_two (g : M.Obj) (a : Fin 0 → M.Obj) (b c : Fin 1 → M.Obj) :
    appChain (m := 0 + 1 + 1) g (Fin.append (Fin.append a b) c) = M.app (M.app g (b 0)) (c 0) := by
  rfl

theorem recVal_eq_recrVal {k' : Nat} (hk' : I₀.level.eval us = k' + 1)
    (hs : ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x)) (l : Nat)
    (mv : Fin 1 → M.Obj) (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → M.Obj)
    (x : IdxSet M Nat.sig) (t : Block.Tree E₀ M H₀ I₀ us (fun _ => none) x) :
    Block.recVal E₀ M H₀ I₀ us (fun _ => none) S l mins x t =
      recrVal S ζ₀ E₀ H₀ Nat.sig I₀ 0 us l (fun _ => none) mv mins (fun i => i.elim0)
        (Block.treeVal E₀ M H₀ I₀ us (fun _ => none) S x t) := by
  obtain rfl := idx_eq x
  exact (Block.recrVal_treeVal hk' hs l mv mins 0 _ t).symm

theorem brec_zero {k' : Nat} (hk' : I₀.level.eval us = k' + 1)
    (hs : ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x)) (l : Nat)
    (mv : Fin 1 → M.Obj) (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → M.Obj)
    (iv : Fin 0 → M.Obj) :
    recrVal S ζ₀ E₀ H₀ Nat.sig I₀ 0 us l (fun _ => none) mv mins iv
      (bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us 0) = mins 0 0 := by
  have hRec : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 0 (fun _ => none)
      (fun _ => none) := fun f => f.elim0
  obtain rfl : iv = Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 0 (fun _ => none) :=
    funext fun i => i.elim0
  show recrVal S ζ₀ E₀ H₀ Nat.sig I₀ 0 us l (fun _ => none) mv mins _
    (Block.ctorVal E₀ M H₀ I₀ us (fun _ => none) S 0 0 (fun _ => none) (fun _ => none)) = _
  rw [Block.recrVal_ctorVal hk' hs l mv mins (nat_fieldsOK₀ _) hRec]
  rfl

theorem brec_succ {k' : Nat} (hk' : I₀.level.eval us = k' + 1)
    (hs : ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x)) (l : Nat)
    (mv : Fin 1 → M.Obj) (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → M.Obj)
    (iv : Fin 0 → M.Obj) (k : Nat) :
    recrVal S ζ₀ E₀ H₀ Nat.sig I₀ 0 us l (fun _ => none) mv mins iv
      (bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us (k + 1)) =
      M.app (M.app (mins 0 1) (bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us k))
        (recrVal S ζ₀ E₀ H₀ Nat.sig I₀ 0 us l (fun _ => none) mv mins iv
          (bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us k)) := by
  have hRec : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 1 (fun _ => none)
      (fun _ => bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us k) := by
    intro f tv _
    obtain rfl := Fin.eq_zero f
    exact bnum_mem hk' hs k _
  have e := Block.recrVal_ctorVal (S := S) hk' hs l mv mins (nat_fieldsOK₁ _) hRec
  obtain rfl : iv = Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 1 (fun _ => none) :=
    funext fun i => i.elim0
  show recrVal S ζ₀ E₀ H₀ Nat.sig I₀ 0 us l (fun _ => none) mv mins _
    (Block.ctorVal E₀ M H₀ I₀ us (fun _ => none) S 0 1 (fun _ => none) _) = _
  rw [e]
  erw [Block.recVal_sup]
  erw [appChain_two]
  congr 2
  · unfold Block.recFieldVals
    erw [lamLv_zero]
    split
    · next h => exact Block.treeVal_child hk' hs hRec 0 Fin.elim0 h
    · next h =>
      exfalso
      apply h
      rw [Block.fieldCtx, nat_params_nil, nat_ord_nil₁,
        tele_self_eq_nil ((I₀.ctors 0 1).recursive 0).tele]
      trivial
  · unfold Block.ihVals
    erw [lamLv_zero]
    split
    · next h =>
      beta_reduce
      rw [recVal_eq_recrVal hk' hs l mv mins]
      erw [Block.treeVal_child hk' hs hRec 0 Fin.elim0 h]
      congr 1
      funext i
      exact i.elim0
    · next h =>
      exfalso
      apply h
      rw [Block.fieldCtx, nat_params_nil, nat_ord_nil₁,
        tele_self_eq_nil ((I₀.ctors 0 1).recursive 0).tele]
      trivial

theorem nat_ctx₁ (fv : Fin (Nat.sig.ctors 0 1).nfields → M.Obj) :
    CtxVal E₀ M H₀ us (Block.fieldCtx I₀ 0 1 ++ ((I₀.ctors 0 1).recursive 0).tele)
      (Fin.append (Fin.append (fun _ => none) fv) Fin.elim0) := by
  rw [Block.fieldCtx, nat_params_nil, nat_ord_nil₁,
    tele_self_eq_nil ((I₀.ctors 0 1).recursive 0).tele]
  trivial

theorem bnum_succ_inj {k' : Nat} (hk' : I₀.level.eval us = k' + 1)
    (hs : ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x)) {j j' : Nat}
    (h : bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us (j + 1) =
      bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us (j' + 1)) :
    bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us j = bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us j' := by
  classical
  have hRa : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 1 (fun _ => none)
      (fun _ => bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us j) := by
    intro f tv _
    obtain rfl := Fin.eq_zero f
    exact bnum_mem hk' hs j _
  have hRb : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 1 (fun _ => none)
      (fun _ => bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us j') := by
    intro f tv _
    obtain rfl := Fin.eq_zero f
    exact bnum_mem hk' hs j' _
  unfold bnum at h
  unfold Block.ctorVal at h
  simp only [hk', dite_eq_left hs, dite_eq_left (And.intro (nat_fieldsOK₁ _) hRa),
    dite_eq_left (And.intro (nat_fieldsOK₁ _) hRb)] at h
  have h2 := (S.codeEquiv _).symm.injective (enc_inj (Nat.succ_ne_zero k') h)
  injection h2 with h3 h4 h5
  have h6 := congrFun h5 ⟨0, Fin.elim0, nat_ctx₁ _⟩
  have h7 := congrArg (M.enc _) ((S.codeEquiv _).injective h6)
  rw [M.enc_toElt, M.enc_toElt] at h7
  exact h7

theorem bnum_zero_ne_succ {k' : Nat} (hk' : I₀.level.eval us = k' + 1)
    (hs : ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x)) (j : Nat) :
    bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us 0 ≠
      bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us (j + 1) := by
  intro h
  let mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → M.Obj :=
    fun _ c => if c.val = 0 then objOne M else none
  have e0 := brec_zero hk' hs 0 (fun _ => none) mins Fin.elim0
  have e1 := brec_succ hk' hs 0 (fun _ => none) mins Fin.elim0 j
  rw [h, e1] at e0
  have hm1 : mins 0 1 = none := rfl
  rw [hm1, M.app_none, M.app_none] at e0
  exact objOne_ne_none M e0.symm

theorem bnum_inj {k' : Nat} (hk' : I₀.level.eval us = k' + 1)
    (hs : ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x)) :
    ∀ j j' : Nat, bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us j =
      bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us j' → j = j' := by
  intro j
  induction j with
  | zero =>
    intro j' h
    cases j' with
    | zero => rfl
    | succ j' => exact absurd h (bnum_zero_ne_succ hk' hs j')
  | succ j ih =>
    intro j' h
    cases j' with
    | zero => exact absurd h.symm (bnum_zero_ne_succ hk' hs j)
    | succ j' => exact congrArg (· + 1) (ih j' (bnum_succ_inj hk' hs h))

/-- **`NatValid` at Metalean's block interpretation**: at a head of a block of signature `Nat.sig`
and level `≠ 0` interpreted by `blockSem` with the recursor `recrVal` (`BlockOK`, the `OK` of
Metalean's `blockInterp S (recrVal S)`). -/
theorem natValid_of_blockOK {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
    {η : Head ζ (.inductive Nat.sig)} (hok : BlockOK S (recrVal S) E H η)
    (hL : ∀ us : Fin 0 → Nat, ((E.get η).block.level).eval us ≠ 0) : NatValid H η := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hI₀ := inductiveWF_of_snoc hE₀
  have hlev : ∀ us, I₀.level.eval us ≠ 0 := by
    intro us
    have := hL us
    rwa [block_of_pre pre] at this
  have hind : H.ind (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ind :=
    hX.ind Head.here
  have hctor : H.ctor (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ctor :=
    hX.ctor Head.here
  have hrecr : H.recr (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).recr :=
    hX.recr Head.here
  have hnum : ∀ us k, natNum H (Head.here.map pre.sigs) us k =
      bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us k := by
    intro us k
    induction k with
    | zero =>
      show H.ctor (Head.here.map pre.sigs) 0 0 us _ _ _ = _
      rw [hctor]
      rfl
    | succ k ih =>
      show H.ctor (Head.here.map pre.sigs) 0 1 us _ _
        (fun _ => natNum H (Head.here.map pre.sigs) us k) = _
      rw [hctor, ih]
      rfl
  have hsm : ∀ us, ∃ k', I₀.level.eval us = k' + 1 ∧
      ∀ x, S.Small k' (Block.Tree E₀ M H₀ I₀ us (fun _ => none) x) := by
    intro us
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (hlev us)
    exact ⟨k', hk', small_tree_of_wf S (envWF_of_snoc hE₀) hI₀ (HS us) hk' (fun _ => none)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro us k k' h
    obtain ⟨k₀, hk₀, hs⟩ := hsm us
    rw [hnum, hnum] at h
    exact bnum_inj hk₀ hs k k' h
  · intro us ps is k
    obtain ⟨k₀, hk₀, hs⟩ := hsm us
    obtain rfl : ps = fun _ => none := funext fun i => i.elim0
    rw [hnum, hind]
    show M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ us (fun _ => none) S 0 is))
    unfold Block.indVal
    simp only [hk₀, dite_eq_left (hs ⟨0, is⟩)]
    rw [M.decode_tyVal]
    exact bnum_mem hk₀ hs k ⟨0, is⟩
  · intro us l ps ms mins is
    obtain ⟨k₀, hk₀, hs⟩ := hsm us
    obtain rfl : ps = fun _ => none := funext fun i => i.elim0
    rw [hnum, hrecr]
    exact brec_zero hk₀ hs l ms mins is
  · intro us l ps ms mins is k
    obtain ⟨k₀, hk₀, hs⟩ := hsm us
    obtain rfl : ps = fun _ => none := funext fun i => i.elim0
    rw [hnum, hnum, hrecr]
    exact brec_succ hk₀ hs l ms mins is k

/-- At Metalean's block interpretation the numerals of an environment's `Nat` head are the
constructor values `bnum` of its block. -/
theorem natNum_of_blockOK {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
    {η : Head ζ (.inductive Nat.sig)} (hok : BlockOK S (recrVal S) E H η) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) (I₀ : Inductive ζ₀ Nat.sig),
      ∀ us k, natNum H η us k = bnum (E₀ := E₀) (H₀ := H₀) (I₀ := I₀) S us k := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hctor : H.ctor (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ctor :=
    hX.ctor Head.here
  refine ⟨ζ₀, E₀, H₀, I₀, fun us k => ?_⟩
  induction k with
  | zero =>
    show H.ctor (Head.here.map pre.sigs) 0 0 us _ _ _ = _
    rw [hctor]
    rfl
  | succ k ih =>
    show H.ctor (Head.here.map pre.sigs) 0 1 us _ _
      (fun _ => natNum H (Head.here.map pre.sigs) us k) = _
    rw [hctor, ih]
    rfl

end NaturalModel.HRelStruct
