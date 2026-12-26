import NaturalModel.HRelStruct.EnumBlock
import NaturalModel.HRelStruct.NatBlock
import NaturalModel.HRelStruct.BlockWitness
import MetaleanExt.StructSemantics.IndClassical
import MetaleanExt.StructSemantics.IndIota
import MetaleanExt.StructSemantics.IndWF

/-!
# `EnumValid` at Metalean's block interpretation

`enumValid_of_blockOK`: at a head of an enumeration block of level `≠ 0` interpreted by
Metalean's `blockSem` with the recursor `recrVal` (`BlockOK`, the `OK` of Metalean's
`blockInterp S (recrVal S)`), the recursor at a constructor value is that constructor's minor
premise (`Block.recrVal_ctorVal`, with the trees small by `small_tree_of_wf` and the field and
recursive-field conditions vacuous), and the constructor values are distinct (a minor premise
family separating two constructors). `enumValid_of_blockOK_prop`: the same for an enumeration of
level `0` with at most one constructor. `boolValid_of_blockOK`: the same for the signature
`Bool.sig`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {M : StructModel.{w}}

/-- **`EnumValid` at Metalean's block interpretation.** -/
theorem enumValid_of_blockOK (S : SmallModel M) {E : Env ζ} {H : HeadSem ζ M} {k nl : Nat}
    {η : Head ζ (.inductive (enumSig k nl))} (hok : BlockOK S (recrVal S) E H η)
    (hL : ∀ us : Fin nl → Nat, ((E.get η).block.level).eval us ≠ 0) : EnumValid H η := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hI₀ := inductiveWF_of_snoc hE₀
  have hlev : ∀ us, I₀.level.eval us ≠ 0 := by
    intro us
    have := hL us
    rwa [block_of_pre pre] at this
  have hctor : H.ctor (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ctor :=
    hX.ctor Head.here
  have hrecr : H.recr (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).recr :=
    hX.recr Head.here
  have hpar : I₀.params = .nil := tele_self_eq_nil _
  have hord : ∀ c, (I₀.ctors 0 c).ordinaryTele = .nil := fun c => tele_self_eq_nil _
  have hF : ∀ us pv c fv, Block.FieldsOK E₀ M H₀ I₀ us pv 0 c fv := by
    intro us pv c fv
    unfold Block.FieldsOK
    rw [hpar, hord]
    trivial
  -- the recursor at a constructor value
  have hrec : ∀ (us : Fin nl → Nat) l ps ms mins is (c : Fin k),
      H.recr (Head.here.map pre.sigs) 0 us l ps ms mins is
        (enumCtorV H (Head.here.map pre.sigs) us c) = mins 0 c := by
    intro us l ps ms mins is c
    obtain rfl : ps = fun _ => none := funext fun i => i.elim0
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (hlev us)
    have hs := small_tree_of_wf S (envWF_of_snoc hE₀) hI₀ (HS us) hk' (fun _ => none)
    have hRec : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 c (fun _ => none)
        (fun _ => none) := fun f => f.elim0
    obtain rfl : is = Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 c (fun _ => none) :=
      funext fun i => i.elim0
    unfold enumCtorV
    rw [hrecr, hctor]
    show recrVal S ζ₀ E₀ H₀ (enumSig k nl) I₀ 0 us l (fun _ => none) ms mins
      (Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 c (fun _ => none))
      (Block.ctorVal E₀ M H₀ I₀ us (fun _ => none) S 0 c (fun _ => none) (fun _ => none)) = _
    rw [Block.recrVal_ctorVal hk' hs l ms mins (hF us _ c _) hRec]
    rfl
  refine ⟨fun us c c' h => ?_, hrec⟩
  classical
  by_contra hne
  let mins : (s : Fin (enumSig k nl).nsorts) → Fin ((enumSig k nl).nctors s) → M.Obj :=
    fun _ x => if x = c then none else objOne M
  have e1 := hrec us 0 (fun _ => none) (fun _ => none) mins (fun i => i.elim0) c
  have e2 := hrec us 0 (fun _ => none) (fun _ => none) mins (fun i => i.elim0) c'
  rw [h, e2] at e1
  have hc' : (if c' = c then (none : M.Obj) else objOne M) = objOne M := by
    simp [show c' ≠ c from Ne.symm hne]
  have hc : (if c = c then (none : M.Obj) else objOne M) = none := by simp
  exact objOne_ne_none M (hc'.symm.trans (e1.trans hc))

/-- **`BoolValid` at Metalean's block interpretation.** -/
theorem boolValid_of_blockOK (S : SmallModel M) {E : Env ζ} {H : HeadSem ζ M}
    {η : Head ζ (.inductive Bool.sig)} (hok : BlockOK S (recrVal S) E H η)
    (hL : ∀ us : Fin 0 → Nat, ((E.get η).block.level).eval us ≠ 0) : BoolValid H η := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hI₀ := inductiveWF_of_snoc hE₀
  have hlev : ∀ us, I₀.level.eval us ≠ 0 := by
    intro us
    have := hL us
    rwa [block_of_pre pre] at this
  have hctor : H.ctor (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ctor :=
    hX.ctor Head.here
  have hrecr : H.recr (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).recr :=
    hX.recr Head.here
  have hpar : I₀.params = .nil := tele_self_eq_nil _
  have hrec0 : ∀ (us : Fin 0 → Nat) l ps ms mins is,
      H.recr (Head.here.map pre.sigs) 0 us l ps ms mins is
        (boolCtor H (Head.here.map pre.sigs) us 0) = mins 0 0 := by
    intro us l ps ms mins is
    obtain rfl : ps = fun _ => none := funext fun i => i.elim0
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (hlev us)
    have hs := small_tree_of_wf S (envWF_of_snoc hE₀) hI₀ (HS us) hk' (fun _ => none)
    have hRec : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 0 (fun _ => none)
        (fun _ => none) := fun f => f.elim0
    have hF : Block.FieldsOK E₀ M H₀ I₀ us (fun _ => none) 0 0 (fun _ => none) := by
      unfold Block.FieldsOK
      rw [hpar, show (I₀.ctors 0 0).ordinaryTele = .nil from tele_self_eq_nil _]
      trivial
    obtain rfl : is = Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 0 (fun _ => none) :=
      funext fun i => i.elim0
    unfold boolCtor
    rw [hrecr, hctor]
    show recrVal S ζ₀ E₀ H₀ Bool.sig I₀ 0 us l (fun _ => none) ms mins
      (Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 0 (fun _ => none))
      (Block.ctorVal E₀ M H₀ I₀ us (fun _ => none) S 0 0 (fun _ => none) (fun _ => none)) = _
    rw [Block.recrVal_ctorVal hk' hs l ms mins hF hRec]
    rfl
  have hrec1 : ∀ (us : Fin 0 → Nat) l ps ms mins is,
      H.recr (Head.here.map pre.sigs) 0 us l ps ms mins is
        (boolCtor H (Head.here.map pre.sigs) us 1) = mins 0 1 := by
    intro us l ps ms mins is
    obtain rfl : ps = fun _ => none := funext fun i => i.elim0
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (hlev us)
    have hs := small_tree_of_wf S (envWF_of_snoc hE₀) hI₀ (HS us) hk' (fun _ => none)
    have hRec : Block.RecOK E₀ M H₀ I₀ us (fun _ => none) S k' hs 0 1 (fun _ => none)
        (fun _ => none) := fun f => f.elim0
    have hF : Block.FieldsOK E₀ M H₀ I₀ us (fun _ => none) 0 1 (fun _ => none) := by
      unfold Block.FieldsOK
      rw [hpar, show (I₀.ctors 0 1).ordinaryTele = .nil from tele_self_eq_nil _]
      trivial
    obtain rfl : is = Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 1 (fun _ => none) :=
      funext fun i => i.elim0
    unfold boolCtor
    rw [hrecr, hctor]
    show recrVal S ζ₀ E₀ H₀ Bool.sig I₀ 0 us l (fun _ => none) ms mins
      (Block.tgt E₀ M H₀ I₀ us (fun _ => none) 0 1 (fun _ => none))
      (Block.ctorVal E₀ M H₀ I₀ us (fun _ => none) S 0 1 (fun _ => none) (fun _ => none)) = _
    rw [Block.recrVal_ctorVal hk' hs l ms mins hF hRec]
    rfl
  have hrec : ∀ (us : Fin 0 → Nat) l ps ms mins is (c : Fin 2),
      H.recr (Head.here.map pre.sigs) 0 us l ps ms mins is
        (boolCtor H (Head.here.map pre.sigs) us c) = mins 0 c := by
    intro us l ps ms mins is c
    fin_cases c
    · exact hrec0 us l ps ms mins is
    · exact hrec1 us l ps ms mins is
  refine ⟨fun us h => ?_, hrec⟩
  let mins : (s : Fin Bool.sig.nsorts) → Fin (Bool.sig.nctors s) → M.Obj :=
    fun _ x => if x.val = 0 then none else objOne M
  have e1 := hrec us 0 (fun _ => none) (fun _ => none) mins (fun i => i.elim0) 0
  have e2 := hrec us 0 (fun _ => none) (fun _ => none) mins (fun i => i.elim0) 1
  rw [h, e2] at e1
  exact objOne_ne_none M e1

/-- **`EnumValid` at Metalean's block interpretation, propositional case**: an enumeration of level
`0` with at most one constructor (`True`, `False`). -/
theorem enumValid_of_blockOK_prop (S : SmallModel M) {E : Env ζ} {H : HeadSem ζ M} {k nl : Nat}
    {η : Head ζ (.inductive (enumSig k nl))} (hok : BlockOK S (recrVal S) E H η) (hk : k ≤ 1)
    (hL : ∀ us : Fin nl → Nat, ((E.get η).block.level).eval us = 0) : EnumValid H η := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hlev : ∀ us, I₀.level.eval us = 0 := by
    intro us
    have := hL us
    rwa [block_of_pre pre] at this
  have hrecr : H.recr (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).recr :=
    hX.recr Head.here
  have hpar : I₀.params = .nil := tele_self_eq_nil _
  have hord : ∀ c, (I₀.ctors 0 c).ordinaryTele = .nil := fun c => tele_self_eq_nil _
  have hsub : ∀ c c' : Fin k, c = c' := fun c c' => Fin.ext (by omega)
  refine ⟨fun _ c c' _ => hsub c c', ?_⟩
  intro us l ps ms mins is c
  have hF : Block.FieldsOK E₀ M H₀ I₀ us ps 0 c (fun _ => none) := by
    unfold Block.FieldsOK
    rw [hpar, hord]
    trivial
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ us ps ⟨0, is⟩) :=
    ⟨IW.sup _ ⟨c, fun _ => none, hF, funext fun i => i.elim0⟩ fun b => b.1.elim0⟩
  rw [hrecr]
  show recrVal S ζ₀ E₀ H₀ (enumSig k nl) I₀ 0 us l ps ms mins is _ = _
  unfold recrVal
  simp only [hlev us, dite_eq_left hne]
  generalize Classical.choice hne = t
  cases t with
  | sup x a ch =>
    obtain ⟨c', fv, hfv⟩ := a
    obtain rfl := hsub c' c
    rfl

end NaturalModel.HRelStruct
