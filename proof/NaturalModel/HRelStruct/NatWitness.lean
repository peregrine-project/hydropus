import NaturalModel.HRelStruct.NatBlock
import NaturalModel.HRelStruct.Witness
import NaturalModel.HRelStruct.EnumBlock

/-!
# Satisfiability of `NatValid`

`numHeadSem N T e`: on a `StructModel` `N`, from a type `T` of level `≠ 0` and an injective
sequence `e` of its members, the head semantics whose inductive types denote `T`, whose
constructors `zero`, `succ` denote `e 0` and the successor along `e`, and whose recursor iterates
the minor premises along the numeral of the major premise. It satisfies `NatValid` at every head of
signature `Nat.sig` (`numHeadSem_natValid`). Metalean's tower model has such a sequence in the type
of codes of level `1` (`towerM_natValid`: the codes of level `1` are pairs of ordinals below the
first inaccessible). As for `BlockWitness`, this witnesses the hypothesis alone, not Metalean's
`HeadSound` for this head semantics.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs}

theorem enc_inj {N : StructModel.{w}} {T : N.Ty} (hT : T.1 ≠ 0) {x y : N.Elt T}
    (h : N.enc T x = N.enc T y) : x = y := by
  rw [N.enc_ne_zero hT, N.enc_ne_zero hT] at h
  simpa using h

/-- Iteration of a step along a sequence of values. -/
def natIter {X : Type _} (z : X) (f : X → X → X) (num : Nat → X) : Nat → X
  | 0 => z
  | k + 1 => f (num k) (natIter z f num k)

open Classical in
/-- The head semantics of numerals along a sequence `e` of members of `T`. -/
noncomputable def numHeadSem (ζ : Sigs) (N : StructModel.{w}) (T : N.Ty) (e : Nat → N.Elt T) :
    HeadSem ζ N where
  const _ _ := none
  ind _ _ _ _ _ := N.tyVal T
  ctor := fun {ι} _ s c _ _ _ recFds =>
    if c.val = 0 then N.enc T (e 0)
    else if h : 0 < (ι.ctors s c).nrecFields then
      (if h' : ∃ k, recFds ⟨0, h⟩ = N.enc T (e k) then N.enc T (e (h'.choose + 1)) else none)
    else none
  recr := fun {ι} _ s _ _ _ _ mins _ maj =>
    if h : 1 < ι.nctors s ∧ ∃ k, maj = N.enc T (e k) then
      natIter (mins s ⟨0, by omega⟩) (fun x r => N.app (N.app (mins s ⟨1, h.1⟩) x) r)
        (fun k => N.enc T (e k)) h.2.choose
    else none
  quot _ _ _ _ := none
  quotMk _ _ _ _ _ := none
  quotLift _ _ _ _ _ _ _ _ _ := none
  quotInd _ _ _ _ _ _ _ := none

section

variable {N : StructModel.{w}} {T : N.Ty} {e : Nat → N.Elt T}

theorem numHeadSem_ctor_succ (hT : T.1 ≠ 0) (he : Function.Injective e)
    (η : Head ζ (.inductive Nat.sig)) (us : Fin 0 → Nat) (ps : Fin 0 → N.Obj)
    (fds : Fin (Nat.sig.ctors 0 1).nfields → N.Obj) (k : Nat) :
    (numHeadSem ζ N T e).ctor η 0 1 us ps fds (fun _ => N.enc T (e k)) = N.enc T (e (k + 1)) := by
  classical
  dsimp only [numHeadSem]
  split_ifs with h0 h1 h2
  · exact absurd h0 (by decide)
  · rw [← he (enc_inj hT h2.choose_spec)]
  · exact absurd ⟨k, rfl⟩ h2
  · exact absurd (by decide) h1

theorem numHeadSem_natNum (hT : T.1 ≠ 0) (he : Function.Injective e)
    (η : Head ζ (.inductive Nat.sig)) (us : Fin 0 → Nat) (k : Nat) :
    natNum (numHeadSem ζ N T e) η us k = N.enc T (e k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (numHeadSem ζ N T e).ctor η 0 1 us (fun _ => none) (fun _ => none)
      (fun _ => natNum (numHeadSem ζ N T e) η us k) = _
    rw [ih]
    exact numHeadSem_ctor_succ hT he η us _ _ k

theorem numHeadSem_recr (hT : T.1 ≠ 0) (he : Function.Injective e)
    (η : Head ζ (.inductive Nat.sig)) (us : Fin 0 → Nat) (l : Nat) (ps : Fin 0 → N.Obj)
    (ms : Fin 1 → N.Obj) (mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → N.Obj)
    (is : Fin 0 → N.Obj) (k : Nat) :
    (numHeadSem ζ N T e).recr η 0 us l ps ms mins is (N.enc T (e k)) =
      natIter (mins 0 0) (fun x r => N.app (N.app (mins 0 1) x) r) (fun k => N.enc T (e k)) k := by
  classical
  dsimp only [numHeadSem]
  split_ifs with h
  · rw [← he (enc_inj hT h.2.choose_spec)]
    rfl
  · exact absurd ⟨by decide, k, rfl⟩ h

/-- **`NatValid` is satisfiable**: `numHeadSem` satisfies it at every `Nat` head. -/
theorem numHeadSem_natValid (hT : T.1 ≠ 0) (he : Function.Injective e)
    (η : Head ζ (.inductive Nat.sig)) : NatValid (numHeadSem ζ N T e) η where
  inj us k k' h := by
    rw [numHeadSem_natNum hT he, numHeadSem_natNum hT he] at h
    exact he (enc_inj hT h)
  mem us ps is k := by
    rw [numHeadSem_natNum hT he]
    show N.Mem (N.enc T (e k)) (N.decode (N.tyVal T))
    rw [N.decode_tyVal]
    exact ⟨e k, rfl⟩
  recZero us l ps ms mins is := by
    rw [numHeadSem_natNum hT he, numHeadSem_recr hT he]
    rfl
  recSucc us l ps ms mins is k := by
    rw [numHeadSem_natNum hT he, numHeadSem_natNum hT he, numHeadSem_recr hT he,
      numHeadSem_recr hT he]
    rfl

end

open Classical in
/-- The head semantics whose constructor `c` denotes `e c` and whose recursor selects the minor
premise of the constructor of the major premise. -/
noncomputable def ctorHeadSem (ζ : Sigs) (N : StructModel.{w}) (T : N.Ty) (e : Nat → N.Elt T) :
    HeadSem ζ N where
  const _ _ := none
  ind _ _ _ _ _ := N.tyVal T
  ctor := fun {_} _ _ c _ _ _ _ => N.enc T (e c.val)
  recr := fun {ι} _ s _ _ _ _ mins _ maj =>
    if h : ∃ c : Fin (ι.nctors s), maj = N.enc T (e c.val) then mins s h.choose else none
  quot _ _ _ _ := none
  quotMk _ _ _ _ _ := none
  quotLift _ _ _ _ _ _ _ _ _ := none
  quotInd _ _ _ _ _ _ _ := none

/-- **`EnumValid` is satisfiable**: `ctorHeadSem` satisfies it at every enumeration head. -/
theorem ctorHeadSem_enumValid {N : StructModel.{w}} {T : N.Ty} {e : Nat → N.Elt T}
    (hT : T.1 ≠ 0) (he : Function.Injective e) {k nl : Nat}
    (η : Head ζ (.inductive (enumSig k nl))) : EnumValid (ctorHeadSem ζ N T e) η where
  inj us c c' h := Fin.ext (he (enc_inj hT h))
  recr us l ps ms mins is c := by
    classical
    show (if h : ∃ c' : Fin k, N.enc T (e c.val) = N.enc T (e c'.val) then mins 0 h.choose
      else none) = mins 0 c
    have hc : ∃ c' : Fin k, N.enc T (e c.val) = N.enc T (e c'.val) := ⟨c, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hc)]
    rw [show hc.choose = c from (Fin.ext (he (enc_inj hT hc.choose_spec))).symm]

universe u

open Cardinal in
/-- An injective sequence of members of a type of level `≠ 0` in Metalean's tower model: codes of
level `1`, which are pairs of ordinals below the first inaccessible. -/
theorem towerM_seq : ∃ (T : towerM.{u}.Ty) (e : Nat → towerM.Elt T), T.1 ≠ 0 ∧
    Function.Injective e := by
  have hinf : Infinite (Tower.K Cardinal.inaccessible.{u} 0) := by
    rw [Cardinal.infinite_iff, Tower.K, Cardinal.mk_ord_toType]
    exact (inaccessible_isInaccessible 0).aleph0_lt.le
  let g := Infinite.natEmbedding (Tower.K Cardinal.inaccessible.{u} 0)
  let e : Nat → towerM.{u}.Elt ⟨2, towerM.univ 1⟩ := fun k =>
    (towerM.univEquiv 1).symm ((g k, g k) : Tower.K Cardinal.inaccessible.{u} 0 ×
      Tower.K Cardinal.inaccessible.{u} 0)
  have he : Function.Injective e := by
    intro a b h
    have h' := (towerM.univEquiv 1).symm.injective h
    exact g.injective (congrArg Prod.fst h')
  exact ⟨⟨2, towerM.univ 1⟩, e, by decide, he⟩

/-- **`NatValid` holds in Metalean's tower model** for the numeral head semantics along an
injective sequence of codes of level `1`. -/
theorem towerM_natValid (η : Head ζ (.inductive Nat.sig)) :
    ∃ (T : towerM.{u}.Ty) (e : Nat → towerM.Elt T), NatValid (numHeadSem ζ towerM T e) η := by
  obtain ⟨T, e, hT, he⟩ := towerM_seq.{u}
  exact ⟨T, e, numHeadSem_natValid hT he η⟩

/-- **`EnumValid` holds in Metalean's tower model** for `ctorHeadSem` along the same sequence. -/
theorem towerM_enumValid {k nl : Nat} (η : Head ζ (.inductive (enumSig k nl))) :
    ∃ (T : towerM.{u}.Ty) (e : Nat → towerM.Elt T), EnumValid (ctorHeadSem ζ towerM T e) η := by
  obtain ⟨T, e, hT, he⟩ := towerM_seq.{u}
  exact ⟨T, e, ctorHeadSem_enumValid hT he η⟩

end NaturalModel.HRelStruct
