import EraseProof.MachineEnv.Defeq
import EraseProof.MachineEnv.Sigma
import EraseProof.MachineEnv.Sig
import MetaleanExt.Compat.Level.Kernel

/-!
# The binding fields of `MachineSrc` as checks

`NatBinds B` and `boolNP` of `MachineSrc`, and `BoolBinds B`, are
properties of the name table `B` (and, for `boolNP`, of the Metalean environment `E`). `Head` and
`IndSig` are compared without casts (heads by `Head.position`, signatures by `natSig?`,
`boolSig?` of `Sig.lean`), so each is decided by a Boolean function of `B` that the kernel
evaluates on the table that `buildEnv` returns:

* `natBindsB B`: `B` binds `Nat` to an inductive of signature `natSig` at sort `0`, and
  `Nat.zero`, `Nat.succ` to its constructors `0`, `1` (`natBinds_of_B`);
* `boolBindsB B`: the same for `Bool`, `Bool.false`, `Bool.true` at Metalean's `Bool.sig`, with
  empty field orders (`boolBinds_of_B`);
* `boolNPB E B`: the inductive bound to `Bool` is not at level `0` (`boolNP_of_B`); the level
  equality is decided by `Metalean.Compat.Level.Kernel`'s instance, which the kernel evaluates
  (upstream's instance normalises by well-founded recursion).

Counterpart: none (MetaRocq's environments name inductives directly).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Head ConstKind EnvWF)

namespace EraseProof.MachineEnv

variable {ζ : Metalean.Sigs}

/-! ## Constructor bindings -/

/-- `B c` is the constructor `k` of sort `0` of `η` (heads compared by position, which the kernel
evaluates; `position_inj`). -/
def ctorAtB {ι : Metalean.IndSig} (B : Binds ζ) (c : Name) (η : Head ζ (.inductive ι)) (k : Nat) :
    Bool :=
  match B c with
  | some (.ctor η' s' c' _) => η'.position == η.position && s'.val == 0 && c'.val == k
  | _ => false

/-- `ctorAtB` with the empty field order. -/
def ctorNilAtB {ι : Metalean.IndSig} (B : Binds ζ) (c : Name) (η : Head ζ (.inductive ι))
    (k : Nat) : Bool :=
  match B c with
  | some (.ctor η' s' c' o) =>
    η'.position == η.position && s'.val == 0 && c'.val == k && o.isEmpty
  | _ => false

theorem ctorAt_of_B {ι : Metalean.IndSig} {B : Binds ζ} {c : Name} {η : Head ζ (.inductive ι)}
    {k : Nat} (h : ctorAtB B c η k = true) :
    ∃ (s : Fin ι.nsorts) (c' : Fin (ι.nctors s)) (o : List Nat), s.val = 0 ∧ c'.val = k ∧
      B c = some (.ctor η s c' o) := by
  unfold ctorAtB at h
  split at h
  · rename_i ι' η' s' c' o hB
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hp, hs⟩, hc⟩ := h
    obtain ⟨hsig, he⟩ := position_inj η' η hp
    cases hsig
    cases he
    exact ⟨s', c', o, hs, hc, hB⟩
  · cases h

theorem ctorNilAt_of_B {ι : Metalean.IndSig} {B : Binds ζ} {c : Name} {η : Head ζ (.inductive ι)}
    {k : Nat} (h : ctorNilAtB B c η k = true) :
    ∃ (s : Fin ι.nsorts) (c' : Fin (ι.nctors s)), s.val = 0 ∧ c'.val = k ∧
      B c = some (.ctor η s c' List.nil) := by
  unfold ctorNilAtB at h
  split at h
  · rename_i ι' η' s' c' o hB
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hp, hs⟩, hc⟩, rfl⟩ := h
    obtain ⟨hsig, he⟩ := position_inj η' η hp
    cases hsig
    cases he
    exact ⟨s', c', hs, hc, hB⟩
  · cases h

theorem sig_of_isSome {ι ι₀ : Metalean.IndSig} {x : Option (PLift (ι = ι₀))} (h : x.isSome = true) :
    ι = ι₀ := by
  cases x with
  | none => cases h
  | some p => exact p.down

/-! ## `NatBinds` -/

/-- **The check of `NatBinds`.** -/
def natBindsB (B : Binds ζ) : Bool :=
  match B ``Nat with
  | some (.ind (ι := ι) η s) =>
    (natSig? ι).isSome && s.val == 0 && ctorAtB B ``Nat.zero η 0 && ctorAtB B ``Nat.succ η 1
  | _ => false

theorem natBinds_of_B {B : Binds ζ} (h : natBindsB B = true) : NatBinds B := by
  unfold natBindsB at h
  split at h
  · rename_i ι η s hB
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hsig, hs⟩, h0⟩, h1⟩ := h
    have hι := sig_of_isSome hsig
    subst hι
    obtain ⟨s0, c0, o0, hs0, hc0, hB0⟩ := ctorAt_of_B h0
    obtain ⟨s1, c1, o1, hs1, hc1, hB1⟩ := ctorAt_of_B h1
    have e : s = 0 := Fin.ext hs
    have e0 : s0 = 0 := Fin.ext hs0
    have e1 : s1 = 0 := Fin.ext hs1
    subst e e0 e1
    have f0 : c0 = 0 := Fin.ext hc0
    have f1 : c1 = 1 := Fin.ext hc1
    subst f0 f1
    exact ⟨η, o0, o1, hB, hB0, hB1⟩
  · cases h

/-! ## `BoolBinds` -/

/-- **The check of `BoolBinds`.** -/
def boolBindsB (B : Binds ζ) : Bool :=
  match B ``Bool with
  | some (.ind (ι := ι) η s) =>
    (boolSig? ι).isSome && s.val == 0 && ctorNilAtB B ``Bool.false η 0 &&
      ctorNilAtB B ``Bool.true η 1
  | _ => false

theorem boolBinds_of_B {B : Binds ζ} (h : boolBindsB B = true) : BoolBinds B := by
  unfold boolBindsB at h
  split at h
  · rename_i ι η s hB
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hsig, hs⟩, h0⟩, h1⟩ := h
    have hι := sig_of_isSome hsig
    subst hι
    obtain ⟨s0, c0, hs0, hc0, hB0⟩ := ctorNilAt_of_B h0
    obtain ⟨s1, c1, hs1, hc1, hB1⟩ := ctorNilAt_of_B h1
    have e : s = 0 := Fin.ext hs
    have e0 : s0 = 0 := Fin.ext hs0
    have e1 : s1 = 0 := Fin.ext hs1
    subst e e0 e1
    have f0 : c0 = 0 := Fin.ext hc0
    have f1 : c1 = 1 := Fin.ext hc1
    subst f0 f1
    exact ⟨η, hB, hB0, hB1⟩
  · cases h

/-! ## `tableNS` -/

/-- **The check of `tableNS`.** -/
def tableNSB (B : Binds ζ) : Bool :=
  kernelOps.all fun op => match B op.name with
    | some b => !b.isSpecial
    | none => true

theorem tableNS_of_B {B : Binds ζ} (h : tableNSB B = true) :
    ∀ c op (bb : MBinding ζ), kernelOp? c = some op → B c = some bb → bb.isSpecial = false := by
  intro c op bb hk hb
  obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
  have := List.all_eq_true.1 h op hmem
  rw [hb] at this
  simpa using this

/-! ## `boolNP` -/

/-- **The check of `boolNP`.** -/
def boolNPB (E : Metalean.Env ζ) (B : Binds ζ) : Bool :=
  match B ``Bool with
  | some (.ind η _) => !decide ((E.get η).block.level = .zero)
  | _ => true

theorem boolNP_of_B {E : Metalean.Env ζ} {B : Binds ζ} (h : boolNPB E B = true) :
    ¬ PropInductive E B ``Bool := by
  rintro ⟨ι, η, s, hB, hl⟩
  unfold boolNPB at h
  rw [hB] at h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h hl

end EraseProof.MachineEnv
