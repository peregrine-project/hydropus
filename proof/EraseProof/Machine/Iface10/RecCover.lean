import EraseProof.Machine.Iface10.FragR
import EraseProof.Machine.NV.Progs

/-!
# Which recursors have the simple shape

`recSimpleB` (`Iface10/FragR.lean`) decides `RecSimple`, a condition under which the erasure of a
recursor is proved (for an inductive with indices by `visitRecNR_spec_idxS`). On the closure of one program that uses the recursors of a
recursive inductive (`List`), of inductives with parameters (`Prod`, `Option`, `Fin`), of `Bool`,
of an inductive family with an index (`K10Vec : Nat → Type`) and of a mutual block
(`K10Ev`, `K10Od`), evaluated by the kernel:

* admitted (`recSimple_cover`): `List.rec` (recursive constructor), `Prod.rec`, `Option.rec`,
  `Fin.rec` (parameters; `Fin n` is a structure over the parameter `n`), `Bool.rec`, and the
  recursors of the families with an index `K10Vec.rec`, `Eq.rec` (`recSimple_indexed`), and the
  recursors of the block `K10Ev.rec`, `K10Od.rec` (through `recMutB`);
* rejected (`recSimple_reject`): `Nat.rec` (`T = Nat`: at `.machine` the traversal keeps it as a
  constant, and a separate step treats it).

Counterpart: none (test programs).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv EraseProof.Machine.NV

namespace EraseProof.Machine.Iface10

/-- An inductive family with an index. -/
inductive K10Vec : Nat → Type where
  | nil : K10Vec 0
  | cons {n : Nat} : Nat → K10Vec n → K10Vec (n + 1)

mutual
/-- A mutual block (two inductives). -/
inductive K10Ev : Type where
  | zero : K10Ev
  | succ : K10Od → K10Ev
/-- The second member of the block. -/
inductive K10Od : Type where
  | succ : K10Ev → K10Od
end

/-- One use of the recursors of `List`, `Prod`, `Option`, `Fin`, `K10Vec` and of the block
`K10Ev`/`K10Od`. -/
noncomputable def k10L (l : List Nat) (p : Nat × Bool) (o : Option Nat) (i : Fin 3) (v : K10Vec 1)
    (w : K10Ev) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih) l +
    Prod.rec (motive := fun _ => Nat) (fun a _ => a) p +
    Option.rec (motive := fun _ => Nat) 0 (fun x => x) o +
    Fin.rec (motive := fun _ => Nat) (fun v _ => v) i +
    K10Vec.rec (motive := fun _ _ => Nat) 0 (fun x _ _ => x) v +
    K10Ev.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 0 (fun _ ih => ih + 1)
      (fun _ ih => ih) w

/-- The root of the program. -/
noncomputable def k10Root (n : Nat) : Nat :=
  k10L (List.cons n List.nil) (Prod.mk n true) (Option.some n) (Fin.mk 0 (Nat.zero_lt_succ 2))
    (K10Vec.cons n K10Vec.nil) K10Ev.zero

#fh_prog k10P := EraseProof.Machine.Iface10.k10Root 2

/-- The view of the program. -/
def k10View : EnvView := viewOf k10P_decls k10P_ext k10P_inl

/-- `recSimpleB` at the declaration of a name. -/
def recSimpleAtB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name) :
    Bool :=
  match findDecl decls c with
  | some (.recInfo rv) => recSimpleB view cfg decls c rv
  | _ => false

/-- **`recSimpleAtB` is sound.** Counterpart: none. -/
theorem recSimple_of_atB {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {c : Name} (h : recSimpleAtB view cfg decls c = true) :
    ∃ rv, findDecl decls c = some (.recInfo rv) ∧ RecSimple view cfg decls c rv := by
  unfold recSimpleAtB at h
  split at h
  · rename_i rv hrv
    exact ⟨rv, hrv, recSimpleB_sound h⟩
  · cases h

set_option maxHeartbeats 0 in
/-- **The recursors admitted**: `List.rec`, `Prod.rec`, `Option.rec`, `Fin.rec`, `Bool.rec`, the
recursors of the families with an index `K10Vec.rec`, `Eq.rec`, and the recursors of the block
`K10Ev.rec`, `K10Od.rec` pass `recSimpleB` in the program's declarations (kernel evaluation).
Counterpart: none. -/
theorem recSimple_cover :
    ([``List.rec, ``Prod.rec, ``Option.rec, ``Fin.rec, ``Bool.rec,
      ``EraseProof.Machine.Iface10.K10Vec.rec, ``Eq.rec,
      ``EraseProof.Machine.Iface10.K10Ev.rec, ``EraseProof.Machine.Iface10.K10Od.rec].all fun c =>
      recSimpleAtB k10View cfgK k10P_decls c) = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **The indexed families among them**: `K10Vec.rec` and `Eq.rec` have one index (kernel
evaluation). Counterpart: none. -/
theorem recSimple_indexed :
    ([``EraseProof.Machine.Iface10.K10Vec.rec, ``Eq.rec].all fun c =>
      match findDecl k10P_decls c with
      | some (.recInfo rv) => rv.numIndices == 1
      | _ => false) = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **The recursor rejected**: `Nat.rec` fails `recSimpleB` (at `.machine` the traversal keeps it
as a constant; the simulation has a step of its own for it) (kernel evaluation). Counterpart: none. -/
theorem recSimple_reject : recSimpleAtB k10View cfgK k10P_decls ``Nat.rec = false := by
  decide +kernel

end EraseProof.Machine.Iface10
