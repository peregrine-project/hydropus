import Middle.ComposeK.PrimBits.TabL
import Middle.Feat.PrimEq.BitInst
import Middle.Feat.PrimEq.TabX
import Middle.Feat.PrimEq.JDPart

/-!
# The leaves of the `Nat` operations over `L0`

The checker without proof terms (`Feat/PrimEq/Chk.lean`), over `L0` with its table `T0`:

* `leafL i`, `i < 37`: judgement `i` of `Nat.bitwise f`, for a variable `f`, so once for the three operations;
* `opLeafL n f`: the six leaves of the operation `n`, with the truth table `f`;
* `natLeafL i`, `i < 57`: the leaves of `add`, `beq`, `ble`, `sub`, `mul`, `shiftLeft`, `pow`, `shiftRight`, `div`, `mod`.

`natOps_of_leafB`, `opEqAt_bit_of_leafB`: the equations from the leaves, over any environment.

Counterpart: `Feat/PrimEq/NEq.lean`, which has the same over the environment `nL`. That module is not in a build target
(it imports `Prim/Eq/KLit.lean`), so its two lemmas on environments are repeated here.
-/

open Lean Erasure EraseProof EraseProof.MachineEnv AsmNat
open Middle.Prim.Eq (PF.Tab)
open Middle.Prim.Eq

namespace Middle.Prim.Bits

/-- The table of `L0`. -/
noncomputable def tab0 : PF.Tab L0.ζ := PF.Tab.lit L0.E T0

/-- Leaf `i` of `Nat.bitwise f` over `L0`. -/
noncomputable def leafL (i : Nat) : Bool := PF.leafB tab0 L0.B 70 i

/-- Part `p` of leaf 34. -/
noncomputable def leaf34 (p : Nat) : Bool := PF.leafPB tab0 L0.B 70 34 p

/-- The six leaves of the operation `n` over `L0`. -/
noncomputable def opLeafL (n : Name) (f : Bool → Bool → Bool) : Bool :=
  (List.range 6).all (PF.opLeafB tab0 L0.B 40 n f)

/-- Leaf `i` of the ten other operations over `L0`. -/
noncomputable def natLeafL (i : Nat) : Bool := PF.natLeafB tab0 L0.B 40 i

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {T : PF.Tab ζ}

/-- The leaves of `Nat.bitwise f` as judgements, from their checks. -/
theorem holds_of_leafB {k : Nat} (hE : Metalean.EnvWF E) (hT : T = PF.Tab.std E)
    (h : ∀ i < PF.nLeaf, PF.leafB T B k i = true) :
    ∃ G, PF.lparts T B = some G ∧ ∀ i < PF.nLeaf, (PF.leaf G i).Holds E := by
  subst hT
  cases hG : PF.lparts (PF.Tab.std E) B with
  | none =>
    have := h 0 (by decide)
    simp only [PF.leafB, hG] at this
    cases this
  | some G =>
    refine ⟨G, rfl, fun i hi => ?_⟩
    have := h i hi
    simp only [PF.leafB, hG] at this
    exact PF.JD.sound hE this

/-- The equations of the ten operations, from the checks of their leaves. -/
theorem natOps_of_leafB {k : Nat} (hE : Metalean.EnvWF E) (hT : T = PF.Tab.std E)
    (h : ∀ i < PF.nNat, PF.natLeafB T B k i = true) : PF.NatOps E B := by
  subst hT
  cases hH : PF.nh B with
  | none =>
    have := h 0 (by decide)
    simp only [PF.natLeafB, hH] at this
    cases this
  | some H =>
    refine PF.natOps_of_leaves hH fun i hi => ?_
    have := h i hi
    simp only [PF.natLeafB, hH] at this
    exact PF.JD.sound hE this

/-- The equation of an operation `n = Nat.bitwise f`, from the checks. -/
theorem opEqAt_bit_of_leafB {k k' : Nat} {n : Name} {op : NatOp} {f : Bool → Bool → Bool}
    (hE : Metalean.EnvWF E) (hT : T = PF.Tab.std E) (h : ∀ i < PF.nLeaf, PF.leafB T B k i = true)
    (ho : (List.range 6).all (PF.opLeafB T B k' n f) = true) (hN : PF.NatOps E B)
    (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpEqAt E B n op := by
  obtain ⟨G, hG, hl⟩ := holds_of_leafB hE hT h
  have ho := List.all_eq_true.mp ho
  cases hc : PF.opF T B n with
  | none =>
    have := ho 0 (by decide)
    simp only [PF.opLeafB, hG, hc] at this
    cases this
  | some p =>
    obtain ⟨fT, c⟩ := p
    refine PF.opEqAt_bit_of_leaves hG hc hl (fun i hi => ?_) hN har hop
    have := ho i (List.mem_range.mpr hi)
    simp only [PF.opLeafB, hG, hc] at this
    subst hT
    exact PF.JD.sound hE this

end

end Middle.Prim.Bits
