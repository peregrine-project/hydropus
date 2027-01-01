import NaturalModel.Er.Gen.WalkBuild
import NaturalModel.Er.Gen.DataBlocks

/-!
# An inductive block at a given signature

`stepBlock` computes the signature of a block from Lean's declarations. For `Eq`, `Iff` and `Nonempty` it is equal to that
of the block in `Metalean.ClassicalEnv.E`, but not by reduction: the tables on `Fin 0` are different functions. A comparison
of the two environments is then stuck in Lean's kernel, at a cast along this equation. `stepAt` adds the block at a given
signature with a given Metalean block, as `stepNat` does for `Nat`; all checks of `stepBlock` remain.
The blocks of the types of data `Bool`, `List`, `Prod` and `Subtype` are also at a fixed signature (`classicalBlock?`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (Env Sigs IndSig Inductive)
open EraseProof.ProgModel.Gen

variable {ζ : Sigs} {ι : IndSig} (d : BlockData)

/-- The declarations of a block, at a signature `ι` with one sort. -/
abbrev blockDecls (ι : IndSig) : List ConstantInfo :=
  IndBlock.decls (ι := ι) (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv)

theorem blockDecls_eq (h1 : ι.nsorts = 1) (hc : ∀ s, ι.nctors s = d.cvs.length) :
    blockDecls d ι = .recInfo d.rv :: (d.cvs.map .ctorInfo ++ [.inductInfo d.iv]) := by
  obtain ⟨nl, np, ns, ni, nc, cs⟩ := ι
  obtain rfl : ns = 1 := h1
  obtain rfl : nc = fun _ => d.cvs.length := funext hc
  exact decls_eq d

/-- The name table after a block at the signature `ι`. -/
def bindsAt (B : Binds ζ) (hs : 0 < ι.nsorts) : Binds (ζ.snoc (.inductive ι)) := fun n =>
  if n = d.iv.name then some (.ind .here ⟨0, hs⟩)
  else if n = d.rv.name then some (.recr .here ⟨0, hs⟩ (List.ofFn fun t : Fin ι.nsorts => List.ofFn fun c : Fin (ι.nctors t) =>
    ordersOf d.iv.name d.iv.numParams (ctorAt d c.val)))
  else match d.cvs.findFinIdx? (·.name == n) with
    | some c => if h : c.val < ι.nctors ⟨0, hs⟩ then
        some (.ctor .here ⟨0, hs⟩ ⟨c.val, h⟩ (ordersOf d.iv.name d.iv.numParams (ctorAt d c.val))) else B.wk n
    | none => B.wk n

theorem bindsExt_at (B : Binds ζ) (h1 : ι.nsorts = 1) (hc : ∀ s, ι.nctors s = d.cvs.length) :
    BindsExt B (bindsAt (ι := ι) d B (h1 ▸ Nat.one_pos)) ((blockDecls d ι).map (·.name)) := by
  intro n hn
  rw [blockDecls_eq d h1 hc] at hn
  simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.mem_cons, List.mem_append, List.mem_map,
    Function.comp_apply, List.not_mem_nil, or_false, not_or, not_exists, not_and] at hn
  obtain ⟨h2, h3, h4⟩ := hn
  have h5 : d.cvs.findFinIdx? (·.name == n) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro cv hcv
    simp only [beq_iff_eq]
    exact fun he => h3 cv hcv he
  have h2 : n ≠ d.rv.name := h2
  have h4 : n ≠ d.iv.name := h4
  simp [bindsAt, h4, h2, h5]

/-- **A block at a given signature with a given Metalean block.** -/
def stepAt (k : Nat) {P : List ConstantInfo} (g : GEnv P) (I : Inductive g.ζ ι) (h1 : ι.nsorts = 1)
    (hc : ∀ s, ι.nctors s = d.cvs.length) : Except String (GEnv (blockDecls d ι ++ P)) :=
  stepBlockW k g d.iv.name I d.iv.levelParams (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv)
    (fun _ c => ordersOf d.iv.name d.iv.numParams (ctorAt d c.val)) (bindsAt d g.B (h1 ▸ Nat.one_pos)) (bindsExt_at d g.B h1 hc)

/-- The blocks at a fixed signature: those of `ClassicalEnv.E`, and the types of data `Bool`, `List`, `Prod` and `Subtype`. -/
def classicalBlock? (n : Name) : Option (Σ ι : IndSig, ∀ ζ : Sigs, Inductive ζ ι) :=
  if n == ``Eq then some ⟨Metalean.Eq.sig, fun _ => Metalean.Eq.block⟩
  else if n == ``Iff then some ⟨Metalean.Iff.sig, fun _ => Metalean.Iff.block⟩
  else if n == ``Nonempty then some ⟨Metalean.Nonempty.sig, fun _ => Metalean.Nonempty.block⟩
  else KleeneReal.dataBlock? n

end NaturalModel.E4.Gen
