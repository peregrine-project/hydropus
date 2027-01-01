import LcnfProof.Keq.SuccExt
import LcnfProof.Keq.SimVar

/-!
# The `Nat` builtins of any program

`Prog.withNat P` is `P` with the builtins of `Nat` (`natPrims false`) and the successor. The program of `#erase_lcnf` has them already
(`progOfComps_withNat`), and it is an extension of any program whose builtins it extends
(`withNat_ext`, through `ext_sound`), as `Prog.withSucc` (`SuccExt.lean`); its successor is the
one of `withSucc` (`withNat_succOK`), and its `Nat.add` adds (`withNat_add`, `withNat_addOK`).
-/

open Lean Lean.Compiler.LCNF Erasure.FromLCNF

namespace LcnfProof.Keq

open LcnfProof.Sim

/-- The builtins of `Nat`, with the successor (`natPrimsS`). -/
def natPrimsInf (c : Name) : Option (Nat × (List Val → Option Val)) :=
  if c == ``Nat.succ then some (1, succInf) else natPrims false c

/-- `P` with the unbounded builtins. -/
def _root_.LcnfProof.Prog.withNat (P : Prog) : Prog := { P with prim? := natPrimsInf }

/-- Extensions compose. -/
theorem PrimExt.trans {P Q R : Prog} (h1 : PrimExt P Q) (h2 : PrimExt Q R) : PrimExt P R where
  decl := h2.decl.trans h1.decl
  ctor := h2.ctor.trans h1.ctor
  prim c ar g hc := by
    obtain ⟨g', h', hg'⟩ := h1.prim c ar g hc
    obtain ⟨g'', h'', hg''⟩ := h2.prim c ar g' h'
    exact ⟨g'', h'', fun vs r h => hg'' vs r (hg' vs r h)⟩

/-- **The program of `#erase_lcnf` has the builtins of `withNat`.** -/
theorem progOfComps_withNat (F : Name → Option ConstantInfo) (comps : List Component) :
    (progOfComps F comps).withNat = progOfComps F comps := rfl

/-- **A run of the program of `#erase_lcnf` is a run of the program with the builtins of `withNat`.** -/
theorem withNat_ext (F : Name → Option ConstantInfo) (comps : List Component) :
    PrimExt (progOfComps F comps) (progOfComps F comps).withNat where
  decl := rfl
  ctor := rfl
  prim _ _ g hc := ⟨g, hc, fun _ _ h => h⟩

/-- The successor of `withNat` always returns, when `Nat.succ` is neither a constructor nor a
declaration of the program. -/
theorem withNat_succOK {P : Prog} (hc : P.ctor? ``Nat.succ = none)
    (hd : P.decl? ``Nat.succ = none) : SuccOK P.withNat := by
  intro n
  refine ⟨2, ?_⟩
  simp [constApp, Prog.withNat, natPrimsInf, hc, hd, applyVal, succInf, Res.ofOption, bind,
    Res.bind]

/-- **`Nat.add` of `withNat` adds**, when it is neither a constructor nor a declaration. -/
theorem withNat_add {P : Prog} (hc : P.ctor? ``Nat.add = none) (hd : P.decl? ``Nat.add = none)
    (a b : Nat) : ∃ k, constApp P.withNat k ``Nat.add [.nat a, .nat b] = .ok (.nat (a + b)) := by
  refine ⟨2, ?_⟩
  simp [constApp, Prog.withNat, natPrimsInf, hc, hd, applyVal, natPrims, nat2, Res.ofOption, bind,
    Res.bind]

/-- `withNat` meets the premise `AddOK` of `VConv.natAdd`. -/
theorem withNat_addOK {P : Prog} (hc : P.ctor? ``Nat.add = none) (hd : P.decl? ``Nat.add = none) :
    AddOK P.withNat :=
  fun m n => withNat_add hc hd m n

end LcnfProof.Keq
