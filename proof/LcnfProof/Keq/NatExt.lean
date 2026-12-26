import LcnfProof.Keq.SuccExt
import LcnfProof.Keq.SimVar

/-!
# The `Nat` builtins without the 63-bit bound

A step towards the builtins of `Nat` in the simulation. The
program of `#erase_lcnf` (`progOfComps`) runs the builtins of `natPrims63`, stuck on a result of
`2 ^ 63` or more; a simulation rule for `Nat.add` needs a builtin that always returns on numbers.
`Prog.withNat P` is `P` with the unbounded builtins (`natPrims false`) and the unbounded successor.
A successful run of `progOfComps` is a run of `(progOfComps …).withNat` with the same value
(`withNat_ext`, through `ext_sound`), as for `Prog.withSucc` (`SuccExt.lean`); its successor is the
one of `withSucc` (`withNat_succOK`), and its `Nat.add` adds (`withNat_add`, `withNat_addOK`).
-/

open Lean Lean.Compiler.LCNF Erasure.FromLCNF

namespace LcnfProof.Keq

open LcnfProof.Sim

/-- The unbounded builtins of `Nat`, with the unbounded successor. -/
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

/-- **A run of the program of `#erase_lcnf` is a run of the program with the unbounded builtins.** -/
theorem withNat_ext (F : Name → Option ConstantInfo) (comps : List Component) :
    PrimExt (progOfComps F comps) (progOfComps F comps).withNat where
  decl := rfl
  ctor := rfl
  prim c ar g hc := by
    have hc' : natPrims63 c = some (ar, g) := hc
    by_cases hs : (c == ``Nat.succ) = true
    · have hs' : c = ``Nat.succ := by simpa using hs
      subst hs'
      simp only [natPrims63, beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      refine ⟨succInf, by simp [LcnfProof.Prog.withNat, natPrimsInf], ?_⟩
      intro vs r hr
      match vs, hr with
      | [.nat a], hr =>
        simp only at hr
        split at hr
        · cases hr; rfl
        · cases hr
    · simp only [natPrims63, hs, Bool.false_eq_true, ite_false] at hc'
      obtain ⟨⟨ar', f⟩, hf, heq⟩ := Option.map_eq_some_iff.mp hc'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨f, by simp [LcnfProof.Prog.withNat, natPrimsInf, hs, hf], ?_⟩
      intro vs r hr
      simp only at hr
      cases hfv : f vs with
      | none => rw [hfv] at hr; cases hr
      | some v =>
        rw [hfv] at hr
        simp only [Option.bind_some] at hr
        split at hr
        · cases hr; rfl
        · cases hr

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
