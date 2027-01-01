import Middle.M4.Passes

/-!
# What a pass on λpure has to keep: the numbers of observations

* `Hydropus.IO.Obs`: what a driver can build from the compiled closure: the closure, a number, and applications. `PureNum ds a n`: the observation `a` of the
  program `ds` is the number `n`. At the closure itself (`pureNum_main`) this is "the program returns `n`", the value of the end theorems for a term of type `Nat`.
* `Keeps ds ds'`: every number of an observation of `ds` is its number in `ds'`. This is the theorem on the value that every pass has (`Pass.keeps`).
* `SimBy R ds ds'`: a relation of values that holds for the values of `main`, is kept by applications, and relates a number to itself only. The simulation of a
  pass gives it, and then the pass keeps the numbers (`SimBy.keeps`). The part on applications holds for every closure, so also for one that only the driver applies.

The names of the observations are in the namespace of their users (`proof/Hydropus/IO`).
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP PB)

namespace Hydropus.IO

/-- What a driver can build from the compiled closure. -/
inductive Obs where
  | main
  | num (n : Nat)
  | app (f x : Obs)

/-- The value of an observation in λpure. -/
inductive PureObs (P : LcnfProof.Impure.IProg) : Obs → LcnfProof.Impure.IVal → Prop where
  | main {k v} : LcnfProof.Impure.evalDecl P k LcnfProof.PassB.mainName = .ok v → PureObs P .main v
  | num {n} : PureObs P (.num n) (.num n)
  | app {f x vf vx k v} : PureObs P f vf → PureObs P x vx →
      LcnfProof.Impure.applyVal P k vf (List.cons vx List.nil) = .ok v → PureObs P (.app f x) v

/-- **The observation `a` of the λpure program `ds` is the number `n`.** -/
def PureNum (ds : Array (Decl .impure)) (a : Obs) (n : Nat) : Prop := PureObs (LcnfProof.PassB.N.progOfDecls ds) a (.num n)

end Hydropus.IO

namespace Middle.Inline.Passes

open Hydropus.IO (Obs PureObs PureNum)

/-- The declarations of a λpure program. -/
abbrev Ds := Array (Decl .impure)

/-- The program returns the number `n`: `PureN.Eval` and `PureNL.Eval` of the end theorems. -/
abbrev Returns (ds : Ds) (n : Nat) : Prop := E2E.NatE2E.PureNL.Eval ds (.num n)

theorem pureNum_iff {ds : Ds} {n : Nat} : PureNum ds .main n ↔ Returns ds n :=
  ⟨fun h => by cases h with | main h => exact ⟨_, h⟩, fun ⟨_, h⟩ => .main h⟩

/-- The relation `R` between the values of two programs is a simulation for observations. -/
structure SimBy (R : IVal → IVal → Prop) (ds ds' : Ds) : Prop where
  main : ∀ k v, evalDecl (progP PB ds) k LcnfProof.PassB.mainName = .ok v →
    ∃ m v', evalDecl (progP PB ds') m LcnfProof.PassB.mainName = .ok v' ∧ R v v'
  app : ∀ k f f' x x' v, R f f' → R x x' → applyVal (progP PB ds) k f (List.cons x List.nil) = .ok v →
    ∃ m v', applyVal (progP PB ds') m f' (List.cons x' List.nil) = .ok v' ∧ R v v'
  num : ∀ n, R (.num n) (.num n)
  only : ∀ n v, R (.num n) v → v = .num n

/-- Every number of an observation of `ds` is its number in `ds'`. -/
def Keeps (ds ds' : Ds) : Prop := ∀ a n, PureNum ds a n → PureNum ds' a n

theorem Keeps.refl (ds : Ds) : Keeps ds ds := fun _ _ h => h

theorem Keeps.trans {d₁ d₂ d₃ : Ds} (h : Keeps d₁ d₂) (h' : Keeps d₂ d₃) : Keeps d₁ d₃ :=
  fun a n H => h' a n (h a n H)

/-- The case of the closure itself: the program returns the same number. -/
theorem Keeps.returns {ds ds' : Ds} (h : Keeps ds ds') {n : Nat} (H : Returns ds n) : Returns ds' n :=
  pureNum_iff.1 (h _ n (pureNum_iff.2 H))

theorem SimBy.keeps {R : IVal → IVal → Prop} {ds ds' : Ds} (S : SimBy R ds ds') : Keeps ds ds' := by
  have H : ∀ a v, PureObs (progP PB ds) a v → ∃ v', PureObs (progP PB ds') a v' ∧ R v v' := by
    intro a v h
    induction h with
    | main h => obtain ⟨m, v', e, hr⟩ := S.main _ _ h; exact ⟨v', .main e, hr⟩
    | num => exact ⟨_, .num, S.num _⟩
    | app _ _ h ihf ihx =>
      obtain ⟨f', hf, rf⟩ := ihf
      obtain ⟨x', hx, rx⟩ := ihx
      obtain ⟨m, v', e, hr⟩ := S.app _ _ _ _ _ _ rf rx h
      exact ⟨v', .app hf hx e, hr⟩
  intro a n h
  obtain ⟨v', h', hr⟩ := H a _ h
  obtain rfl := S.only _ _ hr
  exact h'

end Middle.Inline.Passes
