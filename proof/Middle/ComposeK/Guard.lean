import LcnfProof.PassBN.WPipe3
import Middle.M4.WfPassB

/-!
# The chain guard before P1–P5

`Middle.M4.purePassC3` (P1–P5 with the general P3) has the precondition `PureChainPre3`:
`WfPure`, the store conjuncts, `constObjDs` of P4's output and the five decidable checks
`PureChainChecks3`. The store conjuncts and `constObjDs` hold for pass B's output on every `WfLBE3`
program (`noStore_chain_passB`, `constObj_chain_passB`). The five checks are evaluated by a compile
stage, the guard.

* `passBPass3S : PassI LBoxN PureN`: pass B (`passBPass3`) with the postcondition strengthened to
  `PassBPost3`: `WfPure`, `noStoreDs` of the output and `constObjDs` of P4's output, all proved;
* `chainChecksB`: the Boolean form of `PureChainChecks3`, with soundness `pureChainChecks3_of_B`;
* `chainGuard : PassI PureN PureN`: the identity on λpure programs that fails unless
  `chainChecksB` holds; `pre := PassBPost3`, `post := PureChainPre3`, so that the post of the
  guard is the pre of `purePassC3` and the post of `passBPass3S` the pre of the guard.

Counterpart: none in CertiRocq (its passes have no failing validation between them); the
guard is a translation validation stage in the sense of CompCert's validated passes
(`check_function` in CompCert's `Allocation`), whose soundness is `wf` of the guard.
-/

open Lean Lean.Compiler.LCNF
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open Middle.M4 Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

namespace Middle.ComposeK

/-! ## Pass B with the proved store and type conjuncts in its postcondition -/

/-- The postcondition of pass B used before the chain guard: `WfPure`, no store in the output,
and P4's output declares the selected constants with an object type. -/
def PassBPost3 (ds : Array (Decl .impure)) : Prop :=
  WfPure ds ∧ noStoreDs ds = true ∧ constObjDs (d4 ds) = true

/-- **Pass B with the postcondition `PassBPost3`** (`passBPass3` with the conjuncts of
`noStore_chain_passB` and `constObj_chain_passB` added to `post`). Counterpart: CertiRocq's
`correct_rel` with a stronger `Post` (`LambdaANF/toplevel_theorems.v:884`). -/
def passBPass3S : PassI LBoxN PureN where
  Err := LcnfProof.PassB.N.WfB.Callee.passBPass3.Err
  compile := LcnfProof.PassB.N.WfB.Callee.passBPass3.compile
  pre := LcnfProof.PassB.N.WfB.WfLBE3
  post := PassBPost3
  Rel := LcnfProof.PassB.N.WfB.Callee.passBPass3.Rel
  wf := by
    intro p q hp hq
    refine ⟨LcnfProof.PassB.N.WfB.Callee.passBPass3.wf hp hq, ?_⟩
    obtain ⟨out, e, rfl⟩ := LcnfProof.PassB.N.WfB.passBCompile_ok hq
    exact ⟨(noStore_chain_passB hp e).1, constObj_chain_passB hp e⟩
  correct := fun hp hq hv => LcnfProof.PassB.N.WfB.Callee.passBPass3.correct hp hq hv

theorem passBPass3S_compile : passBPass3S.compile = passBCompile := rfl

/-! ## The chain checks as a Boolean function -/

/-- The Boolean form of `PureChainChecks3`. -/
def chainChecksB (ds : Array (Decl .impure)) : Bool :=
  noSelfCallDs3 ds && noBadCallDs3 (d1 ds) && p3CondB (d2 ds) && deadOKDs (d3 ds) &&
    arityGDs (d4 ds)

/-- Soundness of `chainChecksB`. -/
theorem pureChainChecks3_of_B {ds : Array (Decl .impure)} (h : chainChecksB ds = true) :
    PureChainChecks3 ds := by
  simp only [chainChecksB, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Completeness of `chainChecksB`. -/
theorem chainChecksB_of {ds : Array (Decl .impure)} (h : PureChainChecks3 ds) :
    chainChecksB ds = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [chainChecksB, h1, h2, h3, h4, h5]

instance (ds : Array (Decl .impure)) : Decidable (PureChainChecks3 ds) :=
  decidable_of_iff (chainChecksB ds = true) ⟨pureChainChecks3_of_B, chainChecksB_of⟩

/-! ## The guard -/

/-- The guard: the identity on λpure programs that pass `chainChecksB`, an error otherwise. -/
def chainGuardCompile (ds : Array (Decl .impure)) : Except Unit (Array (Decl .impure)) :=
  if chainChecksB ds then .ok ds else .error ()

theorem chainGuardCompile_ok {ds ds' : Array (Decl .impure)}
    (h : chainGuardCompile ds = .ok ds') : chainChecksB ds = true ∧ ds' = ds := by
  unfold chainGuardCompile at h
  by_cases hb : chainChecksB ds = true
  · simp only [hb, ↓reduceIte, Except.ok.injEq] at h
    exact ⟨hb, h.symm⟩
  · simp [hb] at h

/-- **The chain guard** as a pass with invariants: `pre := PassBPost3`, `post := PureChainPre3`
(the precondition of `purePassC3`), the identity relation. -/
def chainGuard : PassI PureN PureN where
  Err := Unit
  compile := chainGuardCompile
  pre := PassBPost3
  post := PureChainPre3
  Rel _ n m := m = n
  wf := by
    intro ds ds' hp hq
    obtain ⟨hb, rfl⟩ := chainGuardCompile_ok hq
    exact ⟨hp.1, pureChainConds3_of_checks hp.2.1 hp.2.2 (pureChainChecks3_of_B hb)⟩
  correct := by
    intro ds ds' n _ hq hv
    obtain ⟨-, rfl⟩ := chainGuardCompile_ok hq
    exact ⟨n, hv, rfl⟩

/-- The side condition of `passBPass3S ≫ chainGuard`. -/
theorem passB_chainGuard_side : ∀ q, passBPass3S.post q → chainGuard.pre q := fun _ h => h

/-- The side condition of `chainGuard ≫ purePassC3`: the post of the guard is the pre of
`purePassC3`. -/
theorem chainGuard_pure_side : ∀ q, chainGuard.post q → purePassC3.pre q := fun _ h => h

end Middle.ComposeK
