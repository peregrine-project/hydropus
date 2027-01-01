import Middle.ComposeK.Guard
import Middle.M4.WfChain3
import Middle.Feat.TypOnce.NamesCode

/-!
# Pass B and the chain guard, for separate kernel evaluations

The checks after pass B in three parts, and the name condition on number codes (`NamesCode.lean`). They are apart from
`RunSplit.lean`, so that these evaluations do not import the composed compiler.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Middle.ComposeK
open Middle.M4 Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

namespace Middle.Feat.TypOnce

/-- Pass B succeeds and its output satisfies `f`. -/
def runB1 (f : Array (Decl .impure) → Bool) (L : LProg) : Bool :=
  match passBCompile L with
  | .ok ds => f ds
  | .error _ => false

/-- Pass B and the chain guard. -/
def runBack (L : LProg) : Bool := runB1 chainChecksB L

/-- The names that P3's name condition checks. -/
def chainNames (ds : Array (Decl .impure)) : List Name :=
  (E2E.NatW.wrapDs (d2 ds) ++ Uncurry.WfS.specNameDs (d2 ds)).map (·.name)

/-- `chainNames` of the output of pass B. -/
def runNames (L : LProg) : Option (List Name) :=
  match passBCompile L with
  | .ok ds => some (chainNames ds)
  | .error _ => none

/-- The first two conditions of the chain guard and the first two of P3's condition `p3CondB`; the names
condition as an equation with a list of names, which is checked apart (`namesC`). The names inside the
declarations are unevaluated terms, which the pairwise comparison would evaluate again each time. -/
def chainA (N : List Name) (ds : Array (Decl .impure)) : Bool :=
  noSelfCallDs3 ds && noBadCallDs3 (d1 ds) && decide (chainNames ds = N) &&
    (d2 ds).toList.all (Uncurry.WfC.selfOKS (PU (d2 ds)) (Uncurry.stabOfP PB true (d2 ds)))

/-- The last two conditions of P3's condition `p3CondB`. -/
def chainC (ds : Array (Decl .impure)) : Bool :=
  (Uncurry.specDecls (PU (d2 ds)) (Uncurry.stabOfP PB true (d2 ds))).all
      (Uncurry.WfC.selfOKS2 (PU (d2 ds)) (Uncurry.stabOfP PB true (d2 ds))) &&
    Uncurry.WfC.specLoopB (d2 ds)

/-- The last two conditions of the chain guard. -/
def chainB (ds : Array (Decl .impure)) : Bool := deadOKDs (d3 ds) && arityGDs (d4 ds)

/-- **The chain guard from its parts**: the codes of the names, and three evaluations. -/
theorem runBack_of {L : LProg} {N : List Name} {M : Nat} {A : List Nat} (hN : codes N = A)
    (hc : namesC M A = true) (hA : runB1 (chainA N) L = true) (hC : runB1 chainC L = true)
    (hB : runB1 chainB L = true) : runBack L = true := by
  unfold runBack
  unfold runB1 at hA hB hC ⊢
  rcases hp : passBCompile L with e | ds
  · rw [hp] at hA; cases hA
  · rw [hp] at hA hB hC
    have hA' : chainA N ds = true := hA
    have hB' : chainB ds = true := hB
    have hC' : chainC ds = true := hC
    show chainChecksB ds = true
    simp only [chainA, chainB, chainC, Bool.and_eq_true, decide_eq_true_eq] at hA' hB' hC'
    have hS : Uncurry.WfS.specNamesB (d2 ds) = true := by
      unfold Uncurry.WfS.specNamesB
      have e : (E2E.NatW.wrapDs (d2 ds) ++ Uncurry.WfS.specNameDs (d2 ds)).map
          (fun d => Middle.Known.Wf.nmDecl d.name) = N.map Middle.Known.Wf.nmDecl := by
        rw [← hA'.1.2, chainNames, List.map_map]
        rfl
      rw [Middle.Known.Wf.namesP2_nm, e]
      exact namesP2_of_codes hN hc
    simp only [chainChecksB, p3CondB, Bool.and_eq_true]
    exact ⟨⟨⟨hA'.1.1, ⟨⟨hS, hA'.2⟩, hC'.1⟩, hC'.2⟩, hB'.1⟩, hB'.2⟩

end Middle.Feat.TypOnce
