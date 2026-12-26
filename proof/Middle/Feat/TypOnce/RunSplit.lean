import Middle.ComposeK.Iface15.Runs
import Middle.Feat.TypOnce.NamesCode
import NaturalModel.Norm.Norm2WhnfX

/-!
# The compilation of a program in separate kernel evaluations

`runKE n₀ s` evaluates K1, the expansion of the operations, the λ□ passes, the guards, pass B and the
λpure passes in one kernel evaluation. `runKE_of_parts` cuts it at two λ□ programs `L₁` (after K1 and the
expansion) and `L₂` (after the λ□ passes); `runBack_of` cuts the checks after pass B in three, and the name
condition is checked on number codes (`NamesCode.lean`). So the parts are separate modules. The literals
`L₁`, `L₂`, the names and the codes are computed by `val_lit`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface15 Middle.EtaOps
open Middle.FrontProg.Closed
open Middle.M4 Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

namespace Middle.Feat.TypOnce

/-- K1 and the expansion of the operations. -/
def runFront (s : FrontSrc) : Option LProg :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L => some (etaOps L)
  | .error _ => none

/-- K1 alone. -/
def runK1 (s : FrontSrc) : Option LProg :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L => some L
  | .error _ => none

/-- `runFront` from K1 and the expansion, apart. -/
theorem runFront_of {s : FrontSrc} {L₀ L₁ : LProg} (h : runK1 s = some L₀) (h' : etaOps L₀ = L₁) :
    runFront s = some L₁ := by
  unfold runK1 at h
  unfold runFront
  rcases hL : frontMDOf s.view s.cfg s.e with e | L
  · rw [hL] at h; cases h
  · rw [hL] at h
    cases h
    exact congrArg some h'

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
  noSelfCallDs3 ds && noBadCallDs (d1 ds) && decide (chainNames ds = N) &&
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

/-- **`runKE` succeeds when its parts do**: K1 with the expansion, the λ□ passes, the guard of pass B,
pass B with the chain guard. -/
theorem runKE_of_parts {n₀ : Nat} {s : FrontSrc} {L₁ L₂ : LProg} (h₁ : runFront s = some L₁)
    (h₂ : Middle.M4.m4Prog n₀ L₁ = some L₂) (hg : LcnfProof.PassB.N.WfB.wfE3B L₂ = true)
    (hb : runBack L₂ = true) : (runKE n₀ s).isSome = true := by
  unfold runFront at h₁
  unfold runBack runB1 at hb
  rcases hL : frontMDOf s.view s.cfg s.e with e | L
  · rw [hL] at h₁; cases h₁
  · rw [hL] at h₁
    cases h₁
    rcases hp : passBCompile L₂ with e | ds
    · rw [hp] at hb; cases hb
    · rw [hp] at hb
      have ht : (tailK4 n₀).compile (etaOps L) = .ok (Middle.M4.m4Ds ds) := by
        refine PassI.comp_compile_ok.mpr ⟨ds, PassI.comp_compile_ok.mpr ⟨ds,
          PassI.comp_compile_ok.mpr ⟨L₂, PassI.comp_compile_ok.mpr ⟨L₂, ?_, ?_⟩, hp⟩, ?_⟩, rfl⟩
        · show lboxCompile n₀ (etaOps L) = .ok L₂
          unfold lboxCompile
          rw [h₂]
        · show LcnfProof.PassB.N.WfB.guardCompile L₂ = .ok L₂
          simp [LcnfProof.PassB.N.WfB.guardCompile, hg]
        · show chainGuardCompile ds = .ok ds
          have hb' : chainChecksB ds = true := hb
          simp [chainGuardCompile, hb']
      unfold runKE
      rw [hL]
      simp only [ht, Option.isSome_some]

end Middle.Feat.TypOnce
