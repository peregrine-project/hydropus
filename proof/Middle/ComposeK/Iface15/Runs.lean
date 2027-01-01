import EraseProof.Machine.NV.Front
import Middle.ComposeK.FinalLE
import Middle.FrontProg.Closed.FrontCheck

/-!
# The run of the compiler that the compiler theorems assume

The compiler theorems at concrete programs (`lean_veir_k12d`, `lean_veir_recS`, `lean_veir_cases`) assume
`compileK4E n₀ p = .ok ds`, `emitCompileN ds = .ok q`, `EmitRes l q` and `ParsedOK q`. This file is about
the first assumption. `runKE n₀ s` is the compiler `compileK4E` as a function of a front source `s`.
`compileK4E_of_run`: if `runKE n₀ s` succeeds, `compileK4E` succeeds with the same result at every front
program with the view, configuration and main term of `s`.

The last three assumptions go through VeIR's parser, a `partial` function that the kernel does not
reduce; nothing is proved about them here.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.Machine.NV

namespace Middle.ComposeK.Iface15

open Middle.EtaOps

/-- The compiler `compileK4E` on the view, the configuration and the main term of a source, with the optional λ□ passes `o`
(without `o` none). -/
def runKE (n₀ : Nat) (s : FrontSrc) (o : Middle.Red.BoxOpts := .off) : Option (Array (Decl .impure)) :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L =>
    match (tailK4 n₀ o).compile (etaOps L) with
    | .ok ds => some ds
    | .error _ => none
  | .error _ => none

/-- **`runKE` is `compileK4E`** at a program with the source's view, configuration and main term. -/
theorem compileK4E_of_run {n₀ : Nat} {o : Middle.Red.BoxOpts} {s : FrontSrc} {p : FrontProg} (hv : p.view = s.view)
    (hc : p.cfg = s.cfg) (he : p.e = s.e) (h : (runKE n₀ s o).isSome = true) :
    ∃ ds, runKE n₀ s o = some ds ∧ compileK4E n₀ p o = .ok ds := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 h
  refine ⟨ds, hds, ?_⟩
  unfold runKE at hds
  split at hds
  · rename_i L hL
    split at hds
    · rename_i ds' hds'
      cases hds
      refine compileComp_ok.mpr ⟨etaOps L, compileComp_ok.mpr ⟨L, ?_, rfl⟩, hds'⟩
      rw [frontM_eq, hv, hc, he, hL]
    · cases hds
  · cases hds

end Middle.ComposeK.Iface15
