import EraseProof.MachineEnv.DivM0
import Middle.FrontProg.EnvLit.CGen

/-!
# The environment of a program, generated in runs

The kernel's generation of the environment of a program with `<` or `≤` in one run needs more than 12 GB (148 declarations
at `ltIf`). Here it is cut into runs of `n` items each, with a checkpoint literal between two runs, by the
lemmas of `EraseProof/MachineEnv/DivM0.lean`.

* `restN n k P`: the program `P` without its newest `k * n` items; `OkAt P L`: the generation on `P`
  succeeds, with the data of the literal `L`;
* `#ckpt_base`, `#ckpt_step`: one run each;
* `MainAt`: the checks of `frontGen` beside the generation.

The modules with the runs (`Env*/Lits`, `Env*/Gen…`) import only this file and their program. It imports neither the checks of
the operations (`CkptOps.lean`) nor the compiler (`Ckpt.lean`), so a change there does not build the runs again.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.MachineEnv.DivM
open EraseProof.ProgModel.Gen
open Metalean (EnvWF Env Sigs)

namespace Middle.ComposeK.Iface18

/-! ## Runs -/

/-- The newest `n` items of `P` and the older rest. -/
def cutN (n : Nat) (P : List ConstantInfo) : List Item × List ConstantInfo :=
  match takeItems n P with
  | some ⟨x, _⟩ => x
  | none => (List.nil, P)

theorem cutN_eq (n : Nat) (P : List ConstantInfo) : itemsOn (cutN n P).2 (cutN n P).1 = P := by
  unfold cutN
  split
  · rename_i x hx _
    exact hx
  · rfl

/-- `P` without its newest `k * n` items. -/
def restN (n : Nat) : Nat → List ConstantInfo → List ConstantInfo
  | 0, P => P
  | k + 1, P => (cutN n (restN n k P)).2

/-- The generation of the environment succeeds on `P`, with the data of `L`. -/
def OkAt (P : List ConstantInfo) (L : CLit) : Prop :=
  ∃ g : GEnv P, buildEnv 300 300 P.length P = .ok g ∧ cMatch g L = true

theorem OkAt.props {P : List ConstantInfo} {L : CLit} (h : OkAt P L) :
    ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E := by
  obtain ⟨g, -, hm⟩ := h
  exact cLit_props hm

theorem okAt_base {P : List ConstantInfo} {L : CLit}
    (h : (buildEnv 300 300 P.length P).map (cMatch · L) = .ok true) : OkAt P L :=
  except_map_ok h

/-- **One run**: from the literal `L₀` of the older rest over the newest `n` items. The run is the last
premise: its allocations count against the heartbeats of what is elaborated after it. -/
theorem okAt_step {P : List ConstantInfo} {n : Nat} {L₀ L : CLit} (h₀ : OkAt (cutN n P).2 L₀)
    (hf : (cutN n P).1.length + (cutN n P).2.length ≤ P.length)
    (hr : (buildOnItems 300 300 (L₀.genv h₀.props) (cutN n P).1).map (cMatch · L) = .ok true) :
    OkAt P L := by
  have hp := h₀.props
  have hr' : (buildOnItems 300 300 (L₀.genv hp) (cutN n P).1).map (cMatch · L) = .ok true := hr
  obtain ⟨g, hA, hm⟩ := h₀
  obtain ⟨g', hB, hm'⟩ := checkpoint_step hA hm hp hr'
  have hB' := buildEnv_fuel_le hf hB
  revert g'
  rw [cutN_eq]
  intro g' _ hm' hB'
  exact ⟨g', hB', hm'⟩

/-- `#ckpt_lit L : s, n, k`: the literal `L` of `restN n k s.P`. A command of its own, as the compiled run
counts against the heartbeats of the command it is in. -/
macro "#ckpt_lit " L:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(#clit $L := clitRun 300 300 (restN $n $k (FrontSrc.P $s)).length (restN $n $k (FrontSrc.P $s)) over
      sigsOf (restN $n $k (FrontSrc.P $s)).length (restN $n $k (FrontSrc.P $s)))

/-- `#ckpt_base L h : s, n, k`: the theorem `h : OkAt (restN n k s.P) L`, in one run. -/
macro "#ckpt_base " L:ident hL:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(theorem $hL : OkAt (restN $n $k (FrontSrc.P $s)) $L := okAt_base (by decide +kernel))

/-- `#ckpt_step L h from L₀ h₀ : s, n, k`: the theorem `h : OkAt (restN n k s.P) L`, by a run from the
literal `L₀` of `restN n (k + 1) s.P`. -/
macro "#ckpt_step " L:ident hL:ident " from " L₀:ident h₀:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(theorem $hL : OkAt (restN $n $k (FrontSrc.P $s)) $L :=
      okAt_step (n := $n) (L₀ := $L₀) $h₀ (by decide +kernel) (by decide +kernel))

/-! ## The checks of `frontGen` on the last literal -/

/-- The conditions of `frontGen` beside the generation of the environment. -/
structure MainAt (s : FrontSrc) (L : CLit) (hE : EnvWF L.E) : Prop where
  names : viewNamesB s.view s.names = true
  pre : (preDefsCheck 300 300 L.E L.B hE s.view s.cfg s.P).toBool = true
  main : mainB 300 300 L.E L.B hE s.e = true

end Middle.ComposeK.Iface18
