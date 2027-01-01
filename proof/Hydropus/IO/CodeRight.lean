import Hydropus.IO.CodeMap

/-!
# A run of the model that returns, and the user's term

`code_of_runs_word` allows that the model fails at every bound, and its conclusion does not mention the user's term. Here are the two complements.

* **`right_of_model`**: if the driver returns on the model at one choice of the bounds, then it returns on the module, and every result that it returns
  there is right. `right_of_runs`: the same for an output.
* `runs_of_fail`: if the driver fails on the model at every bound, `Runs` holds for every `Q`. So the premise of `right_of_model` is needed.
* `goodLink`: a linked side with the contracts of `NumLink`, by pure-veir's kernels. So the theorems for all `L : NumLink` are not empty.
* `pure_of_B`: one evaluation by the kernel gives the λpure program of a source at all options.
* **`user_of_runs`**: the user's term at `x` is `g x` by definition and no other number, for each `x` at which the prepared source has a number.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink PureVeir.Proof.Loop PureVeir.Proof.Ren
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt)
open Middle.Inline.Big (NumLink)
open PureVeir.Proof.Mpn (KernelRuns kernelNames kernelOracle)
open Erasure (EnvView)
open Middle.FrontProg.Inst (cfgK)
open NaturalModel.E4.Gen.Mach (classP KernelFun)

namespace Hydropus.IO

universe u

/-! ## One run of the model that returns -/

section
variable {β : Type} {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {d : CallOracle → MemoryState → Interp β}

/-- **One run of the model that returns, at any bounds, excludes the second case of `Runs`** for this start memory and this linked side: the driver returns
on the module, and every result that it returns there has `Q`. -/
theorem right_of_model_from {Q : MemoryState → β → Prop} (H : Runs r ds C q d Q) {L : NumLink} {μ : MemoryState}
    (hμ : Middle.Inline.FromStart (q.M L.rt) μ) {F fi fuel lv : Nat} {x : β} (h : d (model r ds C q L F fi fuel lv) μ = .ok x) :
    (∃ res, d (interpretSym (q.M L.rt)) μ = .ok res) ∧ ∀ res, d (interpretSym (q.M L.rt)) μ = .ok res → Q μ res := by
  rcases H L μ hμ with ⟨res, h1, h2⟩ | h1
  · exact ⟨⟨res, h1⟩, fun res' h' => by rw [h1] at h'; cases h'; exact h2⟩
  · obtain ⟨op, e⟩ := h1 F fi fuel lv
    rw [h] at e; cases e

/-- `right_of_model_from` for VeIR's own start memory with the heap limit `l`. -/
theorem right_of_model {Q : MemoryState → β → Prop} (H : Runs r ds C q d Q) {l : Nat} {L : NumLink} {F fi fuel lv : Nat} {x : β}
    (h : d (model r ds C q L F fi fuel lv) (q.m₀ L.rt l) = .ok x) :
    (∃ res, d (interpretSym (q.M L.rt)) (q.m₀ L.rt l) = .ok res) ∧
      ∀ res, d (interpretSym (q.M L.rt)) (q.m₀ L.rt l) = .ok res → Q (q.m₀ L.rt l) res :=
  right_of_model_from H (.own _ l) h

/-- If the driver fails on the model at every bound, `Runs` holds for every `Q`, also for a false one. -/
theorem runs_of_fail (Q : MemoryState → β → Prop)
    (h : ∀ (L : NumLink) (μ : MemoryState), Middle.Inline.FromStart (q.M L.rt) μ → ∀ F fi fuel lv, ∃ op, d (model r ds C q L F fi fuel lv) μ = .fail op) :
    Runs r ds C q d Q :=
  fun L μ hμ => .inr (h L μ hμ)

/-- **`right_of_model` for an output**: `C` and `q` are the module that `emit` built, and `o.text` is its text. -/
theorem right_of_runs {c : Config} {o : Output} {Q : MemoryState → β → Prop} (H : o.Runs c d Q) (hq : c.route.emitBig o.pure = some (C, q)) :
    o.text = q.C.module.print ∧ ∀ (l : Nat) (L : NumLink) (F fi fuel lv : Nat) (x : β),
      d (model c.route o.pure C q L F fi fuel lv) (q.m₀ L.rt l) = .ok x →
        (∃ res, d (interpretSym (q.M L.rt)) (q.m₀ L.rt l) = .ok res) ∧
          ∀ res, d (interpretSym (q.M L.rt)) (q.m₀ L.rt l) = .ok res → Q (q.m₀ L.rt l) res := by
  obtain ⟨C', q', h1, h2, h3⟩ := H
  rw [hq] at h1
  cases h1
  exact ⟨h2, fun _ _ _ _ _ _ _ h => right_of_model h3 h⟩
end

/-! ## A linked side -/

/-- The linked side with the two allocators of the model and the kernels `K`. -/
def extOf (K : CallOracle) : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) := fun s =>
  if s = sym "pg_alloc" then some pgAlloc else if s = sym "pg_free" then some pgFreeModel
  else if s = sym "pg_num_alloc" then some pgAlloc else if s = sym "pg_num_free" then some pgFreeModel else some (K s)

/-- Kernels with the contracts `KernelRuns` give a `NumLink`. -/
def linkOf (K : CallOracle) (h : KernelRuns K) : NumLink where
  ext := extOf K
  alloc := by simp [extOf]
  free := by unfold extOf; rw [ite_eq_right (by decide), ite_eq_left rfl]
  numAlloc := by unfold extOf; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  numFree := by unfold extOf; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  kernels := K
  runs := h
  linked := by
    intro n hn
    unfold extOf
    simp only [kernelNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- **There is a `NumLink`**: that of pure-veir's kernels. -/
noncomputable def goodLink : NumLink := linkOf kernelOracle Mpn.kernelOracle_models.runs

/-! ## The program that `kernelPure` gives -/

/-- `kernelPure` accepts the source without the optional λ□ passes. The kernel of Lean evaluates this for small programs. With the passes it does not:
their guard (`Middle.Red.pathsOK`) runs the optimiser, whose functions are `partial`. -/
def pureB (s : Middle.FrontProg.Closed.FrontSrc) : Bool := match kernelPure .off s with
  | .ok _ => true
  | .error _ => false

/-- **What `kernelPure` accepts without the optional λ□ passes it accepts with every choice of them**, since a pass that a later step refuses is left
out. So the premise `hp` of `code_of_runs_word` holds for some `ds`, at all options. -/
theorem pure_of_B {s : Middle.FrontProg.Closed.FrontSrc} (h : pureB s = true) (b : Middle.Red.BoxOpts) : ∃ ds, kernelPure b s = .ok ds := by
  unfold pureB at h
  split at h
  case h_2 => cases h
  rename_i ds hds
  have h1 := kernelPure_ok hds
  unfold Middle.Word.runKS at h1
  split at h1
  case h_2 => cases h1
  rename_i L hL
  split at h1
  case h_2 => cases h1
  rename_i ds' hds'
  obtain ⟨d, hd⟩ := Middle.ComposeK.tailK4_accepts b hds'
  refine ⟨d, ?_⟩
  unfold kernelPure Middle.Word.runKS
  simp only [hL, hd]

/-! ## The user's term -/

/-- An observation has at most one value in λpure. -/
theorem pureObs_det {P : LcnfProof.Impure.IProg} {a : Obs} {v w : LcnfProof.Impure.IVal} (h : PureObs P a v) (h' : PureObs P a w) : v = w := by
  induction h generalizing w with
  | @main k v h =>
    cases h' with
    | @main k' _ h' =>
      have e := (LcnfProof.Impure.evalDecl_mono h (Nat.le_max_left k k')).symm.trans (LcnfProof.Impure.evalDecl_mono h' (Nat.le_max_right k k'))
      cases e; rfl
  | num => cases h'; rfl
  | @app f x vf vx k v _ _ h ih1 ih2 =>
    cases h' with
    | @app _ _ vf' vx' k' _ h1 h2 h' =>
      cases ih1 h1
      cases ih2 h2
      have e := (LcnfProof.Impure.applyVal_mono h (Nat.le_max_left k k')).symm.trans (LcnfProof.Impure.applyVal_mono h' (Nat.le_max_right k k'))
      cases e; rfl

/-- **The number of the user's term.** `p` is the user's program and `p'` the prepared one. If `p'` has the number `n` at `x` by the evaluation of
`input_correct` (`SrcNum`), then `n` is `g x`, and the user's term at `x` is `g x` by definition and no other number (`OnlyNum p`). That `p'` has a
number at `x` is a premise here; `numsB` computes it for given inputs (`Programs`). `hpl` is computed: the prepared main term is no constructor,
`casesOn`, recursor or quotient function. The other premises are among those of `code_of_runs_word`. -/
theorem user_of_runs {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {b : Middle.Red.BoxOpts}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) (hpl : plainB u.src = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClassFun k ns v u.src = true)
    (hp : kernelPure b u.src = .ok ds) {g : ℕ → ℕ} (hr : RunsAt (classP v ns) u.src.e g) :
    ∃ p p', Programs fuel u p p' ∧ ∀ x n, SrcNum p' (.app .main (.num x)) n → n = g x ∧ OnlyNum p (.app .main (.num x)) (g x) := by
  obtain ⟨p, p', hP, -, H⟩ := front_num hcfg h hpl hp
  obtain ⟨f, hf, -, hn⟩ := pure_total hm hi hcfg h hcl hp
  refine ⟨p, p', hP, fun x n hx => ?_⟩
  obtain ⟨h1, h2⟩ := H _ _ hx
  have e := pureObs_det h2 (hn x)
  injection e with e
  have e' : n = g x := e.trans (kernelFun_eq hf hr x).symm
  exact ⟨e', e' ▸ h1⟩

end Hydropus.IO
