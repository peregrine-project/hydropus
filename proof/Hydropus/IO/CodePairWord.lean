import Hydropus.IO.CodePair
import Hydropus.IO.CodeWordParts
import NaturalModel.Er.Gen.MachProgPair

/-!
# The emitted code of `F : (Nat → Nat) → Nat → Nat` at a function of the same module, for all inputs

`code_of_runs_word` for the selector of `CodePair.lean`, whose value at 0 is `F` and at 1 is `h`. No premise says that the program has values.

* `inClassPair`: the class for a selector; the kernel checks the types of `main 0` and `main 1`. `inClassPair_of_parts`: the check in three parts.
* `pure_pair`: the λpure program has a value at every input, from one check.
* `RunsAtPair`: the source computes `(e 0) (e 1) x` for all `x`. `kernelPair_eq`: the function of the kernel is the one that these runs give.
* **`code_of_runs_pair`**: the end theorem.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Metalean (EnvWF Env Sigs)
open NaturalModel.E4.Gen.Mach (acceptPairM pair_of_acceptPairM opsChk opsChk_snd runM_ok classP KernelPair)

namespace Hydropus.IO.Pair

universe u

/-! ## The class -/

/-- `inClassFun` for a selector. -/
def inClassPair (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool :=
  match acceptPairM (opsChk (opsKB k)) k (classP v ns) s.view s.cfg s.e with
  | .ok _ => true
  | .error _ => false

/-- `inClassPair` without the equations of the kernel operations. -/
def classRunP (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool :=
  match acceptPairM (opsChk fun g => natBindsB g.B && boolBindsB g.B) k (classP v ns) s.view s.cfg s.e with
  | .ok _ => true
  | .error _ => false

theorem inClassPair_of_parts {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : classRunP k ns v s = true)
    (h1 : classOps₁ k ns v = true) (h2 : classOps₂ k ns v = true) : inClassPair k ns v s = true := by
  unfold classOps₁ envB at h1
  unfold classOps₂ envB at h2
  unfold classRunP acceptPairM at h
  unfold inClassPair acceptPairM
  split at h1
  case h_2 => cases h1
  rename_i g hg
  rw [hg] at h h2 ⊢
  dsimp only at h h2 ⊢
  by_cases hc : opsChk (fun g => natBindsB g.B && boolBindsB g.B) g = true
  · simp only [hc, ite_true] at h
    simp only [opsChk_of_parts hc h1 h2, ite_true]
    exact h
  · grind

/-! ## From the check to λpure -/

/-- **The λpure program has a value of `(main 0) (main 1) x` at every input `x`**: that of one function `f`, which agrees with every numeral that the kernel
gives to this term (`KernelPair`). -/
theorem pure_pair {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClassPair k ns v u.src = true)
    (hp : kernelPure b u.src = .ok ds) :
    ∃ f : ℕ → ℕ, KernelPair (classP v ns) u.src.e f ∧ E2E.NatW.wcheck ds = true ∧ ∀ x, PureNum ds (obs x) (f x) := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  obtain ⟨p, hP, hv, hcf, he, hF, hM, hO⟩ := prepared_front hcfg h1
  unfold inClassPair at hcl
  split at hcl
  case h_2 => cases hcl
  rename_i q hq
  obtain ⟨⟨decls, hr⟩, f, hev, hf⟩ := pair_of_acceptPairM hm hi (fun g hg => opsChk_snd (fun h => opsK_of_B g h) hg) hq
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  have hfront : frontM p = .ok q := by
    rw [frontM_eq, hv, hcf, he]
    simp only [frontMDOf, h8, h9]
  obtain ⟨L, hL, hds⟩ := Middle.Word.compileKS_ok (Middle.Word.compileKS_of_run hv hcf he (kernelPure_ok hp))
  obtain ⟨h5, h6⟩ := Middle.Inline.Hyd.frontWf_at (s := u.src) hcfg hP hv hcf he hF hM hO h3 h4 hL
  rw [hfront] at hL
  cases hL
  exact ⟨f, hf, ((Middle.ComposeK.tailK4 _ _).wf ((Middle.Word.stageFor u.src).sound.1 _ _ (Middle.EtaOps.etaOps_wfLB_decl h5 h6) rfl) hds).wcheck,
    fun x => tail_num h5 h6 hds (hev x)⟩

/-! ## The source -/

/-- **The main term `e` computes the Lean function `g` as `(e 0) (e 1)`**: `RunsAt` for a selector. For the source of a selector of `F` and `h`, the
function `g` is `F h`. -/
structure RunsAtPair (P : List ConstantInfo) (e : Lean.Expr) (g : ℕ → ℕ) : Prop where
  check : (KleeneReal.natCtorB P ``Nat.zero 0 && KleeneReal.natCtorB P ``Nat.succ 1 && headB P e) = true
  run : ∀ k, ∃ v, KleeneReal.Runs P ((obs k).expr e) v ∧ KleeneReal.IsNum v (g k)

/-- **The function of the kernel is the one that the runs of the source give.** -/
theorem kernelPair_eq {P : List ConstantInfo} {e : Lean.Expr} {f g : ℕ → ℕ} (h : KernelPair P e f) (hr : RunsAtPair P e g) : ∀ x, g x = f x := by
  obtain ⟨ζ, E, B, η, t, henv, hE, hNat, hn, ht, hty, hu⟩ := h
  have hc := hr.check
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨cz, z1, z2, z3⟩ := KleeneReal.natCtorB_ok hc.1.1
  obtain ⟨cs, s1, s2, s3⟩ := KleeneReal.natCtorB_ok hc.1.2
  obtain ⟨b0, b1⟩ := KleeneReal.nat_names henv hNat z1 s1 z2 s2 z3 s3
  have hns : ¬ SpecialHead B e := by
    rintro ⟨c', us, b, h1, h2, h3⟩
    have hh := hc.2
    unfold headB at hh
    split at hh
    · cases h1
      obtain ⟨d, hd⟩ := KleeneReal.defnB_ok hh
      obtain ⟨ηc, hB, -⟩ := henv.lookup_def hd
      rw [hB] at h2; cases h2; cases h3
    · cases h1
    · cases hh
  -- an application has the head of its function
  have hns' : ∀ {f a : Lean.Expr}, ¬ SpecialHead B f → ¬ SpecialHead B (.app f a) := fun hf h => hf h
  intro x
  obtain ⟨v, hv, hv'⟩ := hr.run x
  have hP := KleeneReal.subEnv_self henv
  have lit : ∀ k, TrM E B .nil .nil .nil (.lit (.natVal k)) (natLitM η k) := fun k => (KleeneReal.IsNum.lit k).tr (E := E) hNat b0 b1 rfl rfl
  have ha : TrM E B .nil .nil .nil ((obs x).expr e) (.app (NaturalModel.E4.Gen.Mach.pairM η t) (natLitM η x)) :=
    .app (hns' (hns' hns)) (.app (hns' hns) (.app hns ht (lit 0)) (.app hns ht (lit 1))) (lit x)
  obtain ⟨t', h1, h2⟩ := (SrcDefeq.sound_of henv hE hP (SrcProof.proofSound henv hE hP) (hv (SrcConv E B .nil))).1 ha
    (NaturalModel.E4.Gen.Mach.app_lit_typed hn hty x)
  rw [Middle.Feat.WF.TrM.det hv'.noProj h1 (hv'.tr hNat b0 b1 rfl rfl)] at h2
  exact hu x _ h2

/-! ## The end theorem -/

/-- **The emitted code of `F : (Nat → Nat) → Nat → Nat` at a function `h` of the same module, on machine words.** The main term is a selector of `F` and
`h`, and its source computes `g`, which is `F h` (`RunsAtPair`). For every `x < 2^63`, the driver makes both closures with `main`, applies the first to the
second, and the result to the word of `x`. It gets the number `g x`, the word `box (g x)` if `g x < 2^63`, and only the objects of this number are left.
Or on the model an operation fails at every bound.

What this does not say and what it assumes is in the docstring of `code_of_runs_word`: inputs below `2^63`, only runs that return, the contracts of the
linked side, the computed premises, and the tower of cardinals. The closure `h` is compiled with `F`: the theorem says nothing
about a closure of a client. -/
theorem code_of_runs_pair {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClassPair k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    {g : ℕ → ℕ} (hr : RunsAtPair (classP v ns) u.src.e g) :
    ∀ x < 2 ^ 63, o.Runs c (fun call => runObs call (obs x)) fun m₀ res => NumFreed (g x) m₀ res ∧ (g x < 2 ^ 63 → res.2 = box (g x)) := by
  obtain ⟨f, hf, hw, hn⟩ := pure_pair hm hi hcfg h hcl hp
  obtain rfl : g = f := funext (kernelPair_eq hf hr)
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  intro x hx
  refine ⟨C, q, hq, ht, fun L μ hμ => ?_⟩
  rcases back_num (route_direct c) hk hq hl hg (obs_small hx) (dsBig_wcheck hw) (passes_num (hn x)) L μ hμ with ⟨res, h4, h5⟩ | h4
  · exact .inl ⟨res, h4, h5, box_of_freed h5⟩
  · exact .inr h4

end Hydropus.IO.Pair
