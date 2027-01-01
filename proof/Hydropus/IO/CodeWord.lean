import Hydropus.CorrectTotal
import Hydropus.IO.Open
import Middle.E2E.RealRuns
import NaturalModel.Er.Gen.MachProgFun

/-!
# The emitted code of a program `Nat → Nat`, for all inputs, on machine words

* `inClassFun`: the class of `compile_correct_total` for a main term of the type `Nat → Nat`.
* `pure_total`: the λpure program of a term of the class has a value at every input, from one check.
* `code_total`: so the emitted module gives this value at every input below `2^63`, or the model fails at every bound. No premise says that the program has
  values.
* `RunsAt`: `RunsTo` for a main term in place of a constant. `kernelFun_eq`: the function of the kernel is the one that the runs of the source give.
* **`code_of_runs_word`**: the end theorem.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Metalean (EnvWF Env Sigs)
open NaturalModel.E4.Gen.Mach (acceptFunM fun_of_acceptFunM opsChk opsChk_snd runM_ok classP KernelFun)

namespace Hydropus.IO

universe u

/-- `inClass` for a main term of the type `Nat → Nat`. -/
def inClassFun (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool :=
  match acceptFunM (opsChk (opsKB k)) k (classP v ns) s.view s.cfg s.e with
  | .ok _ => true
  | .error _ => false

/-- **The λpure program has a value at every input**: that of one function `f`, which agrees with every numeral that the kernel gives to the main term at an
input (`KernelFun`). `KernelFun` does not say that there is such a numeral. -/
theorem pure_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {b : Middle.Red.BoxOpts} {ds : Array (Decl .impure)} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClassFun k ns v u.src = true)
    (hp : kernelPure b u.src = .ok ds) :
    ∃ f : ℕ → ℕ, KernelFun (classP v ns) u.src.e f ∧ E2E.NatW.wcheck ds = true ∧ ∀ x, PureNum ds (.app .main (.num x)) (f x) := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  obtain ⟨p, hP, hv, hcf, he, hF, hM, hO⟩ := prepared_front hcfg h1
  unfold inClassFun at hcl
  split at hcl
  case h_2 => cases hcl
  rename_i q hq
  obtain ⟨⟨decls, hr⟩, f, hev, hf⟩ := fun_of_acceptFunM hm hi (fun g hg => opsChk_snd (fun h => opsK_of_B g h) hg) hq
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

/-- **The emitted code of a program `Nat → Nat` of the class, for all inputs, without a premise that the program has values.** All premises but the tower
are computations, made once and not for each input. There is a function `f` that agrees with every numeral that the kernel gives to the
source at an input (`KernelFun`, which does not say that there is one), such that at every `x < 2^63` the driver gets the number `f x` from the module, or
the model fails at every bound. -/
theorem code_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClassFun k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ f : ℕ → ℕ, KernelFun (classP v ns) u.src.e f ∧
      ∀ x < 2 ^ 63, o.Runs c (fun call => runObs call (.app .main (.num x))) (NumFreed (f x)) := by
  obtain ⟨f, hf, hw, hn⟩ := pure_total hm hi hcfg h hcl hp
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  exact ⟨f, hf, fun x hx => ⟨C, q, hq, ht, back_num (route_direct c) hk hq hl hg ⟨trivial, hx⟩
    (dsBig_wcheck hw) (passes_num (hn x))⟩⟩

/-! ## `RunsTo` as the specification -/

/-- The form of a main term: a definition, or an abstraction (the preparation gives `fun a => c a` for a recursive `c`). -/
def headB (P : List ConstantInfo) : Lean.Expr → Bool
  | .const n .nil => KleeneReal.defnB P n
  | .lam .. => true
  | _ => false

/-- **The main term `e` computes the Lean function `g`**: `RunsTo` for a main term in place of a constant. -/
structure RunsAt (P : List ConstantInfo) (e : Lean.Expr) (g : ℕ → ℕ) : Prop where
  check : (KleeneReal.natCtorB P ``Nat.zero 0 && KleeneReal.natCtorB P ``Nat.succ 1 && headB P e) = true
  run : ∀ k, ∃ v, KleeneReal.Runs P (.app e (.lit (.natVal k))) v ∧ KleeneReal.IsNum v (g k)

theorem RunsAt.of_runsTo {P : List ConstantInfo} {n : Name} {g : ℕ → ℕ} (h : KleeneReal.RunsTo P n g) : RunsAt P (.const n .nil) g :=
  ⟨h.check, h.run⟩

/-- The expansion `fun a => n a` runs as `n`. -/
theorem RunsAt.eta {P : List ConstantInfo} {n : Name} {g : ℕ → ℕ} (h : KleeneReal.RunsTo P n g) (a : Name) (A : Lean.Expr) (bi : BinderInfo) :
    RunsAt P (.lam a A (.app (.const n .nil) (.bvar 0)) bi) g := by
  have hc := h.check
  unfold KleeneReal.runsB at hc
  rw [Bool.and_eq_true] at hc
  refine ⟨by rw [hc.1]; rfl, fun k => ?_⟩
  obtain ⟨v, hv, hv'⟩ := h.run k
  exact ⟨v, fun C => .beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (.atom trivial) .lit (hv C), hv'⟩

theorem headB_ok {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) {e : Lean.Expr} (hh : headB P e = true) :
    ¬ SpecialHead B e := by
  rintro ⟨c', us, b, h1, h2, h3⟩
  unfold headB at hh
  split at hh
  · cases h1
    obtain ⟨d, hd⟩ := KleeneReal.defnB_ok hh
    obtain ⟨ηc, hB, -⟩ := henv.lookup_def hd
    rw [hB] at h2; cases h2; cases h3
  · cases h1
  · cases hh

/-- **The function of the kernel is the one that the runs of the source give.** -/
theorem kernelFun_eq {P : List ConstantInfo} {e : Lean.Expr} {f g : ℕ → ℕ} (h : KernelFun P e f) (hr : RunsAt P e g) : ∀ x, g x = f x := by
  obtain ⟨ζ, E, B, η, t, henv, hE, hNat, hn, ht, hty, hu⟩ := h
  have hc := hr.check
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨cz, z1, z2, z3⟩ := KleeneReal.natCtorB_ok hc.1.1
  obtain ⟨cs, s1, s2, s3⟩ := KleeneReal.natCtorB_ok hc.1.2
  obtain ⟨b0, b1⟩ := KleeneReal.nat_names henv hNat z1 s1 z2 s2 z3 s3
  have hns := headB_ok henv hc.2
  intro x
  obtain ⟨v, hv, hv'⟩ := hr.run x
  have hP := KleeneReal.subEnv_self henv
  have ha : TrM E B .nil .nil .nil (.app e (.lit (.natVal x))) (.app t (natLitM η x)) :=
    .app hns ht ((KleeneReal.IsNum.lit x).tr (E := E) hNat b0 b1 rfl rfl)
  obtain ⟨t', h1, h2⟩ := (SrcDefeq.sound_of henv hE hP (SrcProof.proofSound henv hE hP) (hv (SrcConv E B .nil))).1 ha
    (NaturalModel.E4.Gen.Mach.app_lit_typed hn hty x)
  rw [Middle.Feat.WF.TrM.det hv'.noProj h1 (hv'.tr hNat b0 b1 rfl rfl)] at h2
  exact hu x _ h2

/-- The result is the word of `n`, for `n` below `2^63`. -/
theorem box_of_freed {n : ℕ} {m₀ : Veir.MemoryState} {res : Veir.MemoryState × Veir.RuntimeValue} (h : NumFreed n m₀ res) (hn : n < 2 ^ 63) :
    res.2 = box n := by
  obtain ⟨⟨p, _, hr, _, _, h⟩, _⟩ := h
  rcases h with ⟨_, hp, _⟩ | ⟨hb, _⟩
  · subst hp
    have := congrArg (fun a => a[0]?) hr
    simpa [box] using this
  · omega

/-- **The emitted code of a program `Nat → Nat` returns the value of its Lean function on machine words, or the model fails at every bound.** If the main
term computes `g` (`RunsAt`), then for every `x < 2^63` the driver that calls `main` and applies the closure to the word of `x` gets the number `g x`: the
word `box (g x)` if `g x < 2^63`, and a pointer to a number object with the value `g x` above; and it leaves only the objects of this number. Or on the
model an operation fails at every bound.

**What the statement does not say, and what it assumes:**

* **Inputs** are below `2^63`, the numbers that a tagged word holds. The driver refuses a larger one.
* **Results** of `2^63` or more are number objects. The statement ends before a driver reads the digits and releases the object.
* **Only runs that return.** For each heap limit and each linked side (`Output.Runs`), the driver returns with this result, or on the model an operation
  fails at every bound. In the second case nothing is said about the module. No theorem says which of the two holds for a given program and limit; one run
  of the model that returns excludes the second (`right_of_model` in `CodeRight.lean`).
* **The linked side** (`NumLink`): the allocators are the two functions of the model, `pgAlloc` and `pgFreeModel`, and not any that meet a contract. The
  seven kernels for large numbers are any that meet the contract `KernelRuns`. An eighth name, that of the comparison, is linked without a contract. That
  the C code or the binary is such a side is not proved here.
* **The computed premises** `h`, `hcl`, `hp`, `ho` and `hb` are made once, not for each input. The kernel of Lean evaluates `h` and `hcl` for small
  programs, and that there is a `ds` with `hp` (`pure_of_B` in `CodeRight.lean`). It cannot evaluate `ho` with `hb`: they run VeIR's parser on the text, which
  is `partial`. Where compiled code computes a premise, this code is trusted.
* **An assumption on cardinals**: `hm` and `hi`, a tower of inaccessible cardinals. Lean does not prove that there is one.
* `RunsAt` is about the declarations `classP v ns` of the model and the prepared main term `u.src.e`, which the command compiles, not the user's. -/
theorem code_of_runs_word {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClassFun k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    {g : ℕ → ℕ} (hr : RunsAt (classP v ns) u.src.e g) :
    ∀ x < 2 ^ 63, o.Runs c (fun call => runObs call (.app .main (.num x)))
      fun m₀ res => NumFreed (g x) m₀ res ∧ (g x < 2 ^ 63 → res.2 = box (g x)) := by
  obtain ⟨f, hf, H⟩ := code_total hm hi hcfg h hcl hp ho hb
  intro x hx
  obtain ⟨C, q, h1, h2, h3⟩ := H x hx
  rw [← kernelFun_eq hf hr x] at h3
  refine ⟨C, q, h1, h2, fun L μ hμ => ?_⟩
  rcases h3 L μ hμ with ⟨res, h4, h5⟩ | h4
  · exact .inl ⟨res, h4, h5, box_of_freed h5⟩
  · exact .inr h4

end Hydropus.IO
