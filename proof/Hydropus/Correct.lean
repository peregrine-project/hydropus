import Hydropus.Compile
import Middle.Inline.Hyd.Front
import Middle.LPure.Link.Correct

/-!
# The theorems of the command `#hydropus`

When the checks that `#hydropus validate` evaluates hold and the compiler writes a text, the text is that of a module that is correct, at
every choice of the optional passes:

* `compile_correct` for the kernel front: `Middle.Inline.Hyd.Prep.prep_value`, stated for the functions of `Hydropus/Compile.lean`. It speaks
  about the user's program, before the preparation;
* `compile_correct_compiler` for the front `.compiler`: `Middle.Inline.Hyd.lcnfVeirHyd_mode`. It allows an overflow of 63 bits and uses the
  axiom `Cardinal.exists_inaccessibles`;
* `pure_file_correct` for λpure files.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.ComposeK.Iface15 Middle.Inline.Hyd
open Middle.RouteRR.RcM (VBuilt)
open Middle.RouteRR.RcR (BudgetR)

namespace Hydropus

theorem kernelPure_ok {s : FrontSrc} {ds : Array (Decl .impure)} (h : kernelPure s = .ok ds) :
    runKE rounds s = some ds := by
  unfold kernelPure at h
  split at h
  · rename_i ds' hr
    cases h
    exact hr
  · split at h <;> cases h

theorem emit_ok {c : Config} {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) :
    c.route.text ds = .ok o.text := by
  unfold emit at h
  split at h
  · rename_i t ht
    cases h
    exact ht
  · cases h

theorem emit_pure {c : Config} {ds : Array (Decl .impure)} {o : Output} (h : emit c ds = .ok o) : o.pure = ds := by
  unfold emit at h
  split at h
  · cases h
    rfl
  · cases h

/-- **The lines of `#hydropus validate` are the premises**: all checks hold if and only if `checksB` is true. -/
theorem checks_eq (fuel : Option Nat) (u : Prep.UserSource) : (checks fuel u).all (·.holds) = checksB fuel u := by
  unfold checks frontChecks checksB
  rw [sourceEnvB_eq]
  cases sourceEnv fuel u <;> simp [Except.toBool]

/-- The text of the command is that of `Route.frontText`. -/
theorem frontText_of_emit {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output}
    (h3 : Middle.ComposeK.Iface9.frontEndB s = true) (h4 : frontChecksCB s = true) (hp : kernelPure s = .ok ds) (ho : emit c ds = .ok o) :
    c.route.frontText s = .ok (ds, o.text) := by
  have hr : runKE 3 s = some ds := kernelPure_ok hp
  simp only [Route.frontText, h3, h4, hr, emit_ok ho, ite_true]

/-- The correctness of a text for a source `s` that is the whole program, without a step before it: at any generated environment `r₀` of `s`
that passes the two checks, whatever generator and fuel gave it. -/
theorem compile_correct_of_gen {c : Config} {s : FrontSrc} (r₀ : FrontOK s) {k k' : Nat} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : s.cfg = cfgK) (h1 : EraseProof.MachineEnv.k1EnvB k r₀ = true)
    (h2 : EraseProof.Machine.Iface2.opTypesR k' r₀ = true) (h3 : Middle.ComposeK.Iface9.frontEndB s = true)
    (h4 : frontChecksCB s = true) (hp : kernelPure s = .ok ds) (ho : emit c ds = .ok o) (hcost : BudgetR (c.route.ds ds)) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧
      ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, o.text = q.C.module.print ∧ c.route.Correct ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanVeirHyd_of_gen r₀ hcfg h1 h2 h3 h4
  refine ⟨p, hP, hv, hcf, hl, he, hH, fun n hn => ?_⟩
  obtain ⟨ds', hr, hc⟩ := compileK4E_of_run (n₀ := rounds) hv hcf he (by rw [kernelPure_ok hp]; rfl)
  rw [kernelPure_ok hp] at hr
  cases hr
  obtain ⟨hk, q, hq, hf, ht⟩ := Route.text_ok (emit_ok ho)
  exact ⟨q, ht, H c.route rounds ds q hc hk hq hf hcost n hn⟩

/-- **The theorem of the command**, for the kernel front, every choice of the optional passes, and every value `fuel` of the option
`envFuel`. It speaks about two programs:

* `p` is the user's program `u.user`;
* `p'` is the prepared program `u.src`, which the command compiles: panics, default proofs and `@[macro_inline]` functions are unfolded.

If `p'` evaluates to the number `m`, then the user's main term is `m` by definition, it is no other number, and the text is that of a module
that is correct for `m`. If `p` evaluates to `n`, then `n = m`. The bodies of recursive functions that the compiler reads are equal by definition
in both programs (`Prep.SlotsOK`).

`checksB` is what `#hydropus validate` computes (`checks_eq`). Not computed: `BudgetR`, that the run handles fewer than `2^32` references, and that
`p'` evaluates to a number. That `u.user` is the user's program in Lean's environment is read off `Prep.userOf`: it is, up to the axioms
`u.axioms`. -/
theorem compile_correct {c : Config} {fuel : Option Nat} {u : Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true) (hp : kernelPure u.src = .ok ds) (ho : emit c ds = .ok o)
    (hcost : BudgetR (c.route.ds ds)) :
    ∃ p p' : FrontProg, (p.P = u.user.P ∧ p.view = u.user.view ∧ p.cfg = u.user.cfg ∧ p.lps = List.nil ∧ p.e = u.user.e ∧ FrontHyp p) ∧
      (p'.P = u.src.P ∧ p'.view = u.src.view ∧ p'.cfg = u.src.cfg ∧ p'.e = u.src.e ∧ FrontHyp p') ∧
        Prep.SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, LeanMN.Eval p n → Prep.EqNum p n) ∧
          ∀ m, LeanMN.Eval p' m → (Prep.EqNum p m ∧ ∀ n, Prep.EqNum p n → n = m) ∧
            ∃ q : VBuilt, o.text = q.C.module.print ∧ c.route.Correct ds q m := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  exact Prep.prep_value hcfg h1 (frontText_of_emit h3 h4 hp ho) hcost

/-- **`compile_correct` for the output of the command**: `p` is what the kernel front gives for a term (`compileKernel`), and `s` its
source, with the user's program `s.user` and the prepared one `s.src`. -/
theorem Compiled.correct {c : Config} {p : Compiled c} {s : RCBDriver.Source} (hs : p.source? = some s) (hcfg : s.user.cfg = cfgK)
    (h : checksB c.envFuel s.toUserSource = true) {o : Output} (ho : p.out.get = .ok o) (hcost : BudgetR (c.route.ds o.pure)) :
    ∃ q q' : FrontProg, (q.P = s.user.P ∧ q.view = s.user.view ∧ q.cfg = s.user.cfg ∧ q.lps = List.nil ∧ q.e = s.user.e ∧ FrontHyp q) ∧
      (q'.P = s.src.P ∧ q'.view = s.src.view ∧ q'.cfg = s.src.cfg ∧ q'.e = s.src.e ∧ FrontHyp q') ∧
        Prep.SlotsOK q.E q.B q.view q'.view q.cfg q.P ∧ (∀ n, LeanMN.Eval q n → Prep.EqNum q n) ∧
          ∀ m, LeanMN.Eval q' m → (Prep.EqNum q m ∧ ∀ n, Prep.EqNum q n → n = m) ∧
            ∃ v : VBuilt, o.text = v.C.module.print ∧ c.route.Correct o.pure v m := by
  have ho' := (p.linkedK s hs).symm.trans ho
  rcases hk : kernelPure s.src with r | ds
  · rw [hk] at ho'
    cases ho'
  · rw [hk] at ho'
    have ho' : emit c ds = .ok o := ho'
    obtain rfl := emit_pure ho'
    exact compile_correct hcfg h hk ho' hcost

/-- The correctness of a text for a source `s` that is the whole program, without a step before it, with the two older checks of the
environment, `k1EnvCheck` and `k1EnvRun` at the fuel 300. -/
theorem compile_correct_k1 {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} (hcfg : s.cfg = cfgK)
    (h : checksK1B s = true) (hp : kernelPure s = .ok ds) (ho : emit c ds = .ok o) (hcost : BudgetR (c.route.ds ds)) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧
      ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, o.text = q.C.module.print ∧ c.route.Correct ds q n := by
  simp only [checksK1B, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨r₀, _, h1, h2⟩ := Middle.RouteRR.RcB.gen_of_front h1 h2
  exact compile_correct_of_gen r₀ hcfg h1 h2 h3 h4 hp ho hcost

/-! ## The front `.compiler` -/

section
open Metalean EraseProof.ProgModel
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL
open NaturalModel.AdeqUni.Eval (IsNatVal)

/-- **The theorem of the command for the front `.compiler`**, for every choice of the optional passes, from
`Middle.Inline.Hyd.lcnfVeirHyd_mode_route` (at the default options `lcnfVeirHyd_mode`). `P` is the run of the compiler that gives the
program of the command (`hP`), and `r` is a result of `LcnfPure.hyps`, the computed hypotheses (`#hydropus validate`, or the option
`checked`). The output `o` of the command is made from `P` alone (`Compiled.linked`), so its text is that of the theorem also when the
hypotheses are not computed.

If the kernel term `x.s.e` has a value `v` that is the number `n`, then the text is that of a module that is correct for
`n % 2 ^ 63`, **or the program overflows 63 bits** (`Overflow63N`): it has a value with unbounded numbers and none with the 63-bit
operations. Such a program has no guarantee, and nothing computes whether a program is one.

Not computed: `BudgetR`, that the run handles fewer than `2^32` references, and that the term has a value.

**Axiom**: besides the three of Lean, the theorem uses `Cardinal.exists_inaccessibles`, that there are inaccessible cardinals; the
relation of the erased kernel term to its source rests on it. `compile_correct` does not use it. -/
theorem compile_correct_compiler {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P) (r : P.run.Hyps)
    {o : Output} (ho : p.out.get = .ok o) (hcost : BudgetR (c.route.ds P.run.ds)) :
    ∀ v n, SrcEval (evalEnvOf P.x.s.view P.x.s.cfg P.x.s.P) (SrcConv r.1.a.1.E r.1.a.1.B List.nil) P.x.s.e v → IsNatVal v n →
      (∃ q : VBuilt, o.text = q.C.module.print ∧ c.route.Correct P.run.ds q (n % 2 ^ 63)) ∨ Overflow63N P.x.p.toProg := by
  obtain ⟨r, hr, hN, hw⟩ := r
  have H := lcnfVeirHyd_mode_route (o := r) hN hw (r := c.route) (txt := o.text)
  rw [hr] at H
  exact H (emit_ok ((p.linked P hP).symm.trans ho)) hcost

end

/-- **The theorem for λpure files** of Peregrine, for every choice of the optional passes: if the command accepts the text and the program
that it reads computes `n` (`Middle.LPure.Link.Computes`), then the text that it writes is that of a module that is correct for `n`
(`Route.Correct`). The premises that are not computed are that the program computes a number, and `BudgetR`. -/
theorem pure_file_correct {c : Config} {text : String} {ds : Array (Decl .impure)} {o : Output}
    (hp : pureFile c.result text = .ok ds) (ho : emit c ds = .ok o) (hcost : BudgetR (c.route.ds ds)) :
    ∃ p, Middle.LPure.Link.readProg text = .ok p ∧ ∀ n, Middle.LPure.Link.Computes p c.result.res n →
      ∃ q : VBuilt, o.text = q.C.module.print ∧ c.route.Correct ds q n := by
  unfold pureFile at hp
  split at hp
  · cases hp
  · rename_i p h1
    split at hp
    · cases hp
    · rename_i ds' h2
      split at hp
      · rename_i hw
        cases hp
        exact ⟨p, h1, fun n hn => Route.text_correct (Middle.LPure.Link.toHyd_correct h2 hn) hw (emit_ok ho) hcost⟩
      · cases hp

end Hydropus
