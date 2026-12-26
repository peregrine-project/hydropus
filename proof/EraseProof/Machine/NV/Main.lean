import EraseProof.Machine.NV.Front
import EraseProof.Machine.NV.EnvCases
import EraseProof.Machine.NV.EnvRec
import EraseProof.Machine.NV.EnvBle

/-!
# Inhabitants of the precondition of the K1 pass, and a counterexample

`K1Pre p` is the precondition of the K1 pass over `frontMP` and of `k1PassMD` (`FrontHyp`,
`nat = .machine`, `MachineSrc`, `CollectMHyp`; `k1PassMD_pre`). It holds at the five test
programs: by the environment checks evaluated by the kernel (`k1Pre_of_checks`: the `Nat.casesOn`
program, the recursion program, `Nat.ble 1 2`) and, for the literals `5` and `2 ^ 62 + 1`, from the
program `k1all 2` with the main term replaced (`k1Pre_lit`: Metalean's translation of a literal is a unary chain, which the
kernel does not build for `2 ^ 62 + 1`; its typing is `natLitM_typed`).

* `frontMP` (the front with `erasePure`): at `5`, `2 ^ 62 + 1`, the `Nat.casesOn` program and the
  recursion program it succeeds with `WfLB` (`k1nv_five` … `k1nv_rec`). At `Nat.ble 1 2` and at
  `k1all 2` it succeeds with an output that is not `WfLB` (`k1nv_ble_cex`, `k1nv_all_cex`): the λ□
  environment declares the axiom `Nat.ble` (`Nat.beq`) and not `Bool`, so `AxResOK` fails. Hence
  the front statement over it is false (`not_K1_front_statement''`), and so are the erasure
  statements from which it is derived (`not_erasePure_erasesM_statement'`,
  `not_erasePure_erasesM_statement`) and the K1 statement that contains one of them
  (`not_K1_statement`).
* `frontMD`, equal to `frontM` (`erasePureD` declares the `.machine` prelude): at all five it
  succeeds with `WfLB` (`k1nvD_five` … `k1nvD_all`); the conclusion of `k1PassMD` holds there for
  every `H : K1_front_statementD` (`k1PassMD_at`).

Counterpart: none (non-vacuity witnesses; CertiRocq's pipeline tests are runs, not theorems).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv
open Pipeline Pipeline.Spec

namespace EraseProof.Machine.NV

/-- **The precondition of the K1 pass** (also of `k1PassMD`). -/
def K1Pre (p : FrontProg) : Prop :=
  FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧ CollectMHyp p.P p.view p.cfg

theorem k1PassM''_pre (H : K1_front_statement'') (p : FrontProg) :
    (k1PassM'' H).pre p ↔ K1Pre p := Iff.rfl

theorem k1PassMD_pre (H : K1_front_statementD) (p : FrontProg) :
    (k1PassMD H).pre p ↔ K1Pre p := Iff.rfl

/-- `K1Pre` from the environment checks on a front source at `cfgK`. -/
theorem k1Pre_of_checks {s : FrontSrc} (h : k1EnvCheck 300 300 300 s = true)
    (hc : collectMHypB s.P s.view s.cfg = true) (hcfg : s.cfg = cfgK) :
    ∃ p : FrontProg, p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ K1Pre p := by
  obtain ⟨p, hP, hv, hcf, -, he, hH, hS⟩ := frontHyp_machineSrc_of_check h
  refine ⟨p, hv, hcf, he, hH, by rw [hcf, hcfg]; rfl, hS, ?_⟩
  rw [hP, hv, hcf]
  exact collectMHyp_iff.1 hc

/-- **A literal main term**: in a program with `K1Pre`, the main term replaced by the literal `k`
and its translation by the unary chain `natLitM` (`TrM.lit`, `natLitM_typed`). -/
theorem k1Pre_lit {p : FrontProg} (hp : K1Pre p) (k : Nat) :
    ∃ p' : FrontProg, p'.view = p.view ∧ p'.cfg = p.cfg ∧ p'.e = .lit (.natVal k) ∧ K1Pre p' := by
  obtain ⟨hH, hnat, hS, hC⟩ := hp
  obtain ⟨ηNat, o₀, o₁, hN, h0, h1⟩ := hS.natBinds
  refine ⟨{ p with e := .lit (.natVal k), t := natLitM ηNat k }, rfl, rfl, rfl,
    ⟨hH.henv, hH.hwf, hH.hview, hH.hpre, TrM.lit hN h0 h1,
      ⟨_, OracleInfer.natLitM_typed (lps := p.lps) ηNat k⟩⟩, hnat, hS, hC⟩

/-- `K1Pre` of the program `k1all 2`. -/
theorem k1Pre_all : ∃ p : FrontProg, p.view = allS.view ∧ p.cfg = cfgK ∧ p.e = allS.e ∧ K1Pre p := by
  obtain ⟨p, hP, hv, hc, -, he, hH, hS, hC⟩ := machineSrc_and_collect
  exact ⟨p, hv, hc, he, hH, by rw [hc]; rfl, hS, hC⟩

/-- `K1Pre` of the literal `k` over the program `allS`. -/
theorem k1Pre_allLit (k : Nat) :
    ∃ p : FrontProg, p.view = allS.view ∧ p.cfg = cfgK ∧ p.e = .lit (.natVal k) ∧ K1Pre p := by
  obtain ⟨p, hv, hc, -, hp⟩ := k1Pre_all
  obtain ⟨p', hv', hc', he', hp'⟩ := k1Pre_lit hp k
  exact ⟨p', hv'.trans hv, hc'.trans hc, he', hp'⟩

/-- From a `K1Pre` program and a check of the compiler's run on its view, configuration and main
term: the precondition, the successful run and `WfLB`. -/
theorem pre_wf_of {view : EnvView} {e : Lean.Expr} {comp : FrontProg → Except EraseError LProg}
    {compOf : EnvView → ErasureConfig → Lean.Expr → Except EraseError LProg}
    (hcomp : ∀ p, comp p = compOf p.view p.cfg p.e)
    (hp : ∃ p : FrontProg, p.view = view ∧ p.cfg = cfgK ∧ p.e = e ∧ K1Pre p)
    (hw : wfRunB (compOf view cfgK e) = true) :
    ∃ p q, K1Pre p ∧ p.e = e ∧ comp p = .ok q ∧ WfLB q := by
  obtain ⟨p, hv, hc, he, hpre⟩ := hp
  obtain ⟨q, hq, hwq⟩ := wfRun_of_B hw
  exact ⟨p, q, hpre, he, by rw [hcomp, hv, hc, he, hq], hwq⟩

/-! ## `frontMP`: four programs with `K1Pre`, a successful compilation and `WfLB` -/

/-- **`5`.** -/
theorem k1nv_five : ∃ p q, K1Pre p ∧ p.e = eFive ∧ frontMP p = .ok q ∧ WfLB q :=
  pre_wf_of frontMP_eq (k1Pre_allLit 5) fiveWfB

/-- **`2 ^ 62 + 1`** (`litBig`). -/
theorem k1nv_big : ∃ p q, K1Pre p ∧ p.e = eBig ∧ frontMP p = .ok q ∧ WfLB q :=
  pre_wf_of frontMP_eq (k1Pre_allLit (2 ^ 62 + 1)) bigWfB

/-- **The `Nat.casesOn` program.** -/
theorem k1nv_cases : ∃ p q, K1Pre p ∧ p.e = eCases ∧ frontMP p = .ok q ∧ WfLB q :=
  pre_wf_of frontMP_eq (k1Pre_of_checks casesEnvB casesCollectB rfl) casesWfB

/-- **The structural-recursion program.** -/
theorem k1nv_rec : ∃ p q, K1Pre p ∧ p.e = eRec ∧ frontMP p = .ok q ∧ WfLB q :=
  pre_wf_of frontMP_eq (k1Pre_of_checks recEnvB recCollectB rfl) recWfB

/-- **The conclusion of the K1 pass** at a program with its precondition and a successful
compilation: the invariant and the simulation, for every `H`. -/
theorem k1PassM''_at (H : K1_front_statement'') {p : FrontProg} {q : LProg}
    (hp : K1Pre p) (hq : frontM p = .ok q) :
    (k1PassM'' H).post q ∧
      ∀ n, LeanMNP.Eval p n → ∃ m, LBoxN.Eval q m ∧ (k1PassM'' H).Rel p n m :=
  ⟨(k1PassM'' H).wf hp hq, fun _ hv => (k1PassM'' H).correct hp hq hv⟩

/-! ## `frontMP`: the counterexample -/

/-- **`Nat.ble 1 2`**: `K1Pre`, `frontMP` succeeds, and its output is not `WfLB`. -/
theorem k1nv_ble_cex : ∃ p q, K1Pre p ∧ p.e = eBle ∧ frontMP p = .ok q ∧ ¬ WfLB q := by
  obtain ⟨p, hv, hc, he, hp⟩ := k1Pre_of_checks bleEnvB bleCollectB rfl
  obtain ⟨q, hq, hw⟩ := axFail_of_B (.inr rfl) bleFailB
  exact ⟨p, q, hp, he, by rw [frontMP_eq, hv, hc, he]; exact hq, hw⟩

/-- **`k1all 2`**: `K1Pre`, `frontMP` succeeds, and its output is not
`WfLB`. -/
theorem k1nv_all_cex : ∃ p q, K1Pre p ∧ p.e = allS.e ∧ frontMP p = .ok q ∧ ¬ WfLB q := by
  obtain ⟨p, hv, hc, he, hp⟩ := k1Pre_all
  obtain ⟨q, hq, hw⟩ := axFail_of_B (.inl rfl) allFailB
  exact ⟨p, q, hp, he, by rw [frontMP_eq, hv, hc, he]; exact hq, hw⟩

/-- **The front statement over `frontMP` is false**: at `Nat.ble 1 2`
its precondition holds and `frontMP` succeeds, with an output that is not `WfLB`. The erasure
statement from which it is derived is also false
(`not_erasePure_erasesM_statement'`). -/
theorem not_K1_front_statement'' : ¬ K1_front_statementP'' := by
  intro H
  obtain ⟨p, q, ⟨hH, hnat, hS, hC⟩, -, hq, hw⟩ := k1nv_ble_cex
  exact hw (H p q hH hnat hS hC hq).1

/-- **The erasure statement for `erasePure` at `.machine` is false** at `Nat.ble 1 2`: its
hypotheses hold (`FrontHyp`, `nat = .machine`, the runs of `collectDepsMachine` and `erasePure`
inside `frontMP`), and its conclusion `WfLB (lenv, tb)` fails (here with a `ProgEnv` of Lean's
prelude). -/
theorem not_erasePure_erasesM_statement' : ¬ erasePure_erasesM_statement' := by
  intro h2
  obtain ⟨p, q, ⟨hH, hnat, -, -⟩, -, hq, hw⟩ := k1nv_ble_cex
  unfold frontMP at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, -, -, -, hwf, -⟩ :=
      h2 hH.henv hH.hwf hH.hview hH.hpre hnat hH.he hH.hty hcd hep
    cases hpq
    exact hw hwf
  · cases hq

/-- **The first form of the erasure statement for `erasePure` is false** at `Nat.ble 1 2`, as is
its corrected form (`not_erasePure_erasesM_statement'`): its
conclusion `WfLB (lenv, tb)` fails on `erasePure`'s output. -/
theorem not_erasePure_erasesM_statement : ¬ erasePure_erasesM_statement := by
  intro h2
  obtain ⟨p, q, ⟨hH, hnat, -, -⟩, -, hq, hw⟩ := k1nv_ble_cex
  unfold frontMP at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, -, -, -, hwf⟩ :=
      h2 hH.henv hH.hwf hH.hview hH.hpre hnat hH.he hH.hty hcd hep
    cases hpq
    exact hw hwf
  · cases hq

/-- **The K1 statement is false** (its second conjunct, the erasure statement over `erasePure`, at
`Nat.ble 1 2`). Over `frontM` (`erasePureD`) the last conjunct holds at the five programs
(`k1nvD_all_five`). -/
theorem not_K1_statement : ¬ K1_statement := by
  rintro ⟨-, h2, -, -⟩
  exact not_erasePure_erasesM_statement h2

/-- **The variant of the K1 statement with the same second conjunct is false.** -/
theorem not_K1_statementP : ¬ K1_statementP := by
  rintro ⟨-, h2, -, -⟩
  exact not_erasePure_erasesM_statement h2

/-! ## `frontMD`: the five programs -/

theorem k1nvD_five : ∃ p q, K1Pre p ∧ p.e = eFive ∧ frontMD p = .ok q ∧ WfLB q :=
  pre_wf_of frontMD_eq (k1Pre_allLit 5) fiveWfDB

theorem k1nvD_big : ∃ p q, K1Pre p ∧ p.e = eBig ∧ frontMD p = .ok q ∧ WfLB q :=
  pre_wf_of frontMD_eq (k1Pre_allLit (2 ^ 62 + 1)) bigWfDB

theorem k1nvD_cases : ∃ p q, K1Pre p ∧ p.e = eCases ∧ frontMD p = .ok q ∧ WfLB q :=
  pre_wf_of frontMD_eq (k1Pre_of_checks casesEnvB casesCollectB rfl) casesWfDB

theorem k1nvD_rec : ∃ p q, K1Pre p ∧ p.e = eRec ∧ frontMD p = .ok q ∧ WfLB q :=
  pre_wf_of frontMD_eq (k1Pre_of_checks recEnvB recCollectB rfl) recWfDB

theorem k1nvD_ble : ∃ p q, K1Pre p ∧ p.e = eBle ∧ frontMD p = .ok q ∧ WfLB q :=
  pre_wf_of frontMD_eq (k1Pre_of_checks bleEnvB bleCollectB rfl) bleWfDB

theorem k1nvD_all : ∃ p q, K1Pre p ∧ p.e = allS.e ∧ frontMD p = .ok q ∧ WfLB q :=
  pre_wf_of frontMD_eq k1Pre_all allWfDB

/-- **The conclusion of `k1PassMD`** at a program with its precondition and a successful
compilation, for every `H`. -/
theorem k1PassMD_at (H : K1_front_statementD) {p : FrontProg} {q : LProg}
    (hp : K1Pre p) (hq : frontMD p = .ok q) :
    (k1PassMD H).post q ∧
      ∀ n, LeanMNP.Eval p n → ∃ m, LBoxN.Eval q m ∧ (k1PassMD H).Rel p n m :=
  ⟨(k1PassMD H).wf hp hq, fun _ hv => (k1PassMD H).correct hp hq hv⟩

/-- **The five programs together**: each has the precondition of `k1PassMD` and a successful
compilation by `frontMD` with `WfLB`. -/
theorem k1nvD_all_five :
    (∃ p q, K1Pre p ∧ p.e = eBle ∧ frontMD p = .ok q ∧ WfLB q) ∧
    (∃ p q, K1Pre p ∧ p.e = eFive ∧ frontMD p = .ok q ∧ WfLB q) ∧
    (∃ p q, K1Pre p ∧ p.e = eBig ∧ frontMD p = .ok q ∧ WfLB q) ∧
    (∃ p q, K1Pre p ∧ p.e = eCases ∧ frontMD p = .ok q ∧ WfLB q) ∧
    (∃ p q, K1Pre p ∧ p.e = eRec ∧ frontMD p = .ok q ∧ WfLB q) :=
  ⟨k1nvD_ble, k1nvD_five, k1nvD_big, k1nvD_cases, k1nvD_rec⟩

end EraseProof.Machine.NV
