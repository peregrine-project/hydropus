import Middle.EmitWf.PrimsProg
import Pipeline.NonVacuity
import Pipeline.Spec.Compose
import PureVeirTest.RtWitness
import PureVeirTest.MainBNonVacuity
import Asm.Nat.MachineInst
import Middle.EmitWf.Statement

/-!
# The builtin conjunct of `moduleBN` from a program-side check

`moduleBN` requires the emitted builtins (`primsN`: the builtins of `specPrims` whose mangled name
is the name of a function of the module) to lie in `goodW`. `WfPure` does not imply this (`dsU`,
`Counter.lean`). `primsB ds` is a decidable check on the translated declarations: no `fap` or
`pap` target, no root and no companion has the mangled name of a builtin of `specPrims` outside
`goodW` (`badM`). With `WfPure` it implies `PrimsGood` for the emission (`primsGood_of_primsB`),
by the names of the emitted functions (`compileProg_names`).

`E_statement_p`: `WfPure ds → primsB ds = true → emitCompileN ds = .ok q → EmitRes l q →
ParsedOK q → emitCheckN l ds = true`, proved (`e_statement_p`).

Counterpart: none (CertiRocq's back end has no table of runtime builtins).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open E2E.NatW E2E.NatE2E Pipeline Pipeline.Spec
open Middle.EmitWf.R (CallsIn)

namespace Middle.EmitWf

/-- The mangled names of the builtins of `specPrims` outside `goodW`. -/
def badM : List String :=
  (specPrims.filter fun g => !goodW.contains g).map fun g => mangle (nameStr g)

/-- `f`'s mangled name is not that of a builtin outside `goodW`. -/
def okName (f : Name) : Bool := !badM.contains (mangle (nameStr f))

/-- **The program-side check of the emitted builtins**: on the translated declarations, every
`fap`/`pap` target and the entry have an `okName`, and no companion name is in `badM`. -/
def primsB (ds : Array (Decl .impure)) : Bool :=
  ((wrapDs ds).all fun d => match d.value with
    | .code b => callsB okName b
    | .extern _ => true) &&
  okName LcnfProof.PassB.mainName &&
  (wrapDs ds).all fun d => !badM.contains (mangle (nameStr d.name) ++ "._clo")

/-- The fixed functions of a module do not have a name of `badM` (kernel). -/
theorem fixed_not_badM :
    badM.contains "pg_apply_1" = false ∧ badM.contains "pg_alloc" = false ∧
      badM.contains "pg_unsupported" = false ∧ (rtExterns.all fun e => !badM.contains e.name) = true ∧
      (realExterns.all fun e => !badM.contains e.name) = true ∧
      badM.contains arrIncFn.name = false := by
  decide +kernel

/-- **`PrimsGood` from `primsB`.** -/
theorem primsGood_of_primsB {ds : Array (Decl .impure)} {q : VProgN} (hw : WfPure ds)
    (hp : primsB ds = true) (hq : emitCompileN ds = .ok q) : PrimsGood q := by
  obtain ⟨C, hC, -, -, hps, -⟩ := emitCompileN_ok hq
  simp only [primsB, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨hcalls, hmain⟩, hclo⟩ := hp
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fixed_not_badM
  have hfn := compileProg_names (S := IsDecl (IProg.ofDeclsP (wrapDs ds)))
    (T := fun f => okName f = true) (fun x => badM.contains x = false)
    (fun f d hd => (IProg.ofDeclsP_decl hd).2)
    (fun f d hd b hb => by
      refine ⟨?_, papsIn_of_inFragment hw.frag hd b hb⟩
      have := hcalls d (IProg.ofDeclsP_decl hd).1
      rw [hb] at this
      exact callsIn_of_callsB b this)
    (fun r hr => by simp at hr; subst hr; exact hmain)
    (fun f hf => by simpa [okName] using hf)
    (fun f ⟨d, hd⟩ => by
      have := hclo d (IProg.ofDeclsP_decl hd).1
      rw [(IProg.ofDeclsP_decl hd).2] at this
      simpa using this)
    ⟨f1, f2, f3, fun e he => by simpa using List.all_eq_true.mp f4 e he,
      fun e he => by simpa using List.all_eq_true.mp f5 e he, f6⟩ hC
  unfold PrimsGood
  rw [hps, List.all_eq_true]
  intro g hg
  simp only [primsN, List.mem_filter, List.contains_iff_mem, List.mem_map] at hg
  obtain ⟨hgs, fn, hfn', hname⟩ := hg
  have hb := hfn fn hfn'
  rw [hname] at hb
  by_contra hng
  have : mangle (nameStr g) ∈ badM := by
    simp only [badM, List.mem_map, List.mem_filter]
    exact ⟨g, ⟨hgs, by simpa using hng⟩, rfl⟩
  simp [this] at hb

/-- **The corrected statement of E with a program-side builtin check.** -/
def E_statement_p : Prop :=
  ∀ (l : Nat) (ds : Array (Decl .impure)) (q : VProgN), WfPure ds → primsB ds = true →
    emitCompileN ds = .ok q → EmitRes l q → ParsedOK q → emitCheckN l ds = true

theorem e_statement_p : E_statement_p :=
  fun l ds q hw hp hq hl hpo => e_statement_c l ds q hw hq hl hpo (primsGood_of_primsB hw hp hq)

/-- The precondition of E with the program-side builtin check. -/
def EmitPreP (l : Nat) (ds : Array (Decl .impure)) : Prop :=
  WfPure ds ∧ primsB ds = true ∧ ∀ q, emitCompileN ds = .ok q → EmitRes l q ∧ ParsedOK q

/-- **The pass E with invariants**, `pre := EmitPreP l`: `WfPure`, the builtin check on the
program, and on the emitted module `EmitRes` and the parser validation. -/
def emitPassP (rt : LeanRt) (l : Nat) : PassIR PureNL (VeirNL rt l) where
  Err := E2E.EmitErr
  compile := emitCompileN
  pre := EmitPreP l
  post _ := True
  Rel := EmitRelN rt
  wf := fun _ _ => trivial
  correct := by
    intro ds q v hp hq hv
    obtain ⟨hw, hpb, hr⟩ := hp
    obtain ⟨hl, hpo⟩ := hr q hq
    exact (emitNR rt l).correct (e_statement_p l ds q hw hpb hq hl hpo) hq hv

/-- The check refuses the counterexample (kernel). -/
theorem primsB_dsU : primsB dsU = false := by
  decide +kernel

end Middle.EmitWf
