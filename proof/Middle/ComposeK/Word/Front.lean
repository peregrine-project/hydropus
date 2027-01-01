import Middle.ComposeK.Word.Unb.Pass

/-!
# The stage of a source, and the theorem at a generated environment

* `isCopy`: the names of the copies of operations that the driver makes (`Middle/Inline/Hyd/Words.lean`).
* `stageFor s`: `unbStage` for a λ□ program with copies, that is one that computes with machine words; it changes no other program (`Stage.when`).
* `leanVeirS_of_gen`: `leanVeirHyd_of_gen` for a stage.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Word

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.RouteRR.RcM (VBuilt)

/-- The name of the copy of an operation: a definition with the Lean body of the operation, equal to it by definition. -/
def copyName (n : Name) : Name := `Hyd.byDef ++ n

/-- Is it the name of a copy? -/
def isCopy (n : Name) : Bool := (`Hyd.byDef).isPrefixOf n

/-- Is it the path of the name of a copy, or of a name below one? -/
def isCopyMp : ModPath → Bool
  | .MPdot p s => .MPdot p s == toModPath `Hyd.byDef || isCopyMp p
  | .MPfile _ => false

/-- **The program declares a copy of an operation.** The question is put to the λ□ program and not to the names of the source: those have what only proofs
mention, so the compiled text would depend on which proofs are axioms. -/
def hasCopies (p : LProg) : Bool := p.1.any fun d => isCopyMp d.1.mp

example : isCopyMp (toKername (copyName `UInt8.ofNat)).mp = true := by decide
example : isCopyMp (toKername (copyName `f)).mp = true := by decide
example : isCopyMp (toKername `UInt8.ofNat).mp = false := by decide

/-- **The stage for a source**, the same for all: it changes the programs with copies. The operations on words keep their Lean definitions, which become operations on `Nat`. The stage
`wordUnbStage` (`Word/Ops/Pass.lean`) would call the operations of the run-time system instead. They take words that are not boxed, and λpure
code of this compiler has words in boxes only, so the tail refuses such a program ("no code for the operation `UInt32.add`"). -/
def stageFor (_ : FrontSrc) : Stage := unbStage.when hasCopies

/-- **From Lean to the text with a stage, at an environment** `r₀` that meets the premises on the kernel's operations, whatever check says so. -/
theorem leanVeirS_of_src (st : Stage) {s : FrontSrc} (r₀ : FrontOK s) {k' : Nat} (hcfg : s.cfg = cfgK)
    (hM : MachineSrc r₀.1.E r₀.1.B r₀.1.lps r₀.1.σ) (ho : EraseProof.Machine.Iface2.opTypesR k' r₀ = true) (hf : frontEndB s = true)
    (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧
      ∀ (r : Middle.Inline.Hyd.Route) (n₀ : Nat) (ds : Array (Decl .impure)) (txt : String), runKS st n₀ s r.box = some ds → r.text ds = .ok txt →
        compileKS st n₀ p r.box = .ok ds ∧
          ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r₀
  refine ⟨p, hP, hv, hcf, hl, he, hH, fun r n₀ ds txt hrun htx => ?_⟩
  have hcp := compileKS_of_run hv hcf he hrun
  refine ⟨hcp, fun n hev => ?_⟩
  obtain ⟨hp, hw⟩ := leanPureS_at st hcfg hP hv hcf he hH hM (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hc hcp hev
  exact Middle.Inline.Hyd.Route.text_correct hp hw.wcheck htx

/-- `leanVeirS_of_src` with the check `k1EnvB`. -/
theorem leanVeirS_of_gen (st : Stage) {s : FrontSrc} (r₀ : FrontOK s) {k k' : Nat} (hcfg : s.cfg = cfgK) (h : k1EnvB k r₀ = true)
    (ho : EraseProof.Machine.Iface2.opTypesR k' r₀ = true) (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧ p.e = s.e ∧ FrontHyp p ∧
      ∀ (r : Middle.Inline.Hyd.Route) (n₀ : Nat) (ds : Array (Decl .impure)) (txt : String), runKS st n₀ s r.box = some ds → r.text ds = .ok txt →
        compileKS st n₀ p r.box = .ok ds ∧
          ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n :=
  leanVeirS_of_src st r₀ hcfg (machineSrc_of_checks r₀ h) ho hf hc

end Middle.Word
