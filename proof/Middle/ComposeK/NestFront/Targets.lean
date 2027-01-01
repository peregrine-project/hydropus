import Middle.ComposeK.NestFront.Final
import Middle.ComposeK.NestFront.Typed
import LcnfProof.Init.SrcSelf
import EraseProof.Source.ProofSound

/-!
# The typed environment of the two fronts

`Tgt` lists what the simulation of nested types needs from the translated program. The kernel front has it from `MachineEnv`, for numbers with the
operations of the kernel (`Tgt.machine`). The compiler front has it from the typed environment alone, for unary numbers (`Tgt.unary`).
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec
open Metalean (EnvWF)

namespace Middle.NestFront

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name} {σ : EvalEnv}

/-- The environment of the kernel front. -/
theorem Tgt.machine {lenv : GlobalDeclarations} (env : ProgEnv P ζ E B) (wf : EnvWF E) (sub : SubEnv σ.decls P) (H : MachineEnv E B lps σ lenv)
    (hB : BoolDecl σ) : Tgt false E B P lps σ where
  env := env
  wf := wf
  sub := sub
  sound h := (soundMA_of H (natLitSound_of H.natBinds) env wf sub h.toMA).1
  step hns hf ha := (case_betaMA H env wf sub hns hf.toMA (soundMA_of H (natLitSound_of H.natBinds) env wf sub hf.toMA) ha
    fun ht hT => ⟨_, ht, hT⟩).1
  final h := .ofMA (value_final H.table hB H.natDecl h.toMA)
  tableNS c op b hk hb := H.tableNS c op b (by simpa using hk) hb
  natDecl _ := H.natDecl

/-- The environment of the compiler front. -/
theorem Tgt.unary (env : ProgEnv P ζ E B) (wf : EnvWF E) (sub : SubEnv σ.decls P) : Tgt true E B P lps σ where
  env := env
  wf := wf
  sub := sub
  sound h := (SrcDefeq.sound_of env wf sub (SrcProof.proofSound env wf sub) h.toSrc).1
  step hns hf ha := (SrcDefeq.case_beta env wf sub hns hf.toSrc (SrcDefeq.sound_of env wf sub (SrcProof.proofSound env wf sub) hf.toSrc) ha
    fun ht hT => ⟨_, ht, hT⟩).1
  final h := .ofSrc (LcnfProof.Init.SrcSelf.srcEval_self h.toSrc)
  tableNS _ _ _ hk := by simp at hk
  natDecl h := by cases h

end Middle.NestFront
