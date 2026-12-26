import Middle.Feat.Builtin.Table
import Middle.LcnfInit.RootNatOp
import Middle.LcnfInit.RootNatSubB
import Middle.LcnfInit.RootNatMul
import Middle.LcnfInit.RootNatMulB
import LcnfProof.Init.NatBrecB
import LcnfProof.KlSim.Builtin

/-!
# The kernel-semantics column

The source semantics `SrcEval` evaluates an application of a `Nat` builtin's constant
through the constant's kernel definition. `OpSem σ C op f` states that every value
of `op a b` is, on numerals, `f m n`. The column `BuiltinOp.kdef` gives the binary meaning of the
entry's kernel definition (`binOp`: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`,
`Nat.div`, `Nat.mod`); `kEnvB` is the decided check on the environment under which `OpSem` is
proved for the entry: the pre-definition (`natAddEnvB`, `natSubEnvB`, `natMulEnvB`) or the kernel
definition through `Nat.brecOn` (the three `brecEnvB`). `opSem_of_tbl`: `OpSem` for every entry
under its check. `Nat.pow`, `Nat.div` and `Nat.mod` have no check (`kEnvB` is `false`): `OpSem`
is not proved for them (for `Nat.mod`).

Counterpart: CertiRocq's `prim_funs` entries are given by their Gallina function; the agreement
of the kernel definition with that function is not a lemma there (the primitive is axiomatised).
MetaRocq's primitive values (`prim_val`) have no kernel definition.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF


namespace Middle.Feat.Nat

/-- **The kernel-semantics column**: the binary meaning on numbers of the entry's kernel
definition (`binOp`). Counterpart: the Gallina function of a `prim_funs` entry
(CertiRocq); none in MetaRocq. -/
def _root_.Middle.Feat.Builtin.BuiltinOp.kdef (op : Middle.Feat.Builtin.BuiltinOp) :
    Option (Nat → Nat → Nat) :=
  LcnfProof.KlSim.binOp op.name

/-- **The decided facts about the environment for the entry's kernel constants**: the decisions
of the LCNF root and the LCNF front (pre-definitions or `Nat.brecOn`) for `Nat.add`, `Nat.sub`,
`Nat.mul`; none for the other entries. -/
def kEnvB (n : Lean.Name) (σ : EvalEnv) : Bool :=
  if n == ``Nat.add then LcnfProof.Keq.NatAdd.natAddEnvB σ || LcnfProof.Init.NatBrec.brecEnvB σ
  else if n == ``Nat.sub then
    Middle.LcnfInit.RootNatSub.natSubEnvB σ || Middle.LcnfInit.RootNatSubB.brecEnvB σ
  else if n == ``Nat.mul then
    Middle.LcnfInit.RootNatMul.natMulEnvB σ || Middle.LcnfInit.RootNatMulB.brecEnvB σ
  else false

/-- `OpSem` of a constant from the kernel column and the decided check. -/
theorem opSem_of_kEnvB {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {P : LcnfProof.Prog} {n : Lean.Name}
    {f : Nat → Nat → Nat} (hk : LcnfProof.KlSim.binOp n = some f) (he : kEnvB n σ = true)
    (hN : LcnfProof.Keq.NatOK σ P) : Middle.LcnfInit.RootNatOp.OpSem σ C n f := by
  unfold kEnvB at he
  by_cases h1 : n = ``Nat.add
  · subst h1
    have hf : f = (· + ·) := by simp [LcnfProof.KlSim.binOp] at hk; exact hk.symm
    subst hf
    simp only [beq_self_eq_true, ite_true, Bool.or_eq_true] at he
    rcases he with he | he
    · exact (Middle.LcnfInit.RootNatOp.opSem_add).mp
        (LcnfProof.Keq.NatAdd.addSem_of_env (LcnfProof.Keq.NatAdd.natAddEnv_of_B he) hN)
    · exact LcnfProof.Init.NatBrec.addSem_of_brec (LcnfProof.Init.NatBrec.brecEnv_of_B he) hN
  have h1' : (n == ``Nat.add) = false := by simpa using h1
  simp only [h1', Bool.false_eq_true, ite_false] at he
  by_cases h2 : n = ``Nat.sub
  · subst h2
    have hf : f = (· - ·) := by simp [LcnfProof.KlSim.binOp] at hk; exact hk.symm
    subst hf
    simp only [beq_self_eq_true, ite_true, Bool.or_eq_true] at he
    rcases he with he | he
    · exact Middle.LcnfInit.RootNatSub.opSem_sub_of_env
        (Middle.LcnfInit.RootNatSub.natSubEnv_of_B he) hN
    · exact Middle.LcnfInit.RootNatSubB.opSem_sub_of_brec
        (Middle.LcnfInit.RootNatSubB.brecEnv_of_B he) hN
  have h2' : (n == ``Nat.sub) = false := by simpa using h2
  simp only [h2', Bool.false_eq_true, ite_false] at he
  by_cases h3 : n = ``Nat.mul
  · subst h3
    have hf : f = (· * ·) := by simp [LcnfProof.KlSim.binOp] at hk; exact hk.symm
    subst hf
    simp only [beq_self_eq_true, ite_true, Bool.or_eq_true] at he
    rcases he with he | he
    · exact Middle.LcnfInit.RootNatMul.opSem_mul_of_env
        (Middle.LcnfInit.RootNatMul.natMulEnv_of_B he) hN
    · exact Middle.LcnfInit.RootNatMulB.opSem_mul_of_brec
        (Middle.LcnfInit.RootNatMulB.brecEnv_of_B he) hN
  have h3' : (n == ``Nat.mul) = false := by simpa using h3
  simp only [h3', Bool.false_eq_true, ite_false] at he

/-- **The kernel semantics of every `Nat` entry**: on an environment that passes the entry's
decided check, an application of the entry's constant denotes its meaning on numerals.
Counterpart: the agreement of a `prim_funs` entry with its Gallina function (CertiRocq, assumed
there). -/
theorem opSem_of_tbl {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {P : LcnfProof.Prog} :
    ∀ op ∈ Middle.Feat.Builtin.natTblPart, ∀ f, op.kdef = some f → kEnvB op.name σ = true →
      LcnfProof.Keq.NatOK σ P → Middle.LcnfInit.RootNatOp.OpSem σ C op.name f :=
  fun _ _ _ hk he hN => opSem_of_kEnvB hk he hN

/-- The kernel column agrees with the table's source meaning: an entry with a kernel meaning `f`
computes `f` on two numbers. -/
theorem kdef_src : ∀ op ∈ Middle.Feat.Builtin.natTblPart, ∀ f, op.kdef = some f → ∃ o,
    op.src = some o ∧ o.ar = 2 ∧ ∀ a b, o.f (a :: b :: List.nil) = .nat (f a b) := by
  intro op hop f hk
  simp only [Middle.Feat.Builtin.natTblPart, List.mem_map] at hop
  obtain ⟨o, ho, rfl⟩ := hop
  simp only [AsmNat.natOpsN, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Middle.Feat.Builtin.BuiltinOp.kdef, Middle.Feat.Builtin.ofNatOp,
      LcnfProof.KlSim.binOp, AsmNat.opAdd, AsmNat.opSub, AsmNat.opMul, AsmNat.opDiv, AsmNat.opMod,
      AsmNat.opPow, AsmNat.opGcd, AsmNat.opLand, AsmNat.opLor, AsmNat.opXor, AsmNat.opShiftLeft,
      AsmNat.opShiftRight, AsmNat.opPred, AsmNat.opSucc, AsmNat.opLog2, AsmNat.opBeq, AsmNat.opBle,
      AsmNat.opBlt, AsmNat.opDecEq, AsmNat.opDecLt, AsmNat.opDecLe, AsmNat.op1, AsmNat.op2] at hk <;> subst hk <;>
    exact ⟨_, rfl, rfl, fun a b => rfl⟩

/-- The entries whose `OpSem` is proved under a check: `Nat.add`, `Nat.sub`, `Nat.mul`. -/
theorem kEnvB_names {n : Lean.Name} {σ : EvalEnv} (h : kEnvB n σ = true) :
    n = ``Nat.add ∨ n = ``Nat.sub ∨ n = ``Nat.mul := by
  unfold kEnvB at h
  split at h
  · exact .inl (by simpa using ‹(n == ``Nat.add) = true›)
  split at h
  · exact .inr (.inl (by simpa using ‹(n == ``Nat.sub) = true›))
  split at h
  · exact .inr (.inr (by simpa using ‹(n == ``Nat.mul) = true›))
  cases h

end Middle.Feat.Nat
