import Asm.Nat.MachineSpec
import LcnfProof.PassBN.EndToEnd
import LcnfProof.PassB.FuelMono
import Pipeline.Pass

/-!
# Pass B with `Nat` primitives as a pass

* `LBoxS`: λ□ programs (environment and main term) with the strict evaluation `LBEvalS RNatS`, in
  which the axioms for the `Nat` operations are realised and β does not apply to the encoding of a
  number.
* `PureNL`: pass B's λpure programs with `Nat` builtins (`PassB.N.progOfDecls`, builtins
  `natPrimsB`), as declaration arrays, run at `mainName`.
* `passBN : Pass LBoxS PureNL`: the compilation `PassB.N.passBOut` with the check `natChecks`. It is
  correct by `lbox_to_pure_nat`: the λpure value represents the λ□ value (`PassBNRel`), and the value
  of the encoding of a number `x` is `x`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.Sim AsmNat AsmNat.Machine Pipeline

namespace E2E.NatE2E

/-! ## The source language -/

/-- A program of the fragment with the view and configuration of `#erase`. -/
structure NatProg where
  view : EnvView
  cfg : ErasureConfig
  k : KExp

/-- The declarations the `.machine` fragment test collects (empty if it fails). -/
def NatProg.decls (p : NatProg) : List ConstantInfo :=
  match collectDepsMachine p.view p.cfg p.k.toExpr with
  | .ok d => d
  | .error _ => List.nil

/-- The front: the `.machine` fragment test, then the pure eraser; the environment and the main
term of the untyped program. -/
def frontNCompile (p : NatProg) : Except EraseError (GlobalDeclarations × LBTerm) :=
  match collectDepsMachine p.view p.cfg p.k.toExpr with
  | .error err => .error err
  | .ok decls => match erasePure p.view p.cfg decls p.k.toExpr with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- The open steps of the source side, as one structure. -/
structure NatHyp (p : NatProg) : Prop where
  /-- The program is closed (the scoping `Sc`). -/
  sc : p.k.Sc 0
  /-- The open step: the pure eraser over the collected declarations emits `KExp.toLB`
  in an environment with the axioms the realizer needs. -/
  run : MachineHyp p.view p.cfg p.decls p.k
  /-- The emitted program evaluates in the strict λ□ semantics `LBEvalS RNatS`. -/
  strict : ∀ lenv tb, frontNCompile p = .ok (lenv, tb) →
    ∃ w, LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags lenv tb w

/-- Lean programs of the `.machine` fragment under `NatHyp`, with numbers as values. -/
def LeanNat : Lang where
  Prog := { p : NatProg // NatHyp p }
  Val := Nat
  Eval p v := SrcNatM List.nil p.1.k.toExpr v

/-- λ□ programs with the strict evaluation of pass B's proof with `Nat` primitives. -/
def LBoxS : Lang where
  Prog := GlobalDeclarations × LBTerm
  Val := LBTerm
  Eval p v := LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags p.1 p.2 v

/-- Pass B's λpure programs with `Nat` builtins, as declaration arrays run at `mainName`; a program
diverges when every run of the entry is out of fuel. -/
def PureNL : Lang where
  Prog := Array (Decl .impure)
  Val := LcnfProof.Impure.IVal
  Eval ds w := ∃ n, LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
    LcnfProof.PassB.mainName = .ok w
  Diverges ds := ∀ n, LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
    LcnfProof.PassB.mainName = .timeout
  OutOfFuel ds n := LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n LcnfProof.PassB.mainName = .timeout

/-! ## The front -/

/-- The check of the front: the `.machine` fragment test accepts the program. -/
def frontNCheck (p : NatProg) : Bool :=
  match collectDepsMachine p.view p.cfg p.k.toExpr with
  | .ok _ => true
  | .error _ => false

theorem frontNCompile_ok {p : NatProg} {lenv : GlobalDeclarations} {tb : LBTerm}
    (h : frontNCompile p = .ok (lenv, tb)) :
    ∃ inl, collectDepsMachine p.view p.cfg p.k.toExpr = .ok p.decls ∧
      erasePure p.view p.cfg p.decls p.k.toExpr = .ok (.untyped lenv (some tb), inl) := by
  unfold frontNCompile at h
  split at h
  · cases h
  · rename_i decls hc
    have hd : p.decls = decls := by simp [NatProg.decls, hc]
    rw [hd]
    split at h
    · cases h
    · rename_i lenv' tb' inl hp
      cases h
      exact ⟨inl, hc, hp⟩
    · cases h

/-- **The main theorem as a pass.** The λ□ value is the encoding of the source number. -/
def frontN : Pass LeanNat LBoxS where
  Err := EraseError
  compile p := frontNCompile p.1
  check p := frontNCheck p.1
  Rel _ v w := w = enc v
  correct := by
    rintro ⟨p, H⟩ ⟨lenv, tb⟩ v - hq hev
    obtain ⟨inl, hfrag, hrun⟩ := frontNCompile_ok hq
    obtain ⟨lenv', inl', tb', hp, -, huniq, -, -⟩ :=
      erase_correct_machine.{0} H.sc hfrag H.run hev
    rw [hrun] at hp
    cases hp
    obtain ⟨w, hw⟩ := H.strict lenv tb hq
    have := huniq w (LcnfProof.PassB.N.LBEvalS.toRNat hw)
    subst this
    exact ⟨_, hw, rfl⟩

/-! ## Pass B with `Nat` primitives -/

/-- The relation of pass B with `Nat` primitives: the λpure value represents a λ□env value that represents the λ□
value. -/
def PassBNRel (p : GlobalDeclarations × LBTerm) (v : LBTerm) (w : LcnfProof.Impure.IVal) : Prop :=
  ∃ out, LcnfProof.PassB.N.passBOut p.1 p.2 = .ok out ∧
    ∃ rv, LcnfProof.LBEnv.G0.ReprG rv v ∧ LcnfProof.PassB.N.W p.1 (LcnfProof.PassB.originOf out) rv w

/-- The λpure run of a program is unique (fuel monotonicity). -/
theorem evalDecl_unique {P : LcnfProof.Impure.IProg} {c : Name} {n m : Nat} {w w' : LcnfProof.Impure.IVal}
    (h : LcnfProof.Impure.evalDecl P n c = .ok w) (h' : LcnfProof.Impure.evalDecl P m c = .ok w') :
    w = w' := by
  have e1 := LcnfProof.Impure.evalDecl_mono h (Nat.le_max_left n m)
  have e2 := LcnfProof.Impure.evalDecl_mono h' (Nat.le_max_right n m)
  rw [e1] at e2
  cases e2
  rfl

/-- **Pass B with `Nat` primitives as a pass**: `passBOut`, check `natChecks`, correct by
`lbox_to_pure_nat` and, on a number, `lbox_to_pure_nat_num`. The relation: `PassBNRel`, and the
λpure value of the encoding of `x` is the number `x`. -/
def passBN : Pass LBoxS PureNL where
  Err := LcnfProof.PassB.PassBError
  compile p := (LcnfProof.PassB.N.passBOut p.1 p.2).map (·.decls)
  check p := LcnfProof.PassB.N.natChecks p.1 p.2
  Rel p v w := PassBNRel p v w ∧ ∀ x, v = enc x → w = .num x
  correct := by
    rintro ⟨lenv, t⟩ ds v hk hq hv
    match hout : LcnfProof.PassB.N.passBOut lenv t with
    | .error e => simp [hout, Except.map] at hq
    | .ok out =>
      simp only [hout, Except.map] at hq
      cases hq
      obtain ⟨-, n, w, rv, hw, hr, hW⟩ := LcnfProof.PassB.N.lbox_to_pure_nat hv hk hout
      refine ⟨w, ⟨n, hw⟩, ⟨out, hout, rv, hr, hW⟩, ?_⟩
      intro x hx
      subst hx
      obtain ⟨-, m, hm⟩ := LcnfProof.PassB.N.lbox_to_pure_nat_num hv hk hout
      exact evalDecl_unique hw hm

end E2E.NatE2E
