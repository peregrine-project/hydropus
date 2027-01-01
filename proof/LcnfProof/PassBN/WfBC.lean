import LcnfProof.PassBN.WfB
import Middle.Shrink.Fun

/-!
# The precondition of pass B: operations and sizes

`WfLB p` does not ensure that the output of pass B satisfies `WfPure`. Two classes of programs are
excluded here:

* a reachable realised axiom whose operation is outside `goodW` (`Nat.pred`, `Nat.succ`, the `UInt` operations of `natOps`):
  pass B calls it, and `wcheck`, a part of `WfPure`, refuses the call (`B_wf_counterexample`,
  `WfCex.lean`);
* a constructor of `lenv` of arity at least `2 ^ 16`: pass B emits its wrapper with that many
  parameters, which `arB`, a part of `WfPure`, refuses.

`WfLBE p` adds to `WfLB p` the decidable conditions `opsB` (every reachable constant without body
that pass B calls is realised by an operation of `goodW`) and `sizeEB` (the main term and the
reachable bodies below `2 ^ 15` nodes or below `2 ^ 16` nested binders, which bounds the parameters
of the lifted globals, and every constructor arity of `lenv` below `2 ^ 15`). `WfLBE` does not suffice either
(`B_wf_corrected_counterexample`, `WfCex.lean`); `WfBC2.lean` and `WfBC3.lean` add further conditions.

Counterpart: none in CertiRocq, whose λANF has no partial primitive table.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat AsmNat.NonVacuity
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-! ## The added conditions -/

/-- The realised axioms reachable from the main term have an operation of `goodW`: every
reachable constant without body whose operation `natOpOf` names is one of the operations
of `goodW`, those that the λpure emitter supports. (A constant without body and without operation makes pass B fail.) -/
def opsB (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  (reachable lenv t).all fun kn => match lookupConst lenv kn with
    | some { cst_body := none } => match natOpOf kn with
      | some op => goodW.contains op.name
      | none => true
    | _ => true

/-- The constructor arities of `lenv` (parameters and fields) are below `2 ^ 15`. -/
def ctorArB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun d => match d.2 with
    | .inductiveDecl mib => mib.bodies.all fun oib =>
        oib.ctors.all fun cb => decide (mib.npars + cb.nargs < 2 ^ 15)
    | _ => true

mutual
/-- The number of binders that pass B can have in scope inside `t`: the length of the environment
of `compileTerm` grows by at most `depth t`. -/
def depth : LBTerm → Nat
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => 0
  | .lambda _ b => depth b + 1
  | .letIn _ b c => max (depth b) (depth c + 1)
  | .app f a => max (depth f) (depth a)
  | .construct _ _ as => depthL as
  | .case _ d bs => max (depth d) (depthB bs)
  | .proj _ d => depth d
  | .fix ds _ => depthD ds + ds.length + 1
/-- `depth` of argument lists. -/
def depthL : List LBTerm → Nat
  | [] => 0
  | a :: as => max (depth a) (depthL as)
/-- `depth` of case branches: a branch binds the fields. -/
def depthB : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (ns, b) :: bs => max (depth b + ns.length) (depthB bs)
/-- `depth` of fixpoint bodies. -/
def depthD : List (@FixDef LBTerm) → Nat
  | [] => 0
  | ⟨_, b, _⟩ :: ds => max (depth b) (depthD ds)
end

/-- The bound of the parameters of the lifted globals of `t`: fewer than `2 ^ 15` nodes, or fewer
than `2 ^ 16` nested binders. A long list of literals has many nodes and few nested binders. -/
def sizeOK (t : LBTerm) : Bool := decide (Middle.size t < 2 ^ 15) || decide (depth t < 2 ^ 16)

/-- The sizes: `sizeOK` of the main term and of the reachable bodies, and `ctorArB`. -/
def sizeEB (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  sizeOK t &&
  (reachable lenv t).all (fun kn => match lookupConst lenv kn with
    | some { cst_body := some b } => sizeOK b
    | _ => true) &&
  ctorArB lenv

/-- **The first precondition of pass B**: `WfLB` with `opsB` and `sizeEB`. -/
structure WfLBE (p : LProg) : Prop where
  wf : WfLB p
  ops : opsB p.1 p.2 = true
  size : sizeEB p.1 p.2 = true

/-- Pass B maps programs that satisfy `WfLBE` to programs that satisfy `WfPure`. This is false
(`B_wf_corrected_counterexample`). -/
def B_wf_corrected_statement : Prop :=
  ∀ (p : LProg) (out : PassBOut), WfLBE p → passBOut p.1 p.2 = .ok out → WfPure out.decls

/-- The corrected `B_statement`: the corrected invariant and the pinned correctness. -/
def B_corrected_statement : Prop :=
  B_wf_corrected_statement ∧
  (∀ (p : LProg) (out : PassBOut) (n : Nat), WfLB p →
    passBOut p.1 p.2 = .ok out → LBoxN.Eval p n → PureN.Eval out.decls n)

/-- The program fails `opsB`. -/
theorem opsB_LL : opsB LL TL = false := by decide +kernel

/-! ## Non-vacuity: programs that satisfy `WfLBE` and whose output satisfies `WfPure` -/

theorem wfLBE_L1 : WfLBE (L1, T1) :=
  ⟨wfLB_of_checks (by decide +kernel) Instance.chk1, by decide +kernel, by decide +kernel⟩

theorem wfPure_out1 : WfPure Instance.out1.decls := (wfPure_iff _).mpr (by decide +kernel)

/-- The program with `Nat.gcd` satisfies the corrected precondition. -/
theorem wfLBE_L2 : WfLBE (L2, T2) := ⟨wfLB_L2, by decide +kernel, by decide +kernel⟩

theorem wfPure_out2 : WfPure Instance.out2.decls := (wfPure_iff _).mpr (by decide +kernel)

theorem wfLBE_R3 : WfLBE (Instance.LR3, Instance.TR3) :=
  ⟨wfLB_of_checks (by decide +kernel) Instance.chk3, by decide +kernel, by decide +kernel⟩

theorem wfPure_out3 : WfPure Instance.out3.decls := (wfPure_iff _).mpr (by decide +kernel)

/-- The corrected invariant on `(L1, T1)` (`2 ^ 100 + 1`) and on `(LR3, TR3)` (a structural
recursion, compiled with a lifted fixpoint). -/
theorem B_wf_corrected_instances :
    (WfLBE (L1, T1) ∧ passBOut L1 T1 = .ok Instance.out1 ∧ WfPure Instance.out1.decls) ∧
    (WfLBE (Instance.LR3, Instance.TR3) ∧
      passBOut Instance.LR3 Instance.TR3 = .ok Instance.out3 ∧ WfPure Instance.out3.decls) :=
  ⟨⟨wfLBE_L1, Instance.passBOut1, wfPure_out1⟩, ⟨wfLBE_R3, Instance.passBOut3, wfPure_out3⟩⟩

/-! ## The compiler -/

theorem passBCompile_ok {p : LProg} {ds : Array (Decl .impure)} (hq : passBCompile p = .ok ds) :
    ∃ out, passBOut p.1 p.2 = .ok out ∧ ds = out.decls := by
  unfold passBCompile at hq
  rcases ho : passBOut p.1 p.2 with e | out
  · simp [ho, Except.map] at hq
  · rw [ho] at hq
    cases hq
    exact ⟨out, rfl, rfl⟩

/-- **Pass B as a pass with invariants, `pre := WfLB`, `post := True`**: no hypothesis, no
Boolean check. -/
def passBPassT : PassI LBoxN PureN where
  Err := PassBError
  compile := passBCompile
  pre := WfLB
  post _ := True
  Rel _ n m := m = n
  wf := fun _ _ => trivial
  correct := by
    intro p ds n hp hq hv
    obtain ⟨out, ho, rfl⟩ := passBCompile_ok hq
    exact ⟨n, passB_correct_wfLB p out n hp ho hv, rfl⟩

/-- **Pass B as a pass with invariants, `pre := WfLBE`, `post := WfPure`**, from the corrected
invariant. -/
def passBPassE (H : B_wf_corrected_statement) : PassI LBoxN PureN where
  Err := PassBError
  compile := passBCompile
  pre := WfLBE
  post := WfPure
  Rel _ n m := m = n
  wf := by
    intro p ds hp hq
    obtain ⟨out, ho, rfl⟩ := passBCompile_ok hq
    exact H p out hp ho
  correct := by
    intro p ds n hp hq hv
    obtain ⟨out, ho, rfl⟩ := passBCompile_ok hq
    exact ⟨n, passB_correct_wfLB p out n hp.wf ho hv, rfl⟩

/-- The corrected statement gives the pinned one on the programs that satisfy `opsB` and
`sizeEB`; the pinned correctness holds unconditionally (`B_correct_statement`). -/
theorem B_corrected_of (H : B_wf_corrected_statement) : B_corrected_statement :=
  ⟨H, B_correct_statement⟩

end LcnfProof.PassB.N.WfB

