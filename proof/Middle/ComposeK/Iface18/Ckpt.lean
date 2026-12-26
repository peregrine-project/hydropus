import EraseProof.MachineEnv.DivM0
import EraseProof.MachineEnv.DivM5
import Middle.ComposeK.Iface17.ChainH
import Middle.FrontProg.EnvLit.CGen

/-!
# The compiler theorem with a value, with the environment generated in runs

A program with `<` or `≤` declares `Nat.decLe`, and with it Lean's proofs about `Nat.ble` (148 declarations
at `ltIf`). The kernel's generation of the environment in one run then needs more than
12 GB. Here it is cut into runs of `n` items each, with a checkpoint literal between two runs, by the
lemmas of `EraseProof/MachineEnv/DivM0.lean` and `DivM5.lean`. The program keeps
Lean's own proofs.

* `restN n k P`: the program `P` without its newest `k * n` items; `OkAt P L`: the generation on `P`
  succeeds, with the data of the literal `L`;
* `#ckpt_base`, `#ckpt_step`: one run each;
* `leanVeirValue_of_okAt`: the theorem from the checks on the last literal.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivM
open EraseProof.ProgModel.Gen Pipeline.Spec
open Metalean (EnvWF Env Sigs)

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

/-! ## Runs -/

/-- The newest `n` items of `P` and the older rest. -/
def cutN (n : Nat) (P : List ConstantInfo) : List Item × List ConstantInfo :=
  match takeItems n P with
  | some ⟨x, _⟩ => x
  | none => (List.nil, P)

theorem cutN_eq (n : Nat) (P : List ConstantInfo) : itemsOn (cutN n P).2 (cutN n P).1 = P := by
  unfold cutN
  split
  · rename_i x hx _
    exact hx
  · rfl

/-- `P` without its newest `k * n` items. -/
def restN (n : Nat) : Nat → List ConstantInfo → List ConstantInfo
  | 0, P => P
  | k + 1, P => (cutN n (restN n k P)).2

/-- The generation of the environment succeeds on `P`, with the data of `L`. -/
def OkAt (P : List ConstantInfo) (L : CLit) : Prop :=
  ∃ g : GEnv P, buildEnv 300 300 P.length P = .ok g ∧ cMatch g L = true

theorem OkAt.props {P : List ConstantInfo} {L : CLit} (h : OkAt P L) :
    ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E := by
  obtain ⟨g, -, hm⟩ := h
  exact cLit_props hm

theorem okAt_base {P : List ConstantInfo} {L : CLit}
    (h : (buildEnv 300 300 P.length P).map (cMatch · L) = .ok true) : OkAt P L :=
  except_map_ok h

/-- **One run**: from the literal `L₀` of the older rest over the newest `n` items. The run is the last
premise: its allocations count against the heartbeats of what is elaborated after it. -/
theorem okAt_step {P : List ConstantInfo} {n : Nat} {L₀ L : CLit} (h₀ : OkAt (cutN n P).2 L₀)
    (hf : (cutN n P).1.length + (cutN n P).2.length ≤ P.length)
    (hr : (buildOnItems 300 300 (L₀.genv h₀.props) (cutN n P).1).map (cMatch · L) = .ok true) :
    OkAt P L := by
  have hp := h₀.props
  have hr' : (buildOnItems 300 300 (L₀.genv hp) (cutN n P).1).map (cMatch · L) = .ok true := hr
  obtain ⟨g, hA, hm⟩ := h₀
  obtain ⟨g', hB, hm'⟩ := checkpoint_step hA hm hp hr'
  have hB' := buildEnv_fuel_le hf hB
  revert g'
  rw [cutN_eq]
  intro g' _ hm' hB'
  exact ⟨g', hB', hm'⟩

/-- `#ckpt_lit L : s, n, k`: the literal `L` of `restN n k s.P`. A command of its own, as the compiled run
counts against the heartbeats of the command it is in. -/
macro "#ckpt_lit " L:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(#clit $L := clitRun 300 300 (restN $n $k (FrontSrc.P $s)).length (restN $n $k (FrontSrc.P $s)) over
      sigsOf (restN $n $k (FrontSrc.P $s)).length (restN $n $k (FrontSrc.P $s)))

/-- `#ckpt_base L h : s, n, k`: the theorem `h : OkAt (restN n k s.P) L`, in one run. -/
macro "#ckpt_base " L:ident hL:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(theorem $hL : OkAt (restN $n $k (FrontSrc.P $s)) $L := okAt_base (by decide +kernel))

/-- `#ckpt_step L h from L₀ h₀ : s, n, k`: the theorem `h : OkAt (restN n k s.P) L`, by a run from the
literal `L₀` of `restN n (k + 1) s.P`. -/
macro "#ckpt_step " L:ident hL:ident " from " L₀:ident h₀:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(theorem $hL : OkAt (restN $n $k (FrontSrc.P $s)) $L :=
      okAt_step (n := $n) (L₀ := $L₀) $h₀ (by decide +kernel) (by decide +kernel))

/-! ## The checks on the last literal -/

/-- The conditions of `frontGen` beside the generation of the environment. -/
structure MainAt (s : FrontSrc) (L : CLit) (hE : EnvWF L.E) : Prop where
  names : viewNamesB s.view s.names = true
  pre : (preDefsCheck 300 300 L.E L.B hE s.view s.cfg s.P).toBool = true
  main : mainB 300 300 L.E L.B hE s.e = true

/-- `decOpB` at the comparison `o`, with the test `f` in place of its three. -/
def decPart {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (o : DecOp)
    (f : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → ι = Metalean.Nat.sig → Bool) :
    Bool :=
  (B o.op).isNone || (decNPB E B &&
    match B ``Nat with
    | some (.ind (ι := ι) ηN s) =>
      match natSig? ι with
      | some ⟨h⟩ => s.val == 0 && f ηN h
      | none => false
    | _ => false)

/-- The three tests of `decOpB` at `o`, in a run each. -/
structure DecAt {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (o : DecOp) : Prop where
  prop : decPart E B o (fun ηN h => typedB 300 300 E hE B (pDec o.op) (tyP3 ηN h)) = true
  pf : decPart E B o (fun ηN h => typedB 300 300 E hE B (hDec o.op) (tyP3 ηN h)) = true
  eqn : decPart E B o (fun ηN _ => eqnB 300 300 E hE B ηN o.op) = true

/-- The checks of the operations, in a run each. -/
structure OpsAt {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Prop where
  all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone) = true
  ble : bleEqB 300 E hE B = true
  add : addEqB 300 E hE B = true
  beq : beqEqB 300 E hE B = true
  sub : subEqB 300 E hE B = true
  mul : mulEqB 300 E hE B = true
  shl : shlEqB 300 E hE B = true
  rest : (powEqB 300 E hE B && DivGo.divEqB 300 E hE B && shrEqB 300 E hE B &&
    ModGo.modEqB 300 E hE B && GcdFix.gcdEqB 300 E hE B && BitFix.bitEqB 300 E hE B ``Nat.land and &&
    BitFix.bitEqB 300 E hE B ``Nat.lor or && BitFix.bitEqB 300 E hE B ``Nat.xor bne) = true
  dec : ∀ o ∈ decOps, DecAt E hE B o

theorem decOpB_of_parts {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ o ∈ decOps, DecAt E hE B o) : decOpB 300 300 E hE B = true := by
  unfold decOpB
  rw [List.all_eq_true]
  intro o ho
  obtain ⟨h1, h2, h3⟩ := h o ho
  unfold decPart at h1 h2 h3
  by_cases hn : (B o.op).isNone = true
  · rw [hn]; rfl
  · rw [Bool.eq_false_iff.2 hn, Bool.false_or, Bool.and_eq_true] at h1 h2 h3 ⊢
    refine ⟨h1.1, ?_⟩
    replace h1 := h1.2
    replace h2 := h2.2
    replace h3 := h3.2
    generalize B ``Nat = b at h1 h2 h3 ⊢
    split at h1
    · rename_i ι ηN s
      generalize hx : natSig? ι = x at h1 h2 h3 ⊢
      cases x with
      | none => cases h1
      | some p =>
        obtain ⟨hp⟩ := p
        simp only [hx, Bool.and_eq_true] at h1 h2 h3 ⊢
        exact ⟨⟨⟨h1.1, h1.2⟩, h2.2⟩, h3.2⟩
    · cases h1

theorem kernelOpsB_of_opsAt {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ} (h : OpsAt E hE B) :
    kernelOpsB 300 E hE B = true := by
  have hr := h.rest
  simp only [Bool.and_eq_true] at hr
  simp only [kernelOpsB, moreEqB, Bool.and_eq_true, h.ble, h.add, h.beq, h.sub, h.mul, h.shl, hr,
    decOpB_of_parts h.dec, h.all, and_self]

/-- The checks of the environment. -/
structure EnvAt (s : FrontSrc) (L : CLit) (hE : EnvWF L.E) : Prop where
  sigma : (machineSigmaB s.view s.cfg s.P && natBindsB L.B && boolBindsB L.B && boolNPB L.E L.B) = true
  ops : OpsAt L.E hE L.B
  fo : foChecksB 300 L.E hE L.B = true
  types : EraseProof.Machine.Iface2.opTypesB 300 L.E hE L.B = true

/-- The hook at the recursors, on an environment. -/
def hookOn (s : FrontSrc) (ζ : Sigs) (E : Env ζ) (_ : EnvWF E) (B : Binds ζ) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => EraseProof.Machine.Iface17.recHookB s.view s.cfg E B D
  | .error _ => false

/-- The run of the source, on an environment. -/
def evalOn (s : FrontSrc) (fuel n : Nat) (ζ : Sigs) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  runsTo (evalMA (evalEnvOf s.view s.cfg s.P) (cvOf 300 300 E B hE (evalEnvOf s.view s.cfg s.P)) fuel
    s.e) n

variable {s : FrontSrc} {L : CLit}

theorem genOn_of_okAt (h : OkAt s.P L) (hm : MainAt s L h.props.2) :
    GenOn s L.E h.props.2 L.B := by
  have hp := h.props
  obtain ⟨g, hA, hg⟩ := h
  exact frontGen_of_cLit hA hg hp hm.names hm.pre hm.main

/-- **The compiler theorem with a value from the checks on the literal of the last run.** Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem leanVeirValue_of_okAt {fuel n n₀ : Nat} (hcfg : s.cfg = cfgK) (h : OkAt s.P L)
    (hm : MainAt s L h.props.2) (he : EnvAt s L h.props.2)
    (hk : hookOn s L.ζ L.E h.props.2 L.B = true) (hv : evalOn s fuel n L.ζ L.E h.props.2 L.B = true)
    (hc : frontCHB s = true) (hr : (runKE n₀ s).isSome = true) : LeanVeirValue s n₀ n := by
  have hg := genOn_of_okAt h hm
  have h1 := k1EnvCheck_of_gen hg he.sigma (kernelOpsB_of_opsAt he.ops) he.fo
  have h2 := opTypes_of_gen hg he.types
  refine leanVeirValue_ofH3 (k := 300) (tk := 300) (k' := 300) (fuel := fuel) hcfg ?_
    (k1EnvRun_of_gen hg _ (hookOn s) (fun _ => rfl) hk)
    (k1EnvRun_of_gen hg _ (evalOn s fuel n) (fun _ => rfl) hv) hc hr
  unfold k1EnvCheck at h1
  unfold k1EnvRun at h2 ⊢
  split at h1
  · rename_i r hr'
    rw [hr'] at h2 ⊢
    exact Bool.and_eq_true_iff.2 ⟨h1, h2⟩
  · cases h1

/-! ## One environment, many main terms -/

/-- The source `s` with the main term `e`. The generated environment is that of `s`. -/
def withMain (s : FrontSrc) (e : Lean.Expr) : FrontSrc := { s with e := e }

/-- The checks that do not depend on the main term. -/
structure EnvOk (s : FrontSrc) (L : CLit) : Prop where
  gen : OkAt s.P L
  names : viewNamesB s.view s.names = true
  pre : (preDefsCheck 300 300 L.E L.B gen.props.2 s.view s.cfg s.P).toBool = true
  env : EnvAt s L gen.props.2

/-- The checks of the main term `e` with the value `n`. -/
structure TestOn {s : FrontSrc} {L : CLit} (h : EnvOk s L) (e : Lean.Expr) (n : Nat) : Prop where
  main : mainB 300 300 L.E L.B h.gen.props.2 e = true
  hook : hookOn (withMain s e) L.ζ L.E h.gen.props.2 L.B = true
  value : evalOn (withMain s e) 400 n L.ζ L.E h.gen.props.2 L.B = true
  front : frontCHB (withMain s e) = true
  run : (runKE 3 (withMain s e)).isSome = true

/-- **The compiler theorem at `e`, with the value `n`.** Counterpart: none. -/
theorem value_of_test {s : FrontSrc} {L : CLit} {h : EnvOk s L} {e : Lean.Expr} {n : Nat}
    (hcfg : s.cfg = cfgK) (t : TestOn h e n) : LeanVeirValue (withMain s e) 3 n :=
  leanVeirValue_of_okAt (s := withMain s e) (L := L) (fuel := 400) hcfg h.gen
    ⟨h.names, h.pre, t.main⟩ ⟨h.env.sigma, h.env.ops, h.env.fo, h.env.types⟩ t.hook t.value t.front t.run

end Middle.ComposeK.Iface18
