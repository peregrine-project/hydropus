import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.PrimP1.LitEnv
import Middle.Typed.RunsM

/-!
# A table of operations, each with its equation

An entry of the front's table is an operation of the kernel table, the operations whose equations it uses, a check of a
program's environment, and **the equation as a field**: the check and the equations below it give `OpEqAt`. The theorems
here are for every table, so a new operation, or a new way to check an old one, is a new entry and no change of them.

* `OpEntry`, `TableOK` (no program occurs in it), `Checked`, `Covers`;
* `opEqAt_of_table`: the equations of all operations that the program declares;
* `leanVeir_of_table`: **the compiler theorem over a table**; `value_of_table`: with a value, on a literal;
* `natTable`: today's fourteen operations with today's checks. `checked_natTable`, `covers_natTable`: `kernelOpsB` gives the
  premises, so today's theorem is the instance `natTable` (`leanVeir_of_gen_table`).

The three comparisons with a `Decidable` result have no `OpEqAt`; they stay with `decOpB`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivM
open AsmNat Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf EraseProof.ProgModel.Gen EraseProof.Machine.Trav.M
open Middle.ComposeK (compileK4E)
open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18
open EraseProof.Machine.Iface4 EraseProof.Machine.Iface11 EraseProof.Machine.Iface17
open Metalean (EnvWF Env Sigs)

namespace Middle.Prim

/-! ## Entries -/

/-- An operation of the front with its equation. -/
structure OpEntry where
  /-- the name, the arity and the meaning -/
  op : NatOp
  /-- the operations whose equations it uses -/
  deps : List NatOp
  /-- what is checked of the environment of a program -/
  chk : ∀ {ζ : Sigs} (E : Env ζ), EnvWF E → Binds ζ → Prop
  /-- **the equation**: on literals the constant equals its meaning, if the program declares it -/
  eqn : ∀ {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}, chk E hE B →
    (∀ d ∈ deps, OpEqAt E B d.name d) → OpEqAt E B op.name op

/-- Each entry is an operation of the kernel table and uses only entries after it. -/
def TableOK : List OpEntry → Prop
  | [] => True
  | e :: T => kernelOp? e.op.name = some e.op ∧ (∀ d ∈ e.deps, ∃ e' ∈ T, e'.op = d) ∧ TableOK T

variable {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}

/-- The checks of all entries. -/
def Checked (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (T : List OpEntry) : Prop :=
  ∀ e ∈ T, e.chk E hE B

/-- Every operation of the kernel table that the program declares is an entry or a comparison. -/
def Covers (B : Binds ζ) (T : List OpEntry) : Prop :=
  ∀ op ∈ kernelOps, (T.any fun e => e.op.name == op.name) = true ∨ (decOp? op.name).isSome = true ∨
    B op.name = none

theorem kernelOp?_of_mem : ∀ {T : List OpEntry}, TableOK T → ∀ e ∈ T, kernelOp? e.op.name = some e.op
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, h, _, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact kernelOp?_of_mem h.2.2 _ he

/-- The equations of the entries. -/
theorem eqn_of_mem : ∀ {T : List OpEntry}, TableOK T → Checked E hE B T →
    ∀ e ∈ T, OpEqAt E B e.op.name e.op
  | [], _, _, _, h => absurd h List.not_mem_nil
  | a :: T, h, hc, e, he => by
    have ih := eqn_of_mem (T := T) h.2.2 (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.1 he with rfl | he
    · refine e.eqn (hc e List.mem_cons_self) fun d hd => ?_
      obtain ⟨e', he', rfl⟩ := h.2.1 d hd
      exact ih e' he'
    · exact ih e he

/-- **The equations of all operations that the program declares**, from a table. -/
theorem opEqAt_of_table {T : List OpEntry} (hT : TableOK T) (hv : Covers B T) (hc : Checked E hE B T) :
    ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op := by
  intro c op hk hd
  obtain ⟨hm, rfl⟩ := kernelOp?_some hk
  rcases hv op hm with h | h | h
  · obtain ⟨e, he, hn⟩ := List.any_eq_true.1 h
    have hn' : e.op.name = op.name := beq_iff_eq.1 hn
    have h1 := kernelOp?_of_mem hT e he
    rw [hn', hk] at h1
    cases h1
    exact eqn_of_mem hT hc e he
  · rw [hd] at h
    cases h
  · intro bc hb
    rw [h] at hb
    cases hb

/-! ## The compiler theorem over a table -/

/-- What is checked of a generated front program, with the equations by a table. -/
structure GenT (T : List OpEntry) {s : FrontSrc} (r : FrontOK s) : Prop where
  sigma : (machineSigmaB r.1.view r.1.cfg r.1.P && natBindsB r.1.B && boolBindsB r.1.B &&
    boolNPB r.1.E r.1.B) = true
  covers : Covers r.1.B T
  checked : Checked r.1.E r.2.2.2.2.2.2.hwf r.1.B T
  dec : decOpB 300 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B = true
  fo : foChecksB 300 r.1.E r.2.2.2.2.2.2.hwf r.1.B = true
  types : EraseProof.Machine.Iface2.opTypesR 300 r = true

theorem GenT.src {T : List OpEntry} {s : FrontSrc} {r : FrontOK s} (hT : TableOK T) (h : GenT T r) :
    MachineSrc r.1.E r.1.B r.1.lps r.1.σ :=
  Middle.Typed.machineSrc_of_ops r h.sigma (opEqAt_of_table hT h.covers h.checked) h.dec h.fo

/-- **The compiler theorem over a table of operations**: `leanVeir_of_gen` with any table in place of `kernelOpsB`.
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeir_of_table {T : List OpEntry} (hT : TableOK T) {s : FrontSrc} (r : FrontOK s)
    (hcfg : s.cfg = cfgK) (h : GenT T r) (hf : Middle.ComposeK.Iface9.frontEndB s = true)
    (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  have hM := h.src hT
  have ho := h.types
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  exact ⟨p, hP, hv, hcf, hl, he, hH, leanVeir_at hcfg hP hv hcf he hH hM
    (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hc⟩

/-- **The compiler theorem with a value, over a table**: `leanVeirValue_of_genHB` with any table. -/
theorem leanVeirValue_of_table {T : List OpEntry} (hT : TableOK T) {s : FrontSrc} (r : FrontOK s)
    {fuel n n₀ : Nat} (hcfg : s.cfg = cfgK) (h : GenT T r) (hev : evalRunRK 300 300 fuel n r = true)
    (hk : hookRB r = true) (hc : frontCHB s = true) (hr : (runKE n₀ s).isSome = true) :
    LeanVeirValue s n₀ n := by
  have hM := h.src hT
  have ho := h.types
  obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.1 hc
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  obtain ⟨ds, hds, hcp⟩ := compileK4E_of_run hv hcf he hr
  have hE : LeanMN.Eval p n := by
    refine ⟨_, ?_, rfl⟩
    have h1 := evalMA_sound _ _ _ (cRecC_cvOf 300 300 p.E p.B hH.hwf _) fuel s.e _ (runsTo_some hev)
    unfold FrontProg.σ
    rw [hP, hv, hcf, hl, he]
    exact h1
  have hT' : ∀ D, collectDepsMachine s.view s.cfg s.e = .ok D →
      CoreEnvM p.E p.B p.P D p.view p.cfg →
      EraseProof.Machine.Iface12.HookT p.view p.cfg p.E p.B D
        (@EraseProof.Machine.Iface15.QC recFlagAny p.view p.cfg D) := fun D hD hG => by
    refine hookT_of_R6B hG ?_
    unfold hookRB at hk
    rw [hD] at hk
    rw [hv, hcf]
    exact hk
  exact ⟨p, ds, hP, hv, hcf, hl, he, hH, hE, hds, hcp, fun l q h3 h4 h5 rt =>
    @leanVeir_atG recFlagAny s p hcfg hP hv hcf he hH hM
      (EraseProof.Machine.Iface2.opTypes_of_B ho) hT' hf hc n₀ l ds q hcp h3 h4 h5 n hE rt⟩

/-! ## On a literal -/

/-- The checks of the environment of `s` on the literal `L`, with the equations by the table `T`. The field `gen` asks that
`L` is the environment of the program, and not that the generator computes it (`litAt_of_okAt`). -/
structure EnvOkT (T : List OpEntry) (s : FrontSrc) (L : CLit) : Prop where
  gen : LitAt s.P L
  names : viewNamesB s.view s.names = true
  pre : (preDefsCheck 300 300 L.E L.B gen.props.2 s.view s.cfg s.P).toBool = true
  sigma : (machineSigmaB s.view s.cfg s.P && natBindsB L.B && boolBindsB L.B && boolNPB L.E L.B) = true
  covers : Covers L.B T
  checked : Checked L.E gen.props.2 L.B T
  dec : ∀ o ∈ decOps, DecAt L.E gen.props.2 L.B o
  fo : foChecksB 300 L.E gen.props.2 L.B = true
  types : EraseProof.Machine.Iface2.opTypesB 300 L.E gen.props.2 L.B = true

/-- **The compiler theorem with a value, over a table, from the checks on a literal.** Counterpart: none. -/
theorem value_of_table {T : List OpEntry} (hT : TableOK T) {s : FrontSrc} {L : CLit} {fuel n n₀ : Nat}
    (hcfg : s.cfg = cfgK) (h : EnvOkT T s L) (hm : mainB 300 300 L.E L.B h.gen.props.2 s.e = true)
    (hk : hookOn s L.ζ L.E h.gen.props.2 L.B = true)
    (hv : evalOn s fuel n L.ζ L.E h.gen.props.2 L.B = true) (hc : frontCHB s = true)
    (hr : (runKE n₀ s).isSome = true) : LeanVeirValue s n₀ n := by
  classical
  obtain ⟨r, hF⟩ := frontOK_of_lit h.gen ⟨h.names, h.pre, hm⟩
  obtain ⟨hP, hvw, hcf, -⟩ := r.2
  refine leanVeirValue_of_table (fuel := fuel) hT r hcfg ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ hc hr
  · rw [hP, hvw, hcf]
    exact (hF fun _ E _ B => machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB E B).trans
      h.sigma
  · exact of_decide_eq_true
      ((hF fun _ _ _ B => decide (Covers B T)).trans (decide_eq_true h.covers))
  · exact of_decide_eq_true
      ((hF fun _ E hE B => decide (Checked E hE B T)).trans (decide_eq_true h.checked))
  · exact (hF fun _ E hE B => decOpB 300 300 E hE B).trans (decOpB_of_parts h.dec)
  · exact (hF fun _ E hE B => foChecksB 300 E hE B).trans h.fo
  · exact (hF fun _ E hE B => EraseProof.Machine.Iface2.opTypesB 300 E hE B).trans h.types
  · exact (hF (evalOn s fuel n)).trans hv
  · exact (hF (hookOn s)).trans hk

/-! ## Today's operations -/

theorem depsNil {P : NatOp → Prop} : ∀ d ∈ ([] : List NatOp), P d := fun _ h => absurd h List.not_mem_nil

def bleE : OpEntry := ⟨opBle, [], fun E hE B => bleEqB 300 E hE B = true, fun h _ => opEqAt_ble_of_B h⟩
def addE : OpEntry := ⟨opAdd, [], fun E hE B => addEqB 300 E hE B = true, fun h _ => opEqAt_add_of_B h⟩
def beqE : OpEntry := ⟨opBeq, [], fun E hE B => beqEqB 300 E hE B = true, fun h _ => opEqAt_beq_of_B h⟩
def subE : OpEntry := ⟨opSub, [], fun E hE B => subEqB 300 E hE B = true, fun h _ => opEqAt_sub_of_B h⟩
def mulE : OpEntry := ⟨opMul, [opAdd], fun E hE B => mulEqB 300 E hE B = true,
  fun h hd => opEqAt_mul_of_B h (hd opAdd (by simp))⟩
def shlE : OpEntry := ⟨opShiftLeft, [opMul], fun E hE B => shlEqB 300 E hE B = true,
  fun h hd => opEqAt_shl_of_B h (hd opMul (by simp))⟩
def powE : OpEntry := ⟨opPow, [opMul], fun E hE B => powEqB 300 E hE B = true,
  fun h hd => opEqAt_pow_of_B h (hd opMul (by simp))⟩
def divE : OpEntry := ⟨opDiv, [opSub, opBle], fun E hE B => DivGo.divEqB 300 E hE B = true,
  fun h hd => DivGo.opEqAt_div_of_B h (hd opSub (by simp)) (hd opBle (by simp))⟩
def shrE : OpEntry := ⟨opShiftRight, [opDiv], fun E hE B => shrEqB 300 E hE B = true,
  fun h hd => opEqAt_shr_of_B h (hd opDiv (by simp))⟩
def modE : OpEntry := ⟨opMod, [opSub, opBle], fun E hE B => ModGo.modEqB 300 E hE B = true,
  fun h hd => ModGo.opEqAt_mod_of_B h (hd opSub (by simp)) (hd opBle (by simp))⟩
def gcdE : OpEntry := ⟨opGcd, [opMod, opBeq], fun E hE B => GcdFix.gcdEqB 300 E hE B = true,
  fun h hd => GcdFix.opEqAt_gcd_of_B h (hd opMod (by simp)) (hd opBeq (by simp))⟩
def landE : OpEntry := ⟨opLand, [opMod, opBeq, opDiv, opAdd],
  fun E hE B => BitFix.bitEqB 300 E hE B ``Nat.land and = true,
  fun h hd => BitFix.opEqAt_bit_of_B h rfl (fun _ _ => rfl) (hd opMod (by simp)) (hd opBeq (by simp))
    (hd opDiv (by simp)) (hd opAdd (by simp))⟩
def lorE : OpEntry := ⟨opLor, [opMod, opBeq, opDiv, opAdd],
  fun E hE B => BitFix.bitEqB 300 E hE B ``Nat.lor or = true,
  fun h hd => BitFix.opEqAt_bit_of_B h rfl (fun _ _ => rfl) (hd opMod (by simp)) (hd opBeq (by simp))
    (hd opDiv (by simp)) (hd opAdd (by simp))⟩
def xorE : OpEntry := ⟨opXor, [opMod, opBeq, opDiv, opAdd],
  fun E hE B => BitFix.bitEqB 300 E hE B ``Nat.xor bne = true,
  fun h hd => BitFix.opEqAt_bit_of_B h rfl (fun _ _ => rfl) (hd opMod (by simp)) (hd opBeq (by simp))
    (hd opDiv (by simp)) (hd opAdd (by simp))⟩

/-- **Today's table**: the operations of `kernelOpsB` with its checks. -/
def natTable : List OpEntry :=
  [xorE, lorE, landE, gcdE, modE, shrE, divE, powE, shlE, mulE, subE, beqE, addE, bleE]

theorem natTable_ok : TableOK natTable := by
  simp only [natTable, TableOK, xorE, lorE, landE, gcdE, modE, shrE, divE, powE, shlE, mulE, subE, beqE, addE,
    bleE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
    exists_eq_left, true_or, or_true, and_true, true_and, false_implies, implies_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `kernelOpsB` gives the checks of today's table. -/
theorem checked_natTable (h : kernelOpsB 300 E hE B = true) : Checked E hE B natTable := by
  simp only [kernelOpsB, moreEqB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩, m9⟩, m10⟩, m11⟩⟩, -⟩ := h
  intro e he
  simp only [natTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, h3, h2, h1]

/-- `kernelOpsB` gives the coverage of today's table. -/
theorem covers_natTable (h : kernelOpsB 300 E hE B = true) : Covers B natTable := by
  simp only [kernelOpsB, Bool.and_eq_true] at h
  intro op hm
  have h1 := List.all_eq_true.1 h.1.1.1.1.1 op hm
  simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at h1
  have key : ∀ op ∈ kernelOps, op.name = ``Nat.ble ∨ op.name = ``Nat.add ∨ op.name = ``Nat.beq ∨
      op.name ∈ moreOps → (natTable.any fun e => e.op.name == op.name) = true := by decide
  rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1
  · exact .inl (key op hm (.inl (beq_iff_eq.1 h1)))
  · exact .inl (key op hm (.inr (.inl (beq_iff_eq.1 h1))))
  · exact .inl (key op hm (.inr (.inr (.inl (beq_iff_eq.1 h1)))))
  · exact .inl (key op hm (.inr (.inr (.inr (List.contains_iff_mem.1 h1)))))
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

/-- **Today's theorem is the instance `natTable`**: `leanVeir_of_gen` at fuel `300`, proved from `leanVeir_of_table`. -/
theorem leanVeir_of_gen_table {s : FrontSrc} (r : FrontOK s) (hcfg : s.cfg = cfgK)
    (h : k1EnvB 300 r = true) (ho : EraseProof.Machine.Iface2.opTypesR 300 r = true)
    (hf : Middle.ComposeK.Iface9.frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  refine leanVeir_of_table natTable_ok r hcfg ?_ hf hc
  simp only [k1EnvB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hσ, hN⟩, hBo⟩, hNP⟩, hops⟩, hfo⟩ := h
  exact ⟨by simp only [hσ, hN, hBo, hNP, Bool.and_self], covers_natTable hops, checked_natTable hops,
    decOpB_of_kernelOpsB hops, hfo, ho⟩

end Middle.Prim
