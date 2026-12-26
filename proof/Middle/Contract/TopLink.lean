import Middle.Contract.SimKnotA
import Middle.Contract.Bump

/-!
# From the main simulation to the back-end theorem

Peregrine's `main_correct_of_sim : sim_exp_statement -> LambdaANF_to_LLVM_correct_statement`
(`theories/CodegenLLVM/LLVM_toplevel_link.v:1129`) and `LambdaANF_to_LLVM_correct :=
main_correct_of_sim sim_exp_proof` (`LLVM_sim_exp.v:120`). Here:

* `pvCorrect_of_sim : SimKnotStatement → PVCorrectStatement`: the proofs of pure-veir's
  `pure_veir_correct2CE` (`PureVeir/Proof/KnotRt.lean:853`: the knot at the entry, and the
  masking lemma for part (ii)) and `pure_veir_correct2SR` (`:959`: the model `knotCall2SE`), with
  the statement of the main simulation in place of `knot2CE`;
* `main_correct_of_sim : SimKnotStatement → EmitContractStatement`: with `emit_contract_correct_of`
  (`Bump.lean`);
* `main_correct_of_cfg : SimCfgStatement → EmitContractStatement`: through
  the main simulation for every allocator meeting the clause (`sim_knotA_of_cfg`,
  `SimKnotA.lean`) at VeIR's allocation (`simKnot_of_A`), from the statement of pure-veir's
  code-level simulation.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

namespace Middle.Contract

/-- **pure-veir's main theorem from the main simulation**: `pure_veir_correct2CE` and
`pure_veir_correct2SR` with `SimKnotStatement` in place of `knot2CE`. -/
theorem pvCorrect_of_sim (SIM : SimKnotStatement) : PVCorrectStatement := by
  intro vctx M T ds ns cs ps widths m₀ N hrt hfrag hsrc hnames hcs har hptr hint hsh hshA halloc
    hheap main d rt hsig n v h
  have e := knotCall2CE_eq_SE (T := T) (widths := widths) (N := N) hsrc (interpretSym M)
    (fns2P (IProg.ofDeclsP ds) ds ns cs ps)
  have hL := knotLinked2P_ds (ns := ns) (N := N) hrt.toPlatform hfrag hnames hcs
  have H : KnotHyp T (rtOfP ds widths N) (IProg.ofDeclsP ds) (fns2P (IProg.ofDeclsP ds) ds ns cs ps)
      (interpretSym M) :=
    ⟨hptr, hint, rtOfP_rar ds widths, fun _ _ _ => rfl, rtOfP_arAll har, hL,
      (rtNamesOK2_ds hnames).1, (rtNamesOK2_ds hnames).2, hrt.models⟩
  have hsh' := shapesB_sound hsh
  have happ := PureVeir.RtHandlers.applyLinkCP_lit hptr.choose_spec halloc hshA
  obtain ⟨pa, hT⟩ := hptr
  have hcd : PureVeir.Impure.callDecl (IProg.ofDeclsP ds) (n + 1) main List.nil = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT (rtOfP ds widths N) m₀ List.nil List.nil List.nil :=
    ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec := fun k => (SIM _ _ _ _ _ H (n + 1)).1 k main d List.nil rt hsig m₀ List.nil List.nil v hheap hrl hcd
  have hle := knotCall2CE_le_mask (R := rtOfP ds widths N) (Pg := IProg.ofDeclsP ds) hT halloc happ
    hL.notUnsupported hL.notRt (fun fn h => funcLinkMask_of_shaped (hsh' fn h))
  have key : (∀ k, OkOrFail (knotCall2CE T (rtOfP ds widths N) (IProg.ofDeclsP ds) (interpretSym M)
        (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP ds widths N) r.1 rt v rv) ∧
      (∀ k r, knotCall2CE T (rtOfP ds widths N) (IProg.ofDeclsP ds) (interpretSym M)
          (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
        interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
        Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) := by
    refine ⟨hspec, fun k r hr => ⟨mask_oracleLe M T _ _ _ _ _ (hle k _ _ _ _ hr), ?_⟩⟩
    rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq
  simp only [e] at key
  exact key

/-- **The back-end theorem from the main simulation** (`main_correct_of_sim`). -/
theorem main_correct_of_sim (SIM : SimKnotStatement) : EmitContractStatement :=
  fun C l _ _ _ _ hk hq hw => emit_contract_correct_of (pvCorrect_of_sim SIM) C l hk hq hw

/-- **The back-end theorem from the code-level simulation**: the statement of
the case lemmas of `CodeOKB` (`SimCfgStatement`) gives the main simulation for every allocator
meeting the clause (`sim_knotA_of_cfg`), its instance at VeIR's allocation (`simKnot_of_A`), and
the theorem. -/
theorem main_correct_of_cfg (SIMC : SimCfgStatement) : EmitContractStatement :=
  main_correct_of_sim (simKnot_of_A (sim_knotA_of_cfg SIMC))

/-- **The emitter's theorem under the runtime contract, through the restructured main
simulation** (`LambdaANF_to_LLVM_correct := main_correct_of_sim sim_exp_proof`), with the
code-level simulation split per construct (`sim_cfg_split`). -/
theorem emit_contract_main : EmitContractStatement := main_correct_of_cfg sim_cfg_split

end Middle.Contract
