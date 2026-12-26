import HydropusExtra
import EraseProof.MachineEnv.AccBlock
import EraseProof.MachineEnv.QuotBlock

/-!
# The theorems that keep name and statement

Run from `proof/Middle`: `lb env lean ../../HYD/Check.lean`. For the main theorems (`names`) it writes
`HYD/out/check.txt` (statement, hash of the statement and axioms of each theorem) and
`HYD/out/base.txt` (the definitions of the project on which the statements rest, unfolded to the
end, each with a hash of its type and value). The first run is `HYD/axioms-HYD-CLEAN-1.txt` and
`HYD/statement-base.txt`; compare with `diff`. For the further results (`further`) it writes
`HYD/out/further.txt`, in the form of `check.txt`; compare with `HYD/further-results.txt`. It fails if
a name is missing or has no docstring.
-/

open Lean Elab Command Meta

namespace HydCheck

def names : List Name :=
  [`Middle.ComposeK.Iface15.leanVeir_of_frontK,
    `Middle.ComposeK.Iface15.leanVeir_of_front,
    `Middle.Typed.typed_front,
    `Middle.Typed.typed_front_full,
    `Middle.RouteRR.Rc0.leanVeirRC_of_frontK,
    `Middle.RouteRR.Rc0.leanVeirRC_of_front,
    `Middle.RouteRR.RcR.leanVeirMR_of_front,
    `Middle.RouteRR.RcB.leanVeirRCB_of_frontK,
    `Middle.RouteRR.RcB.leanVeirRCB_of_front,
    `LBoxEntry.routeLB_eq_tail,
    `LBoxEntry.routeLB_ok,
    `LBoxEntry.readLB_ok,
    `LBoxEntry.lbox_veir_correct,
    `Middle.ComposeK.Iface18.lean_veir_ltIf,
    `Middle.ComposeK.Iface18.lean_veir_beqIf,
    `Middle.ComposeK.Iface18.lean_veir_leIf,
    `Middle.ComposeK.Iface18.lean_veir_litMatch3,
    `Middle.ComposeK.Iface18.lean_veir_sort,
    `Middle.ComposeK.Iface18.lean_veir_rbLt,
    `Middle.ComposeK.Iface18.lean_veir_constFold,
    `Middle.ComposeK.Iface19.lean_veir_const_fold,
    `Middle.ComposeK.Iface19.constFold_sparse,
    `Middle.ComposeK.Iface19.lean_veir_litMatch2,
    `Middle.ComposeK.Iface19.lean_veir_litMatch5,
    `Middle.ComposeK.Iface19.lean_veir_litMatch0,
    `Middle.ComposeK.Iface19.lean_veir_litMatch_all,
    `Middle.ComposeK.Iface19.lean_veir_rbmap_beans,
    -- The driver's default route, and `Nat.gcd` and `Nat.log2`
    `Middle.Inline.Hyd.leanVeirHyd_text,
    `Middle.Inline.Hyd.leanVeirHyd_of_front,
    `Middle.Inline.Hyd.typedVeirHyd_of_front,
    `Middle.Inline.Hyd.leanVeirCntHyd_of_front,
    `Middle.Inline.Hyd.Route.correct,
    `Middle.Inline.Hyd.Route.text_correct,
    `Middle.Prim.Gcd.lean_veir_gcd,
    `Middle.Prim.Log2.lean_veir_log2,
    -- `Nat.land`, `Nat.lor`, `Nat.xor` and `Nat.shiftRight`
    `Middle.Prim.Bits.lean_veir_land,
    `Middle.Prim.Bits.lean_veir_lor,
    `Middle.Prim.Bits.lean_veir_xor,
    `Middle.Prim.Bits.lean_veir_shiftRight,
    -- The reader of λ□ programs inverts the printer
    `LBBoundary.Parse.programOf_programSX,
    `LBBoundary.Parse.parse_print,
    `LBBoundary.Parse.print_injective,
    `LBBoundary.Parse.parse_printProgram?,
    `LBBoundary.Parse.printProgram?_isOk,
    `LBBoundary.Parse.parse_printPeregrine?,
    -- A program that uses the compiled bodies of core functions
    `Middle.ComposeK.Own.lean_veir_list,
    `Middle.ComposeK.Own.listMain_value,
    -- `buildModule` refuses no mangled name
    `Middle.RouteRR.RcM.refOf_mangle,
    -- the function that the driver calls
    `Middle.Inline.Hyd.Route.frontText_correct,
    -- The LCNF front
    `Middle.Inline.Hyd.lcnfVeirHyd_of_checks,
    `Middle.Inline.Hyd.lcnfVeirHyd_text,
    -- The same theorems at every generated environment, and with the check of the driver
    `Middle.Inline.Hyd.Route.frontText_correct_env,
    `Middle.Inline.Hyd.Route.frontText_correct_of_gen,
    `Middle.Inline.Hyd.leanVeirHyd_of_gen,
    `Middle.Inline.Hyd.leanVeirHyd_text_of_gen,
    `Middle.Inline.Hyd.typedVeirHyd_of_gen,
    `Middle.Inline.Hyd.leanVeirCntHyd_of_gen,
    `EraseProof.MachineEnv.Lazy.gen_of_envCheckD,
    -- What the specification of the source environment excludes
    `EraseProof.no_indBlock_of_ih,
    `EraseProof.not_constTyped_quot]

/-- Results that the main theorems do not use: the reader of program texts, runtime contracts,
computed checks, and examples that show why a condition is needed. -/
def further : List Name :=
  [`LBBoundary.Parse.parseSX_render,
    `LBBoundary.Parse.programOf_programSX,
    `LBBoundary.Parse.parse_print,
    `LBBoundary.Parse.print_injective,
    `LBoxEntry.lbox_veir_correct_eeval,
    `LBoxEntry.lbox_veir_correct_file,
    `AsmNat.natOp_g_enc,
    `AsmNat.RNat_correct,
    `LcnfProof.PassB.N.evalS_sound,
    `LcnfProof.PassB.N.WfB.B_wf_counterexample,
    `LcnfProof.PassB.N.WfB.B_wf_corrected_counterexample,
    `LcnfProof.PassB.N.WfB.B_wf_corrected2_counterexample,
    `LcnfProof.PassB.N.WfB.Callee.B_wf_corrected3,
    `Pipeline.Spec.wfLB_of_checks,
    `Middle.EtaOps.not_etaOps_opsSat,
    `EraseProof.MachineEnv.DivRepl.mem_replDecls,
    `Middle.ComposeK.Iface18.mem_cmpD,
    `Middle.ComposeK.Iface15.leanMN_eval_of_run,
    `Middle.ComposeK.Iface17.leanVeirValue_ofHL,
    `Middle.Contract.emit_contract_correct,
    `Middle.Contract.pgAlloc_contract,
    `Middle.Contract.outOfMemory_of_runOOM]

/-- Libraries whose definitions are not part of the project. -/
def outside : List Name :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Metalean, `PureVeir, `Veir]

/-- The project definitions on which a set of constants rests; of a theorem only the statement. -/
partial def base (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | c :: cs, s =>
    if s.contains c then base env cs s
    else match env.getModuleIdxFor? c with
      | none => base env cs s
      | some i =>
        if outside.contains env.header.moduleNames[i.toNat]!.getRoot then base env cs s
        else match env.find? c with
          | none => base env cs s
          | some ci =>
            let v := match ci with
              | .thmInfo _ => #[]
              | .inductInfo iv => iv.ctors.toArray
              | _ => (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
            base env (ci.type.getUsedConstants.toList ++ v.toList ++ cs) (s.insert c)

/-- The statement, its hash and the axioms of each theorem of a list. -/
def report (cs : List Name) : CommandElabM String := do
  let env ← getEnv
  let mut out := ""
  for c in cs do
    let some ci := env.find? c | throwError "no {c}"
    if (← findDocString? env c).isNone then logError m!"no docstring at {c}"
    let ax := (← liftCoreM <| collectAxioms c).qsort Name.lt
    let sig ← liftTermElabM <| PrettyPrinter.ppSignature c
    out := out ++ s!"{c}\nhash {ci.type.hash}\naxioms {ax.toList}\n{sig.fmt.pretty 100}\n\n"
  return out

def run : CommandElabM Unit := do
  let env ← getEnv
  let out ← report names
  let todo := names.reverse.flatMap fun c =>
    ((env.find? c).map (·.type.getUsedConstants.toList)).getD []
  let b := base env todo {}
  let mut o2 := ""
  for c in b.toList.toArray.qsort (·.toString < ·.toString) do
    let some ci := env.find? c | continue
    let vh := match ci with
      | .thmInfo _ => 0
      | _ => (ci.value? (allowOpaque := true)).elim 0 (·.hash)
    o2 := o2 ++ s!"{c} {ci.type.hash} {vh}\n"
  IO.FS.createDirAll "../../HYD/out"
  IO.FS.writeFile "../../HYD/out/check.txt" out
  IO.FS.writeFile "../../HYD/out/base.txt" o2
  IO.FS.writeFile "../../HYD/out/further.txt" (← report further)
  logInfo m!"{names.length} theorems, {b.size} definitions of the project below them; {
    further.length} further results"

end HydCheck

run_cmd HydCheck.run
