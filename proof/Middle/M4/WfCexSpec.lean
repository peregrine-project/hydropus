import Middle.M4.WfCex
import Middle.Uncurry.Wf
import Middle.Uncurry.WfSpecNames
import Middle.Uncurry.WfSpecCall
import Middle.Uncurry.WfSpecShape
import Middle.Uncurry.WfSpecSrc
import Middle.M4.NamesSplit

/-!
# A counterexample to `WfPure` after specialization (pass P3)

`uncurryDsP PB true` adds the specialized global `specName g₂ = g₂._spec` of every table entry
`(g₂, i, h)`; `validEntry` checks that no declaration is named `g₂._spec`. The emitter's name check
`namesB2` (part of `namesP2`, a conjunct of `WfPure`) also asks the symbols of the declarations
to differ from the symbols of the closure companions, `mangle (nameStr d.name) ++ "._clo"`. A
declaration named `g₂._spec._clo` has the symbol of the companion of `g₂._spec`, so the output
fails `namesP2` while the input passes the whole of `WfPure` and the conditions of
`P2_corrected` (`noBadCallDs`, `noStoreDs`) (`cexS`).

`specNamesOK` is the decidable name condition a corrected P3 needs: the symbols of the specialized globals and of their companions are
fresh, and the table names each `g₂` once (`specDecls` adds one `g₂._spec` per entry, and
`closeCands` keeps two entries of the same `g₂` at different indices).

Counterpart: CompCert's global environments allocate a fresh positive identifier for every
symbol (`Genv.add_globals`), so a symbol clash cannot arise there; MetaRocq's
`ErasureFunction` keeps kernel names unchanged.
-/

open Lean Lean.Compiler.LCNF
open Pipeline.Spec E2E.NatW E2E.NatE2E

namespace Middle.M4.WfCexSpec

open LcnfProof.PassB (mkDecl letV tobjTy mainName)
open Middle.M4.WfCex (v)

/-- The closure target `h x := return x`. -/
def hName : Name := `cex.h
/-- The specialized global `g₂ p y := let r := fvar p [y]; return r`. -/
def g2Name : Name := `cex.g2
/-- The W2 wrapper `w := let F := pap h []; let r := pap g₂ [F]; return r`. -/
def wName : Name := `cex.w

def hD : Decl .impure := mkDecl hName (List.cons (v 30) List.nil) (.return (v 30))

def g2D : Decl .impure :=
  mkDecl g2Name (v 40 :: v 41 :: List.nil)
    (letV (v 42) (.fvar (v 40) #[.fvar (v 41)]) (.return (v 42)))

def wD : Decl .impure :=
  mkDecl wName List.nil (letV (v 50) (.pap hName #[])
    (letV (v 51) (.pap g2Name #[.fvar (v 50)]) (.return (v 51))))

/-- The declaration named like the companion of `g₂._spec`. -/
def cloD : Decl .impure :=
  mkDecl (.str (.str g2Name "_spec") "_clo") (List.cons (v 60) List.nil) (.return (v 60))

def cexS : Array (Decl .impure) := #[WfCex.mainG, hD, g2D, wD, cloD]

/-- The table has the entry `(g₂, 0, h)`. -/
theorem stabOfP_cexS :
    Middle.M4.Uncurry.stabOfP Middle.M4.PB true cexS = List.cons (g2Name, 0, hName) List.nil := by
  decide +kernel

theorem cexS_wf : WfPure cexS := (NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem cexS_conds : Middle.Uncurry.Wf.noBadCallDs cexS = true ∧ Middle.Known.Wf.noStoreDs cexS = true := by
  decide +kernel

/-- The output fails exactly the name check. -/
theorem cexS_out_names :
    PureVeir.Proof.namesP2 (wrapDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true cexS)) = false := by
  rw [NamesSplit.namesP2_eq_D, NamesSplit.namesP2D_eq_E]
  decide +kernel

theorem cexS_out_not_wf : ¬ WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true cexS) := by
  rw [NamesSplit.wfPure_iff_E]; decide +kernel

/-- The name condition of the specialized globals. -/
def specNamesOK (ds : Array (Decl .impure)) : Bool :=
  let S := Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds
  decide ((S.map (·.1)).Nodup) &&
  S.all fun e =>
    let s := PureVeir.Compiler.mangle (PureVeir.Compiler.nameStr (Middle.Uncurry.specName e.1))
    (wrapDs ds).all fun d =>
      let t := PureVeir.Compiler.mangle (PureVeir.Compiler.nameStr d.name)
      decide (t ≠ s) && decide (t ≠ s ++ "._clo") && decide (t ++ "._clo" ≠ s) &&
      decide (s ≠ "pg_alloc") && decide (s ≠ "pg_apply_1") && decide (s ≠ "pg_unsupported") &&
      decide (s ++ "._clo" ≠ "pg_alloc") && decide (s ++ "._clo" ≠ "pg_apply_1") &&
      decide (s ++ "._clo" ≠ "pg_unsupported")

theorem specNamesOK_cexS : specNamesOK cexS = false := by decide +kernel

/-- Non-vacuity: without `cloD`, the table is the same, the condition holds, and the output
passes `WfPure`. -/
def dsS : Array (Decl .impure) := #[WfCex.mainG, hD, g2D, wD]

theorem stabOfP_dsS :
    Middle.M4.Uncurry.stabOfP Middle.M4.PB true dsS = List.cons (g2Name, 0, hName) List.nil := by
  decide +kernel

theorem specNamesOK_dsS : specNamesOK dsS = true := by decide +kernel

theorem dsS_wf : WfPure dsS := (NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem dsS_out_wf : WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true dsS) :=
  (NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

/-- `Uncurry.WfS.specNamesB` (equivalent to the output's name conjunct, `namesP2_spec_iff`)
fails on `cexS` and holds on `dsS`. -/
theorem specNamesB_cexS_dsS :
    Middle.Uncurry.WfS.specNamesB cexS = false ∧ Middle.Uncurry.WfS.specNamesB dsS = true := by
  simp only [Middle.Uncurry.WfS.specNamesB, NamesSplit.namesP2_eq_D, NamesSplit.namesP2D_eq_E]
  decide +kernel

open PureVeir.Proof PureVeir.Compiler PureVeir.Impure in
/-- Non-vacuity of `Uncurry.WfC.chk_trC`'s hypothesis `hS` on `dsS`: the target program has an
object signature of `g₂._spec` with the arity of `g₂`. -/
theorem hS_dsS : ∀ e ∈ Middle.M4.Uncurry.stabOfP Middle.M4.PB true dsS, ∃ dd,
    objSigB (IProg.ofDeclsP (wrapDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true dsS)))
      (Middle.Uncurry.specName e.1) = some dd ∧
    ∀ n, (Middle.M4.progP Middle.M4.PB dsS).arity? e.1 = some n → dd.params.size = n := by
  rw [stabOfP_dsS]
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  have hs : (objSigB (IProg.ofDeclsP (wrapDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true dsS)))
      (Middle.Uncurry.specName g2Name)).map (·.params.size) = some 2 := by decide +kernel
  have ha : (Middle.M4.progP Middle.M4.PB dsS).arity? g2Name = some 2 := by decide +kernel
  cases h : objSigB (IProg.ofDeclsP (wrapDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true dsS)))
      (Middle.Uncurry.specName g2Name) with
  | none => rw [h] at hs; cases hs
  | some dd =>
    rw [h] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    refine ⟨dd, rfl, fun n hn => ?_⟩
    rw [ha] at hn
    cases hn
    exact hs

/-- **The statement of P3 is false also under the conditions of `P2_corrected`.** -/
theorem not_P3_of_conds : ¬ (∀ ds, WfPure ds → Middle.Uncurry.Wf.noBadCallDs ds = true →
    Middle.Known.Wf.noStoreDs ds = true → WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true ds)) :=
  fun h => cexS_out_not_wf (h _ cexS_wf cexS_conds.1 cexS_conds.2)

/-! ## Self calls created by the specialization -/

/-- `g₂ p y := let c := fap w []; let a := fvar c [y]; let c' := fap w []; let r := fvar c' [a];
return r`: through the wrapper `w`, both applications become calls of `g₂._spec` in the
specialized global, the second a self tail call, the first a non-tail self call. Without the
table (`noBadCallDs` reads the program with the empty table), the wrapper is not recognized. -/
def g2T : Decl .impure :=
  mkDecl g2Name (v 40 :: v 41 :: List.nil)
    (letV (v 43) (.fap wName #[]) (letV (v 44) (.fvar (v 43) #[.fvar (v 41)])
      (letV (v 45) (.fap wName #[]) (letV (v 46) (.fvar (v 45) #[.fvar (v 44)])
        (.return (v 46))))))

def cexT : Array (Decl .impure) := #[WfCex.mainG, hD, g2T, wD]

theorem stabOfP_cexT :
    Middle.M4.Uncurry.stabOfP Middle.M4.PB true cexT = List.cons (g2Name, 0, hName) List.nil := by
  decide +kernel

theorem cexT_wf : WfPure cexT := (NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem cexT_conds : Middle.Uncurry.Wf.noBadCallDs cexT = true ∧
    Middle.Known.Wf.noStoreDs cexT = true ∧ specNamesOK cexT = true := by
  decide +kernel

open PureVeir.Proof PureVeir.Compiler PureVeir.Impure Middle.LBoxNat in
/-- The output fails the emitter's fragment check and passes the name check. -/
theorem cexT_out_frag :
    let o := Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true cexT
    InFragment (rtOfP (wrapDs o) (EmitRelN.widthsN o)) (IProg.ofDeclsP (wrapDs o)) (wrapDs o) =
      false ∧ namesP2 (wrapDs o) = true := by
  simp only [NamesSplit.namesP2_eq_D, NamesSplit.namesP2D_eq_E]
  decide +kernel

theorem cexT_out_not_wf : ¬ WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true cexT) := by
  rw [NamesSplit.wfPure_iff_E]; decide +kernel

/-- Non-vacuity of `Uncurry.WfC.declB_trC`'s condition `selfOKS` with a nonempty table: it holds
on every declaration of `dsS` and of `cexT` (`cexT` fails in its specialized global, which
`selfOKS` on the source declarations does not cover). -/
theorem selfOKS_dsS_cexT :
    dsS.toList.all (Middle.Uncurry.WfC.selfOKS (Middle.M4.progP Middle.M4.PB dsS)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true dsS)) = true ∧
    cexT.toList.all (Middle.Uncurry.WfC.selfOKS (Middle.M4.progP Middle.M4.PB cexT)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true cexT)) = true := by
  decide +kernel

/-- The condition `selfOKS` on the specialized declarations holds on `dsS` and fails on `cexT`:
it excludes the self calls created inside a specialized global. The table's closure is no
excluded operation on `dsS`. -/
theorem selfOKS_spec_dsS_cexT :
    (Middle.Uncurry.specDecls (Middle.M4.progP Middle.M4.PB dsS)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true dsS)).all
      (Middle.Uncurry.WfC.selfOKS (Middle.M4.progP Middle.M4.PB dsS)
        (Middle.M4.Uncurry.stabOfP Middle.M4.PB true dsS)) = true ∧
    (Middle.Uncurry.specDecls (Middle.M4.progP Middle.M4.PB cexT)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true cexT)).all
      (Middle.Uncurry.WfC.selfOKS (Middle.M4.progP Middle.M4.PB cexT)
        (Middle.M4.Uncurry.stabOfP Middle.M4.PB true cexT)) = false ∧
    (Middle.M4.Uncurry.stabOfP Middle.M4.PB true dsS).all (fun e => !E2E.NatW.bad e.2.2) = true := by
  decide +kernel

/-- **The statement of P3 is false also under the conditions of `P2_corrected` and
`specNamesOK`.** -/
theorem not_P3_of_conds_names : ¬ (∀ ds, WfPure ds → Middle.Uncurry.Wf.noBadCallDs ds = true →
    Middle.Known.Wf.noStoreDs ds = true → specNamesOK ds = true →
    WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true ds)) :=
  fun h => cexT_out_not_wf (h _ cexT_wf cexT_conds.1 cexT_conds.2.1 cexT_conds.2.2)

end Middle.M4.WfCexSpec
