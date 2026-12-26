import EraseProof.Machine.Rec.NatRecStuck
import EraseProof.Machine.Rec.IotaMut
import EraseProof.Machine.Iota.StatementN
import EraseProof.Machine.Iota.TransferMR

/-!
# The open cases after `recIota` at inductives other than `Nat`

`OpenCasesMA8`: `OpenCasesMA7` with the fields `recIota` and `recIotaMut` narrowed to the recursor
of `Nat` (`recIotaNat`, `recIotaMutNat`) and the two steps of `simM_recIotaM` and
`simM_recIotaMutM` as fields: the application of an erased head to
the erasures of values (`AppArgsM`) and the replacement of the minors of a recursor's fixpoint by
their values. `OpenCasesMA8.to7` derives `OpenCasesMA7`
(the fields at `T ≠ Nat` are `simM_recIotaM` and `simM_recIotaMutM`), so the simulation (`simMA_ofE8`) and the
statement `erases_correct_MA_statementN` (`erases_correct_MA_of_M8`) and its `ErasesMR` form
(`erases_correct_MR_of_M8`) follow from `OpenCasesMA8`. The fields are closed in the `ErasesM`
form; its `ErasesMR` form is obtained through `erasesM_toMR` as for `OpenCasesMA7`.

Counterpart: MetaRocq `erases_correct` (`ErasureCorrectness.v`), case `eval_fix`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

open EraseProof.Machine.Rec

/-- The open cases of the simulation over `SrcEvalMA` under `EtaTotal`, `NoSNR` and `NoSNREnv`
after `simM_recIotaM` and `simM_recIotaMutM`: `AppArgsM`, the substitution of minors' values, and `recIota`,
`recIotaMut` at the recursor of `Nat`. -/
structure OpenCasesMA8 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- Values applied to an erased head (`AppArgsM`). -/
  appArgs : AppArgsM E B lps σ lenv
  /-- The minors of a recursor's fixpoint may be replaced by their values. -/
  recFixSubst : RecFixSubstS E B σ lenv
  /-- The `recIota` case at the recursor of `Nat` (`SrcEvalMA.recIota`, `T = Nat`). -/
  recIotaNat : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr}, findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → T = ``Nat → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) → ps.length = rv.numParams →
      ms.length = rv.numMotives → mins.length = rv.numMinors → mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalMA σ (SrcConv E B lps) m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠ (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) → SrcEvalMA σ (SrcConv E B lps) maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[k]? = some mi → mvs[k]? = some mk → (mi.ihs.mapM fun h => fs[h.field]?) = some rfs →
      rfs.length = ihvs.length → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `recIotaMut` case at the recursor of `Nat` (`SrcEvalMA.recIotaMut`, `T = Nat`). -/
  recIotaMutNat : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal} {j : Nat}, findDecl σ.decls c = some (.recInfo rv) →
      T ∈ rv.all → T = ``Nat → c = mkRecName T → σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 →
      (∀ iv ∈ ivs, iv.numIndices = 0) → rv.all.idxOf? T = some j →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) = (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
      (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧ rv'.all = rv.all ∧ recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) = some (motives, minors)) →
      (∀ iv ∈ ivs, ∀ iv' ∈ ivs, (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length → (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv) → SrcEvalMA σ (SrcConv E B lps) maj mj →
      CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f →
      ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **`OpenCasesMA7` from `OpenCasesMA8`**: the fields `recIota` and `recIotaMut` at an inductive
other than `Nat` are `simM_recIotaM` and `simM_recIotaMutM`. -/
theorem OpenCasesMA8.to7 (O : OpenCasesMA8 E B lps σ lenv) (H : MachineEnv E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hbinj : BlockNamesInj σ.decls) : OpenCasesMA7 E B lps σ lenv := by
  have hN : NatLitSound E B lps := natLitSound_of H.natBinds
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  have hTab : TableOK σ := tableOK_of H.table H.natDecl hB
  refine { recIota := ?_, recIotaMut := ?_ }
  swap
  · intro c rv T cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs ivs j h1 h2 h3 h4
      h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
    by_cases hTN : T = ``Nat
    · exact O.recIotaMutNat h1 h2 hTN h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
        h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
    · exact simM_recIotaMutM H sr hTab O.appArgs O.recFixSubst henv hE hsub hbinj h1 h2 hTN h3 h4 h5 h6
        h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  intro c rv T iv cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs h1 h2 h3 h4 h5 h6
    h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  by_cases hTN : T = ``Nat
  · exact O.recIotaNat h1 h2 hTN h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25
  · exact simM_recIotaM H sr hTab O.appArgs O.recFixSubst henv hE hsub hbinj h1 h2 hTN h3 h4 h5 h6 h7
      h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25

/-- **The simulation from `OpenCasesMA8`** (`simMA_ofE7` over `OpenCasesMA8`). -/
theorem simMA_ofE8 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (hEnv : NoSNREnv σ)
    (O : OpenCasesMA8 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr} (hn : NoSNR σ e)
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simMA_ofE7 H hT hEnv (O.to7 H henv hE hsub hB hbinj) henv hE hsub hB hinj hbinj harity hn hev

/-- **`erases_correct_MA_statementN` from `OpenCasesMA8`** (the statement of
`erases_correct_MA_of_M7` over `OpenCasesMA8`). -/
theorem erases_correct_MA_of_M8
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA8 E B lps σ lenv) :
    erases_correct_MA_statementN :=
  erases_correct_MA_of_M7 fun henv hE hsub hinj hbinj har hcl hB H =>
    (hO henv hE hsub hinj hbinj har hcl hB H).to7 H henv hE hsub hB hbinj

/-- **`erases_correct_MR_statementN` from `OpenCasesMA8`** (the statement of
`erases_correct_MR_of_M7` over `OpenCasesMA8`). -/
theorem erases_correct_MR_of_M8
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA8 E B lps σ lenv) :
    erases_correct_MR_statementN :=
  erases_correct_MR_of_M7 fun henv hE hsub hinj hbinj har hcl hB H =>
    (hO henv hE hsub hinj hbinj har hcl hB H).to7 H henv hE hsub hB hbinj

end EraseProof.Machine
