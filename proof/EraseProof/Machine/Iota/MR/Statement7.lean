import EraseProof.Machine.Iota.MR.IotaSimMA6
import EraseProof.Machine.Iota.EtaNatRec

/-!
# The simulation over `ErasesMR` from the cases `recIota` and `recIotaMut`

The files `Iota/MR/*.lean` (namespace `EraseProof.MachineMR`) prove the cases of the simulation over
`SrcEvalMA` for the erasure `ErasesMR` (`NatRecSat.lean`), with the declarations of the λ□
environment erased by the same relation (`ErasesDepsMR`, `Base.lean`). In that relation the field
`etaNatRec` of `OpenCasesMA6` holds: an erasure of a short spine of the recursor of `Nat` is `□` or
an erasure of its η-expansion (`ErasesMR.eta_inv`, `simMR_etaNatRec`). So `OpenCasesMR7`, with the
two fields `recIota` and `recIotaMut`, gives `OpenCasesMA6` (`OpenCasesMR7.to6`), the simulation
(`simMR_ofE7`) and the statement `erases_correct_MR_statement7` (`erases_correct_MR_of_M7'`).

Counterpart: MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v:51`), whose erasure of a
recursor application needs no saturation premise (`MR E/Extract.v:88`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

/-- **The open cases of the simulation over `ErasesMR`**: `recIota` and `recIotaMut`, stated over
the motive `SimM` of `EraseProof.MachineMR` (`ErasesMR` on both sides, `ErasesDepsMR`). -/
structure OpenCasesMR7 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `recIota` case (`SrcEvalMA.recIota`). -/
  recIota : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr}, findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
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
  /-- The `recIotaMut` case (`SrcEvalMA.recIotaMut`). -/
  recIotaMut : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal} {j : Nat}, findDecl σ.decls c = some (.recInfo rv) →
      T ∈ rv.all → c = mkRecName T → σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 →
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

/-- **The `eta` case under `ErasesMR`, at every head** (the recursor of `Nat` included): the
corrected inversion `ErasesMR.eta_inv` (the step of `simMR_eta`, `simMR_etaNatRec`) with
`SubjRedMA`. Counterpart: none (MetaRocq evaluates no short spines). -/
theorem simM_etaR (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) {c : Name}
    {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (heta : σ.etaSpine? c us as = some e') :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e' := by
  intro t tb _ _ her _
  obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam heta
  rcases ErasesMR.eta_inv H (findFix_nil (ζ := ζ) (lps := lps)) heta her with ⟨rfl, hbx⟩ | h
  · exact simM_boxA H sr (.eta heta) hbx
  · exact ⟨tb, h, .atom (lam_erasesM_atom h), fun _ hx => by cases hx⟩

/-- `SimMR` (`NatRecSat.lean`, with `ErasesDepsM`) gives the motive `SimM` with `ErasesDepsMR`:
`ErasesDepsMR` is contained in `ErasesDepsM`. -/
theorem simM_ofSimMR {e v : Lean.Expr} (h : SimMR E B lps σ lenv e v) : SimM E B lps σ lenv e v :=
  fun htr hty her hdeps => h htr hty her (ErasesDepsMR.toM hdeps)

/-- **`OpenCasesMR7` gives `OpenCasesMA6`**: the field `etaNatRec` holds for `ErasesMR` by
`simMR_etaNatRec` (with `subjRedM_of`). -/
theorem OpenCasesMR7.to6 (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (O : OpenCasesMR7 E B lps σ lenv) : OpenCasesMA6 E B lps σ lenv :=
  { etaNatRec := fun heta hc hall =>
      simM_ofSimMR (simMR_etaNatRec H (subjRedM_of H (natLitSound_of H.natBinds) henv hE hsub)
        heta hc hall)
    recIota := O.recIota, recIotaMut := O.recIotaMut }

/-- **The simulation over `SrcEvalMA` and `ErasesMR`** under `EtaTotal`, from `OpenCasesMR7`
(no `NoSNR`/`NoSNREnv`). -/
theorem simMR_ofE7 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ)
    (O : OpenCasesMR7 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simMA_ofE6 H hT (O.to6 H henv hE hsub) henv hE hsub hB hinj hbinj harity hev

end EraseProof.MachineMR

namespace EraseProof.Machine

/-- **K1's simulation over the corrected rules and the corrected erasure**: `ErasesMR` for the
term, the value and the declarations of the λ□ environment (`ErasesDepsMR`), under `EtaTotal` and
`MachineEnv`; `erases_correct_MR_statementN` without `NoSNREnv σ`, `NoSNR σ e`, with `ErasesDepsMR`
in place of `ErasesDepsM` (`Base.lean`: with `ErasesDepsM` the statement is false).
Counterpart: MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v:51`). -/
def erases_correct_MR_statement7 : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm}
    {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    MachineEnv E B lps σ lenv → EtaTotal σ →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesMR E B lps σ .nil List.nil e tb → ErasesDepsMR E B σ lenv tb →
      SrcEvalMA σ (SrcConv E B lps) e v →
      ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb

/-- **K1 over `ErasesMR` from the open cases `OpenCasesMR7`** (`recIota`, `recIotaMut`). -/
theorem erases_correct_MR_of_M7'
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → MachineMR.OpenCasesMR7 E B lps σ lenv) :
    erases_correct_MR_statement7 := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H hT t he ht her hdeps hev
  obtain ⟨vb, hvb, hevb, -⟩ :=
    MachineMR.simMR_ofE7 H hT (hO henv hE hsub hinj hbinj har hcl hB H) henv hE hsub hB hinj
      hbinj har hev he ht her hdeps
  exact ⟨vb, hvb, hevb⟩

end EraseProof.Machine
