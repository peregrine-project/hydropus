import EraseProof.Machine.Rec.AppArg

/-!
# The open cases after `appArgsM_holds`

`OpenCasesMA9`: `OpenCasesMA8` without the field `appArgs`, which `appArgsM_holds` proves under
`MachineEnv`: the field `recFixSubst` and the fields `recIota`, `recIotaMut` at the recursor of `Nat`.
`OpenCasesMA9.to8` and `OpenCasesMA9.to7` derive the earlier structures, so the simulation
(`simMA_ofE9`) and `erases_correct_MA_statementN` (`erases_correct_MA_of_M9`), with its `ErasesMR`
form (`erases_correct_MR_of_M9`), follow from `OpenCasesMA9`.

Counterpart: MetaRocq `erases_correct` (`ErasureCorrectness.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

open EraseProof.Machine.Rec

/-- The open cases of the simulation over `SrcEvalMA` under `EtaTotal`, `NoSNR` and `NoSNREnv`
after `simM_recIotaM`, `simM_recIotaMutM` and `appArgsM_holds`: `recFixSubst`, and `recIota`,
`recIotaMut` at the recursor of `Nat`. -/
structure OpenCasesMA9 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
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

/-- **`OpenCasesMA8` from `OpenCasesMA9`**: the field `appArgs` is `appArgsM_holds`. -/
theorem OpenCasesMA9.to8 (O : OpenCasesMA9 E B lps σ lenv) (H : MachineEnv E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ) :
    OpenCasesMA8 E B lps σ lenv :=
  { appArgs := appArgsM_holds H (subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub)
      (tableOK_of H.table H.natDecl hB) henv hE hsub
    recFixSubst := O.recFixSubst
    recIotaNat := O.recIotaNat
    recIotaMutNat := O.recIotaMutNat }

/-- **`OpenCasesMA7` from `OpenCasesMA9`**. -/
theorem OpenCasesMA9.to7 (O : OpenCasesMA9 E B lps σ lenv) (H : MachineEnv E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hbinj : BlockNamesInj σ.decls) : OpenCasesMA7 E B lps σ lenv :=
  (O.to8 H henv hE hsub hB).to7 H henv hE hsub hB hbinj

/-- **The simulation from `OpenCasesMA9`** (`simMA_ofE7` over `OpenCasesMA9`). -/
theorem simMA_ofE9 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (hEnv : NoSNREnv σ)
    (O : OpenCasesMA9 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr} (hn : NoSNR σ e)
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simMA_ofE7 H hT hEnv (O.to7 H henv hE hsub hB hbinj) henv hE hsub hB hinj hbinj harity hn hev

/-- **`erases_correct_MA_statementN` from `OpenCasesMA9`**. -/
theorem erases_correct_MA_of_M9
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA9 E B lps σ lenv) :
    erases_correct_MA_statementN :=
  erases_correct_MA_of_M7 fun henv hE hsub hinj hbinj har hcl hB H =>
    (hO henv hE hsub hinj hbinj har hcl hB H).to7 H henv hE hsub hB hbinj

/-- **`erases_correct_MR_statementN` from `OpenCasesMA9`**. -/
theorem erases_correct_MR_of_M9
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA9 E B lps σ lenv) :
    erases_correct_MR_statementN :=
  erases_correct_MR_of_M7 fun henv hE hsub hinj hbinj har hcl hB H =>
    (hO henv hE hsub hinj hbinj har hcl hB H).to7 H henv hE hsub hB hbinj

end EraseProof.Machine
