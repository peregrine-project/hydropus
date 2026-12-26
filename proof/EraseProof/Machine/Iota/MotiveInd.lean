import EraseProof.Machine.MotiveHead
import EraseProof.Machine.CasesIotaSatA

/-!
# A constant has no head β-step

`noHead_const'`: a term that is a constant is no application with a λ at its head. The induction of
the head-β motive (`Iota/MR/IotaMotiveInd.lean`) uses this for the rules that evaluate a constant.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- The open cases of the simulation over `SrcEvalMA` under `EtaTotal` without `casesIota`:
`etaNatRec`, `recIota`, `recIotaMut` (the fields of `OpenCasesMA5` but `casesIota`). -/
structure OpenCasesMA6 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalMA.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands,
  the other heads: `simM_eta`). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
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

/-- `OpenCasesMA5` without its `casesIota` field. -/
theorem OpenCasesMA5.to6 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} {lenv : GlobalDeclarations} (O : OpenCasesMA5 E B lps σ lenv) :
    OpenCasesMA6 E B lps σ lenv :=
  { etaNatRec := O.etaNatRec, recIota := O.recIota, recIotaMut := O.recIotaMut }

/-- The `casesIota` case (`SrcEvalMA.casesIota`) outside the cases proved in `simM_casesIota_orA`,
with the head-β motive `SimMH` of the alternative applied to the fields as its hypothesis (the
premise of `simM_casesIotaFieldsA`). -/
def CasesIotaH {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop :=
  ∀ {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
    ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
    σ.casesOn? c = some iv → as.length = casesArity iv →
    as[casesMajor iv]? = some m → SrcEvalMA σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
    as[casesMajor iv + 1 + i]? = some alt →
    SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
    SimM E B lps σ lenv m mv → SimMH E B lps σ lenv (mkAppN alt fs.toArray) v →
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- A `.const` has no head β-step. -/
theorem noHead_const' {c : Name} {us : List Level} :
    ∀ f a, Lean.Expr.const c us = .app f a → ∀ n A b bi,
      (Lean.Expr.const c us).getAppFn ≠ .lam n A b bi :=
  noHead_of_const rfl

/-- **The assembled induction of the head-β motive** (E22): under `EtaTotal`, every evaluation of
`SrcEvalMA` satisfies `SimMH`, from `OpenCasesMA6` and the `casesIota` case `CasesIotaH`. -/
theorem simMH_of_gen (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ)
    (O : OpenCasesMA6 E B lps σ lenv) (hci : CasesIotaH E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimMH E B lps σ lenv e v := by
  have hN : NatLitSound E B lps := natLitSound_of H.natBinds
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  have hET : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr},
      σ.etaSpine? c us as = some e' → SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e' := by
    intro c us as e' h1
    by_cases hr : ∃ rv, findDecl σ.decls c = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hrv, hall⟩ := hr
      exact O.etaNatRec h1 hrv hall
    · exact simM_etaA H sr h1 fun rv hrv hall => hr ⟨rv, hrv, hall⟩
  induction hev with
  | beta h1 h2 h3 h4 i1 i2 i3 =>
    exact simMH_beta H hN henv hE hsub hB hET h1 h2 h3 h4 i1 i2 i3
  | zeta h1 h2 i1 i2 =>
    exact simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.zeta h1 h2)
      (simM_zetaA H sr (valueSpecialA (tableOK_of H.table H.natDecl hB)) H.resDeps henv hE hsub
        h1 h2 (simM_of_simMH i1) (simM_of_simMH i2))
  | delta h1 h2 h3 i1 =>
    exact simMH_of_noHead noHead_const' (.delta h1 h2 h3)
      (simM_deltaA H sr henv hE hsub hinj h1 h2 h3 (simM_of_simMH i1))
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 i1 i2 =>
    exact simMH_of_noHead noHead_spine (.deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
      (simM_deltaRecA H sr henv hE hsub hinj h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw)) (simM_of_simMH i2))
  | constAtom h1 => exact simMH_of_noHead noHead_const' (.constAtom h1) (simM_constAtom h1)
  | eta h1 => exact simMH_of_noHead noHead_spine (.eta h1) (hET h1)
  | ctor h1 h2 h3 h4 h5 i1 =>
    exact simMH_of_noHead noHead_spine (.ctor h1 h2 h3 h4 h5)
      (simM_ctorA H sr henv hsub hbinj h1 h2 h3 h4 h5
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw)))
  | casesIota h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact simMH_of_noHead noHead_spine (.casesIota h1 h2 h3 h4 h5 h6 h7)
      (simM_casesIota_orA H sr henv hE hsub hbinj harity
        (fun h0 h0' => hci h0 h0' h1 h2 h3 h4 h5 h6 h7 (simM_of_simMH i1) i2)
        h1 h2 h3 h4 h5 h6 h7 (simM_of_simMH i1) (simM_of_simMH i2))
  | casesLitZero h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact simMH_of_noHead noHead_spine (.casesLitZero h1 h2 h3 h4 h5 h6 h7)
      (simM_casesLitZeroA H sr henv hsub h1 h2 h3 h4 h5 h6 h7 (simM_of_simMH i1) (simM_of_simMH i2))
  | casesLitSucc h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact simMH_of_noHead noHead_spine (.casesLitSucc h1 h2 h3 h4 h5 h6 h7)
      ((Classical.em (SpecialSpine σ _)).elim
        (fun hs => simM_casesLitSucc_ET H sr henv hE hsub hT hs h1 h2 h3 h4 h5 h6 h7
          (simM_of_simMH i1) (simM_of_simMH i2))
        (fun hs => simM_casesLitSuccA H sr henv hE hsub hs h1 h2 h3 h4 h5 h6 h7
          (simM_of_simMH i1) (simM_of_simMH i2)))
  | casesProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i1 i2 =>
    exact simMH_of_noHead noHead_spine
      (.casesProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
      (simM_casesProofA H sr henv hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        (simM_of_simMH i1) (simM_of_simMH i2))
  | quotMk h1 h2 h3 i1 =>
    exact simMH_of_noHead noHead_spine (.quotMk h1 h2 h3)
      (simM_quotMkA H sr henv hsub h1 h2 h3 (simM_of_simMH i1))
  | quotLift h1 h2 h3 h4 h5 h6 h7 i1 i2 i3 =>
    exact simMH_of_noHead noHead_spine (.quotLift h1 h2 h3 h4 h5 h6 h7)
      (simM_quotLift_orA H sr hB henv hE hsub
        (fun hl => absurd hl (binderNameOf_ne_limbs _)) h1 h2 h3 h4 h5 h6 h7
        (simM_of_simMH i1) (simM_of_simMH i2) (simM_of_simMH i3))
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      i1 i2 i3 i4 =>
    exact simMH_of_noHead noHead_spine
      (.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21)
      (O.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw)) (simM_of_simMH i2)
        (fun i a w ha hw => simM_of_simMH (i3 i a w ha hw)) (simM_of_simMH i4))
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h24 h25 i1 i2 i3 i4 =>
    exact simMH_of_noHead noHead_spine
      (.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
        h22 h23 h24 h25)
      (O.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
        h22 h23 h24 h25 (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw)) (simM_of_simMH i2)
        (fun i h a w hh ha hw => simM_of_simMH (i3 i h a w hh ha hw)) (simM_of_simMH i4))
  | recIotaNested _ _ hind hnn => exact absurd (SrcDefeq.numNested_eq_zero henv hsub hind) hnn
  | recProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
      h25 h26 h27 i1 i2 i3 =>
    exact simMH_of_noHead noHead_spine
      (.recProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
        h24 h25 h26 h27)
      (Iface19.simM_recProofA H sr henv hE hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw)) (simM_of_simMH i2) (simM_of_simMH i3))
  | proj h1 h2 h3 i1 =>
    exact simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.proj h1 h2 h3)
      (simM_projA H sr henv hE hsub hB hbinj h1 h2 h3 (simM_of_simMH i1))
  | projProp h1 h2 h3 i1 =>
    exact simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.projProp h1 h2 h3)
      (simM_projPropA H sr henv hE hsub hbinj h1 h2 h3 (simM_of_simMH i1))
  | lit =>
    exact simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) .lit (simM_lit H _)
  | appCong h1 h2 h3 h4 h5 i1 i2 =>
    exact simMH_appCong H hN henv hE hsub hB h1 h2 h3 h4 h5 i1 i2
  | mdata h1 i1 =>
    exact simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.mdata h1)
      (simM_mdataA H sr h1 (simM_of_simMH i1))
  | atom h1 =>
    exact simMH_of_noHead (noHead_of_notApp fun _ _ h => by subst h; exact h1.elim) (.atom h1)
      (simM_atom h1)
  | kernelConst h1 =>
    exact simMH_of_noHead noHead_const' (.kernelConst h1) (simM_kernelConstA H sr h1)
  | kernelOp h1 h2 h3 h4 h5 i1 =>
    exact simMH_of_noHead noHead_spine (.kernelOp h1 h2 h3 h4 h5)
      (simM_kernelOpA H sr hE hB h1 h2 h3 h4 h5 (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw)))
  | natZero => exact simMH_of_noHead noHead_const' .natZero (simM_natZeroA H sr)
  | natSucc h1 i1 =>
    exact simMH_of_noHead (noHead_of_const rfl) (.natSucc h1)
      (simM_natSuccA H sr henv hsub h1 (simM_of_simMH i1))
  | kernelOpApp h1 h2 h3 h4 h5 h6 i1 i2 =>
    exact simMH_kernelOpApp H hN hE hB henv hsub h1 h2 h3 h4 h5 h6 i1 i2

/-- **The head-β motive from `OpenCasesMA5`**: `∀ e v, SrcEvalMA σ C e v →
SimMH E B lps σ lenv e v` under the hypotheses of `simMA_ofE5`. -/
theorem simMH_of (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (O : OpenCasesMA5 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls) :
    ∀ e v, SrcEvalMA σ (SrcConv E B lps) e v → SimMH E B lps σ lenv e v := by
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub
  intro e v hev
  exact simMH_of_gen H hT O.to6
    (fun h0 h0' hcs hlen hm hmv hcv halt hv ihm iha =>
      simM_casesIota_5 H sr henv hE hsub O h0 h0' hcs hlen hm hmv hcv halt hv ihm
        (simM_of_simMH iha))
    henv hE hsub hB hinj hbinj harity hev

end EraseProof.Machine
