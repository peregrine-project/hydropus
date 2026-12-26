import EraseProof.Machine.StatementMA

/-!
# The simulation over the corrected rules without `EtaTotal`

`OpenCasesMAR`: `OpenCasesMA5` with the field `casesLitSucc` at `RestAltM` (short special spines
without η-expansion, which `EtaTotal` excludes); `simMA_ofR`: the simulation over `SrcEvalMA` from
it, in every environment.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- The open cases of the simulation over `SrcEvalMA` without `EtaTotal`. -/
structure OpenCasesMAR {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalMA.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands;
  the other heads: `simM_etaA`). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
  /-- The `casesIota` case (`SrcEvalMA.casesIota`) at a constructor value with fields or of `Nat`,
  other than a `casesOn` reduced at erasure time at an alternative that is no special spine (the
  others: `simM_casesIota0A`, `simM_casesIotaRedA`). -/
  casesIota : ∀ {as : List Lean.Expr}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ SatAltNE E B lps σ alt fs) →
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalMA σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv m mv → SimM E B lps σ lenv (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `casesLitSucc` case (`SrcEvalMA.casesLitSucc`) at a short special spine without
  η-expansion (`RestAltM`; the other alternatives: `simM_casesLitSuccA`, `_etaA`, `_satA`,
  `_ctorOverA`). -/
  casesLitSucc : ∀ {as : List Lean.Expr}, RestAltM σ alt →
      σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv m (.lit (.natVal (k + 1))) →
      SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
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

/-- `casesLitSucc` at a special-spine alternative from the field at `RestAltM`. -/
theorem simM_casesLitSucc_R (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (O : OpenCasesMAR E B lps σ lenv)
    {c : Name} {us : List Level} {iv : InductiveVal} {m alt v : Lean.Expr} {k : Nat}
    {as : List Lean.Expr} (hsp : SpecialSpine σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases hs : ShortAltM2 σ alt
  · obtain ⟨c', us', bs, x, A, b, bi, hfn, heta⟩ := hs
    exact simM_casesLitSucc_etaA H sr henv hE hsub hfn heta (binderNameOf_ne_limbs x) hcs hnat hlen
      hm hmv halt hv ihm iha
  by_cases hsat : SatAltM σ alt
  · obtain ⟨c', us', bs, ar, hfn, har, hge, hz, hsu⟩ := hsat
    exact simM_casesLitSucc_satA H sr henv hE hsub hfn har hge hz hsu hcs hnat hlen hm hmv halt hv
      ihm iha
  by_cases hco : CtorOverAltM σ alt
  · exact simM_casesLitSucc_ctorOverA henv hE hsub sr hco hcs hnat hlen hm hmv halt
  exact O.casesLitSucc (casesLitSucc_rest H.natDecl hsp hs hsat hco) hcs hnat hlen hm hmv halt hv
    ihm iha

/-- **The simulation over `SrcEvalMA` from `OpenCasesMAR`**, in every environment. -/
theorem simMA_ofR (H : MachineEnv E B lps σ lenv) (O : OpenCasesMAR E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub
  have O5 : OpenCasesMA5 E B lps σ lenv :=
    { etaNatRec := O.etaNatRec
      casesIota := O.casesIota
      recIota := O.recIota
      recIotaMut := O.recIotaMut }
  simMA_of H
    { etaNatRec := O.etaNatRec
      casesIota := fun h0 h0' hcs hlen hm hmv hcv halt hv ihm iha =>
        simM_casesIota_5 H sr henv hE hsub O5 h0 h0' hcs hlen hm hmv hcv halt hv ihm iha
      casesLitSucc := fun hsp h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
        simM_casesLitSucc_R H sr henv hE hsub O hsp h1 h2 h3 h4 h5 h6 h7 i1 i2
      recIota := O.recIota
      recIotaMut := O.recIotaMut
      appCongTable := fun hfn hk hlt _ _ hf _ _ _ _ =>
        (appCongTable_vacuous (tableOK_of H.table H.natDecl hB) hfn hk hlt hf).elim }
    henv hE hsub hB hinj hbinj harity hev

end EraseProof.Machine
