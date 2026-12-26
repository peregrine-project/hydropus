import EraseProof.Machine.SimMACases5
import EraseProof.Machine.LimbsName
import EraseProof.Machine.Main
import EraseProof.Machine.Iface19.SimRecProof

/-!
# The simulation over the corrected rules

`simMA_of`: every evaluation of `SrcEvalMA` satisfies the motive `SimM`, from the cases proved for
the corrected rules (`SimMACases*.lean`, `SimKernelOpApp.lean`) and the open cases
`OpenCasesMA`: `OpenCasesM` stated for `SrcEvalMA`, without the two `limbs` fields (no source
binder erases to `limbs`, `binderNameOf_ne_limbs`), with `casesLitSucc` at every special-spine
alternative, and with `appCongTable` above the operation's arity only (at the arity the corrected
`appCong` does not apply, `kernelFull_app_of_table`). The case `kernelOpApp` is
`simM_kernelOpApp_all` with the subject reduction `soundMA_of`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- The open cases of the simulation over `SrcEvalMA`. -/
structure OpenCasesMA {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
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
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalMA σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv m mv → SimM E B lps σ lenv (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `casesLitSucc` case (`SrcEvalMA.casesLitSucc`) at a successor alternative that is a special
  spine (the other alternatives: `simM_casesLitSuccA`). -/
  casesLitSucc : ∀ {as : List Lean.Expr}, SpecialSpine σ alt →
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
  /-- The `appCong` case (`SrcEvalMA.appCong`) at a head whose value is a spine of a table constant
  and an application above the operation's arity (at the arity the corrected `appCong` does not
  apply, `kernelFull_app_of_table`; the partial applications: `simM_appCongPartialA`; the other
  heads: `simM_appCongA`). -/
  appCongTable : ∀ {c : Name} {us : List Level} {op : NatOp}, f'.getAppFn = .const c us →
      kernelOp? c = some op → op.ar < f'.getAppNumArgs + 1 → ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f' a') → SrcEvalMA σ (SrcConv E B lps) f f' →
      ¬ BlocksCong σ f' → SrcEvalMA σ (SrcConv E B lps) a a' → SimM E B lps σ lenv f f' →
      SimM E B lps σ lenv a a' → SimM E B lps σ lenv (.app f a) (.app f' a')

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **The induction on `SrcEvalMA`**: every evaluation satisfies the motive `SimM`, from the
proved cases and the open cases `OpenCasesM`. -/
theorem simMA_of_sr (H : MachineEnv E B lps σ lenv) (O : OpenCasesMA E B lps σ lenv)
    (sr : SubjRedMA E B lps σ) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v := by
  induction hev with
  | @beta f a n A b bi a' v h1 h2 h3 h4 i1 i2 i3 =>
    exact simM_betaA H sr henv hE hsub hB h1 (binderNameOf_ne_limbs n) h2 h3 h4 i1 i2 i3
  | zeta h1 h2 i1 i2 =>
    exact simM_zetaA H sr (valueSpecialA (tableOK_of H.table H.natDecl hB)) H.resDeps henv hE hsub h1 h2 i1 i2
  | delta h1 h2 h3 i1 => exact simM_deltaA H sr henv hE hsub hinj h1 h2 h3 i1
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 i1 i2 =>
    exact simM_deltaRecA H sr henv hE hsub hinj h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 i1 i2
  | constAtom h1 => exact simM_constAtom h1
  | @eta c us e' as h1 =>
    by_cases hr : ∃ rv, findDecl σ.decls c = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hrv, hall⟩ := hr
      exact O.etaNatRec h1 hrv hall
    · exact simM_etaA H sr h1 fun rv hrv hall => hr ⟨rv, hrv, hall⟩
  | ctor h1 h2 h3 h4 h5 i1 => exact simM_ctorA H sr henv hsub hbinj h1 h2 h3 h4 h5 i1
  | casesIota h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact simM_casesIota_orA H sr henv hE hsub hbinj harity
      (fun h0 h0' => O.casesIota h0 h0' h1 h2 h3 h4 h5 h6 h7 i1 i2)
      h1 h2 h3 h4 h5 h6 h7 i1 i2
  | casesLitZero h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact simM_casesLitZeroA H sr henv hsub h1 h2 h3 h4 h5 h6 h7 i1 i2
  | casesLitSucc h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact (Classical.em (SpecialSpine σ _)).elim
      (fun hs => O.casesLitSucc hs h1 h2 h3 h4 h5 h6 h7 i1 i2)
      (fun hs => simM_casesLitSuccA H sr henv hE hsub hs h1 h2 h3 h4 h5 h6 h7 i1 i2)
  | casesProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i1 i2 =>
    exact simM_casesProofA H sr henv hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i1 i2
  | quotMk h1 h2 h3 i1 => exact simM_quotMkA H sr henv hsub h1 h2 h3 i1
  | quotLift h1 h2 h3 h4 h5 h6 h7 i1 i2 i3 =>
    exact simM_quotLift_orA H sr hB henv hE hsub
      (fun hl => absurd hl (binderNameOf_ne_limbs _)) h1 h2 h3 h4 h5 h6 h7 i1 i2 i3
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      i1 i2 i3 i4 =>
    exact O.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      i1 i2 i3 i4
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h24 h25 i1 i2 i3 i4 =>
    exact O.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      h22 h23 h24 h25 i1 i2 i3 i4
  | recIotaNested _ _ hind hnn => exact absurd (SrcDefeq.numNested_eq_zero henv hsub hind) hnn
  | recProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
      h25 h26 h27 i1 i2 i3 =>
    exact Iface19.simM_recProofA H sr henv hE hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 i1 i2 i3
  | proj h1 h2 h3 i1 => exact simM_projA H sr henv hE hsub hB hbinj h1 h2 h3 i1
  | projProp h1 h2 h3 i1 => exact simM_projPropA H sr henv hE hsub hbinj h1 h2 h3 i1
  | lit => exact simM_lit H _
  | @appCong f a f' a' h1 h2 h3 h4 h5 i1 i2 =>
    by_cases ht : ∃ c us op, f'.getAppFn = .const c us ∧ kernelOp? c = some op
    · obtain ⟨c, us, op, hfn, hk⟩ := ht
      by_cases hp : f'.getAppNumArgs + 1 < op.ar
      · exact simM_appCongPartialA H sr henv hE hsub h1 h2 h3 h4 h5 hfn hk hp i1 i2
      · rcases Nat.lt_or_ge op.ar (f'.getAppNumArgs + 1) with hlt | hge
        · exact O.appCongTable hfn hk hlt h1 h2 h3 h4 h5 i1 i2
        · exact absurd (kernelFull_app_of_table hfn hk (by omega)) h2
    · exact simM_appCongA H sr henv hE hsub hB h1 h2 h3 h4 h5 ht i1 i2
  | mdata h1 i1 => exact simM_mdataA H sr h1 i1
  | atom h1 => exact simM_atom h1
  | kernelConst h1 => exact simM_kernelConstA H sr h1
  | kernelOp h1 h2 h3 h4 h5 i1 => exact simM_kernelOpA H sr hE hB h1 h2 h3 h4 h5 i1
  | natZero => exact simM_natZeroA H sr
  | natSucc h1 i1 => exact simM_natSuccA H sr henv hsub h1 i1
  | kernelOpApp h1 h2 h3 h4 h5 h6 i1 i2 =>
    exact simM_kernelOpApp_all H hE hB henv hsub h1 h2 h3 h6 h4 (soundMA_of H hN henv hE hsub h4)
      (soundMA_of H hN henv hE hsub h5).1 i1 i2

/-- **The simulation over `SrcEvalMA`**, with the subject reduction `subjRedMA_of`. -/
theorem simMA_of (H : MachineEnv E B lps σ lenv) (O : OpenCasesMA E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simMA_of_sr H O (subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub)
    (natLitSound_of H.natBinds) henv hE hsub hB hinj hbinj harity hev

end EraseProof.Machine
