import EraseProof.Machine.QuotLift
import EraseProof.Machine.CasesSucc
import EraseProof.Machine.DeltaRec
import EraseProof.Machine.NatLit
import EraseProof.Machine.AppCongTable
import EraseProof.Machine.CasesIota0
import EraseProof.Machine.EtaAlt

/-!
# K1 at `nat := .machine`: the induction on `SrcEvalM`

`simM_of`: every `SrcEvalM` derivation satisfies the motive `SimM`, by induction on the derivation,
under the environment hypotheses `MachineEnv` and the open cases `OpenCasesM`. The proved cases
(`Machine/Cases.lean`, `CasesNat.lean`, `Deps.lean`, `Zeta.lean`, `CasesSpine.lean`,
`CasesCtor.lean`, `CasesQuot.lean`, `CasesProj.lean`, `CasesProjProp.lean`, `CasesProof.lean`,
`Beta.lean`, `AppCong.lean`, `AppCongTable.lean`, `Delta.lean`, `QuotLift.lean`, `CasesSucc.lean`,
`DeltaRec.lean`, `CasesIota0.lean`, `EtaAlt.lean`) are used directly: `lit`, `kernelConst`,
`kernelOp`, `natZero`, `natSucc`, `mdata`, `atom`, `casesLitZero`, `casesLitSucc` (alternatives
that are not special spines, and short special spines), `casesIota` (constructors without fields
of inductives other than `Nat`),
`zeta`, `constAtom`, `eta` (heads other than the recursor of `Nat`), `ctor`, `quotMk`, `proj`,
`projProp`, `casesProof`, `beta` (binders other than `limbs`), `appCong` (heads whose value is
no table spine, and partial table spines), `delta`, `deltaRec`, `quotLift` (binders other than
`limbs`); `recIotaNested` is impossible in a `ProgEnv` (no nested inductive,
`SrcDefeq.numNested_eq_zero`). The other rules
are the fields of `OpenCasesM`, each the case lemma of its rule with the induction hypotheses as
premises, in the form of the case lemmas of the simulation (`EraseProof/Simulation/`); subject
reduction is `subjRedM_of` (`SubjRed.lean`, with `natLitSound_of`, `NatLit.lean`).

`erases_correct_M_of`: the simulation statement for `ErasesM` from `OpenCasesM` in
every environment that satisfies the hypotheses.

Counterpart: MetaRocq `erases_correct` (`erasure/theories/ErasureCorrectness.v:51`), by induction
on the evaluation; the simulation at `.peano` (`EraseProof/Simulation/Main.lean`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- **The open cases of the simulation over `SrcEvalM`**: one case lemma
per rule of `SrcEvalM` that is not proved here, with the rule's premises and the induction
hypotheses (`SimM` at each evaluated premise). The proved rules are not fields. Counterpart: the
case lemmas of the simulation at `.peano` (`EraseProof/Simulation/Cases.lean`, `Ind.lean`,
`Iota.lean`, `Quot.lean`, `Rec.lean`, `RecMut.lean`). -/
structure OpenCasesM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `beta` case (`SrcEvalM.beta`) at a λ whose binder is named `limbs` (an encoding for λ□;
  the other binders are proved). -/
  betaLimbs : ¬ ShortSpine σ (.app f a) → binderNameOf n = .named "limbs" → SrcEvalM σ (SrcConv E B lps) f (.lam n A b bi) →
      SrcEvalM σ (SrcConv E B lps) a a' → SrcEvalM σ (SrcConv E B lps) (b.instantiate1' a') v →
      SimM E B lps σ lenv f (.lam n A b bi) → SimM E B lps σ lenv a a' →
      SimM E B lps σ lenv (b.instantiate1' a') v → SimM E B lps σ lenv (.app f a) v
  /-- The `eta` case (`SrcEvalM.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands;
  the other heads are proved). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
  /-- The `casesIota` case (`SrcEvalM.casesIota`) at a constructor value with fields or of `Nat`,
  other than a `casesOn` reduced at erasure time at an alternative that is no special spine (the
  others are proved: `simM_casesIota0`, `simM_casesIotaRed`). -/
  casesIota : ∀ {as : List Lean.Expr}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalM σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalM σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv m mv → SimM E B lps σ lenv (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `casesLitSucc` case (`SrcEvalM.casesLitSucc`) at a successor alternative that is a special
  spine, neither a short spine that η-expands, nor a `SatAltM` one, nor a saturated constructor
  spine (the other alternatives are proved). -/
  casesLitSucc : ∀ {as : List Lean.Expr}, SpecialSpine σ alt → ¬ ShortAltM σ alt →
      ¬ SatAltM σ alt → ¬ CtorSatAltM σ alt →
      σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv m (.lit (.natVal (k + 1))) →
      SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `quotLift` case (`SrcEvalM.quotLift`) at a λ whose binder is named `limbs` (the other
  binders are proved). -/
  quotLiftLimbs : binderNameOf x = .named "limbs" → findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEvalM σ (SrcConv E B lps) f (.lam x A b bi) →
      SrcEvalM σ (SrcConv E B lps) q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalM σ (SrcConv E B lps) (b.instantiate1' a) v → SimM E B lps σ lenv f (.lam x A b bi) →
      SimM E B lps σ lenv q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray) →
      SimM E B lps σ lenv (b.instantiate1' a) v →
      SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v
  /-- The `recIota` case (`SrcEvalM.recIota`). -/
  recIota : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr}, findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) → ps.length = rv.numParams →
      ms.length = rv.numMotives → mins.length = rv.numMinors → mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalM σ (SrcConv E B lps) m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠ (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) → SrcEvalM σ (SrcConv E B lps) maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[k]? = some mi → mvs[k]? = some mk → (mi.ihs.mapM fun h => fs[h.field]?) = some rfs →
      rfs.length = ihvs.length → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalM σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `recIotaMut` case (`SrcEvalM.recIotaMut`). -/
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
      SrcEvalM σ (SrcConv E B lps) m mv) → SrcEvalM σ (SrcConv E B lps) maj mj →
      CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalM σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalM σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f →
      ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `appCong` case (`SrcEvalM.appCong`) at a head whose value is a spine of a table constant
  and an application that reaches the operation's arity (false as stated; the partial
  applications and the other heads are proved). -/
  appCongTable : ∀ {c : Name} {us : List Level} {op : NatOp}, f'.getAppFn = .const c us →
      kernelOp? c = some op → op.ar ≤ f'.getAppNumArgs + 1 → ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f a) → SrcEvalM σ (SrcConv E B lps) f f' →
      ¬ BlocksCong σ f' → SrcEvalM σ (SrcConv E B lps) a a' → SimM E B lps σ lenv f f' →
      SimM E B lps σ lenv a a' → SimM E B lps σ lenv (.app f a) (.app f' a')


variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- `SrcEvalM.kernelOp` at the two arities of the kernel table. -/
theorem simM_kernelOp (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) (hE : EnvWF E)
    (hB : BoolDecl σ) {c : Name} {us : List Level} {op : NatOp} {as : List Lean.Expr}
    {xs : List Nat} {v : Lean.Expr} (hk : kernelOp? c = some op) (hlen : as.length = op.ar)
    (hlen' : as.length = xs.length)
    (hargs : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
      SrcEvalM σ (SrcConv E B lps) a (.lit (.natVal x)))
    (hres : resExpr (op.f xs) = some v)
    (ih : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
      SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  have hev : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .kernelOp hk hlen hlen' hargs hres
  obtain ⟨hm, -⟩ := kernelOp?_spec hk
  rcases kernelOps_ar op hm with har | har
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans har)
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen'.symm.trans (hlen.trans har))
    have e1 : mkAppN (Lean.Expr.const c us) ([a] : List Lean.Expr).toArray =
        .app (.const c us) a := rfl
    rw [e1] at hev ⊢
    exact @simM_kernelOp1 _ _ _ _ _ _ H sr hE hB _ _ _ _ _ _ hk har hev hres (ih 0 a x rfl rfl)
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen'.symm.trans (hlen.trans har))
    have e1 : mkAppN (Lean.Expr.const c us) ([a, b] : List Lean.Expr).toArray =
        .app (.app (.const c us) a) b := rfl
    rw [e1] at hev ⊢
    exact @simM_kernelOp2 _ _ _ _ _ _ H sr hE hB _ _ _ _ _ _ _ _ hk har hev hres (ih 0 a x rfl rfl)
      (ih 1 b y rfl rfl)

/-- **The induction on `SrcEvalM`**: every evaluation satisfies the motive `SimM`, from the
proved cases and the open cases `OpenCasesM`. -/
theorem simM_of_sr (H : MachineEnv E B lps σ lenv) (O : OpenCasesM E B lps σ lenv)
    (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalM σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v := by
  induction hev with
  | @beta f a n A b bi a' v h1 h2 h3 h4 i1 i2 i3 =>
    by_cases hl : binderNameOf n = .named "limbs"
    · exact O.betaLimbs h1 hl h2 h3 h4 i1 i2 i3
    · exact simM_beta H sr henv hE hsub hB h1 hl h2 h3 h4 i1 i2 i3
  | zeta h1 h2 i1 i2 =>
    exact simM_zeta H sr (valueSpecial H.table hB) H.resDeps henv hE hsub h1 h2 i1 i2
  | delta h1 h2 h3 i1 => exact simM_delta H sr henv hE hsub hinj h1 h2 h3 i1
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 i1 i2 =>
    exact simM_deltaRec H sr henv hE hsub hinj h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 i1 i2
  | constAtom h1 => exact simM_constAtom h1
  | @eta c us e' as h1 =>
    by_cases hr : ∃ rv, findDecl σ.decls c = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hrv, hall⟩ := hr
      exact O.etaNatRec h1 hrv hall
    · exact simM_eta H sr h1 fun rv hrv hall => hr ⟨rv, hrv, hall⟩
  | ctor h1 h2 h3 h4 h5 i1 => exact simM_ctor H sr henv hsub hbinj h1 h2 h3 h4 h5 i1
  | casesIota h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact simM_casesIota_or H sr henv hE hsub hbinj harity
      (fun h0 h0' => O.casesIota h0 h0' h1 h2 h3 h4 h5 h6 h7 i1 i2)
      h1 h2 h3 h4 h5 h6 h7 i1 i2
  | casesLitZero h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact simM_casesLitZero H sr henv hsub h1 h2 h3 h4 h5 h6 h7 i1 i2
  | casesLitSucc h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    exact (Classical.em (SpecialSpine σ _)).elim
      (fun hs => simM_casesLitSucc_or H sr henv hE hsub
        (fun hn hn' hn'' => O.casesLitSucc hs hn hn' hn'' h1 h2 h3 h4 h5 h6 h7 i1 i2)
        h1 h2 h3 h4 h5 h6 h7 i1 i2)
      (fun hs => simM_casesLitSucc H sr henv hE hsub hs h1 h2 h3 h4 h5 h6 h7 i1 i2)
  | casesProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i1 i2 =>
    exact simM_casesProof H sr henv hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i1 i2
  | quotMk h1 h2 h3 i1 => exact simM_quotMk H sr henv hsub h1 h2 h3 i1
  | quotLift h1 h2 h3 h4 h5 h6 h7 i1 i2 i3 =>
    exact simM_quotLift_or H sr hB henv hE hsub
      (fun hl => O.quotLiftLimbs hl h1 h2 h3 h4 h5 h6 h7 i1 i2 i3) h1 h2 h3 h4 h5 h6 h7 i1 i2 i3
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      i1 i2 i3 i4 =>
    exact O.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      i1 i2 i3 i4
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h24 h25 i1 i2 i3 i4 =>
    exact O.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      h22 h23 h24 h25 i1 i2 i3 i4
  | recIotaNested _ _ hind hnn => exact absurd (SrcDefeq.numNested_eq_zero henv hsub hind) hnn
  | proj h1 h2 h3 i1 => exact simM_proj H sr henv hE hsub hB hbinj h1 h2 h3 i1
  | projProp h1 h2 h3 i1 => exact simM_projProp H sr henv hE hsub hbinj h1 h2 h3 i1
  | lit => exact simM_lit H _
  | @appCong f a f' a' h1 h2 h3 h4 h5 i1 i2 =>
    by_cases ht : ∃ c us op, f'.getAppFn = .const c us ∧ kernelOp? c = some op
    · obtain ⟨c, us, op, hfn, hk⟩ := ht
      by_cases hp : f'.getAppNumArgs + 1 < op.ar
      · exact simM_appCongPartial H sr henv hE hsub h1 h2 h3 h4 h5 hfn hk hp i1 i2
      · exact O.appCongTable hfn hk (by omega) h1 h2 h3 h4 h5 i1 i2
    · exact simM_appCong H sr henv hE hsub hB h1 h2 h3 h4 h5 ht i1 i2
  | mdata h1 i1 => exact simM_mdata H sr h1 i1
  | atom h1 => exact simM_atom h1
  | kernelConst h1 => exact simM_kernelConst H sr h1
  | kernelOp h1 h2 h3 h4 h5 i1 => exact simM_kernelOp H sr hE hB h1 h2 h3 h4 h5 i1
  | natZero => exact simM_natZero H sr
  | natSucc h1 i1 => exact simM_natSucc H sr henv hsub h1 i1


/-- **The induction on `SrcEvalM`**, with subject reduction from `subjRedM_of`. -/
theorem simM_of (H : MachineEnv E B lps σ lenv) (O : OpenCasesM E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalM σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simM_of_sr H O (subjRedM_of H (natLitSound_of H.natBinds) henv hE hsub) henv hE hsub hB hinj hbinj
    harity hev

/-- **K1, the simulation, from the open cases**: the corrected statement holds in every
environment whose open cases hold. -/
theorem erases_correct_M_of
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM E B lps σ lenv) :
    erases_correct_M_statement' := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H t he ht her hdeps hev
  obtain ⟨vb, hvb, hevb, -⟩ :=
    simM_of H (hO henv hE hsub hinj hbinj har hcl hB H) henv hE hsub hB hinj hbinj har hev he ht her
      hdeps
  exact ⟨vb, hvb, hevb⟩

end EraseProof.Machine
