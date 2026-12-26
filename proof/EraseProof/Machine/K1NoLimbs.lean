import EraseProof.Machine.SimNL
import EraseProof.Machine.LimbsName

/-!
# Short alternatives of `Nat.casesOn`

`ShortAltM2 σ alt`: the alternative `alt` is a special spine with missing arguments whose
η-expansion is a λ. The definition has no condition on the name of the λ's binder: the eraser gives
no λ□ binder the name `limbs`, which marks the encoding of a large number
(`binderNameOf_ne_limbs`, `LimbsName.lean`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (EnvWF)
open Pipeline

namespace EraseProof.Machine

/-! ## Every term and environment has no `limbs` binder -/

/-- **No binder of any term is named `limbs`** by `binderNameOf` (Q3). -/
theorem noLimbs_all : ∀ e : Lean.Expr, NoLimbs e
  | .lam n t b _ => ⟨binderNameOf_ne_limbs n, noLimbs_all t, noLimbs_all b⟩
  | .forallE n t b _ => ⟨binderNameOf_ne_limbs n, noLimbs_all t, noLimbs_all b⟩
  | .letE _ t v b _ => ⟨noLimbs_all t, noLimbs_all v, noLimbs_all b⟩
  | .app f a => ⟨noLimbs_all f, noLimbs_all a⟩
  | .mdata _ e => noLimbs_all e
  | .proj _ _ e => noLimbs_all e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => trivial

/-- **No declaration of any environment has a `limbs` binder** (Q3). -/
theorem noLimbsEnv_all (σ : EvalEnv) : NoLimbsEnv σ :=
  fun _ _ _ => ⟨noLimbs_all _, fun _ _ => noLimbs_all _, fun _ _ => noLimbs_all _⟩

/-! ## The simulation without `NoLimbs` -/

/-- **K1, the simulation, from the open cases without the `limbs` cases**: the corrected
statement `erases_correct_M_statement'` (no `NoLimbs` hypothesis) from `OpenCasesNL`. -/
theorem erases_correct_M_of_nl
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesNL E B lps σ lenv) :
    erases_correct_M_statement' := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H t he ht her hdeps hev
  exact erases_correct_M_nl hO henv hE hsub hinj hbinj har hcl hB H (noLimbsEnv_all σ)
    (noLimbs_all e) he ht her hdeps hev

/-- Run 1's `OpenCasesM` from `OpenCasesNL`: its fields `betaLimbs` and `quotLiftLimbs` are
vacuous after Q3 (`binderNameOf_ne_limbs`). -/
theorem openCasesM_of_nl {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} {lenv : GlobalDeclarations} (O : OpenCasesNL E B lps σ lenv) :
    OpenCasesM E B lps σ lenv where
  betaLimbs _ hl := absurd hl (binderNameOf_ne_limbs _)
  etaNatRec := O.etaNatRec
  casesIota := O.casesIota
  casesLitSucc := O.casesLitSucc
  quotLiftLimbs hl := absurd hl (binderNameOf_ne_limbs _)
  recIota := O.recIota
  recIotaMut := O.recIotaMut
  appCongTable := O.appCongTable

/-! ## Short alternatives -/

/-- A successor alternative that is a short special spine whose η-expansion is a λ. -/
def ShortAltM2 (σ : EvalEnv) (alt : Lean.Expr) : Prop :=
  ∃ c' us' bs x A b bi, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    σ.etaSpine? c' us' bs = some (.lam x A b bi)

theorem shortAltM_of_2 {σ : EvalEnv} {alt : Lean.Expr} (h : ShortAltM2 σ alt) : ShortAltM σ alt := by
  obtain ⟨c', us', bs, x, A, b, bi, h1, h2⟩ := h
  exact ⟨c', us', bs, x, A, b, bi, h1, h2, binderNameOf_ne_limbs x⟩

/-- **The open cases of the simulation after Q3**: `OpenCasesNL` with the premise of
`casesLitSucc` stated by `ShortAltM2`, so that no field mentions the binder `limbs`. The open
fields: `etaNatRec` (E7), `casesIota` (E10, E14), `casesLitSucc` at over-applied
`Nat.zero`/`Nat.succ` spines (E13), `recIota`, `recIotaMut` (E10), `appCongTable` (E9). -/
structure OpenCasesM2 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalM.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands,
  the other heads: `simM_eta`). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
  /-- The `casesIota` case (`SrcEvalM.casesIota`) at a constructor value with fields or of `Nat`,
  other than a `casesOn` reduced at erasure time at an alternative that is no special spine (the
  others: `simM_casesIota0`, `simM_casesIotaRed`). -/
  casesIota : ∀ {as : List Lean.Expr}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalM σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalM σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv m mv → SimM E B lps σ lenv (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `casesLitSucc` case (`SrcEvalM.casesLitSucc`) at a successor alternative that is a special
  spine, neither `ShortAltM` nor `SatAltM` nor `CtorSatAltM` (the other alternatives:
  `simM_casesLitSucc`, `simM_casesLitSucc_eta`, `simM_casesLitSucc_sat`,
  `simM_casesLitSucc_ctor`). -/
  casesLitSucc : ∀ {as : List Lean.Expr}, SpecialSpine σ alt → ¬ ShortAltM2 σ alt →
      ¬ SatAltM σ alt → ¬ CtorSatAltM σ alt →
      σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv m (.lit (.natVal (k + 1))) →
      SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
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
  and an application that reaches the operation's arity (false; the
  partial applications: `simM_appCongPartial`; the other heads: `simM_appCong`). -/
  appCongTable : ∀ {c : Name} {us : List Level} {op : NatOp}, f'.getAppFn = .const c us →
      kernelOp? c = some op → op.ar ≤ f'.getAppNumArgs + 1 → ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f a) → SrcEvalM σ (SrcConv E B lps) f f' →
      ¬ BlocksCong σ f' → SrcEvalM σ (SrcConv E B lps) a a' → SimM E B lps σ lenv f f' →
      SimM E B lps σ lenv a a' → SimM E B lps σ lenv (.app f a) (.app f' a')

/-- `OpenCasesNL` from `OpenCasesM2` (`shortAltM_of_2`). -/
theorem openCasesNL_of_M2 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} {lenv : GlobalDeclarations} (O : OpenCasesM2 E B lps σ lenv) :
    OpenCasesNL E B lps σ lenv where
  etaNatRec := O.etaNatRec
  casesIota := O.casesIota
  casesLitSucc h1 h2 := O.casesLitSucc h1 (fun h => h2 (shortAltM_of_2 h))
  recIota := O.recIota
  recIotaMut := O.recIotaMut
  appCongTable := O.appCongTable

/-! ## K1 without `NoLimbs` -/

/-- **K1, the simulation, from the open cases after Q3**: `erases_correct_M_statement'` from
`OpenCasesM2`. -/
theorem erases_correct_M_of_M2
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM2 E B lps σ lenv) :
    erases_correct_M_statement' :=
  erases_correct_M_of_nl fun h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    openCasesNL_of_M2 (hO h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- **K1 as a pass after Q3**: `k1PassM''` (precondition `FrontHyp ∧ nat = .machine ∧
MachineSrc ∧ CollectMHyp`, postcondition `WfLB`, no `NoLimbs`) from the open cases
`OpenCasesM2` and the erasure statement `erasePure_erasesM_statement'`. Counterpart: CertiRocq
`correct_rel` (`LambdaANF/toplevel_theorems.v:884`). -/
def k1PassM2
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM2 E B lps σ lenv)
    (h2 : erasePure_erasesM_statement') : PassI LeanMNP LBoxN :=
  k1PassMP'' (K1_front_of'' (erases_correct_M_of_M2 hO) h2)

/-- The front form `K1_front_statement_nl` of run 1 is `K1_front_statement''`: its two added
premises hold for every program (`noLimbs_all`, `noLimbsEnv_all`). -/
theorem K1_front_nl_of'' (h : K1_front_statement'') : K1_front_statement_nl :=
  fun p q hp hnat hS hH _ _ hq => h p q hp hnat hS hH hq

theorem K1_front_of_nl'' (h : K1_front_statement_nl) : K1_front_statement'' :=
  fun p q hp hnat hS hH hq => h p q hp hnat hS hH (noLimbs_all _) (noLimbsEnv_all _) hq

end EraseProof.Machine
