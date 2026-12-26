import EraseProof.Machine.CasesSuccOver

/-!
# Short special spines have an η-expansion

`etaSpine?` reads the arity's Π-binders of a special constant's declared type syntactically
(`piInst`, `lamsOf`). When every special constant of the declarations has at least its arity of
leading Π-binders (`EtaTotal`), every short special spine has an η-expansion (`etaSpine?_isSome`), so
no alternative satisfies `RestAltM`, which asks for a short special spine without η-expansion
(`not_restAltM`).

Counterpart: none (MetaRocq's λ□ η-expansion `MR E/EEtaExpanded.v` reads the arity from the
global environment's declarations, not from types).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq EnvWF WHRedS)
open Pipeline

namespace EraseProof.Machine

/-- The number of leading Π-binders of a type. -/
def piCount : Lean.Expr → Nat
  | .forallE _ _ b _ => piCount b + 1
  | _ => 0

theorem piCount_instLevels (ps : List Name) (us : List Level) :
    ∀ e : Lean.Expr, piCount (Pure.instLevels ps us e) = piCount e
  | .forallE n t b bi => by
    simp only [Pure.instLevels, piCount, piCount_instLevels ps us b]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ _ | .letE _ _ _ _ _
  | .lit _ | .mdata _ _ | .proj _ _ _ => by simp [Pure.instLevels, piCount]

theorem piCount_instantiate1' (a : Lean.Expr) :
    ∀ (e : Lean.Expr) (d : Nat), piCount e ≤ piCount (e.instantiate1' a d)
  | .forallE n t b bi, d => by
    simp only [Lean.Expr.instantiate1', piCount]
    have := piCount_instantiate1' a b (d + 1)
    omega
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .app _ _, _
  | .lam _ _ _ _, _ | .letE _ _ _ _ _, _ | .lit _, _ | .mdata _ _, _ | .proj _ _ _, _ => by
    simp [piCount]

theorem piInst_some : ∀ (as : List Lean.Expr) (ty : Lean.Expr), as.length ≤ piCount ty →
    ∃ ty', piInst as ty = some ty' ∧ piCount ty - as.length ≤ piCount ty'
  | [], ty, _ => ⟨ty, rfl, by omega⟩
  | a :: as, ty, h => by
    cases ty with
    | forallE n t b bi =>
      simp only [List.length_cons, piCount] at h
      have hb := piCount_instantiate1' a b 0
      obtain ⟨ty', h1, h2⟩ := piInst_some as (b.instantiate1' a) (by omega)
      exact ⟨ty', h1, by simp only [List.length_cons, piCount]; omega⟩
    | _ => simp [piCount] at h

theorem lamsOf_isSome : ∀ (k : Nat) (ty body : Lean.Expr), k ≤ piCount ty →
    (lamsOf k ty body).isSome
  | 0, _, _, _ => rfl
  | k + 1, ty, body, h => by
    cases ty with
    | forallE n d b bi =>
      simp only [piCount] at h
      simp only [lamsOf, Option.isSome_map]
      exact lamsOf_isSome k b body (by omega)
    | _ => simp [piCount] at h

/-- **A short spine of a special constant with enough Π-binders has an η-expansion.** -/
theorem etaSpine?_isSome {σ : EvalEnv} {c : Name} {us : List Level} {as : List Lean.Expr}
    {ci : ConstantInfo} {ar : Nat} (hc : findDecl σ.decls c = some ci)
    (har : specialArity σ c = some ar) (hlt : as.length < ar) (hpi : ar ≤ piCount ci.type) :
    (σ.etaSpine? c us as).isSome := by
  unfold EvalEnv.etaSpine?
  rw [hc, har]
  simp only [hlt, ↓reduceIte]
  obtain ⟨ty', h1, h2⟩ := piInst_some as (Pure.instLevels ci.levelParams us ci.type)
    (by rw [piCount_instLevels]; omega)
  rw [h1, Option.bind_some]
  exact lamsOf_isSome _ _ _ (by rw [piCount_instLevels] at h2; omega)

theorem findDecl_of_casesInfo {decls : List ConstantInfo} {c : Name} {ci : Lean.CasesInfo}
    (h : casesInfo? decls c = some ci) : (findDecl decls c).isSome := by
  unfold casesInfo? at h
  split at h
  · split at h
    · rename_i d I R hd _ _
      show (findConst decls _).isSome
      rw [hd]; rfl
    · cases h
  · cases h

theorem findDecl_of_specialArity {σ : EvalEnv} {c : Name} {ar : Nat}
    (h : specialArity σ c = some ar) : ∃ ci, findDecl σ.decls c = some ci := by
  unfold specialArity at h
  split at h
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · obtain ⟨iv, hiv, -⟩ := Option.map_eq_some_iff.mp h
    unfold EvalEnv.casesOn? at hiv
    split at hiv
    · rename_i ci hci
      exact Option.isSome_iff_exists.mp (findDecl_of_casesInfo hci)
    · cases hiv

/-- Every special constant of `σ` has at least its arity of leading Π-binders. -/
def EtaTotal (σ : EvalEnv) : Prop :=
  ∀ c ci ar, findDecl σ.decls c = some ci → specialArity σ c = some ar → ar ≤ piCount ci.type

/-- The check of `EtaTotal`, per declaration. -/
def etaTotalB (σ : EvalEnv) : Bool :=
  σ.decls.all fun ci => match specialArity σ ci.name with
    | some ar => decide (ar ≤ piCount ci.type)
    | none => true

/-- **Soundness of the check.** -/
theorem etaTotal_of_B {σ : EvalEnv} (h : etaTotalB σ = true) : EtaTotal σ := by
  intro c ci ar hc har
  obtain ⟨hmem, rfl⟩ := findDecl_eq_some hc
  have := List.all_eq_true.mp h ci hmem
  rw [har] at this
  simpa using this

/-- Under `EtaTotal` no successor alternative is `RestAltM`. -/
theorem not_restAltM {σ : EvalEnv} (hT : EtaTotal σ) {alt : Lean.Expr} : ¬ RestAltM σ alt := by
  rintro ⟨c', us', bs, ar, -, har, hlt, hnone⟩
  obtain ⟨ci, hci⟩ := findDecl_of_specialArity har
  have := etaSpine?_isSome (us := us') hci har hlt (hT c' ci ar hci har)
  rw [hnone] at this
  cases this

/-- The field `casesLitSucc` of `OpenCasesM3` under `EtaTotal`: vacuous. -/
theorem openCasesM3_casesLitSucc {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations} (hT : EtaTotal σ)
    {c : Name} {us : List Level} {alt v : Lean.Expr} {as : List Lean.Expr} (h : RestAltM σ alt) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v :=
  absurd h (not_restAltM hT)

/-- **The open cases of the simulation under `EtaTotal`**: `OpenCasesM3` without `casesLitSucc`
(`openCasesM3_casesLitSucc`). The open fields: `etaNatRec` (E7), `casesIota`, `recIota`,
`recIotaMut` (E10, E14), `appCongTable` (E9). -/
structure OpenCasesM4 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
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

theorem openCasesM3_of_4 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} {lenv : GlobalDeclarations} (hT : EtaTotal σ) (O : OpenCasesM4 E B lps σ lenv) :
    OpenCasesM3 E B lps σ lenv where
  etaNatRec := O.etaNatRec
  casesIota := O.casesIota
  casesLitSucc h _ _ _ _ _ _ _ _ _ := openCasesM3_casesLitSucc hT h
  recIota := O.recIota
  recIotaMut := O.recIotaMut
  appCongTable := O.appCongTable

/-- **K1, the simulation, under `EtaTotal`** (`erases_correct_M_statement'` with the decidable
condition `EtaTotal σ`, `etaTotal_of_B`). -/
def erases_correct_M_statementE : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm}
    {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    MachineEnv E B lps σ lenv → EtaTotal σ →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesM E B lps σ .nil List.nil e tb → ErasesDepsM E B σ lenv tb →
      SrcEvalM σ (SrcConv E B lps) e v →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb

/-- **K1, the simulation, from the open cases `OpenCasesM4`** (no `casesLitSucc` field). -/
theorem erases_correct_M_of_M4
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM4 E B lps σ lenv) :
    erases_correct_M_statementE := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H hT t he ht her hdeps hev
  have O3 := openCasesM3_of_4 hT (hO henv hE hsub hinj hbinj har hcl hB H)
  have ONL := openCasesNL_of_M2 (openCasesM2_of_3 H henv hE hsub O3)
  obtain ⟨vb, hvb, hevb, -⟩ :=
    (simM_nl H ONL (subjRedM_of H (natLitSound_of H.natBinds) henv hE hsub) (noLimbsEnv_all σ)
      henv hE hsub hB hinj hbinj har hev (noLimbs_all e)).2 he ht her hdeps
  exact ⟨vb, hvb, hevb⟩

end EraseProof.Machine
