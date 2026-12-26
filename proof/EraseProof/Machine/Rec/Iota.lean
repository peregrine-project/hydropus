import EraseProof.Machine.Rec.Core
import EraseProof.Machine.Rec.DepsSubst
import EraseProof.Machine.SubjRedA

/-!
# Two facts for the ι step of a recursor

* `recFixOf_minors`: the data of the minor premises in a recursor's λ□ fixpoint (`RecFixOf`) are
  those computed from the recursor's type (`recShape`).
* `natLitCtor_of_ne`: at an inductive other than `Nat`, a constructor value is not a literal, so
  `natLitCtor` leaves it unchanged.

`Rec/MR/Iota.lean` uses them for the case `recIota` of the simulation.

Counterpart: none (MetaRocq has no recursors).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-! ## The open λ□ step of the `recFix` form -/

/-- **`LBFixed` terms are values of `LBEvalS`**: a closed λ□ term that `LBEval` evaluates, in every
environment, to itself only, evaluates under `LBEvalS RNatS` in `lenv` to itself only. It is the
step from the premise `LBFixed` of `ErasesM.recFix` (stated for `LBEval`) to the λ□ semantics of the
`.machine` statements. Counterpart: none (MetaRocq has one λ□ evaluation). -/
def FixedS (lenv : GlobalDeclarations) : Prop :=
  ∀ w v, closedn 0 w = true → LBFixed w → LBEvalS RNatS defaultFlags lenv w v → v = w

/-- Without constants, `LBEvalS` evaluates as `LBEval`: no rule for an axiom or a definition
applies in the empty environment. -/
theorem lbEval_of_evalS_nil {t v : LBTerm} (h : LBEvalS RNatS defaultFlags List.nil t v) :
    LBEval defaultFlags List.nil t v := by
  induction h with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 => exact .iota a ih1 c d e f ih2
  | iotaSing a _ c d _ ih1 ih2 => exact .iotaSing a ih1 c d ih2
  | fix a _ _ d _ ih1 ih2 ih3 => exact .fix a ih1 ih2 d ih3
  | fixValue a _ _ d e ih1 ih2 => exact .fixValue a ih1 ih2 d e
  | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 c ih2 ih3
  | delta a => simp [lookupConst] at a
  | proj a _ c d e _ ih1 ih2 => exact .proj a ih1 c d e ih2
  | projProp a _ c ih => exact .projProp a ih c
  | construct a b _ d _ ih1 ih2 => exact .construct a b ih1 d ih2
  | appCong _ b _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    simp only [Bool.or_eq_false_iff] at b ⊢
    exact b.1
  | prim => exact .prim
  | atom a => exact .atom a
  | axConst a => simp [lookupConst] at a
  | axPartial _ b => simp [lookupConst] at b
  | axFull _ b => simp [lookupConst] at b

/-- **Non-vacuity of `FixedS`**: it holds in the empty λ□ environment. -/
theorem fixedS_nil : FixedS List.nil := fun _ _ _ hf h => hf _ _ (lbEval_of_evalS_nil h)

/-- **The minors of a recursor's fixpoint may be replaced by their values** (open): for a recursor
without indices of a block whose induction hypotheses take no arguments, the fixpoint with closed λ□ terms `ws` substituted for
its minors, applied to a closed `a`, evaluates like the fixpoint with their values `ws'`
substituted. λ□ evaluates a minor's term only at the head of the alternative it selects, where it
has the value `ws'[i]`; the recursive calls are evaluated as arguments, so the fixpoint does not
occur in a result. With indices the premise `rv.numIndices = 0` is needed: the member then binds
the indices before the major, the fixpoint applied to one argument is a partial application
(`LBEvalS.fixValue`), a value that keeps the substituted terms, and the two sides have different
values when `ws ≠ ws'`. It is the step from the form `recFix` of `ErasesM`, whose substituted minors'
erasures need not be values, to the minors' values. Counterpart: none (MetaRocq has no recursors;
the step is a case of the contextual equivalence of a term and its value). -/
def RecFixSubstS (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (lenv : GlobalDeclarations) :
    Prop :=
  ∀ {rv : RecursorVal} {us : List Level} {minors : List RecMinor} {F : LBTerm}
    {ws ws' : List LBTerm},
    RecFixOf E B σ rv us minors F → rv.numIndices = 0 →
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
    ws.length = ws'.length →
    (∀ (i : Nat) w w', ws[i]? = some w → ws'[i]? = some w' →
      LBEvalS RNatS defaultFlags lenv w w') →
    (∀ w' ∈ ws', LBEvalS RNatS defaultFlags lenv w' w') → (∀ w ∈ ws, closedn 0 w = true) →
    (∀ w' ∈ ws', closedn 0 w' = true) →
    ∀ (a r : LBTerm), closedn 0 a = true →
      LBEvalS RNatS defaultFlags lenv (.app (substl ws'.reverse F) a) r →
      LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse F) a) r

/-! ## Helpers -/

/-- The minors of a fixpoint of a recursor are those of its shape. -/
theorem recFixOf_minors {rv : RecursorVal} {us : List Level} {minors' minors : List RecMinor}
    {F : LBTerm} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} (hRF : RecFixOf E B σ rv us minors' F)
    (hblk : σ.recBlock? rv = some (ivs, cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors)) : minors' = minors := by
  obtain ⟨ivs', cvs', motives', members, T', ivT, j', direct, hblk', hsh', -⟩ := hRF
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [hshape] at hsh'
  exact (Prod.mk.inj (Option.some.inj hsh')).2.symm

/-- An erasure of a source atom (a λ, a sort, a Π) evaluates to itself. -/
theorem atom_evalS {e : Lean.Expr} {tb : LBTerm} (ha : SrcAtom e)
    (her : ErasesM E B lps σ .nil List.nil e tb) : LBEvalS RNatS defaultFlags lenv tb tb := by
  refine .atom ?_
  have hns : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
      e ≠ mkAppN (.const c us) as.toArray := by
    intro c us as h
    have := congrArg Lean.Expr.getAppFn h
    rw [SrcDefeq.getAppFn_mkAppN_const] at this
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha this
  generalize hx : e = x at her
  cases her with
  | lam | box => rfl
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx hns
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
  | natZero | natSucc | mdata =>
    subst hx; simp [SrcAtom] at ha

/-- The dependencies of a chain of `let`s (`SimRec.deps_letChain` for `ErasesDepsM`). -/
theorem deps_letChainM : ∀ {ms : List (LBTerm × RecMinor)} {b : LBTerm},
    ErasesDepsM E B σ lenv (letChain ms b) →
      (∀ p ∈ ms, ErasesDepsM E B σ lenv p.1) ∧ ErasesDepsM E B σ lenv b
  | [], _, h => ⟨by simp, h⟩
  | (m, mi) :: ms, b, h => by
    cases h with
    | letIn hv hb =>
      obtain ⟨h1, h2⟩ := deps_letChainM hb
      refine ⟨fun p hp => ?_, h2⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv
      · exact h1 p hp

/-- A chain of `let`s of terms with erased dependencies around a body with erased dependencies. -/
theorem deps_letChainM_intro : ∀ {ms : List (LBTerm × RecMinor)} {b : LBTerm},
    (∀ p ∈ ms, ErasesDepsM E B σ lenv p.1) → ErasesDepsM E B σ lenv b →
      ErasesDepsM E B σ lenv (letChain ms b)
  | [], _, _, h => h
  | (_, _) :: _, _, hm, hb =>
    .letIn (hm _ (.head _)) (deps_letChainM_intro (fun p hp => hm p (.tail _ hp)) hb)

/-- The dependencies of the fixpoint's body give those of the minors' erasures
(`SimRec.deps_recBody` for `ErasesDepsM`). -/
theorem deps_recBodyM {direct : Bool} {indid : InductiveId} {npars : Nat} {minors : List RecMinor}
    {ws : List LBTerm} {fixv : Nat → LBTerm}
    (h : ErasesDepsM E B σ lenv (SimRec.recBody direct indid npars minors ws fixv)) :
    ∀ c ∈ recCs minors, ErasesDepsM E B σ lenv (ws.getD c.1 .box) := by
  have hhead : ∀ (gi n : Nat) (fv : LBTerm) (ihs : List RecIH),
      ErasesDepsM E B σ lenv (recAltS (ws.getD gi .box) n fv ihs) →
        ErasesDepsM E B σ lenv (ws.getD gi .box) := fun gi B fv ihs h =>
    (ErasesDepsM.mkApps_iff.1 h).1
  unfold SimRec.recBody innerS at h
  split at h
  · rename_i c' hcs
    intro c hc
    rw [hcs] at hc
    obtain rfl := List.mem_singleton.1 hc
    obtain ⟨gi, mi, mask⟩ := c
    rw [foldl_app_eq_mkApps] at h
    have h1 := (ErasesDepsM.mkApps_iff.1 h).1
    simp only [altG] at h1
    have : ∀ (xs : List BinderName) (b : LBTerm), ErasesDepsM E B σ lenv (xs.foldr .lambda b) →
        ErasesDepsM E B σ lenv b := by
      intro xs
      induction xs with
      | nil => exact fun _ h => h
      | cons x xs ih => intro b h; cases h with | lambda h => exact ih b h
    exact hhead _ _ _ _ (this _ _ h1)
  · cases h with
    | case _ _ _ hbrs =>
    intro c hc
    obtain ⟨gi, mi, mask⟩ := c
    exact hhead _ _ _ _ (hbrs _ (List.mem_map.2 ⟨_, hc, rfl⟩))

/-- The constructor form of a value of an inductive other than `Nat` is the value itself: a
literal's constructor form is a constructor of `Nat`. -/
theorem natLitCtor_of_ne (hN : NatDecl σ) {T : Name} {mj : Lean.Expr} {k : Nat}
    {fs : List Lean.Expr} (hTN : T ≠ ``Nat) (hcv : CtorValue σ T (natLitCtor mj) k fs) :
    natLitCtor mj = mj := by
  have key : ∀ C, (∃ cv, findDecl σ.decls C = some (.ctorInfo cv) ∧ cv.induct = ``Nat) →
      ∀ us, (natLitCtor mj).getAppFn = .const C us → False := by
    intro C ⟨cv0, hcv0, hind0⟩ us hfn
    obtain ⟨C', us', cv, ps, hC, hind, -, -, -, he⟩ := hcv
    rw [he, SrcDefeq.getAppFn_mkAppN_const] at hfn
    cases hfn
    rw [hC] at hcv0
    cases hcv0
    exact hTN (hind ▸ hind0)
  unfold natLitCtor at key ⊢
  split
  · rename_i h0
    rw [h0] at key
    obtain ⟨⟨cv0, hcv0, -, hind0, -⟩, -⟩ := hN
    exact (key _ ⟨cv0, hcv0, hind0⟩ List.nil rfl).elim
  · rename_i k' h0
    rw [h0] at key
    obtain ⟨-, ⟨cv1, hcv1, -, hind1, -⟩⟩ := hN
    exact (key _ ⟨cv1, hcv1, hind1⟩ List.nil rfl).elim
  · rfl

/-! ## The case lemma -/

/-- **The `recIota` case at an inductive other than `Nat`** (`SimRec.erases_correct_recIota` for
the `.machine` relations), in the form of the field `recIota` of `OpenCasesMA7`, under `AppArgsM`
and `RecFixSubstS`. -/
theorem simM_recIotaM (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) (hTab : TableOK σ)
    (hAA : AppArgsM E B lps σ lenv) (hRS : RecFixSubstS E B σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mj : Lean.Expr} {k : Nat}
    {mi : RecMinor} {mk : Lean.Expr} {us : List Level} {v : Lean.Expr}
    {ps ms mins mvs fs rfs ihvs : List Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hTN : T ≠ ``Nat)
    (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv)
    (hatom : ∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m)
    (hmaj : SrcEvalMA σ (SrcConv E B lps) maj mj) (hcv : CtorValue σ T (natLitCtor mj) k fs)
    (hmi : minors[k]? = some mi)
    (hmk : mvs[k]? = some mk) (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (hrl : rfs.length = ihvs.length)
    (hih : ∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v)
    (ihm : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv)
    (ihmaj : SimM E B lps σ lenv maj mj)
    (ihih : ∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihv : SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v := by
  intro t tb he ⟨T₀, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v :=
    .recIota hcr hall hcT hblk hni hshape hbin hps hms hmins hlm hmv hatom hmaj hcv hmi hmk hrfs hrl
      hih hv
  have hnl := natLitCtor_of_ne H.natDecl hTN hcv
  rw [hnl] at hcv
  obtain ⟨hminTr, hminTy, -⟩ :=
    rec_args_gen henv hE hsub hcr hall hcT hblk hni hshape hps hms hmins he ht
  have hminor : ∀ (i : Nat) m, mins[i]? = some m → ∃ mi, minors[i]? = some mi := by
    intro i m h
    obtain ⟨-, hcl, hnm, hmin⟩ := RecWhred.rec_minors henv hsub hcr hall hcT hblk hni hshape
    have hi := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨cv, hcv'⟩ : ∃ cv, cvs[i]? = some cv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨mi, hmi', -⟩ := hmin i cv hcv'
    exact ⟨mi, hmi'⟩
  have hcase : ∀ (i : Nat) m, mins[i]? = some m → SrcAtom m ∨
      ∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil m a₀ ∧
        E[.nil] ⊢ a₀ : A := by
    intro i m h
    obtain ⟨mi, hmi'⟩ := hminor i m h
    by_cases htr : mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, []))
    · exact .inr (hminTy i m mi h hmi' htr)
    · exact .inl (hatom i m mi h hmi' htr)
  have hlamb : ∀ (i : Nat) m mv mi, mins[i]? = some m → mvs[i]? = some mv → minors[i]? = some mi →
      m ≠ mv → mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) :=
    fun i m mv mi h1 h2 h3 hne => Classical.byContradiction fun htr =>
      hne (atom_eval_eqMA (hatom i m mi h1 h3 htr) (hmv i m mv h1 h2)).symm
  -- the minors' values have a typed translation
  have hmvTr : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      ∃ a₀, TrM E B lps .nil List.nil mv a₀ := by
    intro i m mv h1 h2
    rcases hcase i m h1 with hat | ⟨a₀, A, hTr, hA⟩
    · rw [atom_eval_eqMA hat (hmv i m mv h1 h2)]
      exact hminTr i m h1
    · obtain ⟨mv₀, hmv₀, -⟩ := sr hTr hA (hmv i m mv h1 h2)
      exact ⟨mv₀, hmv₀⟩
  rcases ErasesM.rec_inv H hcr
      (by simp only [List.length_append, List.length_singleton, hps, hms, hmins, hni]; omega) her
    with ⟨rfl, hbx⟩ | ⟨hNat, -⟩ |
    ⟨-, minors', F, ps', ms', mins', is, maj', extra, minsE, is', majE, extra', hRF, has, hps',
      hms', hmins', his, hlmE, hminE, hli, -, hmajE, hle, -, rfl⟩ |
    ⟨-, minors', F, ps', ms', mins', is, maj', extra, ws, is', majE, extra', hRF, has, hps', hms',
      hmins', his, hlw, hwE, hws, hli, -, hmajE, hle, -, rfl⟩
  · exact simM_boxA H sr hsrc hbx
  · exact absurd (hall.symm.trans hNat) (by simpa using hTN)
  · -- the fixpoint under `let`s of the erased minors
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split has (by omega) (by omega) (by omega) (by omega)
    obtain rfl : is' = [] := List.eq_nil_of_length_eq_zero (by simpa using hli.symm)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    have hclE : ∀ (i : Nat) m m', mins[i]? = some m → minsE[i]? = some m' →
        closedn 0 m' = true := fun i m m' h1 h2 => by
      obtain ⟨a₀, hTr⟩ := hminTr i m h1
      exact closed0M hTr (hminE i m m' h1 h2)
    have hclZ : ∀ p ∈ minsE.zip minors', closedn 0 p.1 = true := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp only [List.getElem_zip]
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m :=
        ⟨_, List.getElem?_eq_getElem (by simp at hi; omega)⟩
      exact hclE i m _ hm (List.getElem?_eq_getElem _)
    obtain ⟨T₁, hTm⟩ : ∃ T₁, TrM E B lps .nil List.nil maj T₁ := by
      obtain ⟨-, -, ⟨a₀, -, hTm, -⟩⟩ :=
        rec_args_gen henv hE hsub hcr hall hcT hblk hni hshape hps hms hmins he ht
      exact ⟨a₀, hTm⟩
    have hclmaj : closedn 0 majE = true := closed0M hTm hmajE
    simp only [List.nil_append, List.map_cons, List.map_nil, mkApps] at hdeps ⊢
    rw [RecLam.recLets_closed _ 0 _ hclZ, TargetLift.lbLift_closedn _ _ 0 hclmaj] at hdeps ⊢
    obtain ⟨hdZ, hdb⟩ := deps_letChainM (ms := minsE.zip minors') hdeps
    cases hdb with
    | app hdF hdmaj =>
    have hmn := (RecLam.RecFixOf.closed hRF).1
    have hdE : ∀ (i : Nat) m', minsE[i]? = some m' → ErasesDepsM E B σ lenv m' := by
      intro i m' h
      have hi := (List.getElem?_eq_some_iff.mp h).1
      have hmem : (m', minors'[i]'(by omega)) ∈ minsE.zip minors' := by
        rw [List.mem_iff_getElem?]
        exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨h, List.getElem?_eq_getElem _⟩⟩
      exact hdZ _ hmem
    -- the minors' erasures evaluate to erasures of their values
    have hW : ∀ i < mins.length, ∃ w, ∃ m mv m', mins[i]? = some m ∧ mvs[i]? = some mv ∧
        minsE[i]? = some m' ∧ ErasesM E B lps σ .nil List.nil mv w ∧
        LBEvalS RNatS defaultFlags lenv m' w := by
      intro i hi
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨mv, hmv'⟩ : ∃ mv, mvs[i]? = some mv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨m', hm'⟩ : ∃ m', minsE[i]? = some m' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rcases hcase i m hm with hat | ⟨a₀, A, hTr, hA⟩
      · have hmm := atom_eval_eqMA hat (hmv i m mv hm hmv')
        exact ⟨m', m, mv, m', hm, hmv', hm', by rw [hmm]; exact hminE i m m' hm hm',
          atom_evalS hat (hminE i m m' hm hm')⟩
      · obtain ⟨w, hw, hev, -⟩ :=
          ihm i m mv hm hmv' hTr ⟨A, hA⟩ (hminE i m m' hm hm') (hdE i m' hm')
        exact ⟨w, m, mv, m', hm, hmv', hm', hw, hev⟩
    obtain ⟨ws, hwl, hwsP⟩ := choose_list _ hW
    have hwget : ∀ (i : Nat) w, ws[i]? = some w → ∃ m mv m', mins[i]? = some m ∧
        mvs[i]? = some mv ∧ minsE[i]? = some m' ∧ ErasesM E B lps σ .nil List.nil mv w ∧
        LBEvalS RNatS defaultFlags lenv m' w := hwsP
    have hwe : ∀ (i : Nat) x x', mvs[i]? = some x → ws[i]? = some x' →
        ErasesM E B lps σ .nil List.nil x x' := fun i x x' h1 h2 => by
      obtain ⟨m, mv, m', -, hmv', -, hw, -⟩ := hwget i x' h2
      rw [h1] at hmv'; cases hmv'; exact hw
    have hwc : ∀ w ∈ ws, closedn 0 w = true ∧ LBEvalS RNatS defaultFlags lenv w w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, m', hm, hmv', -, hwE', hev⟩ := hwget i _ (List.getElem?_eq_getElem hi)
      obtain ⟨a₀, hTr⟩ := hmvTr i m mv hm hmv'
      exact ⟨closed0M hTr hwE', Middle.LBoxNat.evalS_idem H.rgood hev⟩
    have hdws : ∀ w ∈ ws, ErasesDepsM E B σ lenv w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, m', -, -, hm', -, hev⟩ := hwget i _ (List.getElem?_eq_getElem hi)
      exact ErasesDepsM.eval H.resDeps (hdE i m' hm') hev
    have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hwc w hw).1
    have hlZ : (ws.zip minors').length = ws.length := by simp; omega
    -- the erasures of the recursive calls: the same form, the `let`s of `ws`
    have hIHE : ∀ (f : Lean.Expr) (f' : LBTerm), ErasesM E B lps σ .nil List.nil f f' →
        closedn 0 f' = true → ErasesDepsM E B σ lenv f' →
        ∃ tb, ErasesM E B lps σ .nil List.nil
            (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) tb ∧
          ErasesDepsM E B σ lenv tb ∧ ∀ r, LBEvalS RNatS defaultFlags lenv tb r →
            LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse F) f') r := by
      intro f f' hf hfc hfd
      have h1 := ErasesM.recLet (ps := ps) (ms := ms) (mins := mvs) (is := []) (extra := [])
        (mins' := ws) (is' := []) (extra' := []) (maj := f) (maj' := f') (us := us) hcr
        (by rw [hall]; simpa using hTN) hRF hps hms (hlm ▸ hmins) hni.symm (by omega) hwe rfl
        (fun _ _ _ h => by simp at h) hf rfl (fun _ _ _ h => by simp at h)
      simp only [List.append_nil, List.nil_append, List.map_cons, List.map_nil, mkApps] at h1
      have hclW : ∀ p ∈ ws.zip minors', closedn 0 p.1 = true := fun p hp =>
        hwscl _ (List.of_mem_zip hp).1
      rw [RecLam.recLets_closed _ 0 _ hclW, TargetLift.lbLift_closedn _ _ 0 hfc] at h1
      refine ⟨_, h1, deps_letChainM_intro (fun p hp => hdws _ (List.of_mem_zip hp).1)
        (.app hdF hfd), fun r hr => ?_⟩
      have h2 := evalS_letChain_inv (ws.zip minors') ws _ r hlZ (fun i p w hp hw => by
          rw [List.getElem?_zip_eq_some] at hp
          rw [hp.1] at hw; cases hw
          exact (hwc _ (List.mem_of_getElem? hp.1)).2)
        hclW hwscl hr
      rwa [substl_app_closed hfc] at h2
    obtain ⟨vb, hvb, hevb, hnum⟩ := rec_coreM H sr hTab hAA henv hE hsub hbinj hcr hall hTN hcT hblk hni
      hshape hbin hps hms hmins hlm hmv hlamb hmaj hcv hmi hmk hrfs hrl hih ihmaj ihih ihv he ht
      hRF (by omega) hwe hwc hdws hIHE hmajE hdmaj
    refine ⟨vb, hvb, evalS_letChain _ ws _ vb (by simp; omega) ?_ hclZ hwscl ?_, ?_⟩
    · intro i p w hp hw
      obtain ⟨m, mv, m', -, -, hm', -, hev⟩ := hwget i w hw
      rw [List.getElem?_zip_eq_some] at hp
      obtain ⟨hp1, -⟩ := hp
      rw [hm'] at hp1
      cases hp1
      exact hev
    · rw [substl_app_closed hclmaj]
      exact hevb
    · exact hnum
  · -- the fixpoint with erasures of the minors substituted
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split has (by omega) (by omega) (by omega) (by omega)
    obtain rfl : is' = [] := List.eq_nil_of_length_eq_zero (by simpa using hli.symm)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    simp only [List.nil_append] at hdeps ⊢
    cases hdeps with
    | app hdF hdmaj =>
    -- the dependencies of the minors' erasures
    have hdws : ∀ (i : Nat) w, ws[i]? = some w → ErasesDepsM E B σ lenv w := by
      obtain ⟨hmm, hmlN, -, -, hsimple, indid, direct, nm, x, -, rfl, -⟩ :=
        recFix_shape henv hsub hcr hall hcT hblk hni hshape hbin hRF
      subst minors'
      have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hws w hw).1
      have hFIX := substl_recFix (N := rv.numMinors) (nm := nm) (x := x) (direct := direct)
        (indid := indid) (npars := rv.numParams) hsimple hmlN (by omega) hwscl
      rw [hFIX] at hdF
      have hdbody : ErasesDepsM E B σ lenv (SimRec.recBody direct indid rv.numParams minors ws
          fun B => .bvar (B + 1)) := by
        cases hdF with
        | fix hd =>
          have := hd _ (.head _)
          cases this with
          | lambda hb => exact hb
      have h1 := deps_recBodyM hdbody
      intro i w hw
      have hi := (List.getElem?_eq_some_iff.mp hw).1
      have hmem : (i, minors.getD i default,
          Array.replicate (minors.getD i default).fields.length ConstructorArgRelevance.keep) ∈
          recCs minors := List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩
      have := h1 _ hmem
      rwa [List.getD_eq_getElem?_getD, hw, Option.getD_some] at this
    have hdF0 : ErasesDepsM E B σ lenv F := ErasesDepsM.of_substl hdF
    obtain ⟨T₁, hTm⟩ : ∃ T₁, TrM E B lps .nil List.nil maj T₁ := by
      obtain ⟨-, -, ⟨a₀, -, hTm, -⟩⟩ :=
        rec_args_gen henv hE hsub hcr hall hcT hblk hni hshape hps hms hmins he ht
      exact ⟨a₀, hTm⟩
    have hclmaj : closedn 0 majE = true := closed0M hTm hmajE
    -- the minors' values: erasures of the minors' values that the erasures `ws` evaluate to
    have hV : ∀ i < mins.length, ∃ w', ∃ m mv w, mins[i]? = some m ∧ mvs[i]? = some mv ∧
        ws[i]? = some w ∧ ErasesM E B lps σ .nil List.nil mv w' ∧
        LBEvalS RNatS defaultFlags lenv w w' := by
      intro i hi
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨mv, hmv'⟩ : ∃ mv, mvs[i]? = some mv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, ws[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rcases hcase i m hm with hat | ⟨a₀, A, hTr, hA⟩
      · have hmm := atom_eval_eqMA hat (hmv i m mv hm hmv')
        exact ⟨w, m, mv, w, hm, hmv', hw, by rw [hmm]; exact hwE i m w hm hw,
          atom_evalS hat (hwE i m w hm hw)⟩
      · obtain ⟨w', hw', hev, -⟩ := ihm i m mv hm hmv' hTr ⟨A, hA⟩ (hwE i m w hm hw) (hdws i w hw)
        exact ⟨w', m, mv, w, hm, hmv', hw, hw', hev⟩
    obtain ⟨vs, hvl, hvsP⟩ := choose_list _ hV
    have hvget : ∀ (i : Nat) w', vs[i]? = some w' → ∃ m mv w, mins[i]? = some m ∧
        mvs[i]? = some mv ∧ ws[i]? = some w ∧ ErasesM E B lps σ .nil List.nil mv w' ∧
        LBEvalS RNatS defaultFlags lenv w w' := hvsP
    have hwe : ∀ (i : Nat) x x', mvs[i]? = some x → vs[i]? = some x' →
        ErasesM E B lps σ .nil List.nil x x' := fun i x x' h1 h2 => by
      obtain ⟨m, mv, w, -, hmv', -, hw', -⟩ := hvget i x' h2
      rw [h1] at hmv'; cases hmv'; exact hw'
    have hwc : ∀ w ∈ vs, closedn 0 w = true ∧ LBEvalS RNatS defaultFlags lenv w w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, w₀, hm, hmv', -, hwE', hev⟩ := hvget i _ (List.getElem?_eq_getElem hi)
      obtain ⟨a₀, hTr⟩ := hmvTr i m mv hm hmv'
      exact ⟨closed0M hTr hwE', Middle.LBoxNat.evalS_idem H.rgood hev⟩
    have hdvs : ∀ w ∈ vs, ErasesDepsM E B σ lenv w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, w₀, -, -, hw₀, -, hev⟩ := hvget i _ (List.getElem?_eq_getElem hi)
      exact ErasesDepsM.eval H.resDeps (hdws i w₀ hw₀) hev
    have hvscl : ∀ w ∈ vs, closedn 0 w = true := fun w hw => (hwc w hw).1
    have hlZ : (vs.zip minors').length = vs.length := by
      have := (RecLam.RecFixOf.closed hRF).1
      simp; omega
    have hclW : ∀ p ∈ vs.zip minors', closedn 0 p.1 = true := fun p hp =>
      hvscl _ (List.of_mem_zip hp).1
    -- the erasures of the recursive calls: the `let`s of `vs`
    have hIHE : ∀ (f : Lean.Expr) (f' : LBTerm), ErasesM E B lps σ .nil List.nil f f' →
        closedn 0 f' = true → ErasesDepsM E B σ lenv f' →
        ∃ tb, ErasesM E B lps σ .nil List.nil
            (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) tb ∧
          ErasesDepsM E B σ lenv tb ∧ ∀ r, LBEvalS RNatS defaultFlags lenv tb r →
            LBEvalS RNatS defaultFlags lenv (.app (substl vs.reverse F) f') r := by
      intro f f' hf hfc hfd
      have h1 := ErasesM.recLet (ps := ps) (ms := ms) (mins := mvs) (is := []) (extra := [])
        (mins' := vs) (is' := []) (extra' := []) (maj := f) (maj' := f') (us := us) hcr
        (by rw [hall]; simpa using hTN) hRF hps hms (hlm ▸ hmins) hni.symm (by omega) hwe rfl
        (fun _ _ _ h => by simp at h) hf rfl (fun _ _ _ h => by simp at h)
      simp only [List.append_nil, List.nil_append, List.map_cons, List.map_nil, mkApps] at h1
      rw [RecLam.recLets_closed _ 0 _ hclW, TargetLift.lbLift_closedn _ _ 0 hfc] at h1
      refine ⟨_, h1, deps_letChainM_intro (fun p hp => hdvs _ (List.of_mem_zip hp).1)
        (.app hdF0 hfd), fun r hr => ?_⟩
      have h2 := evalS_letChain_inv (vs.zip minors') vs _ r hlZ (fun i p w hp hw => by
          rw [List.getElem?_zip_eq_some] at hp
          rw [hp.1] at hw; cases hw
          exact (hwc _ (List.mem_of_getElem? hp.1)).2)
        hclW hvscl hr
      rwa [substl_app_closed hfc] at h2
    obtain ⟨vb, hvb, hevb, hnum⟩ := rec_coreM H sr hTab hAA henv hE hsub hbinj hcr hall hTN hcT hblk hni
      hshape hbin hps hms hmins hlm hmv hlamb hmaj hcv hmi hmk hrfs hrl hih ihmaj ihih ihv he ht
      hRF (by omega) hwe hwc hdvs hIHE hmajE hdmaj
    -- from the minors' values back to their erasures (`RecFixSubstS`)
    have hm' := recFixOf_minors hRF hblk hshape
    subst hm'
    have hwsv : ∀ (i : Nat) w w', ws[i]? = some w → vs[i]? = some w' →
        LBEvalS RNatS defaultFlags lenv w w' := fun i w w' h1 h2 => by
      obtain ⟨m, mv, w₀, -, -, hw₀, -, hev⟩ := hvget i w' h2
      rw [h1] at hw₀; cases hw₀; exact hev
    exact ⟨vb, hvb, hRS hRF hni hbin (by omega) hwsv (fun w' hw' => (hwc w' hw').2)
      (fun w hw => (hws w hw).1) hvscl majE vb hclmaj hevb, hnum⟩

end EraseProof.Machine.Rec
