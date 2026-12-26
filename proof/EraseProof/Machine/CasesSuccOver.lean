import EraseProof.Machine.K1NoLimbs

/-!
# Successor alternatives of `Nat.casesOn` that are special spines

A special spine is a constructor, `casesOn`, quotient or recursor constant applied to arguments.
* The translation of a constructor spine with at least its parameters and fields is a constructor
  node applied to the remaining arguments (`ctorNode_tr_over`), and such a term has no Π-type
  (`appList_ctor_not_pi`). `CtorOverAltM` states that an alternative is such a spine.
* `casesLitSucc_rest`: a special spine that satisfies none of `ShortAltM2`, `SatAltM` and
  `CtorOverAltM` is shorter than its arity, and its η-expansion `etaSpine?` is undefined (`RestAltM`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq EnvWF WHRedS)
open Pipeline

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The translation of a constructor spine with at least its parameters and fields is its
constructor node applied to the remaining arguments (`SimInd.ctorNode_tr` at more arguments). -/
theorem ctorNode_tr_over (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {C : Name}
    {us : List Level} {args : List Lean.Expr} {cv : ConstructorVal}
    {a₀ : Metalean.Expr ζ lps.length 0} (hC : findDecl σ.decls C = some (.ctorInfo cv))
    (hlen : cv.numParams + cv.numFields ≤ args.length)
    (h : TrM E B lps .nil List.nil (mkAppN (.const C us) args.toArray) a₀) :
    ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Metalean.Level lps.length)
      (ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0)
      (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ lps.length 0)
      (recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ lps.length 0)
      (rest : List (Metalean.Expr ζ lps.length 0)),
      a₀ = (Metalean.Expr.ctor η s c ls ps fds recFds).appList rest := by
  obtain ⟨ι, η, s, k, o, hB, -, hnp, hnf, -, hI⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hC)
  obtain ⟨bs', hlen', -, hsat⟩ := TrM.special_inv hB rfl h
  cases hsat with
  | ctorSat ps fs rest fds recFds _ hfs _ _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  | ctorEta _ hlt _ => omega

/-- A constructor node applied to arguments has no Π-type. -/
theorem appList_ctor_not_pi (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Metalean.Level lps.length} {ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0}
    {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ lps.length 0}
    {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ lps.length 0} :
    ∀ (rest : List (Metalean.Expr ζ lps.length 0)) {X : Metalean.Expr ζ lps.length 0}
      {Y : Metalean.Expr ζ lps.length 1},
      E[.nil] ⊢ (Metalean.Expr.ctor η s c ls ps fds recFds).appList rest : .forallE X Y → False := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil =>
    intro X Y h
    exact RelInst.HB.false hE SrcDefeq.nil_ok (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) h
  | append_singleton rest r ih =>
    intro X Y h
    rw [Metalean.Expr.appList, List.foldl_append] at h
    obtain ⟨X', Y', hl, -, -⟩ := h.app_inv
    exact ih hl

/-- A successor alternative that is a constructor spine with at least its parameters and fields. -/
def CtorOverAltM (σ : EvalEnv) (alt : Lean.Expr) : Prop :=
  ∃ c' us' bs cv, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    findDecl σ.decls c' = some (.ctorInfo cv) ∧ cv.numParams + cv.numFields ≤ bs.length

/-- **`Nat.casesOn` on `k + 1` at a constructor alternative with at least its parameters and
fields**: vacuous (the over-applied `Nat.zero`/`Nat.succ` spines of E13 among them). -/
theorem simM_casesLitSucc_ctorOver (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (sr : SubjRedM E B lps σ) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hct : CtorOverAltM σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ _ _
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₂
  subst halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  obtain ⟨X, Y, hl, -, -⟩ := happ.app_inv
  obtain ⟨c', us', bs, cv, rfl, hC, hlenC⟩ := hct
  obtain ⟨ι, η, s, c₀, ls, ps, fds, rfs, rest, rfl⟩ := ctorNode_tr_over henv hsub hC hlenC halt₀
  exact (appList_ctor_not_pi hE rest hl).elim

/-- A special spine has an arity. -/
theorem specialArity_of_spine {alt : Lean.Expr} (h : SpecialSpine σ alt) :
    ∃ c us bs ar, alt = mkAppN (.const c us) (bs : List Lean.Expr).toArray ∧
      specialArity σ c = some ar := by
  obtain ⟨c, us, hfn, hk⟩ := h
  obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
  refine ⟨c, us, bs, ?_⟩
  rcases hk with ⟨cv, hcv⟩ | hcs | ⟨qv, hqv, hq⟩ | ⟨rv, hrv⟩
  · exact ⟨cv.numParams + cv.numFields, rfl, by simp [specialArity, hcv]⟩
  · obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.1 hcs
    exact ⟨_, rfl, SimCases.specialArity_casesOn hiv⟩
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hq
    exact ⟨n, rfl, by simp [specialArity, hqv, hn]⟩
  · exact ⟨rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1, rfl,
      by simp [specialArity, hrv]⟩

/-- The alternative is a spine of a constant with an arity, shorter than that arity, whose
η-expansion `etaSpine?` is undefined. -/
def RestAltM (σ : EvalEnv) (alt : Lean.Expr) : Prop :=
  ∃ c' us' bs ar, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    specialArity σ c' = some ar ∧ bs.length < ar ∧ σ.etaSpine? c' us' bs = none

theorem casesLitSucc_rest (hN : NatDecl σ) {alt : Lean.Expr} (hsp : SpecialSpine σ alt)
    (h1 : ¬ ShortAltM2 σ alt) (h2 : ¬ SatAltM σ alt) (h3 : ¬ CtorOverAltM σ alt) :
    RestAltM σ alt := by
  obtain ⟨c, us, bs, ar, rfl, har⟩ := specialArity_of_spine hsp
  by_cases hlt : bs.length < ar
  · cases he : σ.etaSpine? c us bs with
    | none => exact ⟨c, us, bs, ar, rfl, har, hlt, he⟩
    | some e' =>
      obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam he
      exact absurd ⟨c, us, bs, x, A, b, bi, rfl, he⟩ h1
  · have hge : ar ≤ bs.length := by omega
    by_cases hz : c = ``Nat.zero
    · subst hz
      obtain ⟨⟨cv, hcv, -, -, hp, hf⟩, -⟩ := hN
      rw [show specialArity σ ``Nat.zero = some (cv.numParams + cv.numFields) by
        simp [specialArity, hcv]] at har
      cases har
      exact absurd ⟨_, us, bs, cv, rfl, hcv, hge⟩ h3
    by_cases hs : c = ``Nat.succ
    · subst hs
      obtain ⟨-, ⟨cv, hcv, -, -, hp, hf⟩⟩ := hN
      rw [show specialArity σ ``Nat.succ = some (cv.numParams + cv.numFields) by
        simp [specialArity, hcv]] at har
      cases har
      exact absurd ⟨_, us, bs, cv, rfl, hcv, hge⟩ h3
    exact absurd ⟨c, us, bs, ar, rfl, har, hge, hz, hs⟩ h2

/-- **The open cases of the simulation after this run**: `OpenCasesM2` with the premise of
`casesLitSucc` narrowed to `RestAltM` (short special spines without η-expansion); the over-applied
`Nat.zero`/`Nat.succ` spines of E13 are closed by `simM_casesLitSucc_ctorOver`. -/
structure OpenCasesM3 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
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
  casesLitSucc : ∀ {as : List Lean.Expr}, RestAltM σ alt →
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

theorem casesLitSucc_of_3 (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (O : OpenCasesM3 E B lps σ lenv) {c : Name} {us : List Level}
    {iv : InductiveVal} {m alt v : Lean.Expr} {k : Nat} {as : List Lean.Expr}
    (hsp : SpecialSpine σ alt) (h1 : ¬ ShortAltM2 σ alt) (h2 : ¬ SatAltM σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases h3 : CtorOverAltM σ alt
  · exact simM_casesLitSucc_ctorOver henv hE hsub
      (subjRedM_of H (natLitSound_of H.natBinds) henv hE hsub) h3 hcs hnat hlen hm hmv halt
  · exact O.casesLitSucc (casesLitSucc_rest H.natDecl hsp h1 h2 h3) hcs hnat hlen hm hmv halt
      hv ihm iha

/-- `OpenCasesM2` from `OpenCasesM3`, in an environment with Lean's `Nat` constructors and the
hypotheses of the simulation (`casesLitSucc_rest`, `simM_casesLitSucc_ctorOver`). -/
theorem openCasesM2_of_3 (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (O : OpenCasesM3 E B lps σ lenv) : OpenCasesM2 E B lps σ lenv where
  etaNatRec := O.etaNatRec
  casesIota := O.casesIota
  casesLitSucc hsp h1 h2 _ hcs hnat hlen hm hmv halt hv ihm iha :=
    casesLitSucc_of_3 H henv hE hsub O hsp h1 h2 hcs hnat hlen hm hmv halt hv ihm iha
  recIota := O.recIota
  recIotaMut := O.recIotaMut
  appCongTable := O.appCongTable

/-- **K1, the simulation, from the open cases after this run**: `erases_correct_M_statement'`
from `OpenCasesM3`. -/
theorem erases_correct_M_of_M3
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM3 E B lps σ lenv) :
    erases_correct_M_statement' :=
  erases_correct_M_of_M2 fun h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    openCasesM2_of_3 h9 h1 h2 h3 (hO h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- **K1 as a pass from the open cases after this run** (`k1PassM''`, no `NoLimbs`). -/
def k1PassM3
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesM3 E B lps σ lenv)
    (h2 : erasePure_erasesM_statement') : PassI LeanMNP LBoxN :=
  k1PassMP'' (K1_front_of'' (erases_correct_M_of_M3 hO) h2)

end EraseProof.Machine
