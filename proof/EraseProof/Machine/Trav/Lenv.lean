import EraseProof.Machine.Trav.Plain

/-!
# `Bool` and `Decidable` in the λ□ environment at `.machine`

The λ□ `case` that encodes `Nat.casesOn` branches on `Bool`. `casesEnvS_bool_of`: when the λ□
environment contains the erasure of `Bool`'s block (`ErasesInd`), and `Bool` is declared as in Lean
(`BoolDecl`) and is not a proposition, its two constructors are found in a non-propositional block
without parameters, and have no fields. `boolPart_of` and `decPart_of`: the lookups of the
constructors of `Bool` and of `Decidable.intro` that the results of the realized operations need.

Counterpart: none (MetaRocq has no `.machine` encoding of `Nat.casesOn`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **The `Bool` part of `CasesEnvS`** from the erasure of `Bool`'s block in the λ□ environment,
`Bool` declared as in Lean and not a proposition. -/
theorem casesEnvS_bool_of {P : List ConstantInfo} {lenv : GlobalDeclarations}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) (hbd : BoolDecl σ)
    (hnp : ¬ PropInductive E B ``Bool) (hEI : ErasesInd E B σ lenv ``Bool) :
    ∀ b : Bool, ∃ cdecl, ctorIsPropParsDecl lenv boolInd (if b then 1 else 0) =
      some (false, 0, cdecl) ∧ cdecl.nargs = 0 := by
  obtain ⟨hid, ⟨cf, hcf, hcf0, hcfi, hcfp, hcfn⟩, ⟨ct, hct, hct1, hcti, hctp, hctn⟩⟩ := hbd
  obtain ⟨iv, hiv, hall⟩ := hEI
  have hid' := hid
  unfold IndIdOf at hid'
  rw [hiv] at hid'
  obtain ⟨j, hj, hjb⟩ := Option.map_eq_some_iff.1 hid'
  have hjv : iv.all[j]? = some ``Bool := by
    obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hj
    rw [List.getElem?_eq_getElem hlt]
    simpa using heq
  obtain ⟨iv', mib, ob, hiv', hl, hnp', hlen, hctors, hprop⟩ := hall j ``Bool hjv
  rw [hiv] at hiv'
  cases hiv'
  rw [hjb] at hl
  have hivB : findDecl σ.decls cf.induct = some (.inductInfo iv) := by rw [hcfi]; exact hiv
  obtain ⟨hcf_pos, hnpar⟩ := SimInd.ctor_block henv hsub hcf hivB
  have hivB' : findDecl σ.decls ct.induct = some (.inductInfo iv) := by rw [hcti]; exact hiv
  obtain ⟨hct_pos, -⟩ := SimInd.ctor_block henv hsub hct hivB'
  have hpropF : ob.propositional = false := by
    cases h : ob.propositional
    · rfl
    · exact absurd (hprop.1 h) hnp
  have hnpars : mib.npars = 0 := by rw [hnp', hnpar, hcfp]
  intro b
  cases b with
  | false =>
    rw [hcf0] at hcf_pos
    obtain ⟨cv, cb, hcv, hcb, hna⟩ := hctors 0 ``Bool.false hcf_pos
    rw [hcf] at hcv
    cases hcv
    refine ⟨cb, ?_, by rw [hna, hcfn]⟩
    simp [ctorIsPropParsDecl, lookupCtor, hl, hcb, hpropF, hnpars]
  | true =>
    rw [hct1] at hct_pos
    obtain ⟨cv, cb, hcv, hcb, hna⟩ := hctors 1 ``Bool.true hct_pos
    rw [hct] at hcv
    cases hcv
    refine ⟨cb, ?_, by rw [hna, hctn]⟩
    simp [ctorIsPropParsDecl, lookupCtor, hl, hcb, hpropF, hnpars]

/-! ## The realizer's results: `AxResOK` -/

/-- **`Decidable` declared as in Lean** (the structure `Decidable.intro` with one parameter and two
fields, `Decidable`'s id `decInd`). -/
def DecDeclM (σ : EvalEnv) : Prop :=
  IndIdOf σ ``Decidable = some decInd ∧
    ∃ cv, findDecl σ.decls ``Decidable.intro = some (.ctorInfo cv) ∧ cv.cidx = 0 ∧
      cv.induct = ``Decidable ∧ cv.numParams + cv.numFields = 3

/-- The `Decidable` part of `ResOK` from the erasure of `Decidable`'s block. -/
theorem decPart_of {P : List ConstantInfo} {lenv : GlobalDeclarations}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) (hdd : DecDeclM σ)
    (hEI : ErasesInd E B σ lenv ``Decidable) :
    ∃ mib oib cb, lookupCtor lenv decInd 0 = some (mib, oib, cb) ∧ mib.npars + cb.nargs = 3 := by
  obtain ⟨hid, cv, hcv, hc0, hci, hn3⟩ := hdd
  obtain ⟨iv, hiv, hall⟩ := hEI
  have hid' := hid
  unfold IndIdOf at hid'
  rw [hiv] at hid'
  obtain ⟨j, hj, hjb⟩ := Option.map_eq_some_iff.1 hid'
  have hjv : iv.all[j]? = some ``Decidable := by
    obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hj
    rw [List.getElem?_eq_getElem hlt]
    simpa using heq
  obtain ⟨iv', mib, ob, hiv', hl, hnp', -, hctors, -⟩ := hall j ``Decidable hjv
  rw [hiv] at hiv'
  cases hiv'
  rw [hjb] at hl
  have hivD : findDecl σ.decls cv.induct = some (.inductInfo iv) := by rw [hci]; exact hiv
  obtain ⟨hpos, hnpar⟩ := SimInd.ctor_block henv hsub hcv hivD
  rw [hc0] at hpos
  obtain ⟨cv', cb, hcv', hcb, hna⟩ := hctors 0 ``Decidable.intro hpos
  rw [hcv] at hcv'
  cases hcv'
  refine ⟨mib, ob, cb, ?_, by rw [hnp', hna, hnpar]; exact hn3⟩
  simp [lookupCtor, hl, hcb]

/-- The `Bool` part of `ResOK`, from `casesEnvS_bool_of`. -/
theorem boolPart_of {lenv : GlobalDeclarations}
    (h : ∀ b : Bool, ∃ cdecl, ctorIsPropParsDecl lenv boolInd (if b then 1 else 0) =
      some (false, 0, cdecl) ∧ cdecl.nargs = 0) (b : Bool) :
    ∃ mib oib cb, lookupCtor lenv boolInd (if b then 1 else 0) = some (mib, oib, cb) ∧
      mib.npars + cb.nargs = 0 := by
  obtain ⟨cdecl, hc, hn⟩ := h b
  unfold ctorIsPropParsDecl at hc
  obtain ⟨⟨mib, oib, cb⟩, hl, he⟩ := Option.map_eq_some_iff.1 hc
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, hp, rfl⟩ := he
  exact ⟨mib, oib, _, hl, by rw [hp, hn]⟩

/-- **`AxResOK` from the `Bool` and `Decidable` parts**: every result of a realised operation is a
number, a `Bool` or a `Decidable` over a `Bool`. -/
theorem axResOK_of_parts {lenv : GlobalDeclarations}
    (hb : ∀ b : Bool, ∃ mib oib cb, lookupCtor lenv boolInd (if b then 1 else 0) =
      some (mib, oib, cb) ∧ mib.npars + cb.nargs = 0)
    (hd : ∃ mib oib cb, lookupCtor lenv decInd 0 = some (mib, oib, cb) ∧ mib.npars + cb.nargs = 3) :
    LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  intro c op _ _ xs _
  cases op.f xs with
  | nat _ => trivial
  | bool b => exact hb b
  | dec b => exact ⟨hd, hb b⟩

open Steps in
/-- **`MachineLenv.cases` for `erasePureD`'s output** on the fragment of the `.peano` proof, under
`extern := .preferAxiom`, with `Bool` declared as in Lean (`BoolDecl`) and not a proposition:
the axioms `Nat.beq`, `Nat.sub` (`erasePureD_axioms_plain`) and `Bool`'s block, which the
declarations register (`declare_bool`) and the traversal keeps (`Grows.ext`). -/
theorem erasePureD_casesEnv_plain {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hax : AxDeclOK E B (evalEnvOf view cfg decls))
    (hbool : ∃ iv, findDecl decls ``Bool = some (.inductInfo iv))
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    CasesEnvS defaultFlags lenv := by
  have hax4 := erasePureD_axioms_plain henv hwf hview hpre he hty hcol hm hpa hax hbool hrun
  have hG := coreEnv_of_collectDeps henv hwf hview hpre he hcol
  obtain ⟨-, -, -, -, -, hcE, -, ⟨hrfE, -⟩, -, -, -⟩ := collectDeps_spec henv hview hpre he hcol
  obtain ⟨ivB, hivB⟩ := hbool
  have hirr : cfg.remove_irrel_constr_args = false :=
    hG.irr ivB ⟨_, (findDecl_eq_some hivB).1, rfl⟩
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hdecl, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hok₁ := (declare_ok (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty ⟨_, _, hdecl⟩).1
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all henv (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hdecl⟩
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome) := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    refine ⟨ci, hci, fun v hv hthm hcs d hd => ?_⟩
    rw [TravFrame.declView_value] at hv
    rcases hq : preDef? view cfg ci with _ | q
    · rw [hq] at hv
      exact ConstsIn.nameOccurs (hG.value_consts hci hv hthm hcs).1 hd
    · rw [hq] at hv
      cases hv
      have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
        simp [EvalEnv.casesOn?, (findDecl_eq_some hci).2, hcs]
      exact ConstsIn.nameOccurs (hG.preRead ci (findDecl_eq_some hci).1 _ hq hcsn).1 hd
  have hEI₁ := declare_bool (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty hm ⟨_, _, hdecl⟩
  obtain ⟨-, -, hgr⟩ := (stepIH_of_stepsB stepsB_all hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    (collectDeps_machineFree henv hview hpre he hcol).1
    (collectDeps_natPlain henv hview hpre he hcol).1 hrfE hok₁ he hty hvis
  exact ⟨rfl, hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
    casesEnvS_bool_of henv hG.sub hbd hnpB (StateLemmas.ErasesInd.ext hgr.ext hEI₁)⟩

open Steps in
/-- **`WfLB.axRes` (`AxResOK`) for `erasePureD`'s output** on the fragment of the `.peano` proof, under
`extern := .preferAxiom`, with `Bool` and `Decidable` in the closure as in Lean (`BoolDecl`,
`DecDeclM`), `Bool` not a proposition: the declarations register both blocks (`declare_bool`,
`declare_dec`), the traversal keeps them (`Grows.ext`), and every result of a realised operation
is a number, a `Bool` or a `Decidable` (`axResOK_of_parts`). -/
theorem erasePureD_axResOK_plain {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hax : AxDeclOK E B (evalEnvOf view cfg decls))
    (hbool : ∃ iv, findDecl decls ``Bool = some (.inductInfo iv))
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  have hax4 := erasePureD_axioms_plain henv hwf hview hpre he hty hcol hm hpa hax hbool hrun
  have hG := coreEnv_of_collectDeps henv hwf hview hpre he hcol
  obtain ⟨-, -, -, -, -, hcE, -, ⟨hrfE, -⟩, -, -, -⟩ := collectDeps_spec henv hview hpre he hcol
  obtain ⟨ivB, hivB⟩ := hbool
  have hirr : cfg.remove_irrel_constr_args = false :=
    hG.irr ivB ⟨_, (findDecl_eq_some hivB).1, rfl⟩
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hdecl, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hok₁ := (declare_ok (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty ⟨_, _, hdecl⟩).1
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all henv (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hdecl⟩
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome) := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    refine ⟨ci, hci, fun v hv hthm hcs d hd => ?_⟩
    rw [TravFrame.declView_value] at hv
    rcases hq : preDef? view cfg ci with _ | q
    · rw [hq] at hv
      exact ConstsIn.nameOccurs (hG.value_consts hci hv hthm hcs).1 hd
    · rw [hq] at hv
      cases hv
      have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
        simp [EvalEnv.casesOn?, (findDecl_eq_some hci).2, hcs]
      exact ConstsIn.nameOccurs (hG.preRead ci (findDecl_eq_some hci).1 _ hq hcsn).1 hd
  have hEI₁ := declare_bool (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty hm ⟨_, _, hdecl⟩
  obtain ⟨-, -, hgr⟩ := (stepIH_of_stepsB stepsB_all hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    (collectDeps_machineFree henv hview hpre he hcol).1
    (collectDeps_natPlain henv hview hpre he hcol).1 hrfE hok₁ he hty hvis
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_dec (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty hm hivD ⟨_, _, hdecl⟩
  exact axResOK_of_parts
    (boolPart_of (casesEnvS_bool_of henv hG.sub hbd hnpB (StateLemmas.ErasesInd.ext hgr.ext hEI₁)))
    (decPart_of henv hG.sub hdd (StateLemmas.ErasesInd.ext hgr.ext hED₁))

open Steps in
/-- **The final state of `erasePureD`'s run** on the fragment: its λ□ environment is the output's,
it has the invariant `StateOK`, and it holds the erasures of `Bool`'s block and, when the closure
has it, of `Decidable`'s (`declare_bool`, `declare_dec`, kept by `Grows.ext`). -/
theorem erasePureD_state_plain {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hax : AxDeclOK E B (evalEnvOf view cfg decls))
    (hbool : ∃ iv, findDecl decls ``Bool = some (.inductInfo iv))
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    ∃ st' : ErasureState, lenv = st'.gdecls ∧ StateOK E B (evalEnvOf view cfg decls) st' ∧
      ErasesInd E B (evalEnvOf view cfg decls) lenv ``Bool ∧
      ((∃ iv, findDecl decls ``Decidable = some (.inductInfo iv)) →
        ErasesInd E B (evalEnvOf view cfg decls) lenv ``Decidable) := by
  have hG := coreEnv_of_collectDeps henv hwf hview hpre he hcol
  obtain ⟨-, -, -, -, -, hcE, -, ⟨hrfE, -⟩, -, -, -⟩ := collectDeps_spec henv hview hpre he hcol
  obtain ⟨ivB, hivB⟩ := hbool
  have hirr : cfg.remove_irrel_constr_args = false :=
    hG.irr ivB ⟨_, (findDecl_eq_some hivB).1, rfl⟩
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hdecl, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hok₁ := (declare_ok (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty ⟨_, _, hdecl⟩).1
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all henv (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hdecl⟩
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome) := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    refine ⟨ci, hci, fun v hv hthm hcs d hd => ?_⟩
    rw [TravFrame.declView_value] at hv
    rcases hq : preDef? view cfg ci with _ | q
    · rw [hq] at hv
      exact ConstsIn.nameOccurs (hG.value_consts hci hv hthm hcs).1 hd
    · rw [hq] at hv
      cases hv
      have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
        simp [EvalEnv.casesOn?, (findDecl_eq_some hci).2, hcs]
      exact ConstsIn.nameOccurs (hG.preRead ci (findDecl_eq_some hci).1 _ hq hcsn).1 hd
  have hEI₁ := declare_bool (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty hm ⟨_, _, hdecl⟩
  obtain ⟨-, -, hgr⟩ := (stepIH_of_stepsB stepsB_all hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    (collectDeps_machineFree henv hview hpre he hcol).1
    (collectDeps_natPlain henv hview hpre he hcol).1 hrfE hok₁ he hty hvis
  refine ⟨st', rfl, hgr.inv, StateLemmas.ErasesInd.ext hgr.ext hEI₁, fun ⟨ivD, hivD⟩ => ?_⟩
  exact StateLemmas.ErasesInd.ext hgr.ext (declare_dec (tc := { «config» := cfg })
    (pc := ⟨decls, view⟩) henv hwf hG.sub hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty hm
    hivD ⟨_, _, hdecl⟩)

end EraseProof.Machine.Trav
