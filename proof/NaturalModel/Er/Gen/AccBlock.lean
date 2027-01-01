import NaturalModel.Er.Gen.AccMod
import EraseProof.Core.Steps

/-!
# The run on a block of recursive definitions

For a definition with a pre-definition the traversal takes one variable for each member of the block (`blockVars`), erases the
pre-definitions in the order of the block (`BodyRuns`), closes each over the variables, and declares each member as the same
fixpoint at its position (`block_run`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps

/-! ## The variables of the members -/

/-- The variables of the members `ms`, from the counter `n`. -/
def blockVars : Nat → List Name → List (Name × FVarId)
  | _, .nil => .nil
  | n, m :: ms => (m, fv n) :: blockVars (n + 1) ms

theorem blockVars_fst : ∀ (ms : List Name) (n : Nat), (blockVars n ms).map (·.1) = ms
  | [], _ => rfl
  | m :: ms, n => by simp only [blockVars, List.map_cons, blockVars_fst ms]

theorem blockVars_mem {q : Name × FVarId} : ∀ {ms : List Name} {n : Nat}, q ∈ blockVars n ms →
    ∃ i, n ≤ i ∧ i < n + ms.length ∧ q.2 = fv i
  | [], _, h => nomatch h
  | m :: ms, n, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨n, Nat.le_refl _, by simp, rfl⟩
    · obtain ⟨i, h1, h2, h3⟩ := blockVars_mem h
      exact ⟨i, by omega, by rw [List.length_cons]; omega, h3⟩

theorem blockVars_vars : ∀ (ms : List Name) (n : Nat), ((blockVars n ms).map (·.2)).Nodup
  | [], _ => List.nodup_nil
  | m :: ms, n => by
    simp only [blockVars, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, blockVars_vars ms (n + 1)⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 h
    obtain ⟨i, h1, -, h3⟩ := blockVars_mem hq
    have := pureFVar_inj (h3.symm.trans e)
    omega

theorem blockVars_zip : ∀ (ms : List Name) (n : Nat), ms.zip ((blockVars n ms).map (·.2)) = blockVars n ms
  | [], _ => rfl
  | m :: ms, n => by simp only [blockVars, List.map_cons, List.zip_cons_cons, blockVars_zip ms]

theorem ids_run {st : ErasureState} {tc : TravCtx} {pc : PureCtx} : ∀ (ms : List Name) (n : Nat),
    ((ms.mapM fun _ => (liftM (Backend.freshFVarId (m := PureM)) : EraseT PureM FVarId))).runPure st tc pc ⟨n⟩ =
      .ok (((blockVars n ms).map (·.2), st), ⟨n + ms.length⟩)
  | [], _ => rfl
  | m :: ms, n => by
    rw [List.mapM_cons, runPure_bind, fresh_run, ok_bind']
    dsimp only
    rw [runPure_bind, ids_run ms (n + 1), ok_bind']
    show Except.ok ((_, st), (⟨n + 1 + ms.length⟩ : PureState)) = _
    rw [List.length_cons, show n + 1 + ms.length = n + (ms.length + 1) by omega]
    rfl

section maps

variable {self : List (Name × FVarId)}

theorem self_get (h : (self.map (·.1)).Nodup) {q : Name × FVarId} (hq : q ∈ self) :
    (Erasure.AssocMap.ofList self)[q.1]? = some q.2 := by
  refine Erasure.AssocMap.getElem?_ofList_of_mem (k := q.1) (BEq.refl _) ?_ hq
  have h' : self.Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.1 h
  exact h'.imp fun h => beq_eq_false_iff_ne.2 h

theorem self_none {c : Name} (h : c ∉ self.map (·.1)) : (Erasure.AssocMap.ofList self)[c]? = none :=
  Erasure.AssocMap.getElem?_ofList_of_contains_eq_false (by simpa using h)

theorem self_get! (h : (self.map (·.1)).Nodup) {q : Name × FVarId} (hq : q ∈ self) :
    (Erasure.AssocMap.ofList self)[q.1]! = q.2 := by
  have h : (Erasure.AssocMap.ofList self).get? q.1 = some q.2 := self_get h hq
  unfold getElem! Erasure.AssocMap.instGetElem?Mem
  dsimp only
  rw [h]

/-- **The body of a member**, closed over the variables of the block. -/
theorem mkDef_run (h : (self.map (·.1)).Nodup) {tc : TravCtx} (hf : tc.fixvars = some (Erasure.AssocMap.ofList self))
    {st : ErasureState} {pc : PureCtx} {ps : PureState} {n : Name} {t : LBTerm} :
    (mkDef (m := PureM) n (self.map (·.1)) t).runPure st tc pc ps =
      .ok ((⟨fixDefName n, closeAt 0 (selfZ self.reverse) t, 0⟩, st), ps) := by
  have key : ∀ (l : List (Name × FVarId)), (∀ q ∈ l, q ∈ self) → ∀ (k : Nat) (t : LBTerm)
      (body : Name × Nat → LBTerm → EraseT PureM (ForInStep LBTerm)),
      (∀ x b, (body x b).runPure st tc pc ps = .ok ((.yield (toBvar ((tc.fixvars.get!)[x.1]!) x.2 b), st), ps)) →
      (forIn ((l.map (·.1)).zipIdx k) t body).runPure st tc pc ps = .ok ((closeAt k (selfZ l) t, st), ps) := by
    intro l
    induction l with
    | nil => intro _ k t body _; rfl
    | cons q l ih =>
      intro hl k t body hb
      rw [List.map_cons, List.zipIdx_cons, List.forIn_cons, runPure_bind, hb, ok_bind']
      dsimp only
      rw [ih (fun q hq => hl q (.tail _ hq)) (k + 1) _ body hb, hf, Option.get!_some, self_get! h (hl q (.head _))]
      rfl
  rw [mkDef, ← List.map_reverse, runPure_bind,
    key self.reverse (fun q hq => List.mem_reverse.1 hq) 0 t _ (fun x b => rfl), ok_bind']
  rfl

end maps

/-! ## The run -/

/-- The runs on the terms of the members `ms`, one after the other. -/
inductive BodyRuns (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (fuel : Nat) (tc : TravCtx) :
    List Name → ErasureState → PureState → List LBTerm → ErasureState → PureState → Prop
  | nil {st : ErasureState} {ps : PureState} : BodyRuns decls view cfg fuel tc .nil st ps .nil st ps
  | cons {m : Name} {ms : List Name} {t : LBTerm} {ts : List LBTerm} {st st₁ st₂ : ErasureState} {ps ps₁ ps₂ : PureState} :
      (visitExpr (m := PureM) fuel (valN view cfg decls m)).runPure st { tc with decl := m } ⟨decls, view⟩ ps = .ok ((t, st₁), ps₁) →
      BodyRuns decls view cfg fuel tc ms st₁ ps₁ ts st₂ ps₂ → BodyRuns decls view cfg fuel tc (m :: ms) st ps (t :: ts) st₂ ps₂

/-- The definitions of the emitted fixpoint. -/
def blockFix (ms : List Name) (self : List (Name × FVarId)) (ts : List LBTerm) : List (@FixDef LBTerm) :=
  (ms.zip ts).map fun x => ⟨fixDefName x.1, closeAt 0 (selfZ self.reverse) x.2, 0⟩

variable {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

theorem bodies_run {fuel : Nat} {tc : TravCtx} {F : Name × LBTerm → @FixDef LBTerm} {g : Name → EraseT PureM (@FixDef LBTerm)} :
    ∀ (ms : List Name), (∀ m ∈ ms, ∀ st ps r st' ps', (g m).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') → ∃ t,
        (visitExpr (m := PureM) fuel (valN view cfg decls m)).runPure st { tc with decl := m } ⟨decls, view⟩ ps = .ok ((t, st'), ps') ∧
        r = F (m, t)) →
      ∀ {st st' : ErasureState} {ps ps' : PureState} {defs : List (@FixDef LBTerm)},
        (ms.mapM g).runPure st tc ⟨decls, view⟩ ps = .ok ((defs, st'), ps') →
        ∃ ts, BodyRuns decls view cfg fuel tc ms st ps ts st' ps' ∧ defs = (ms.zip ts).map F
  | [], _, st, st', ps, ps', defs, h => by cases h; exact ⟨.nil, .nil, rfl⟩
  | m :: ms, hg, st, st', ps, ps', defs, h => by
    rw [List.mapM_cons, runPure_bind] at h
    obtain ⟨⟨⟨r, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
    rw [runPure_bind] at h
    obtain ⟨⟨⟨rs, st₂⟩, ps₂⟩, h2, h⟩ := OracleWhnf.ok_of_bind h
    cases h
    obtain ⟨t, ht, rfl⟩ := hg m (.head _) _ _ _ _ _ h1
    obtain ⟨ts, hts, rfl⟩ := bodies_run ms (fun m hm => hg m (.tail _ hm)) h2
    exact ⟨t :: ts, .cons ht hts, rfl⟩

/-- The declarations of the members. -/
def fixDecls (defs : List (@FixDef LBTerm)) (ms : List Name) : GlobalDeclarations :=
  (ms.zipIdx.map fun x => (toKername x.1, .constantDecl ⟨some (.fix defs x.2)⟩)).reverse

theorem regs_run {defs : List (@FixDef LBTerm)} {tc : TravCtx} {pc : PureCtx} {body : Name × Nat → PUnit → EraseT PureM (ForInStep PUnit)}
    (hb : ∀ x st ps r st' ps', (body x ⟨⟩).runPure st tc pc ps = .ok ((r, st'), ps') → r = .yield ⟨⟩ ∧ ps' = ps ∧
      st'.constants = st.constants.insert x.1 (toKername x.1) ∧ st'.inductives = st.inductives ∧
      st'.gdecls = (toKername x.1, .constantDecl ⟨some (.fix defs x.2)⟩) :: st.gdecls) :
    ∀ (l : List (Name × Nat)) {st st' : ErasureState} {ps ps' : PureState} {r : PUnit},
      (forIn l PUnit.unit body).runPure st tc pc ps = .ok ((r, st'), ps') → ps' = ps ∧
        (∀ c, st'.constants[c]? = if c ∈ l.map (·.1) then some (toKername c) else st.constants[c]?) ∧
        st'.inductives = st.inductives ∧
        st'.gdecls = (l.map fun x => (toKername x.1, .constantDecl ⟨some (.fix defs x.2)⟩)).reverse ++ st.gdecls
  | [], st, st', ps, ps', r, h => by cases h; exact ⟨rfl, fun c => rfl, rfl, rfl⟩
  | x :: l, st, st', ps, ps', r, h => by
    rw [List.forIn_cons, runPure_bind] at h
    obtain ⟨⟨⟨r₁, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
    clear h
    obtain ⟨rfl, rfl, k1, k2, k3⟩ := hb _ _ _ _ _ _ h1
    obtain ⟨rfl, j1, j2, j3⟩ := regs_run hb l h2
    refine ⟨rfl, fun c => ?_, j2.trans k2, by rw [j3, k3]; simp⟩
    rw [j1, k1, Erasure.AssocMap.getElem?_insert]
    by_cases hc : c ∈ l.map (·.1)
    · rw [ite_eq_left hc, ite_eq_left (by rw [List.map_cons]; exact .tail _ hc)]
    · rw [ite_eq_right hc]
      by_cases hx : x.1 = c
      · rw [hx, ite_eq_left (BEq.refl c), ite_eq_left (by rw [List.map_cons, hx]; exact .head _)]
      · rw [ite_eq_right (by simpa using hx), ite_eq_right (by
          rw [List.map_cons]; exact fun h => (List.mem_cons.1 h).elim (fun e => hx e.symm) hc)]

theorem preDef?_some {d : DefinitionVal} {e : Expr} (h : preDef? view cfg (.defnInfo d) = some e) :
    (nameOccurs d.name e = true ∨ d.all.length ≠ 1) ∧ e.isLambda = true := by
  simp only [preDef?] at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      exact ⟨hc.1.2.imp id (by simp), hc.2⟩
    · cases h
  · cases h

theorem declView_some {d : DefinitionVal} {e : Expr} (h : preDef? view cfg (.defnInfo d) = some e) :
    TravFrame.declView view cfg (.defnInfo d) = .defnInfo { d with value := e } := by
  unfold TravFrame.declView
  rw [h]

/-- The run on one member, from the declaration `ci` that the eraser reads. -/
theorem member_run {fuel : Nat} {self : List (Name × FVarId)} {ms : List Name} (hms : self.map (·.1) = ms) (hn : ms.Nodup)
    {tc : TravCtx} (hf : tc.fixvars = some (Erasure.AssocMap.ofList self)) {m : Name} {em : Expr} {ci : ConstantInfo}
    (hv : ci.value! (allowOpaque := true) = em) (hl : em.isLambda = true) {st st' : ErasureState} {pc : PureCtx} {ps ps' : PureState}
    {r : @FixDef LBTerm} (h : (do
        let t ← withReader (fun env => { env with decl := remove_unsafe_rec (m := PureM) m }) do
          visitExpr (m := PureM) fuel (← Backend.prepare (m := PureM) (← read).config (ci.value! (allowOpaque := true)))
        let t ← etaFixBody (m := PureM) m ci.type (ci.value! (allowOpaque := true)) t
        mkDef (m := PureM) (remove_unsafe_rec (m := PureM) m) ms t : EraseT PureM (@FixDef LBTerm)).runPure st tc pc ps =
          .ok ((r, st'), ps')) :
    ∃ t, (visitExpr (m := PureM) fuel em).runPure st { tc with decl := m } pc ps = .ok ((t, st'), ps') ∧
      r = ⟨fixDefName m, closeAt 0 (selfZ self.reverse) t, 0⟩ := by
  subst hms
  rw [hv, runPure_bind] at h
  obtain ⟨⟨⟨t, st₂⟩, ps₂⟩, hW, h⟩ := OracleWhnf.ok_of_bind h
  rw [runPure_withReader, runPure_read_bind, runPure_bind] at hW
  obtain ⟨⟨⟨v₁, s₁⟩, p₁⟩, hpr, hW⟩ := OracleWhnf.ok_of_bind hW
  cases hpr
  rw [runPure_bind, etaFixBody_of_isLambda hl, ok_bind'] at h
  dsimp only at h
  rw [show remove_unsafe_rec (m := PureM) m = m from rfl, mkDef_run hn hf] at h
  cases h
  exact ⟨t, hW, rfl⟩

/-- **The run on a definition with a pre-definition**: the runs on the terms of its block, and the declarations. -/
theorem block_run {fuel : Nat} {c : Name} {d : DefinitionVal} {pre : Expr} (hc : findConst decls c = some (.defnInfo d))
    (hp : preDef? view cfg (.defnInfo d) = some pre) (hn : d.all.Nodup)
    (hb : ∀ m ∈ d.all, ∃ dm em, findConst decls m = some (.defnInfo dm) ∧ preDef? view cfg (.defnInfo dm) = some em)
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} (hcfg : tc.config = cfg) (hext : cfg.extern = .preferLogical)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps')) :
    ∃ sb ts st₂, sb.constants = st.constants ∧ sb.inductives = st.inductives ∧ sb.gdecls = st.gdecls ∧
      BodyRuns decls view cfg fuel { tc with fixvars := some (Erasure.AssocMap.ofList (blockVars ps.next d.all)) } d.all sb
        ⟨ps.next + d.all.length⟩ ts st₂ ps' ∧
      (∀ c, st'.constants[c]? = if c ∈ d.all then some (toKername c) else st₂.constants[c]?) ∧
      st'.inductives = st₂.inductives ∧
      st'.gdecls = fixDecls (blockFix d.all (blockVars ps.next d.all) ts) d.all ++ st₂.gdecls := by
  have hname : d.name = c := (findDecl_eq_some hc).2
  obtain ⟨hocc, -⟩ := preDef?_some hp
  rw [visitMutual, runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM) tc.config c) :
      EraseT PureM _).runPure st tc ⟨decls, view⟩ ps = .ok ((some (.defnInfo { d with value := pre }), st), ps) by
    show Except.ok (((findConst decls c).map (TravFrame.declView view tc.config), st), ps) = _
    rw [hc, hcfg]
    show Except.ok ((some (TravFrame.declView view cfg (.defnInfo d)), st), ps) = _
    rw [declView_some hp], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some (ConstantInfo.defnInfo { d with value := pre }))
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((.defnInfo { d with value := pre }, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  have hall : (ConstantInfo.defnInfo { d with value := pre }).all = d.all := rfl
  have hmp : List.map (remove_unsafe_rec (m := PureM)) d.all = d.all := by
    rw [show remove_unsafe_rec (m := PureM) = id from rfl, List.map_id]
  have hfst := blockVars_fst d.all ps.next
  -- the term of a member is closed over the variables of the block
  have hbody : ∀ m ∈ d.all, ∃ dm em, TravFrame.declView view cfg (.defnInfo dm) = .defnInfo { dm with value := em } ∧
      findConst decls m = some (.defnInfo dm) ∧ valN view cfg decls m = em ∧ em.isLambda = true := fun m hm => by
    obtain ⟨dm, em, h1, h2⟩ := hb m hm
    refine ⟨dm, em, declView_some h2, h1, ?_, (preDef?_some h2).2⟩
    unfold valN valOf
    rw [h1]; dsimp only; rw [h2]; rfl
  -- a block with one member may have the attribute `inline`, and the eraser looks for a value
  by_cases hl : d.all.length = 1
  on_goal 1 =>
    have hno : name_occurs (m := PureM) c pre = true := by
      rw [name_occurs_eq, ← hname]; exact hocc.resolve_right (fun h => h hl)
    simp only [hall, hl, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hrun
    generalize view.inlineAttr? c = ia at hrun
    rcases ia with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] at hrun
    all_goals first
      | (rw [runPure_bind] at hrun
         replace hrun := OracleWhnf.ok_of_bind hrun
         obtain ⟨⟨⟨_, sa⟩, pa⟩, h1, hrun⟩ := hrun
         obtain ⟨ca, ia, ga, hpa⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
         subst pa
         try dsimp only at hrun
         rw [runPure_bind] at hrun
         replace hrun := OracleWhnf.ok_of_bind hrun
         obtain ⟨⟨⟨_, sb⟩, pb⟩, h2, hrun⟩ := hrun
         obtain ⟨cb, ib, gb, hpb⟩ :=
           KeepsCG.modify (pc := ⟨decls, view⟩) (fun _ => ⟨rfl, rfl, rfl⟩) _ _ _ _ _ _ h2
         subst pb
         try dsimp only at hrun
         have hcb : sb.constants = st.constants := cb.trans ca
         have hib : sb.inductives = st.inductives := ib.trans ia
         have hgb : sb.gdecls = st.gdecls := gb.trans ga
         clear ca ia ga cb ib gb h1 h2)
      | (obtain ⟨sb, hsb⟩ : ∃ sb, sb = st := ⟨st, rfl⟩
         rw [← hsb] at hrun
         have hcb : sb.constants = st.constants := by rw [hsb]
         have hib : sb.inductives = st.inductives := by rw [hsb]
         have hgb : sb.gdecls = st.gdecls := by rw [hsb]
         clear hsb)
    all_goals
      rw [runPure_bind, show (liftM (Backend.isExtern (m := PureM) c) : EraseT PureM Bool).runPure sb
        tc ⟨decls, view⟩ ps = .ok ((view.isExtern c, sb), ps) from rfl, ok_bind'] at hrun
      dsimp only at hrun
      rw [runPure_read_bind, hcfg, hext, show (ConstantInfo.defnInfo { d with value := pre }).value? (allowOpaque := true) = some pre from rfl] at hrun
    all_goals cases hie : view.isExtern c <;> simp only [hie] at hrun
    all_goals first
      | (rw [runPure_bind] at hrun
         replace hrun := OracleWhnf.ok_of_bind hrun
         obtain ⟨⟨⟨_, sb⟩, pd⟩, h1, hrun⟩ := hrun
         obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
         subst pd
         try dsimp only at hrun
         replace hcb := cd.trans hcb
         replace hib := id.trans hib
         replace hgb := gd.trans hgb
         clear cd id gd h1)
      | skip
    all_goals simp only [Option.getD_some, hno, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
  on_goal -1 =>
    have hl' : (d.all.length == 1) = false := by simpa using hl
    simp only [hall, hl', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨sb, hsb⟩ : ∃ sb, sb = st := ⟨st, rfl⟩
    rw [← hsb] at hrun
    have hcb : sb.constants = st.constants := by rw [hsb]
    have hib : sb.inductives = st.inductives := by rw [hsb]
    have hgb : sb.gdecls = st.gdecls := by rw [hsb]
    clear hsb
  all_goals
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨ids, s0⟩, p0⟩, hids, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [show ps = ⟨ps.next⟩ from rfl] at hids
    replace hids := (ids_run (st := sb) (tc := tc) (pc := ⟨decls, view⟩) d.all ps.next).symm.trans hids
    simp only [Except.ok.injEq, Prod.mk.injEq] at hids
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hids
    dsimp only at hrun
    rw [hmp, blockVars_zip, runPure_withReader, runPure_bind] at hrun
    obtain ⟨⟨⟨defs, st₃⟩, ps₃⟩, hdefs, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨ts, hts, rfl⟩ := bodies_run (cfg := cfg) (fuel := fuel)
      (F := fun x => ⟨fixDefName x.1, closeAt 0 (selfZ (blockVars ps.next d.all).reverse) x.2, 0⟩) d.all (fun m hm st pa r st' pb h => by
        obtain ⟨dm, em, h1, h2, h3, h4⟩ := hbody m hm
        rw [h3]
        by_cases hmc : m = d.name
        · rw [ite_eq_left (show (m == (ConstantInfo.defnInfo { d with value := pre }).name) = true by rw [hmc]; exact BEq.refl d.name),
            runPure_bind] at h
          obtain ⟨⟨⟨ci₂, s2⟩, p2⟩, hci₂, h⟩ := OracleWhnf.ok_of_bind h
          cases hci₂
          rw [hmc, hname, hc] at h2
          cases h2
          rw [declView_some hp] at h1
          exact member_run hfst hn rfl (ConstantInfo.defnInfo.inj h1 ▸ rfl) h4 h
        · rw [ite_eq_right (show ¬ (m == (ConstantInfo.defnInfo { d with value := pre }).name) = true from
            fun e => hmc (beq_iff_eq.1 e)), runPure_bind] at h
          obtain ⟨⟨⟨ci₂, s2⟩, p2⟩, hci₂, h⟩ := OracleWhnf.ok_of_bind h
          have hget : (getDeclInfo (m := PureM) m).runPure st { tc with fixvars := some (Erasure.AssocMap.ofList (blockVars ps.next d.all)) }
              ⟨decls, view⟩ pa = .ok ((.defnInfo { dm with value := em }, st), pa) := by
            unfold getDeclInfo
            rw [runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM) tc.config m) :
                EraseT PureM _).runPure st { tc with fixvars := some (Erasure.AssocMap.ofList (blockVars ps.next d.all)) }
                  ⟨decls, view⟩ pa = .ok ((some (.defnInfo { dm with value := em }), st), pa) by
              show Except.ok (((findConst decls m).map (TravFrame.declView view tc.config), st), pa) = _
              rw [h2, hcfg]
              show Except.ok ((some (TravFrame.declView view cfg (.defnInfo dm)), st), pa) = _
              rw [h1], ok_bind']
            rfl
          cases hget.symm.trans hci₂
          exact member_run hfst hn (em := em) (ci := .defnInfo { dm with value := em }) rfl rfl h4 h) hdefs
    have hvars : (blockVars ps.next d.all).map (·.1) = d.all := hfst
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨u0, s6⟩, p6⟩, hloop, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hrun
    obtain ⟨rfl, j1, j2, j3⟩ := regs_run (defs := blockFix d.all (blockVars ps.next d.all) ts) (fun x st ps r st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨_, s5⟩, p5⟩, hm, h⟩ := OracleWhnf.ok_of_bind h
      cases hm
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩) _ hloop
    refine ⟨sb, ts, st₃, hcb, hib, hgb, hts, fun c => ?_, j2, j3⟩
    rw [j1, List.zipIdx_map_fst]

end NaturalModel.E4.Gen
