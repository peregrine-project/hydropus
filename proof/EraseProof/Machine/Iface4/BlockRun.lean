import EraseProof.Core.Steps
import EraseProof.FixBlock

/-!
# The run of `visitMutual` on a block of several functions

`visitMutual_block`: a successful run of `visitMutual (fuel + 1) c` at a definition with a compiled pre-definition whose block does not
have exactly one member erases the pre-definitions of the members one after the other, with one fresh fix variable for each member
(`MembersRun`), and then registers the members, each with the same fixpoint at its own index (`regBlock`). There is no axiom branch and
no `inlinings` bookkeeping: both are for a declaration that is alone in its block.

Counterpart: the `tFix` case of MetaRocq's `erase` (`MR E/ErasureFunction.v:1022`).
-/

open Lean Erasure EraseProof
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine Steps StateLemmas TravFrame

/-- The same registered constants and inductive types and the same λ□ environment. -/
structure SameRegs (st' st : ErasureState) : Prop where
  constants : st'.constants = st.constants
  inductives : st'.inductives = st.inductives
  gdecls : st'.gdecls = st.gdecls

/-- `st` with the constant `c` registered with the body `b`. -/
abbrev regConst (c : Name) (b : LBTerm) (st : ErasureState) : ErasureState :=
  { st with
    constants := st.constants.insert c (toKername c)
    gdecls := (toKername c, .constantDecl ⟨some b⟩) :: st.gdecls }

/-! ## Lists of names and fix variables -/

/-- The `n` fresh fix variables after the counter `k`. -/
def blockIds (k n : Nat) : List FVarId := (List.range' k n).map pureFVar

theorem length_blockIds (k n : Nat) : (blockIds k n).length = n := by simp [blockIds]

theorem nodup_blockIds (k n : Nat) : (blockIds k n).Nodup := by
  unfold blockIds
  exact List.Nodup.map (fun _ _ h => pureFVar_inj h) List.nodup_range'

theorem mem_blockIds {k n : Nat} {x : FVarId} (h : x ∈ blockIds k n) : ∃ j, x = pureFVar j ∧ k ≤ j ∧ j < k + n := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have := List.mem_range'_1.1 hj
  exact ⟨j, rfl, this.1, this.2⟩

theorem lookup_mem {a : Name} {v : FVarId} : ∀ {l : List (Name × FVarId)}, Erasure.AssocMap.lookup a l = some v → (a, v) ∈ l
  | (k, w) :: l, h => by
    simp only [Erasure.AssocMap.lookup] at h
    split at h
    · rename_i hk
      cases h
      rw [beq_iff_eq.1 hk]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_of_mem {a : Name} {v : FVarId} : ∀ {l : List (Name × FVarId)}, (l.map (·.1)).Nodup → (a, v) ∈ l →
    Erasure.AssocMap.lookup a l = some v
  | (k, w) :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [Erasure.AssocMap.lookup]
    rcases List.mem_cons.1 h with h | h
    · cases h
      simp
    · have hk : ¬ (k == a) = true := fun hk => hn.1 (beq_iff_eq.1 hk ▸ List.mem_map_of_mem h)
      rw [ite_eq_right hk]
      exact lookup_of_mem hn.2 h

theorem ofList_get? (a : Name) (l : List (Name × FVarId)) :
    (Erasure.AssocMap.ofList l)[a]? = Erasure.AssocMap.lookup a l.reverse := by
  rw [← Erasure.AssocMap.get?_eq_getElem?, Erasure.AssocMap.ofList, Erasure.AssocMap.lookup_foldl_insert]
  cases Erasure.AssocMap.lookup a l.reverse <;> rfl

/-- A binding of the fix variables of a block is one of its pairs. -/
theorem ofList_mem {a : Name} {v : FVarId} {l : List (Name × FVarId)} (h : (Erasure.AssocMap.ofList l)[a]? = some v) : (a, v) ∈ l := by
  rw [ofList_get?] at h
  exact List.mem_reverse.1 (lookup_mem h)

theorem ofList_of_mem {a : Name} {v : FVarId} {l : List (Name × FVarId)} (hn : (l.map (·.1)).Nodup) (h : (a, v) ∈ l) :
    (Erasure.AssocMap.ofList l)[a]? = some v := by
  rw [ofList_get?]
  exact lookup_of_mem (by rw [List.map_reverse]; exact List.nodup_reverse.2 hn) (List.mem_reverse.2 h)

theorem getElem!_of_get? {α β : Type} [BEq α] [Inhabited β] {m : Erasure.AssocMap α β} {a : α} {v : β} (h : m[a]? = some v) :
    m[a]! = v := by
  rw [← Erasure.AssocMap.get?_eq_getElem?] at h
  simp only [getElem!, h]

theorem map_fst_zip'{α β : Type} : ∀ {l : List α} {l' : List β}, l.length = l'.length → (l.zip l').map (·.1) = l
  | [], _, _ => rfl
  | a :: l, b :: l', h => by
    simp only [List.zip_cons_cons, List.map_cons, map_fst_zip' (Nat.succ.inj h)]

/-- The fix variable of the member at place `i`. -/
theorem ofList_zip {names : List Name} {ids : List FVarId} (hn : names.Nodup) (hl : names.length = ids.length) {i : Nat} {a : Name}
    {v : FVarId} (ha : names[i]? = some a) (hv : ids[i]? = some v) :
    (Erasure.AssocMap.ofList (names.zip ids))[a]? = some v :=
  ofList_of_mem (by rw [map_fst_zip' hl]; exact hn) (List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨ha, hv⟩))

/-! ## The parts of the run -/

section
variable {pc : PureCtx} {tc : TravCtx}

theorem freshIds_run {st : ErasureState} : ∀ (l : List Name) (k : Nat),
    (l.mapM (fun _ => (liftM (Backend.freshFVarId (m := PureM)) : EraseT PureM FVarId))).runPure st tc pc ⟨k⟩ =
      .ok ((blockIds k l.length, st), ⟨k + l.length⟩)
  | [], k => rfl
  | _ :: l, k => by
    rw [List.mapM_cons, runPure_bind]
    show ((l.mapM (fun _ => (liftM (Backend.freshFVarId (m := PureM)) : EraseT PureM FVarId))) >>=
      fun r => pure (pureFVar k :: r)).runPure st tc pc ⟨k + 1⟩ = _
    rw [runPure_bind, freshIds_run l (k + 1)]
    show Except.ok ((pureFVar k :: blockIds (k + 1) l.length, st), (⟨k + 1 + l.length⟩ : PureState)) = _
    rw [List.length_cons, show k + 1 + l.length = k + (l.length + 1) by omega]
    rfl

theorem mkDef_loop {st : ErasureState} {ps : PureState} {F : Name × Nat → LBTerm → EraseT PureM (ForInStep LBTerm)}
    (hF : ∀ x b, (F x b).runPure st tc pc ps = .ok ((.yield (toBvar ((tc.fixvars.get!)[x.1]!) x.2 b), st), ps)) :
    ∀ (l : List Name) (k : Nat) (b : LBTerm), (forIn (l.zipIdx k) b F).runPure st tc pc ps =
      .ok ((absFixAt (l.map fun n => (tc.fixvars.get!)[n]!) k b, st), ps)
  | [], _, _ => rfl
  | n :: l, k, b => by
    rw [List.zipIdx_cons, List.forIn_cons, runPure_bind, hF, ok_bind']
    exact mkDef_loop hF l (k + 1) _

/-- `mkDef` in a block: the fix variables of the members become bound. -/
theorem mkDef_block {st : ErasureState} {ps : PureState} {names : List Name} {ids : List FVarId} (n : Name) (t : LBTerm)
    (h : tc.fixvars = some (Erasure.AssocMap.ofList (names.zip ids))) (hn : names.Nodup) (hl : names.length = ids.length) :
    (mkDef (m := PureM) n names t).runPure st tc pc ps = .ok ((⟨fixDefName n, absFix ids t, 0⟩, st), ps) := by
  have hids : (names.map fun n => (tc.fixvars.get!)[n]!) = ids := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    cases ha : names[i]? with
    | none => rw [List.getElem?_eq_none (by rw [← hl]; exact List.getElem?_eq_none_iff.1 ha)]; rfl
    | some a =>
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 ha
      have hv : ids[i]? = some ids[i] := List.getElem?_eq_getElem (hl ▸ hi)
      have hg := ofList_zip hn hl ha hv
      rw [hv, h, Option.map_some, Option.get!_some]
      rw [getElem!_of_get? hg]
  rw [mkDef, runPure_bind, mkDef_loop (fun _ _ => rfl) names.reverse 0 t, ok_bind', List.map_reverse, hids]
  rfl

/-- The runs of `visitExpr` on the pre-definitions of the members of a block, one after the other. -/
inductive MembersRun (pc : PureCtx) (fuel : Nat) (tcs : Name → TravCtx) :
    List (Name × Lean.Expr) → ErasureState → PureState → List LBTerm → ErasureState → PureState → Prop
  | nil {st ps} : MembersRun pc fuel tcs List.nil st ps List.nil st ps
  | cons {g p l st ps t st₁ ps₁ ts st' ps'} :
      (visitExpr (m := PureM) fuel p).runPure st (tcs g) pc ps = .ok ((t, st₁), ps₁) →
      MembersRun pc fuel tcs l st₁ ps₁ ts st' ps' → MembersRun pc fuel tcs ((g, p) :: l) st ps (t :: ts) st' ps'

theorem MembersRun.length {fuel : Nat} {tcs : Name → TravCtx} {l : List (Name × Lean.Expr)} {st st' : ErasureState}
    {ps ps' : PureState} {ts : List LBTerm} (h : MembersRun pc fuel tcs l st ps ts st' ps') : ts.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The definitions of the fixpoint of a block with the fix variables `ids` and the erased bodies `ts`. -/
def blockDefs (ids : List FVarId) (l : List (Name × Lean.Expr)) (ts : List LBTerm) : List (@FixDef LBTerm) :=
  List.zipWith (fun g t => ⟨fixDefName g.1, absFix ids t, 0⟩) l ts

/-- A loop whose steps each erase one member is `MembersRun`. -/
theorem mapM_members {fuel : Nat} {tcs : Name → TravCtx} {ids : List FVarId} {H : Name → Lean.Expr → Prop}
    {F : Name → EraseT PureM (@FixDef LBTerm)} : ∀ (l : List Name),
    (∀ g ∈ l, ∀ st ps r st' ps', (F g).runPure st tc pc ps = .ok ((r, st'), ps') → ∃ p t, H g p ∧
      (visitExpr (m := PureM) fuel p).runPure st (tcs g) pc ps = .ok ((t, st'), ps') ∧ r = ⟨fixDefName g, absFix ids t, 0⟩) →
    ∀ {st ps r st' ps'}, (l.mapM F).runPure st tc pc ps = .ok ((r, st'), ps') →
      ∃ ds ts, ds.map (·.1) = l ∧ (∀ x ∈ ds, H x.1 x.2) ∧ MembersRun pc fuel tcs ds st ps ts st' ps' ∧ r = blockDefs ids ds ts
  | [], _, st, ps, r, st', ps', h => by
    cases h
    exact ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil, .nil, rfl⟩
  | g :: l, hF, st, ps, r, st', ps', h => by
    rw [List.mapM_cons, runPure_bind] at h
    obtain ⟨⟨⟨r₁, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
    rw [runPure_bind] at h
    obtain ⟨⟨⟨rs, st₂⟩, ps₂⟩, h2, h⟩ := OracleWhnf.ok_of_bind h
    cases h
    obtain ⟨p, t, hH, hv, rfl⟩ := hF g (List.mem_cons_self ..) _ _ _ _ _ h1
    obtain ⟨ds, ts, rfl, hds, hm, rfl⟩ := mapM_members l (fun g' hg' => hF g' (List.mem_cons_of_mem _ hg')) h2
    refine ⟨(g, p) :: ds, t :: ts, rfl, fun x hx => ?_, .cons hv hm, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hH
    · exact hds x hx

/-- The members registered, each with the fixpoint at its index. -/
def regBlock (defs : List (@FixDef LBTerm)) : List (Name × Nat) → ErasureState → ErasureState
  | [], st => st
  | x :: l, st => regBlock defs l (regConst x.1 (.fix defs x.2) st)

theorem SameRegs.trans {s₁ s₂ s₃ : ErasureState} (h : SameRegs s₁ s₂) (h' : SameRegs s₂ s₃) : SameRegs s₁ s₃ :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3⟩

theorem SameRegs.regBlock {defs : List (@FixDef LBTerm)} : ∀ (l : List (Name × Nat)) {s s' : ErasureState}, SameRegs s s' →
    SameRegs (regBlock defs l s) (regBlock defs l s')
  | [], _, _, h => h
  | x :: l, s, s', h => by
    refine SameRegs.regBlock l ⟨?_, h.2, ?_⟩
    · show s.constants.insert _ _ = s'.constants.insert _ _
      rw [h.1]
    · show _ :: s.gdecls = _ :: s'.gdecls
      rw [h.3]

theorem regBlock_loop {defs : List (@FixDef LBTerm)} {F : Name × Nat → PUnit → EraseT PureM (ForInStep PUnit)}
    (hF : ∀ x u st ps r st' ps', (F x u).runPure st tc pc ps = .ok ((r, st'), ps') →
      r = .yield ⟨⟩ ∧ SameRegs st' (regConst x.1 (.fix defs x.2) st) ∧ ps' = ps) :
    ∀ (l : List (Name × Nat)) {st ps u st' ps'}, (forIn l PUnit.unit F).runPure st tc pc ps = .ok ((u, st'), ps') →
      SameRegs st' (regBlock defs l st) ∧ ps' = ps
  | [], st, ps, u, st', ps', h => by cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  | x :: l, st, ps, u, st', ps', h => by
    rw [List.forIn_cons, runPure_bind] at h
    obtain ⟨⟨⟨r, st₁⟩, ps₁⟩, h1, hr⟩ := OracleWhnf.ok_of_bind h
    clear h
    obtain ⟨rfl, hs, rfl⟩ := hF _ _ _ _ _ _ _ h1
    obtain ⟨h2, h3⟩ := regBlock_loop hF l hr
    exact ⟨h2.trans (hs.regBlock l), h3⟩

end

/-! ## The run -/

section
variable {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

theorem preDef?_isLambda {ci : ConstantInfo} {p : Lean.Expr} (hp : preDef? view cfg ci = some p) : p.isLambda = true := by
  cases ci with
  | defnInfo d =>
    simp only [preDef?] at hp
    split at hp
    · split at hp
      · rename_i hcond
        cases hp
        simp only [Bool.and_eq_true] at hcond
        exact hcond.2
      · cases hp
    · cases hp
  | _ => simp [preDef?] at hp

theorem declView_value! {ci : ConstantInfo} {p : Lean.Expr} (hp : preDef? view cfg ci = some p) :
    (declView view cfg ci).value! (allowOpaque := true) = p := by
  cases ci with
  | defnInfo d => unfold declView; rw [hp]; rfl
  | _ => simp [preDef?] at hp

/-- **The run of `visitMutual` on a block that does not have exactly one member.** -/
theorem visitMutual_block {fuel : Nat} {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hlen : ci.all.length ≠ 1) (hnd : ci.all.Nodup)
    (hmem : ∀ g ∈ ci.all, ∀ cg, findDecl decls g = some cg → ∃ p, preDef? view cfg cg = some p)
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} (hcfg : tc.config = cfg)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps')) :
    ∃ ds ts st₂, ds.map (·.1) = ci.all ∧
      (∀ x ∈ ds, ∃ cg, findDecl decls x.1 = some cg ∧ preDef? view cfg cg = some x.2) ∧
      MembersRun ⟨decls, view⟩ fuel (fun g =>
        { tc with fixvars := some (Erasure.AssocMap.ofList (ci.all.zip (blockIds ps.next ci.all.length))), decl := g })
        ds st ⟨ps.next + ci.all.length⟩ ts st₂ ps' ∧
      SameRegs st' (regBlock (blockDefs (blockIds ps.next ci.all.length) ds ts) ci.all.zipIdx st₂) := by
  obtain ⟨hname₁, hall₁⟩ := declView_name_all view cfg ci
  have hname : ci.name = c := (findDecl_eq_some hci).2
  have hrem : ∀ l : List Name, l.map (remove_unsafe_rec (m := PureM)) = l := fun l =>
    (List.map_congr_left fun n _ => show remove_unsafe_rec (m := PureM) n = n from rfl).trans (List.map_id' l)
  have hdecl : ∀ (n : Name) (s : ErasureState) (tc' : TravCtx) (q : PureState), tc'.config = cfg →
      (liftM (Backend.declInfo? (m := PureM) tc'.config n) : EraseT PureM _).runPure s tc' ⟨decls, view⟩ q =
        .ok (((findDecl decls n).map (declView view cfg), s), q) := by
    intro n s tc' q h
    show Except.ok (((findConst decls n).map (declView view tc'.config), s), q) = _
    rw [h]
    rfl
  rw [visitMutual, runPure_read_bind, runPure_bind, hdecl c _ _ _ hcfg, hci, ok_bind'] at hrun
  dsimp only [Option.map_some] at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some (declView view cfg ci))
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((declView view cfg ci, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure
    st tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure
    st tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  have hl : ((declView view cfg ci).all.length == 1) = false := by rw [hall₁]; exact beq_eq_false_iff_ne.2 hlen
  simp only [hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
  rw [hall₁, hrem] at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨ids, s0⟩, p0⟩, hids, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hids' := hids.symm.trans (freshIds_run (pc := ⟨decls, view⟩) (tc := tc) (st := st) ci.all ps.next)
  cases hids'
  dsimp only at hrun
  rw [runPure_withReader, runPure_bind] at hrun
  obtain ⟨⟨⟨defs, st₂⟩, ps₂⟩, hdefs, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨ds, ts, hds, hH, hm, rfl⟩ := mapM_members (pc := ⟨decls, view⟩) (fuel := fuel)
    (tcs := fun g => { tc with fixvars := some (Erasure.AssocMap.ofList (ci.all.zip (blockIds ps.next ci.all.length))), decl := g })
    (ids := blockIds ps.next ci.all.length)
    (H := fun g p => ∃ cg, findDecl decls g = some cg ∧ preDef? view cfg cg = some p) ci.all (fun g hg s q r s' q' hF => by
      obtain ⟨cg, hcg, hF⟩ : ∃ cg, findDecl decls g = some cg ∧ (do
          let t ← withReader (fun env : TravCtx => { env with decl := remove_unsafe_rec (m := PureM) g }) do
            visitExpr (m := PureM) fuel
              (← Backend.prepare (m := PureM) (← read).config ((declView view cfg cg).value! (allowOpaque := true)))
          let t ← etaFixBody (m := PureM) g (declView view cfg cg).type ((declView view cfg cg).value! (allowOpaque := true)) t
          mkDef (m := PureM) (remove_unsafe_rec (m := PureM) g) ci.all t : EraseT PureM (@FixDef LBTerm)).runPure s
            { tc with fixvars := some (Erasure.AssocMap.ofList (ci.all.zip (blockIds ps.next ci.all.length))) }
            ⟨decls, view⟩ q = .ok ((r, s'), q') := by
        split at hF
        · rename_i hgn
          exact ⟨ci, by rw [beq_iff_eq.1 hgn, hname₁, hname]; exact hci, hF⟩
        · rw [runPure_bind] at hF
          obtain ⟨⟨⟨ci₂, s2⟩, p2⟩, hci₂, hF⟩ := OracleWhnf.ok_of_bind hF
          unfold getDeclInfo at hci₂
          rw [runPure_read_bind, runPure_bind, hdecl g s
            { tc with fixvars := some (Erasure.AssocMap.ofList (ci.all.zip (blockIds ps.next ci.all.length))) } q hcfg, ok_bind'] at hci₂
          cases hfd : findDecl decls g with
          | none => rw [hfd] at hci₂; cases hci₂
          | some cg => rw [hfd] at hci₂; cases hci₂; exact ⟨cg, rfl, hF⟩
      obtain ⟨p, hp⟩ := hmem g hg cg hcg
      rw [runPure_bind] at hF
      obtain ⟨⟨⟨t, s3⟩, p3⟩, hW, hF⟩ := OracleWhnf.ok_of_bind hF
      rw [runPure_withReader, runPure_read_bind, runPure_bind] at hW
      obtain ⟨⟨⟨v₁, s₁⟩, p₁⟩, hpr, hW⟩ := OracleWhnf.ok_of_bind hW
      cases hpr
      rw [declView_value! hp] at hW
      rw [runPure_bind, etaFixBody_of_isLambda (by rw [declView_value! hp]; exact preDef?_isLambda hp), ok_bind'] at hF
      dsimp only at hF
      have hk := hF.symm.trans (mkDef_block (pc := ⟨decls, view⟩) (st := s3) (ps := p3) g t rfl hnd (length_blockIds _ _).symm)
      cases hk
      exact ⟨p, t, ⟨cg, hcg, hp⟩, hW, rfl⟩) hdefs
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨u0, s6⟩, p6⟩, hloop, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  obtain ⟨h1, rfl⟩ := regBlock_loop (pc := ⟨decls, view⟩)
    (defs := blockDefs (blockIds ps.next ci.all.length) ds ts) (fun x u s q r s' q' hF => by
      cases hF
      exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩) ci.all.zipIdx hloop
  exact ⟨ds, ts, st₂, hds, hH, hm, h1⟩

end

end EraseProof.Machine.Iface4
