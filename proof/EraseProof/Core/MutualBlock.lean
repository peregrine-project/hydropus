import EraseProof.Core.BlockMembers

/-!
# The step of the traversal at a block of several functions

`visitMutual` erases the compiled pre-definitions of the members of a block in a context in which every member is a fix variable, and
registers each member with the same λ□ fixpoint at its own index.

* `CoreEnv.blockOf`: the block of a definition with a compiled pre-definition, from `PreDefsB`.
* `membersRun_ok`: each run erases the pre-definition of its member, keeps the state invariant and registers no member.
* `stateOpen_regBlock`: the registration of the members one after the other keeps `StateOKOpen`.
* `visitMutual_block_step`: the step at a block of several functions. `visitMutual_step`: the step of `visitMutual`.

Counterpart: the `tFix` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), and MetaRocq's `erase_global_deps`
(`MR E/ErasureFunction.v:1602`). The machine relation has the same step (`Machine/Iface9/MutualBlockA.lean`).
-/

open Lean Erasure
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof

namespace Steps

open TravFrame StateLemmas EraseProof.Machine.Iface4

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lenv : GlobalDeclarations}

theorem erasesDeps_absFixAt : ∀ (ys : List FVarId) (k : Nat) {b : LBTerm}, ErasesDeps E B σ lenv b →
    ErasesDeps E B σ lenv (absFixAt ys k b)
  | [], _, _, h => h
  | _ :: ys, k, _, h => erasesDeps_absFixAt ys (k + 1) (ErasesDeps.toBvar h k)

/-- **The entry of a member of a block erases its declaration.** -/
theorem erasesDecl_block {lvls : List Name} {d : DefinitionVal} (hlv : d.levelParams = lvls)
    {ms : List (FixMember ζ lvls.length)} {i : Nat} {m : FixMember ζ lvls.length} {pre : Lean.Expr}
    (hax : σ.axiomatized (.defnInfo d) = false) (hp : σ.recPre? (.defnInfo d) = some pre)
    (hB : FixBlockC E B lvls σ lvls (lvls.map .param) ms) (hm : ms[i]? = some m) (hn : m.name = d.name)
    (hb : ∀ m' ∈ ms, Erases E B lvls σ .nil (fixCtx ms) m'.pre m'.b)
    (hcl : closedn 0 (.fix (fixDefs ms) i) = true) (hfv : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false) :
    ErasesDecl E B σ (.defnInfo d) ⟨some (.fix (fixDefs ms) i)⟩ := by
  subst hlv
  unfold ErasesDecl
  exact .inr (.inr ⟨hax, pre, ms, i, m, hp, rfl, hB, hm, hn, hb, hcl, hfv⟩)

/-- **The registration of the members of a block, one after the other, keeps `StateOKOpen`.** -/
theorem stateOpen_regBlock (hinj : KernameInj σ.decls) {defs : List (@FixDef LBTerm)}
    (hcl : ∀ i, closedn 0 (.fix defs i) = true ∧ ∀ y, hasFVar y (.fix defs i) = false) :
    ∀ (l : List (Name × Nat)) {st : ErasureState}, StateOKOpen E B σ st → (l.map (·.1)).Nodup →
      (∀ x ∈ l, KnNotBlock σ x.1 ∧ st.constants[x.1]? = none ∧
        ∃ ci, findDecl σ.decls x.1 = some ci ∧ ErasesDecl E B σ ci ⟨some (.fix defs x.2)⟩) →
      (∀ d ∈ defs, ErasesDeps E B σ st.gdecls d.body) →
      StateOKOpen E B σ (regBlock defs l st) ∧ LenvExt st.gdecls (regBlock defs l st).gdecls
  | [], _, h, _, _, _ => ⟨h, LenvExt.refl⟩
  | x :: l, st, h, hn, hx, hd => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2, ci, h4, h5⟩ := hx x (List.mem_cons_self ..)
    obtain ⟨h6, h7⟩ := StateOKOpen.register h hinj h4 h1 h2 h5 fun b hb => by
      cases hb
      exact ⟨.fix hd, hcl x.2⟩
    have hx' : ∀ y ∈ l, KnNotBlock σ y.1 ∧ (regConst x.1 (.fix defs x.2) st).constants[y.1]? = none ∧
        ∃ ci, findDecl σ.decls y.1 = some ci ∧ ErasesDecl E B σ ci ⟨some (.fix defs y.2)⟩ := by
      intro y hy
      obtain ⟨k1, k2, k4⟩ := hx y (List.mem_cons_of_mem _ hy)
      refine ⟨k1, ?_, k4⟩
      have hne : x.1 ≠ y.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hy)
      show (st.constants.insert x.1 (toKername x.1))[y.1]? = none
      rw [Erasure.AssocMap.getElem?_insert, show (x.1 == y.1) = false from beq_eq_false_iff_ne.2 hne]
      exact k2
    obtain ⟨h8, h9⟩ := stateOpen_regBlock hinj hcl l (st := regConst x.1 (.fix defs x.2) st) h6 hn.2 hx'
      fun d hd' => ErasesDeps.ext h7 (hd d hd')
    exact ⟨h8, LenvExt.trans h7 h9⟩

/-- After the registration of a whole block the clause on blocks holds. -/
theorem blocksWhole_regBlock {st : ErasureState} {all : List Name} {defs : List (@FixDef LBTerm)}
    (h : BlocksWhole σ st) (hall : ∀ g ∈ all, ∃ d, findDecl σ.decls g = some (.defnInfo d) ∧ d.all = all) :
    BlocksWhole σ (regBlock defs all.zipIdx st) := by
  intro c d hr hd hax hl g hg
  have e : (all.zipIdx).map (·.1) = all := List.zipIdx_map_fst 0 all
  rw [regBlock_isSome, e] at hr ⊢
  rcases hr with hr | hr
  · obtain ⟨d', hd', ha⟩ := hall c hr
    rw [hd] at hd'
    cases hd'
    exact .inl (ha ▸ hg)
  · exact .inr (h c d hr hd hax hl g hg)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The block of a definition with a compiled pre-definition**, from `PreDefsB` and a closure that has the members of its
blocks. -/
theorem CoreEnv.blockOf (hG : CoreEnv E B P decls view cfg) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) {p : Lean.Expr} (hp : preDef? view cfg ci = some p)
    (hlen : ci.all.length ≠ 1) : c ∈ ci.all ∧ BlockOf view cfg decls ci.all ci.levelParams := by
  obtain ⟨hm, hn⟩ := findDecl_eq_some hci
  obtain ⟨h1, h2, P₁, P₀, hP, hmem, -⟩ := hG.pre.pre _ (findDecl_eq_some (hG.sub _ hm)).1 _ hp
  have key : ∀ g ∈ ci.all, ∃ d p, findDecl decls g = some (.defnInfo d) ∧ d.all = ci.all ∧
      d.levelParams = ci.levelParams ∧ preDef? view cfg (.defnInfo d) = some p := by
    intro g hg
    obtain ⟨d, hd, hall, hlv, hpd⟩ := hmem g hg
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.1 hpd
    obtain ⟨cg, hcg⟩ := Option.isSome_iff_exists.1 ((hG.deps _ hm).2.1 g hg)
    have hPg : findDecl P g = some (.defnInfo d) := by
      unfold findDecl at hd ⊢
      rw [hP, List.find?_append, hd]
      rfl
    have := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcg
    rw [hPg] at this
    cases this
    exact ⟨d, pg, hcg, hall, hlv, hpg⟩
  have key₂ : ∀ g ∈ ci.all, (evalEnvOf view cfg decls).casesOn? g = none ∧ (evalEnvOf view cfg decls).isAtom g = false := by
    intro g hg
    obtain ⟨d, -, hd, ha, -, -⟩ := key g hg
    rw [show (evalEnvOf view cfg decls).casesOn? g = (evalEnvOf view cfg P).casesOn? g from
        Machine.ExtA.casesOn?_agreeA hG.sub hG.deps (by rw [hd]; rfl) _ _,
      show (evalEnvOf view cfg decls).isAtom g = (evalEnvOf view cfg P).isAtom g from
        Machine.ExtA.isAtom_agreeA hG.sub hG.deps (by rw [hd]; rfl)]
    obtain ⟨hm', hn'⟩ := findDecl_eq_some hd
    rcases hG.pre.cases d (findDecl_eq_some (hG.sub _ hm')).1 with h | h
    · exact absurd (ha ▸ h) hlen
    · rwa [show d.name = g from hn'] at h
  exact ⟨hn ▸ h1, hlen, h2, key, fun g hg => (key₂ g hg).1, fun g hg => (key₂ g hg).2⟩

/-- A member of a block is no recognized `casesOn`. -/
theorem BlockOf.casesInfo {all lvls : List Name} (hB : BlockOf view cfg decls all lvls) {g : Name} (hg : g ∈ all) : casesInfo? decls g = none := by
  have h := hB.cases g hg
  cases h1 : casesInfo? decls g with
  | none => rfl
  | some ci =>
    obtain ⟨T, d, I, R, -, hci, -, hI, -⟩ := Extend.casesInfo?_reads h1
    unfold EvalEnv.casesOn? at h
    dsimp only [evalEnvOf] at h
    rw [h1] at h
    dsimp only at h
    rw [hci, hI] at h
    cases h

/-- What the traversal needs of the pre-definition `p` of a member of the block `all`, at the level parameters `lvls`. The last clause:
a closed scope that holds no member has the other constants of `p`. -/
structure PreFacts (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (all lvls : List Name) (p : Lean.Expr) : Prop where
  closed : FVarsIn (fun _ => False) p
  mf : MachineFree cfg p
  np : NatPlain cfg p
  rs : RecShaped cfg decls p
  consts : ConstsIn (fun c => (findDecl decls c).isSome) p
  at_ : ∀ g ∈ all, ConstAt g (lvls.map .param) p
  tr : ∃ t T : Metalean.Expr ζ lvls.length 0, TrM E B lvls .nil List.nil p t ∧ E[.nil] ⊢ t : T
  r6 : ∀ d, nameOccurs d p = true → Route6Ok view decls d
  scope : ∃ S', ClosedScope (evalEnvOf view cfg decls) S' ∧ (∀ d, S' d → Route6Ok view decls d) ∧
    (∀ d, nameOccurs d p = true → d ∈ all ∨ S' d) ∧ ∀ g ∈ all, ¬ S' g

theorem preFacts_of (hG : CoreEnv E B P decls view cfg) {all lvls : List Name} (hB : BlockOf view cfg decls all lvls) {g : Name}
    (hg : g ∈ all) {cg : ConstantInfo} {p : Lean.Expr} (hcg : findDecl decls g = some cg) (hp : preDef? view cfg cg = some p) :
    PreFacts E B view cfg decls all lvls p := by
  obtain ⟨d, -, hd, ha, hl, -⟩ := hB.mem g hg
  rw [hcg] at hd
  cases hd
  obtain ⟨hm, hn⟩ := findDecl_eq_some hcg
  have hcs := BlockOf.casesInfo hB hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG.preRead _ hm p hp (by simp [EvalEnv.casesOn?, hn, hcs])
  have hsc := hG.preScope hcg hp hcs
  obtain ⟨-, -, -, -, -, -, -, hat, t, T, ht, -, hT⟩ := hG.pre.pre _ (findDecl_eq_some (hG.sub _ hm)).1 _ hp
  subst hl
  subst ha
  have h6 : ∀ x, nameOccurs x p = true → Route6Ok view decls x := hG.r6 _ hm p
    (by unfold readValue?; rw [show (evalEnvOf view cfg decls).recPre? (.defnInfo d) = some p from hp]) rfl (hn ▸ hcs)
  exact ⟨h2, h3, h4, h5, h1, hat, ⟨t, T, ht, hT⟩, h6, hsc⟩

/-- **Each run erases the pre-definition of its member**, in the locals `Δ` in which the names of `m` are fix variables, and registers
no member of the block. -/
theorem membersRun_ok (hG : CoreEnv E B P decls view cfg) {fuel : Nat} (ih : StepIH E B view cfg decls fuel)
    {all lvls : List Name} {Δ : MLCtx ζ lvls.length 0} {m : Erasure.AssocMap Name FVarId}
    (hnobv : ∀ i, Δ.findB i = none)
    (hfix : ∀ c y, m[c]? = some y → c ∈ all ∧ (∀ b, B c = some b → b.isSpecial = false) ∧
      ∃ t, TrM E B lvls .nil Δ (.const c (lvls.map .param)) t ∧ Δ.findFix y = some t)
    (hcov : ∀ g ∈ all, (m[g]?).isSome = true)
    {tcs : Name → TravCtx} (hcfg : ∀ g, (tcs g).config = cfg) (hfv : ∀ g, (tcs g).fixvars = some m)
    {S : Name → Prop} (hS : ScopeOK view cfg decls S)
    {ds : List (Name × Lean.Expr)} {st st' : ErasureState} {ps ps' : PureState} {ts : List LBTerm}
    (hrun : MembersRun ⟨decls, view⟩ fuel tcs ds st ps ts st' ps')
    (hds : ∀ x ∈ ds, PreFacts E B view cfg decls all lvls x.2)
    (hocc : ∀ x ∈ ds, ∀ d, nameOccurs d x.2 = true → d ∈ all ∨ S d)
    (hfresh : ∀ k, ps.next ≤ k → Δ.findF (pureFVar k) = none)
    (hok : StateOK E B (evalEnvOf view cfg decls) st) :
    List.Forall₂ (fun x t => Erases E B lvls (evalEnvOf view cfg decls) .nil Δ x.2 t ∧
        ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls t ∧ PreFacts E B view cfg decls all lvls x.2) ds ts ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' ∧
      ∀ g ∈ all, st.constants[g]? = none → st'.constants[g]? = none := by
  induction hrun with
  | nil => exact ⟨.nil, Grows.refl hok, fun _ _ h => h⟩
  | @cons g p l st ps t st₁ ps₁ ts st' ps' h1 _ ih' =>
    have hpf := hds (g, p) (List.mem_cons_self ..)
    obtain ⟨tp, T, htr, hT⟩ := hpf.tr
    have h1' : (visitExpr (m := PureM) fuel p).runPure st { tcs g with locals := List.nil } ⟨decls, view⟩ ps =
        .ok ((t, st₁), ps₁) := by
      rw [← h1]
      exact (visit_agree (S := fun _ => False) (pc := ⟨decls, view⟩) (tc := tcs g)
        (ls₁ := (tcs g).locals) (ls₂ := List.nil) hG.closed (by rw [hcfg g]; exact hpf.mf) (by rw [hcfg g]; exact hG.mfdV)
        hG.blk hG.idx (by rw [hcfg g]; exact hG.declsPre) (fun _ h => h.elim) (fun _ h => h.elim) hpf.closed).symm
    have hbind : ∀ (c : Name), ((tcs g).fixvars.bind fun m' : Erasure.AssocMap Name FVarId => m'[c]?) = m[c]? := by
      intro c
      rw [hfv g]
      rfl
    have hctx : CtxOK E B lvls (.nil : Metalean.Ctx ζ lvls.length 0 0) Δ cfg { tcs g with locals := List.nil } ps :=
      ⟨.nil, fun _ h => (nomatch h), hnobv, hfresh, fun c y h => (hfix c y ((hbind c).symm.trans h)).2, hcfg g⟩
    have hin : ∀ {S₀ : Name → Prop}, (∀ d, nameOccurs d p = true → d ∈ all ∨ S₀ d) → ∀ d us, OccursAt d us p →
        InScope { tcs g with locals := List.nil } lvls S₀ d us := by
      intro S₀ h d us ho
      refine ⟨fun hn => ?_, fun hs => ?_⟩
      · rcases h d ho.nameOccurs with h' | h'
        · have h2 := hcov d h'
          rw [← hbind d] at h2
          rw [show ((tcs g).fixvars.bind fun m' : Erasure.AssocMap Name FVarId => m'[d]?) = none from hn] at h2
          cases h2
        · exact h'
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
        exact ConstAt.occursAt (hpf.at_ d (hfix d y ((hbind d).symm.trans hy)).1) ho
    have htr' : TrM E B lvls .nil Δ p tp := htr.mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    obtain ⟨her, hdeps, hgr⟩ := ih.expr fuel (Nat.le_refl _) p hctx hS (hin (hocc (g, p) (List.mem_cons_self ..))) hpf.mf hpf.np
      hpf.rs hok htr' ⟨T, hT⟩ h1'
    obtain ⟨S', hS', h6', hoS', hnS'⟩ := hpf.scope
    obtain ⟨-, -, hgr'⟩ := ih.expr fuel (Nat.le_refl _) p hctx (hS'.scopeOK h6') (hin hoS') hpf.mf hpf.np hpf.rs hok htr' ⟨T, hT⟩ h1'
    have hnew : ∀ g ∈ all, st.constants[g]? = none → st₁.constants[g]? = none := fun g hg h => by
      cases h2 : st₁.constants[g]? with
      | none => rfl
      | some kn => exact (hnS' g hg (hgr'.scope g kn h h2 S' hS' fun _ h => h)).elim
    obtain ⟨hF, hgr₂, hnew₂⟩ := ih' (fun x hx => hds x (List.mem_cons_of_mem _ hx)) (fun x hx => hocc x (List.mem_cons_of_mem _ hx))
      (fun k hk => hfresh k (Nat.le_trans hgr.next hk)) hgr.inv
    exact ⟨.cons ⟨her, ErasesDeps.ext hgr₂.ext hdeps, hpf⟩ hF, Grows.trans hgr hgr₂, fun g hg h => hnew₂ g hg (hnew g hg h)⟩

/-- **The step of the traversal at a block of several definitions**: every member is registered with the erasure of its declaration.
Counterpart: the `tFix` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitMutual_block_step (hG : CoreEnv E B P decls view cfg) {fuel : Nat} (ih : StepIH E B view cfg decls fuel)
    {c : Name} {ci : ConstantInfo} {p : Lean.Expr} {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    (hS : S c) (hcfg : tc.config = cfg) (hci : findDecl decls c = some ci) (hp : preDef? view cfg ci = some p)
    (hlen : ci.all.length ≠ 1) (hok : StateOK E B (evalEnvOf view cfg decls) st) (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps')) :
    Grows E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ ∃ kn, st'.constants[c]? = some kn := by
  obtain ⟨hc, hB⟩ := hG.blockOf hci hp hlen
  obtain ⟨ds, ts, st₂, hds, hdp, hm, hs⟩ := visitMutual_block hci hlen hB.nodup (fun g hg cg hcg => by
    obtain ⟨d, q, hd, -, -, hq⟩ := hB.mem g hg
    rw [hcg] at hd
    cases hd
    exact ⟨q, hq⟩) hcfg hrun
  generalize ci.all = all at *
  generalize ci.levelParams = lvls at *
  have hdsa : ∀ x ∈ ds, x.1 ∈ all := fun x hx => hds ▸ List.mem_map_of_mem hx
  -- the translations of the constants
  have htf : ∀ g, ∃ t : Metalean.Expr ζ lvls.length 0, g ∈ all →
      TrM E B lvls .nil List.nil (.const g (lvls.map .param)) t := by
    intro g
    by_cases hg : g ∈ all
    · obtain ⟨d, -, hd, -, hl, -⟩ := hB.mem g hg
      have hdP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hd
      obtain ⟨-, -, -, t, -, ht, -⟩ := ProgEnv.lookup hG.prog hG.wf hdP
      have hn : (ConstantInfo.defnInfo d).name = g := (findDecl_eq_some hd).2
      rw [hn] at ht
      subst hl
      exact ⟨t, fun _ => ht⟩
    · exact ⟨.sort .zero, fun h => absurd h hg⟩
  choose tf htf using htf
  have hspec : ∀ g ∈ all, ∀ b, B g = some b → b.isSpecial = false := by
    intro g hg b hb
    obtain ⟨d, -, hd, -⟩ := hB.mem g hg
    obtain ⟨η, hη, -⟩ := ProgEnv.lookup_def hG.prog (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hd)
    rw [hη] at hb
    cases hb
    rfl
  have hlds : ds.length = all.length := by rw [← hds, List.length_map]
  have hl1 : (blockIds ps.next all.length).length = ds.length := (length_blockIds _ _).trans hlds.symm
  have hl2 : ts.length = ds.length := hm.length
  -- the members
  generalize hms : blockMembers tf (blockIds ps.next all.length) ds ts = ms
  have hnames : ms.map (·.name) = all := by rw [← hms, blockMembers_names hl1 hl2, hds]
  have hvars : ms.map (·.x) = blockIds ps.next all.length := by rw [← hms, blockMembers_vars hl1 hl2]
  have hdefs : fixDefs ms = blockDefs (blockIds ps.next all.length) ds ts := by rw [← hms, fixDefs_blockMembers hl1 hl2]
  have hvn : (ms.map (·.x)).Nodup := by rw [hvars]; exact nodup_blockIds _ _
  have hfixv : ∀ c' y, (memberMap all ps.next)[c']? = some y → c' ∈ all ∧ (∀ b, B c' = some b → b.isSpecial = false) ∧
      ∃ t, TrM E B lvls .nil (fixCtx ms) (.const c' (lvls.map .param)) t ∧ (fixCtx ms).findFix y = some t := by
    intro c' y hy
    have hc' := mem_of_memberMap hy
    obtain ⟨m, hmm, rfl, rfl⟩ := blockMembers_find (tf := tf) hl1 hl2 (by rw [hds]; exact ofList_mem hy)
    rw [hms] at hmm
    have ht : m.t = tf m.name := by
      have hF : List.Forall₂ (fun _ _ => True) ds ts := List.forall₂_iff_get.2 ⟨hl2.symm, fun _ _ _ => trivial⟩
      exact (blockMembers_mem hF m (hms ▸ hmm)).1
    exact ⟨hc', hspec _ hc', m.t, ht ▸ (htf _ hc').mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩,
      findFix_fixCtx hvn m hmm⟩
  -- the runs
  have hcf : ∀ g, TravCtx.config { tc with fixvars := some (memberMap all ps.next), decl := g } = cfg := fun _ => hcfg
  have hfv : ∀ g, TravCtx.fixvars { tc with fixvars := some (memberMap all ps.next), decl := g } = some (memberMap all ps.next) :=
    fun _ => rfl
  have hfr : ∀ k, (⟨ps.next + all.length⟩ : PureState).next ≤ k → (fixCtx ms).findF (pureFVar k) = none :=
    fun k hk => fixCtx_findF (by
      rw [hvars]
      intro h
      obtain ⟨j, hj, -, hj'⟩ := mem_blockIds h
      have := pureFVar_inj hj
      change ps.next + all.length ≤ k at hk
      omega)
  have hfacts : ∀ x ∈ ds, PreFacts E B view cfg decls all lvls x.2 := fun x hx => by
    obtain ⟨cg, hcg, hq⟩ := hdp x hx
    exact preFacts_of hG hB (hdsa x hx) hcg hq
  have hruns : ∀ {S₀ : Name → Prop}, ScopeOK view cfg decls S₀ → (∀ x ∈ ds, ∀ d, nameOccurs d x.2 = true → d ∈ all ∨ S₀ d) → _ :=
    fun hS₀ ho => membersRun_ok hG ih (Δ := fixCtx ms) (m := memberMap all ps.next) (fixCtx_findB ms) hfixv
      (fun _ h => memberMap_isSome hB.nodup _ h) hcf hfv hS₀ hm hfacts ho hfr hok
  obtain ⟨hF, hgr, hnw⟩ := hruns (hG.declScope.scopeOK fun _ h => h.2) fun x hx d hd =>
    .inr ⟨ConstsIn.nameOccurs (hfacts x hx).consts hd, (hfacts x hx).r6 d hd⟩
  have hnewA : ∀ g ∈ all, st.constants[g]? = none := by
    intro g hg
    cases h : st.constants[g]? with
    | none => rfl
    | some kn =>
      obtain ⟨d, -, hd, ha, -, -⟩ := hB.mem g hg
      have := hok.blocks g d (by rw [h]; rfl) hd (axiomatized_block (by show d.all.length ≠ 1; rw [ha]; exact hlen))
        (by rw [ha]; exact hlen) c (ha ▸ hc)
      rw [hnew] at this
      cases this
  have hnew₂ : ∀ g ∈ all, st₂.constants[g]? = none := fun g hg => hnw g hg (hnewA g hg)
  have hmem : ∀ m ∈ ms, m.t = tf m.name ∧ (m.name, m.pre) ∈ ds ∧
      Erases E B lvls (evalEnvOf view cfg decls) .nil (fixCtx ms) m.pre m.b ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st₂.gdecls m.b ∧ PreFacts E B view cfg decls all lvls m.pre := by
    intro m hmm
    exact blockMembers_mem hF m (hms ▸ hmm)
  have hdn : ∀ m ∈ ms, m.name ∈ all := fun m hmm => hnames ▸ List.mem_map_of_mem hmm
  have hdecl : ∀ m ∈ ms, ∃ d, findDecl decls m.name = some (.defnInfo d) ∧ d.all = all ∧ d.levelParams = lvls ∧
      preDef? view cfg (.defnInfo d) = some m.pre := by
    intro m hmm
    obtain ⟨d, -, hd, ha, hl, -⟩ := hB.mem _ (hdn m hmm)
    obtain ⟨cg, hcg, hq⟩ := hdp _ (hmem m hmm).2.1
    dsimp only at hcg hq
    rw [hd] at hcg
    cases hcg
    exact ⟨d, hd, ha, hl, hq⟩
  have haxf : ∀ d : DefinitionVal, d.all = all → axiomatized view cfg (.defnInfo d) = false := fun d ha =>
    axiomatized_block (by show d.all.length ≠ 1; rw [ha]; exact hlen)
  have hblk : FixBlockC E B lvls (evalEnvOf view cfg decls) lvls (lvls.map .param) ms := by
    refine ⟨hnames ▸ hB.nodup, hvn, fun m hmm => ?_, fun m hmm m' hmm' => ?_, fun m hmm => ?_, fun m hmm => ?_,
      .inr fun m hmm => ?_⟩
    · obtain ⟨d, hd, -, hl, hq⟩ := hdecl m hmm
      exact ⟨_, hd, hq, hl⟩
    · exact (hmem m hmm).2.2.2.2.at_ _ (hdn m' hmm')
    · obtain ⟨t, T, ht, -⟩ := (hmem m hmm).2.2.2.2.tr
      exact ⟨t, ht⟩
    · rw [(hmem m hmm).1]
      exact htf _ (hdn m hmm)
    · obtain ⟨d, hd, ha, -⟩ := hdecl m hmm
      refine ⟨fun ci' hci' => ?_, hB.cases _ (hdn m hmm), hB.atom _ (hdn m hmm)⟩
      have hci'' : findDecl decls m.name = some ci' := hci'
      rw [hd] at hci''
      cases hci''
      exact ⟨rfl, haxf d ha⟩
  have hclosed : ∀ i, closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false := by
    refine fixDefs_closed (fun m hmm => ?_) (fun m hmm y hy => ?_)
    · obtain ⟨-, -, her, -, hpf⟩ := hmem m hmm
      obtain ⟨t, T, ht, -⟩ := hpf.tr
      have := Erases.closed (ht.mono (Δ' := fixCtx ms) ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩) her
      rwa [countP_none (fixCtx_findB ms)] at this
    · obtain ⟨-, -, her, -, hpf⟩ := hmem m hmm
      exact Erases.hasFVar_of her (· ∈ ms.map (·.x)) (fun y t h => fixCtx_findFix_mem h)
        (KFV.of_fvarsIn (fvarsIn_mono (fun _ h => h.elim) hpf.closed)) y hy
  -- the registration
  rw [← hdefs] at hs
  have hzi : (all.zipIdx).map (·.1) = all := List.zipIdx_map_fst 0 all
  obtain ⟨hok₃, hx₃⟩ := stateOpen_regBlock hG.inj hclosed all.zipIdx hgr.inv.toStateOKOpen (by rw [hzi]; exact hB.nodup)
    (fun x hx => by
      obtain ⟨g, i⟩ := x
      have hgi : all[i]? = some g := by
        have := List.mem_zipIdx_iff_getElem?.1 hx
        simpa using this
      have hg : g ∈ all := List.mem_of_getElem? hgi
      rw [← hnames, List.getElem?_map] at hgi
      obtain ⟨m, hmi, rfl⟩ := Option.map_eq_some_iff.1 hgi
      have hmm := List.mem_of_getElem? hmi
      obtain ⟨d, hd, ha, hl, hq⟩ := hdecl m hmm
      exact ⟨knNotBlock_of_emits (σ := evalEnvOf view cfg decls) hG.bn hd rfl, hnew₂ _ hg, _, hd,
        erasesDecl_block hl (haxf d ha) hq hblk hmi
          (findDecl_eq_some hd).2.symm (fun m' hm' => (hmem m' hm').2.2.1) (hclosed i).1 (hclosed i).2⟩)
    (fun d hd => by
      obtain ⟨m, hmm, rfl⟩ := List.mem_map.1 hd
      exact erasesDeps_absFixAt _ 0 (hmem m hmm).2.2.2.1)
  have hreg : BlocksWhole (evalEnvOf view cfg decls) (regBlock (fixDefs ms) all.zipIdx st₂) :=
    blocksWhole_regBlock hgr.inv.blocks fun g hg => by
      obtain ⟨d, -, hd, ha, -⟩ := hB.mem g hg
      exact ⟨d, hd, ha⟩
  refine ⟨⟨StateOK.congr ⟨hok₃, hreg⟩ hs.constants hs.inductives hs.gdecls, ?_, ?_, ?_⟩, ?_⟩
  · rw [hs.gdecls]
    exact LenvExt.trans hgr.ext hx₃
  · exact Nat.le_trans (Nat.le_add_right _ _) hgr.next
  · -- what is registered is in every closed scope that holds `c`
    intro c' kn h0 h1 S' hS' hle
    have hall : ∀ g ∈ all, S' g := by
      obtain ⟨d, -, hd, ha, -⟩ := hB.mem c hc
      obtain ⟨ci', hci', -, h3⟩ := hS' c (hle c hS)
      have hci'' : findDecl decls c = some ci' := hci'
      rw [hd] at hci''
      cases hci''
      exact fun g hg => h3 d rfl g (ha ▸ hg)
    have hocc : ∀ x ∈ ds, ∀ d, nameOccurs d x.2 = true → d ∈ all ∨ (S' d ∧ Route6Ok view decls d) := by
      intro x hx d hd
      obtain ⟨cg, hcg, hq⟩ := hdp x hx
      obtain ⟨ci', hci', h2, -⟩ := hS' x.1 (hall _ (hdsa x hx))
      have hci'' : findDecl decls x.1 = some ci' := hci'
      rw [hcg] at hci''
      cases hci''
      refine .inr ⟨h2 x.2 ?_ ?_ (BlockOf.casesInfo hB (hdsa x hx)) d hd, (hfacts x hx).r6 d hd⟩
      · unfold readValue?
        rw [show (evalEnvOf view cfg decls).recPre? cg = some x.2 from hq]
      · cases cg with
        | thmInfo _ => simp [preDef?] at hq
        | _ => rfl
    obtain ⟨-, hgr', -⟩ := hruns ((hG.route6Scope hS').scopeOK fun _ h => h.2) hocc
    rw [hs.constants] at h1
    have h1' : ((regBlock (fixDefs ms) all.zipIdx st₂).constants[c']?).isSome = true := by rw [h1]; rfl
    rw [regBlock_isSome, hzi] at h1'
    rcases h1' with h | h
    · exact hall c' h
    · obtain ⟨kn', h⟩ := Option.isSome_iff_exists.1 h
      exact hgr'.scope c' kn' h0 h S' hS' fun _ h => h.1
  · rw [hs.constants]
    exact Option.isSome_iff_exists.1 ((regBlock_isSome c _ _).2 (.inl (by rw [hzi]; exact hc)))

/-- **The step of `visitMutual`**: `visitMutual_block_step` for a definition with a compiled pre-definition whose block has several
members, else `visitMutual_step_single`. -/
theorem visitMutual_step (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {c : Name} :
    MutualSpec E B view cfg decls (fuel + 1) c := by
  by_cases h1 : ∀ ci p, findDecl decls c = some ci → preDef? view cfg ci = some p → ci.all.length = 1
  · exact visitMutual_step_single hG ih h1
  · intro S st tc ps st' ps' _ hS hcfg _ _ _ hok hnew hrun
    simp only [not_forall] at h1
    obtain ⟨ci, p, hci, hp, hlen⟩ := h1
    exact visitMutual_block_step hG ih hS hcfg hci hp hlen hok hnew hrun

end

end Steps

end EraseProof
