import EraseProof.Machine.Iface6.CtorZSNR
import EraseProof.Machine.Iface9.KnBlock
import EraseProof.FixBlockSubst

/-!
# The step of the traversal at a block of several functions

`visitMutual` erases the compiled pre-definitions of the members of a block in a context in which every member is a fix variable, and
registers each member with the same λ□ fixpoint at its own index.

* The members of the block as the relation has them: `blockMembers` (`Core/BlockMembers.lean`).
* `membersRun_ok`: each run erases the pre-definition of its member; the state invariant is kept.
* `stateOpen_regBlock`: the registration of the members one after the other keeps `StateOKMXOpen`.
* `visitMutualNR_blockA`: the step.

Counterpart: the `tFix` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), and MetaRocq's `erase_global_deps`
(`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface9

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame EraseProof.Machine.Iface5

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lenv : GlobalDeclarations}

theorem erasesDepsMR_absFixAt : ∀ (ys : List FVarId) (k : Nat) {b : LBTerm}, ErasesDepsMR E B σ lenv b →
    ErasesDepsMR E B σ lenv (absFixAt ys k b)
  | [], _, _, h => h
  | _ :: ys, k, _, h => erasesDepsMR_absFixAt ys (k + 1) (ErasesDepsMR.toBvar h k)

/-- **The entry of a member of a block erases its declaration.** -/
theorem erasesDeclMR_block {lvls : List Name} {d : DefinitionVal} (hlv : d.levelParams = lvls)
    {ms : List (FixMember ζ lvls.length)} {i : Nat} {m : FixMember ζ lvls.length} {pre : Lean.Expr}
    (hax : σ.axiomatized (.defnInfo d) = false) (hp : σ.recPre? (.defnInfo d) = some pre)
    (hB : FixBlock E B lvls σ lvls (lvls.map .param) ms) (hm : ms[i]? = some m) (hn : m.name = d.name)
    (hb : ∀ m' ∈ ms, ErasesMR E B lvls σ .nil (fixCtx ms) m'.pre m'.b)
    (hcl : closedn 0 (.fix (fixDefs ms) i) = true) (hfv : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false) :
    ErasesDeclMR E B σ (.defnInfo d) ⟨some (.fix (fixDefs ms) i)⟩ := by
  subst hlv
  unfold ErasesDeclMR
  exact .inr (.inr ⟨hax, pre, ms, i, m, hp, rfl, hB, hm, hn, hb, hcl, hfv⟩)

/-- **The registration of the members of a block, one after the other, keeps `StateOKMXOpen`.** -/
theorem stateOpen_regBlock (hinj : KernameInj σ.decls) {defs : List (@FixDef LBTerm)}
    (hcl : ∀ i, closedn 0 (.fix defs i) = true ∧ ∀ y, hasFVar y (.fix defs i) = false) :
    ∀ (l : List (Name × Nat)) {st : ErasureState}, StateOKMXOpen E B σ st → (l.map (·.1)).Nodup →
      (∀ x ∈ l, KnNotBlock σ x.1 ∧ st.constants[x.1]? = none ∧ x.1 ≠ ``Nat.rec ∧
        ∃ ci, findDecl σ.decls x.1 = some ci ∧ ErasesDeclMR E B σ ci ⟨some (.fix defs x.2)⟩) →
      (∀ d ∈ defs, ErasesDepsMR E B σ st.gdecls d.body) →
      StateOKMXOpen E B σ (regBlock defs l st) ∧ LenvExt st.gdecls (regBlock defs l st).gdecls
  | [], _, h, _, _, _ => ⟨h, LenvExt.refl⟩
  | x :: l, st, h, hn, hx, hd => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2, h3, ci, h4, h5⟩ := hx x (List.mem_cons_self ..)
    obtain ⟨h6, h7⟩ := Trav.M.StateOKMXOpen.register h hinj h4 h1 h2 h3 h5 fun b hb => by
      cases hb
      exact ⟨.fix hd, hcl x.2⟩
    have hx' : ∀ y ∈ l, KnNotBlock σ y.1 ∧ (regConst x.1 (.fix defs x.2) st).constants[y.1]? = none ∧ y.1 ≠ ``Nat.rec ∧
        ∃ ci, findDecl σ.decls y.1 = some ci ∧ ErasesDeclMR E B σ ci ⟨some (.fix defs y.2)⟩ := by
      intro y hy
      obtain ⟨k1, k2, k3, k4⟩ := hx y (List.mem_cons_of_mem _ hy)
      refine ⟨k1, ?_, k3, k4⟩
      have hne : x.1 ≠ y.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hy)
      show (st.constants.insert x.1 (toKername x.1))[y.1]? = none
      rw [Erasure.AssocMap.getElem?_insert, show (x.1 == y.1) = false from beq_eq_false_iff_ne.2 hne]
      exact k2
    obtain ⟨h8, h9⟩ := stateOpen_regBlock hinj hcl l (st := regConst x.1 (.fix defs x.2) st) h6 hn.2 hx'
      fun d hd' => ErasesDepsMR.ext h7 (hd d hd')
    exact ⟨h8, LenvExt.trans h7 h9⟩

end

/-! ## The runs on the pre-definitions -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- What the traversal needs of the pre-definition `p` of a member of the block `all`, at the level parameters `lvls`. -/
def PreFacts (E : Metalean.Env ζ) (B : Binds ζ) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) (all lvls : List Name) (p : Lean.Expr) :
    Prop :=
  FVarsIn (fun _ => False) p ∧ Q p ∧ FrameM.MachineFreeM cfg p ∧ (∀ g ∈ all, ConstAt g (lvls.map .param) p) ∧
    ∃ t T : Metalean.Expr ζ lvls.length 0, TrM E B lvls .nil List.nil p t ∧ E[.nil] ⊢ t : T

theorem preFacts_of (hG : CoreEnvM E B P decls view cfg) (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q)
    {all lvls : List Name} (hB : BlockOf view cfg decls all lvls) {g : Name} (hg : g ∈ all) {cg : ConstantInfo} {p : Lean.Expr}
    (hcg : findDecl decls g = some cg) (hp : preDef? view cfg cg = some p) : PreFacts E B cfg Q all lvls p := by
  obtain ⟨d, -, hd, ha, hl, -⟩ := hB.mem g hg
  rw [hcg] at hd
  cases hd
  obtain ⟨hm, hn⟩ := findDecl_eq_some hcg
  have hnax : ¬ EraseProof.Machine.Iface8.AxNames view cfg decls (ConstantInfo.defnInfo d).name := by
    rintro ⟨ci', hci', hax'⟩
    rw [hn, hcg] at hci'
    cases hci'
    rw [axiomatized_block (by show d.all.length ≠ 1; rw [ha]; exact hB.len)] at hax'
    cases hax'
  obtain ⟨-, h1, h2, h3⟩ := hM.preRead _ hm hnax p hp (by
    rw [hn, Option.isNone_iff_eq_none]
    exact hB.cases g hg)
  obtain ⟨-, -, -, -, -, -, -, hat, t, T, ht, -, hT⟩ := hM.pre.pre _ (findDecl_eq_some (hG.sub _ hm)).1 _ hp
  subst hl
  subst ha
  exact ⟨h1, h2, h3, hat, t, T, ht, hT⟩

/-- **Each run erases the pre-definition of its member**, in the locals `Δ` in which the names of `m` are fix variables. -/
theorem membersRun_ok (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q fuel e)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st → StateOKMX E B (evalEnvOf view cfg decls) st' →
      LenvExt st.gdecls st'.gdecls → R st fv → R st' fv)
    {all lvls : List Name} {Δ : MLCtx ζ lvls.length 0} {m : Erasure.AssocMap Name FVarId}
    (hnobv : ∀ i, Δ.findB i = none)
    (hfix : ∀ c y, m[c]? = some y → c ∈ all ∧ (∀ b, B c = some b → b.isSpecial = false) ∧
      ∃ t, TrM E B lvls .nil Δ (.const c (lvls.map .param)) t ∧ Δ.findFix y = some t)
    {tcs : Name → TravCtx} (hcfg : ∀ g, (tcs g).config = cfg) (hfv : ∀ g, (tcs g).fixvars = some m)
    {ds : List (Name × Lean.Expr)} {st st' : ErasureState} {ps ps' : PureState} {ts : List LBTerm}
    (hrun : MembersRun ⟨decls, view⟩ fuel tcs ds st ps ts st' ps')
    (hds : ∀ x ∈ ds, PreFacts E B cfg Q all lvls x.2)
    (hfresh : ∀ k, ps.next ≤ k → Δ.findF (pureFVar k) = none)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st (some m)) :
    List.Forall₂ (fun x t => ErasesMR E B lvls (evalEnvOf view cfg decls) .nil Δ x.2 t ∧
        ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls t ∧ PreFacts E B cfg Q all lvls x.2) ds ts ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧ ps.next ≤ ps'.next := by
  induction hrun with
  | nil => exact ⟨.nil, hok, LenvExt.refl, Nat.le_refl _⟩
  | @cons g p l st ps t st₁ ps₁ ts st' ps' h1 _ ih' =>
    have hpf := hds (g, p) (List.mem_cons_self ..)
    obtain ⟨hcl, hq, hmf, hat, tp, T, htr, hT⟩ := hpf
    have h1' : (visitExpr (m := PureM) fuel p).runPure st { tcs g with locals := List.nil } ⟨decls, view⟩ ps =
        .ok ((t, st₁), ps₁) := by
      rw [← h1]
      exact (((FrameM.trav hD fuel).expr (S := fun _ => False) ⟨hcl, hmf⟩ st ps (tcs g) (tcs g).locals List.nil (hcfg g)
        (fun _ h => h.elim) (fun _ h => h.elim)).1).symm
    have hbind : ∀ (c : Name) (y : FVarId), ((tcs g).fixvars.bind fun m' : Erasure.AssocMap Name FVarId => m'[c]?) = some y →
        m[c]? = some y := by
      intro c y h
      rw [hfv g] at h
      exact h
    have hctx : CtxOK E B lvls (.nil : Metalean.Ctx ζ lvls.length 0 0) Δ cfg { tcs g with locals := List.nil } ps :=
      ⟨.nil, fun _ h => (nomatch h), hnobv, hfresh, fun c y h => (hfix c y (hbind c y h)).2, hcfg g⟩
    have hus : FixUs { tcs g with locals := List.nil } lvls p := fun d us y ho hy =>
      ConstAt.occursAt (hat d (hfix d y (hbind d y hy)).1) ho
    obtain ⟨her, hdeps, hok₁, hx₁, hn₁⟩ := ih p hq hus
      (htr.mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩) ⟨T, hT⟩ hctx hok
      (by show R st (tcs g).fixvars; rw [hfv g]; exact hR) h1'
    obtain ⟨hF, hok', hx', hn'⟩ := ih' (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      (fun k hk => hfresh k (Nat.le_trans hn₁ hk)) hok₁ (hRk _ _ _ hok hok₁ hx₁ hR)
    exact ⟨.cons ⟨her, ErasesDepsMR.ext hx' hdeps, hds (g, p) (List.mem_cons_self ..)⟩ hF, hok', LenvExt.trans hx₁ hx',
      Nat.le_trans hn₁ hn'⟩

/-- **The step of the traversal at a block of several definitions**: every member is registered with the erasure of its declaration.
Counterpart: the `tFix` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitMutualNR_blockA (hG : CoreEnvM E B P decls view cfg)
    (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q fuel e)
    (hRf : ∀ (m : Erasure.AssocMap Name FVarId) st st' fv,
      (∀ c, (m[c]?).isSome = true → ¬ NatIntX c ∧ c ≠ ``Nat.rec) → st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv → R st' (some m))
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st → StateOKMX E B (evalEnvOf view cfg decls) st' →
      LenvExt st.gdecls st'.gdecls → R st fv → R st' fv)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hrecD : ∀ d, findDecl decls ``Nat.rec ≠ some (.defnInfo d))
    {c : Name} {ci : ConstantInfo} {p : Lean.Expr} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    (hcfg : tc.config = cfg) (hci : findDecl decls c = some ci) (hp : preDef? view cfg ci = some p) (hlen : ci.all.length ≠ 1)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars) (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps')) :
    StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ ∃ kn, st'.constants[c]? = some kn := by
  obtain ⟨hc, hB⟩ := blockOf hG hM.pre hci hp hlen
  obtain ⟨ds, ts, st₂, hds, hdp, hm, hs⟩ := visitMutual_block hci hlen hB.nodup (fun g hg cg hcg => by
    obtain ⟨d, q, hd, -, -, hq⟩ := hB.mem g hg
    rw [hcg] at hd
    cases hd
    exact ⟨q, hq⟩) hcfg hrun
  generalize ci.all = all at *
  generalize ci.levelParams = lvls at *
  have hbX : ∀ g ∈ all, ¬ NatIntX g ∧ g ≠ ``Nat.rec := fun g hg =>
    ⟨hB.natIntX hall hdum0 hg, by
      rintro rfl
      obtain ⟨d, -, hd, -⟩ := hB.mem _ hg
      exact hrecD d hd⟩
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
  obtain ⟨hF, hok₂, hx₂, hn₂⟩ := membersRun_ok hD ih hRk (Δ := fixCtx ms) (m := memberMap all ps.next) (fixCtx_findB ms) hfixv
    hcf hfv hm (fun x hx => by
      obtain ⟨cg, hcg, hq⟩ := hdp x hx
      exact preFacts_of hG hM hB (hdsa x hx) hcg hq)
    (fun k hk => fixCtx_findF (by
      rw [hvars]
      intro h
      obtain ⟨j, hj, -, hj'⟩ := mem_blockIds h
      have := pureFVar_inj hj
      change ps.next + all.length ≤ k at hk
      omega)) hok
    (hRf _ _ _ _ (fun c' h => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
      exact hbX _ (mem_of_memberMap hy)) rfl rfl rfl hR)
  have hnew₂ := hm.new hG hM.pre hnat hirr hrax hall hint hdum0 hB hbX hcf
    (fun _ h hh => bindsFix_memberMap hB.nodup _ hh) (fun x hx => ⟨hdsa x hx, hdp x hx⟩)
    (hB.new_all hbX hok.blocks hc hnew)
  have hmem : ∀ m ∈ ms, m.t = tf m.name ∧ (m.name, m.pre) ∈ ds ∧
      ErasesMR E B lvls (evalEnvOf view cfg decls) .nil (fixCtx ms) m.pre m.b ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st₂.gdecls m.b ∧ PreFacts E B cfg Q all lvls m.pre := by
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
  have hblk : FixBlock E B lvls (evalEnvOf view cfg decls) lvls (lvls.map .param) ms := by
    refine ⟨⟨hnames ▸ hB.nodup, hvn, fun m hmm => ?_, fun m hmm m' hmm' => ?_, fun m hmm => ?_, fun m hmm => ?_,
      .inr fun m hmm => ?_⟩, .inr fun m hmm => ?_⟩
    · obtain ⟨d, hd, -, hl, hq⟩ := hdecl m hmm
      exact ⟨_, hd, hq, hl⟩
    · obtain ⟨-, -, -, hat, -⟩ := (hmem m hmm).2.2.2.2
      exact hat _ (hdn m' hmm')
    · obtain ⟨-, -, -, -, t, T, ht, -⟩ := (hmem m hmm).2.2.2.2
      exact ⟨t, ht⟩
    · rw [(hmem m hmm).1]
      exact htf _ (hdn m hmm)
    · obtain ⟨d, hd, ha, -⟩ := hdecl m hmm
      refine ⟨fun ci' hci' => ?_, hB.cases _ (hdn m hmm), hB.atom _ (hdn m hmm)⟩
      have hci'' : findDecl decls m.name = some ci' := hci'
      rw [hd] at hci''
      cases hci''
      exact ⟨rfl, haxf d ha⟩
    · have hX := (hbX _ (hdn m hmm)).1
      exact ⟨fun h => hX (.inl h), fun h => hX (.inr (.inl h))⟩
  have hclosed : ∀ i, closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false := by
    refine fixDefs_closed (fun m hmm => ?_) (fun m hmm y hy => ?_)
    · obtain ⟨-, -, her, -, -, -, -, -, t, T, ht, -⟩ := hmem m hmm
      have := ErasesM.closed (ht.mono (Δ' := fixCtx ms) ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩) her.toM
      rwa [countP_none (fixCtx_findB ms)] at this
    · obtain ⟨-, -, her, -, hcl, -⟩ := hmem m hmm
      exact ErasesM.hasFVar_of her.toM (· ∈ ms.map (·.x)) (fun y t h => fixCtx_findFix_mem h)
        (KFV.of_fvarsIn (fvarsIn_mono (fun _ h => h.elim) hcl)) y hy
  -- the registration
  rw [← hdefs] at hs
  have hzi : (all.zipIdx).map (·.1) = all := List.zipIdx_map_fst 0 all
  obtain ⟨hok₃, hx₃⟩ := stateOpen_regBlock hM.inj hclosed all.zipIdx hok₂.toStateOKMXOpen (by rw [hzi]; exact hB.nodup)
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
      exact ⟨hB.knNotBlock hG.bn hg, hnew₂ _ hg, (hbX _ hg).2, _, hd, erasesDeclMR_block hl (haxf d ha) hq hblk hmi
        (findDecl_eq_some hd).2.symm (fun m' hm' => (hmem m' hm').2.2.1) (hclosed i).1 (hclosed i).2⟩)
    (fun d hd => by
      obtain ⟨m, hmm, rfl⟩ := List.mem_map.1 hd
      exact erasesDepsMR_absFixAt _ 0 (hmem m hmm).2.2.2.1)
  have hreg : BlockReg (evalEnvOf view cfg decls) (regBlock (fixDefs ms) all.zipIdx st₂) :=
    blockReg_regBlock hok₂.blocks fun g hg => by
      obtain ⟨d, -, hd, ha, -⟩ := hB.mem g hg
      exact ⟨d, hd, ha⟩
  refine ⟨StateOKMX.congr ⟨hok₃, hreg⟩ hs.constants hs.inductives hs.gdecls, ?_, ?_, ?_⟩
  · rw [hs.gdecls]
    exact LenvExt.trans hx₂ hx₃
  · exact Nat.le_trans (Nat.le_add_right _ _) hn₂
  · rw [hs.constants]
    exact Option.isSome_iff_exists.1 ((regBlock_isSome c _ _).2 (.inl (by rw [hzi]; exact hc)))

end

end EraseProof.Machine.Iface9
