import EraseProof.Machine.Iface4.BlockRun
import EraseProof.Machine.Iface6.PreScopeB
import EraseProof.Machine.Iface7.KnFrame
import EraseProof.Machine.Iface8.MutEnvA

/-!
# The registration of a block of several functions keeps `KnI`

`visitMutual` erases the pre-definitions of the members of a block one after the other and then registers all members. While the
members are registered one after the other, the clause `BlockReg` (a block is registered whole) does not hold; the invariant without it
(`KnIOpen`) does, and `BlockReg` holds again at the end (`blockReg_regBlock`).

* `bindsFix_memberMap`: the fix variables of the members (`memberMap`, `Core/BlockMembers.lean`) bind the members.
* `BlockOf.new_all`: if one member is not registered, no member is.
* `MembersRun.new`: the runs on the pre-definitions register no member.
* `knI_visitMutual_block`: `visitMutual` at a block of several definitions keeps `KnI`.

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`) for the `tFix` case of `erase`
(`MR E/ErasureFunction.v:1022`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface9

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 EraseProof.Machine.Iface6 EraseProof.Machine.Iface7

/-- The operations of `natAxNames` are in `NatIntX`. -/
theorem natIntX_of_natAx {c : Name} (h : c ∈ natAxNames) : NatIntX c := by
  simp only [natAxNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inl rfl))

/-! ## The fix variables of the members -/

theorem bindsFix_memberMap {all : List Name} (hn : all.Nodup) (k : Nat) {g : Name} (hg : g ∈ all) :
    BindsFix g (some (memberMap all k)) :=
  memberMap_isSome hn k hg

/-! ## The registered constants after the registration of a block -/

/-- **After the registration of a whole block the clause on blocks holds.** -/
theorem blockReg_regBlock {σ : EvalEnv} {st : ErasureState} {all : List Name} {defs : List (@FixDef LBTerm)}
    (h : BlockReg σ st) (hall : ∀ g ∈ all, ∃ d, findDecl σ.decls g = some (.defnInfo d) ∧ d.all = all) :
    BlockReg σ (regBlock defs all.zipIdx st) := by
  intro c d h1 h2 hr hd hl g hg
  have e : (all.zipIdx).map (·.1) = all := List.zipIdx_map_fst 0 all
  rw [regBlock_isSome, e] at hr ⊢
  rcases hr with hr | hr
  · obtain ⟨d', hd', ha⟩ := hall c hr
    rw [hd] at hd'
    cases hd'
    exact .inl (ha ▸ hg)
  · exact .inr (h c d h1 h2 hr hd hl g hg)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {all lvls : List Name}

/-- If one member of a block is not registered, no member is. -/
theorem _root_.EraseProof.BlockOf.new_all (hB : BlockOf view cfg decls all lvls)
    (hbX : ∀ g ∈ all, ¬ NatIntX g ∧ g ≠ ``Nat.rec) {st : ErasureState} (hR : BlockReg (evalEnvOf view cfg decls) st) {c : Name}
    (hc : c ∈ all) (hnew : st.constants[c]? = none) : ∀ g ∈ all, st.constants[g]? = none := by
  intro g hg
  cases h : st.constants[g]? with
  | none => rfl
  | some kn =>
    obtain ⟨d, -, hd, ha, -, -⟩ := hB.mem g hg
    have := hR g d (fun h' => (hbX g hg).1 (natIntX_of_natAx h')) (hbX g hg).2 (by rw [h]; rfl) hd (ha ▸ hB.len) c (ha ▸ hc)
    rw [hnew] at this
    cases this

/-- A member of a block of definitions has a kername that is no block name. -/
theorem _root_.EraseProof.BlockOf.knNotBlock (hbn : BlockNamesInj decls)
    (hB : BlockOf view cfg decls all lvls) {g : Name} (hg : g ∈ all) : KnNotBlock (evalEnvOf view cfg decls) g := by
  obtain ⟨d, -, hd, -⟩ := hB.mem g hg
  exact knNotBlock_of_emits (σ := evalEnvOf view cfg decls) hbn hd rfl

/-- **The runs on the pre-definitions of the members register no member** (`newIn_block`). -/
theorem _root_.EraseProof.Machine.Iface4.MembersRun.new (hG : CoreEnvM E B P decls view cfg) (hpre : PreDefsB E B view cfg P)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hB : BlockOf view cfg decls all lvls) (hbX : ∀ g ∈ all, ¬ NatIntX g ∧ g ≠ ``Nat.rec) {fuel : Nat} {tcs : Name → TravCtx}
    (hcfg : ∀ g, (tcs g).config = cfg) (hfx : ∀ g, ∀ h ∈ all, BindsFix h (tcs g).fixvars)
    {ds : List (Name × Lean.Expr)} {st st' : ErasureState} {ps ps' : PureState} {ts : List LBTerm}
    (hrun : MembersRun ⟨decls, view⟩ fuel tcs ds st ps ts st' ps')
    (hds : ∀ x ∈ ds, x.1 ∈ all ∧ ∃ cg, findDecl decls x.1 = some cg ∧ preDef? view cfg cg = some x.2)
    (hnew : ∀ g ∈ all, st.constants[g]? = none) : ∀ g ∈ all, st'.constants[g]? = none := by
  induction hrun with
  | nil => exact hnew
  | @cons g p l st ps t st₁ ps₁ ts st' ps' h1 _ ih =>
    obtain ⟨hg, cg, hcg, hp⟩ := hds (g, p) (List.mem_cons_self ..)
    refine ih (fun x hx => hds x (List.mem_cons_of_mem _ hx)) fun h hh => ?_
    exact newIn_block hG hpre hnat hirr hrax hall hint hdum0 hB hbX hg hcg hp (hcfg g) (hfx g) h1 h hh (hnew h hh)

/-- The runs on the pre-definitions keep an invariant that the runs of `visitExpr` keep. -/
theorem _root_.EraseProof.Machine.Iface4.MembersRun.inv {pc : PureCtx} {I : ErasureState → Prop} {fuel : Nat}
    (ih : ∀ x, InvIn pc (fun tc => tc.config = cfg) I (visitExpr (m := PureM) fuel x))
    {tcs : Name → TravCtx} (hcfg : ∀ g, (tcs g).config = cfg) {ds : List (Name × Lean.Expr)} {st st' : ErasureState}
    {ps ps' : PureState} {ts : List LBTerm} (hrun : MembersRun pc fuel tcs ds st ps ts st' ps') (hI : I st) : I st' := by
  induction hrun with
  | nil => exact hI
  | @cons g p l st ps t st₁ ps₁ ts st' ps' h1 _ ih' => exact ih' (ih p _ _ _ _ _ _ (hcfg g) hI h1)

/-- The registration of the members of a block, one after the other, keeps `KnIOpen`. -/
theorem knIOpen_regBlock {σ : EvalEnv} (hinj : KernameInj σ.decls) {defs : List (@FixDef LBTerm)} :
    ∀ (l : List (Name × Nat)) {st : ErasureState}, KnIOpen σ st → (l.map (·.1)).Nodup →
      (∀ x ∈ l, (findDecl σ.decls x.1).isSome = true ∧ KnNotBlock σ x.1 ∧ st.constants[x.1]? = none) →
      KnIOpen σ (regBlock defs l st)
  | [], _, h, _, _ => h
  | x :: l, st, h, hn, hx => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2, h3⟩ := hx x (List.mem_cons_self ..)
    refine knIOpen_regBlock hinj l (h.pushReg hinj h1 h2 h3 _) hn.2 fun y hy => ?_
    obtain ⟨h4, h5, h6⟩ := hx y (List.mem_cons_of_mem _ hy)
    refine ⟨h4, h5, ?_⟩
    have hne : x.1 ≠ y.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hy)
    show (st.constants.insert x.1 (toKername x.1))[y.1]? = none
    rw [Erasure.AssocMap.getElem?_insert, show (x.1 == y.1) = false from beq_eq_false_iff_ne.2 hne]
    exact h6

/-- **`visitMutual` at a block of several definitions keeps `KnI`.** Counterpart: the `tFix` case of
`erase` (`MR E/ErasureFunction.v:1022`). -/
theorem knI_visitMutual_block (hG : CoreEnvM E B P decls view cfg) (hpre : PreDefsB E B view cfg P) (hinj : KernameInj decls)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hrecD : ∀ d, findDecl decls ``Nat.rec ≠ some (.defnInfo d)) {fuel : Nat}
    (ih : ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (visitExpr (m := PureM) fuel x))
    {c : Name} {ci : ConstantInfo} {p : Lean.Expr} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    (hcfg : tc.config = cfg) (hci : findDecl decls c = some ci) (hp : preDef? view cfg ci = some p) (hlen : ci.all.length ≠ 1)
    (hK : KnI (evalEnvOf view cfg decls) st) (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps')) :
    KnI (evalEnvOf view cfg decls) st' := by
  obtain ⟨hc, hB⟩ := blockOf hG hpre hci hp hlen
  have hbX : ∀ g ∈ ci.all, ¬ NatIntX g ∧ g ≠ ``Nat.rec := fun g hg =>
    ⟨hB.natIntX hall hdum0 hg, by
      rintro rfl
      obtain ⟨d, -, hd, -⟩ := hB.mem _ hg
      exact hrecD d hd⟩
  obtain ⟨ds, ts, st₂, hds, hdp, hm, hs⟩ := visitMutual_block hci hlen hB.nodup (fun g hg cg hcg => by
    obtain ⟨d, q, hd, -, -, hq⟩ := hB.mem g hg
    rw [hcg] at hd
    cases hd
    exact ⟨q, hq⟩) hcfg hrun
  have hfx : ∀ g, ∀ h ∈ ci.all, BindsFix h (TravCtx.fixvars { tc with
      fixvars := some (memberMap ci.all ps.next), decl := g }) := fun g h hh => bindsFix_memberMap hB.nodup _ hh
  have hcf : ∀ g, TravCtx.config { tc with fixvars := some (memberMap ci.all ps.next), decl := g } = cfg := fun _ => hcfg
  have hnew₂ := hm.new hG hpre hnat hirr hrax hall hint hdum0 hB hbX hcf hfx
    (fun x hx => ⟨hds ▸ List.mem_map_of_mem hx, hdp x hx⟩) (hB.new_all hbX hK.blocks hc hnew)
  have hK₂ := hm.inv ih hcf hK
  refine knI_reads _ _ _ hs.constants hs.inductives hs.gdecls
    ⟨knIOpen_regBlock hinj _ hK₂.toKnIOpen ?_ fun x hx => ?_, blockReg_regBlock hK₂.blocks fun g hg => ?_⟩
  · rw [List.zipIdx_map_fst]
    exact hB.nodup
  · have hxa : x.1 ∈ ci.all := by
      have := List.mem_map_of_mem (f := (·.1)) hx
      rwa [List.zipIdx_map_fst] at this
    obtain ⟨d, -, hd, -⟩ := hB.mem _ hxa
    exact ⟨by show (findDecl decls x.1).isSome = true; rw [hd]; rfl, hB.knNotBlock hG.bn hxa, hnew₂ _ hxa⟩
  · obtain ⟨d, -, hd, ha, -⟩ := hB.mem g hg
    exact ⟨d, hd, ha⟩

end

end EraseProof.Machine.Iface9
