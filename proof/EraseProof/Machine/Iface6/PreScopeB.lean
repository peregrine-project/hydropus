import EraseProof.Core.BlockMembers
import EraseProof.Machine.Iface6.PreScope
import EraseProof.Machine.Iface6.Acyclic
import EraseProof.Machine.Iface6.MutualNR

/-!
# The scope of the pre-definition runs of a block of functions

`visitMutual` runs `visitExpr` on the compiled pre-definitions of the members of a block in a context that binds every member as a
fix variable. Such a run registers no member of the block.

* `regIn_preScopeB`: `regIn_preScope` for a set `Bk` of names that the context binds.
* `blockOf`: a block of the program has the facts of `BlockOf` (`Core/BlockMembers.lean`), from `PreDefsB`.
* `not_reaches_block`: no constant of the pre-definition of a member, outside the block, reaches a member.
* `newIn_block`: a run on the pre-definition of a member registers only constants other than the members.

Counterpart: the `tFix` case of MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

section
variable {pc : PureCtx}

/-- **The registration scope of the pre-definition runs of a block**: at a scope `T ⊇ NatIntX` closed up to
the axiom branch, every run of `visitExpr`, in a context of the configuration that binds the names of `Bk` as fix variables, on a term
whose constants are in `Bk` or in `T`, registers only constants of `T` or of `NatRegX`. -/
theorem regIn_preScopeB {cfg : ErasureConfig} {σ : EvalEnv} {T Bk : Name → Prop}
    (hX : ∀ d, NatIntX d → T d) (hT : TClosedA pc cfg T) (hnat : cfg.nat = .machine)
    (hint : cfg.intCtors = true) (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (substFields iv.type iv.numParams cv.type).all Option.isNone = true) :
    ∀ n e, InT (fun d => T d ∨ Bk d) e →
      RegIn pc (fun tc => tc.config = cfg ∧ ∀ g, Bk g → BindsFix g tc.fixvars) (fun d => T d ∨ NatRegX d)
        (visitExpr (m := PureM) n e) := by
  have hcfg := regIn_scopeTA hX hT hnat hint hdecls hirr hext hnd hbool hnoidx
  refine RegInD.visitExpr_allB (D := fun fv => ∀ g, Bk g → BindsFix g fv) (termClosed_inT fun d hd => .inl (hX d hd))
    hnat hint hdecls hirr hext hnd hbool hnoidx
    (fun r => RegIn.anti ((RegIn.ensureNatRecMachine hdecls hirr hext
      (fun _ h => hnd _ _ h) r).mono fun _ h => .inr h) fun _ h => h.1)
    (fun n _ d us hd hvis => ?_)
  rcases hd d (by simp [nameOccurs]) with hdT | hdB
  · refine RegIn.anti (RegIn.visitConst_TA hT (fun _ h => .inl h) (fun j _ x hx => hcfg j x hx)
      (fun d' hd' => ?_) hvis) fun _ h => h.1
    have : d' = d := by simpa [nameOccurs] using hd'
    exact this ▸ hdT
  · exact RegIn.anti RegIn.visitConst_fixD fun _ h => ⟨h.1, h.2 d hdB⟩

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The block of a definition with a compiled pre-definition**, from `PreDefsB` and a closure that has the members of its
blocks. -/
theorem blockOf (hG : CoreEnvM E B P decls view cfg) (hpre : PreDefsB E B view cfg P)
    {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci) {p : Lean.Expr} (hp : preDef? view cfg ci = some p)
    (hlen : ci.all.length ≠ 1) : c ∈ ci.all ∧ BlockOf view cfg decls ci.all ci.levelParams := by
  obtain ⟨hm, hn⟩ := findDecl_eq_some hci
  obtain ⟨h1, h2, P₁, P₀, hP, hmem, -⟩ := hpre.pre _ (findDecl_eq_some (hG.sub _ hm)).1 _ hp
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
        ExtA.casesOn?_agreeA hG.sub hG.deps (by rw [hd]; rfl) _ _,
      show (evalEnvOf view cfg decls).isAtom g = (evalEnvOf view cfg P).isAtom g from
        ExtA.isAtom_agreeA hG.sub hG.deps (by rw [hd]; rfl)]
    obtain ⟨hm', hn'⟩ := findDecl_eq_some hd
    rcases hpre.cases d (findDecl_eq_some (hG.sub _ hm')).1 with h | h
    · exact absurd (ha ▸ h) hlen
    · rwa [show d.name = g from hn'] at h
  exact ⟨hn ▸ h1, hlen, h2, key, fun g hg => (key₂ g hg).1, fun g hg => (key₂ g hg).2⟩

/-- **No constant of the pre-definition of a member, outside the block, reaches a member**: a constant that reaches a member
reaches all of them. -/
theorem not_reaches_block (hG : CoreEnvM E B P decls view cfg) (hpre : PreDefsB E B view cfg P)
    (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add) (hdum0 : findConst decls `_inhabitedExprDummy = none)
    {all lvls : List Name} (hB : BlockOf view cfg decls all lvls) {h g : Name} (hh : h ∈ all) (hg : g ∈ all)
    {ci : ConstantInfo} (hci : findDecl decls h = some ci) {p : Lean.Expr} (hp : preDef? view cfg ci = some p) :
    ∀ d, nameOccurs d p = true → d ∉ all → ¬ Reaches ⟨decls, view⟩ cfg d g := by
  intro d hd hda hr
  obtain ⟨dh, -, hdh, hah, -, -⟩ := hB.mem h hh
  obtain ⟨dg, -, hdg, hag, -, -⟩ := hB.mem g hg
  have hci' : ci = .defnInfo dh := Option.some.inj (hci.symm.trans hdh)
  have hedge : DepEdge ⟨decls, view⟩ cfg g h := by
    have hrun : ((Backend.declInfo? (m := PureM) cfg g).run ⟨decls, view⟩).run ⟨0⟩ =
        .ok (some (declInfoOf view cfg (.defnInfo dg)), ⟨0⟩) := by
      rw [declInfo?_run]
      show Except.ok ((findDecl decls g).map _, _) = _
      rw [hdg]
      rfl
    refine ⟨fun hax => hB.len ?_, .inr fun t ht => ?_, _, _, _, hrun, .inl ⟨h, ?_, rfl⟩⟩
    · have := (hax _ _ _ hrun).1
      rwa [declInfoOf_all, show (ConstantInfo.defnInfo dg).all = all from hag] at this
    · rw [show findConst decls g = findDecl decls g from rfl, hdg] at ht
      cases ht
    · rw [declInfoOf_all, show (ConstantInfo.defnInfo dg).all = all from hag]
      exact hh
  refine hp_of_ordered hG hpre hadd hdum0 hci hp d hd (by rw [hci']; show d ∉ dh.all; rw [hah]; exact hda) ?_
  clear hd hda
  induction hr with
  | refl => exact .step hedge (.refl _)
  | step he _ ih => exact .step he (ih hg hdg hedge)

/-- **A run on the pre-definition of a member registers no member**, in a context that binds the members as fix variables. -/
theorem newIn_block (hG : CoreEnvM E B P decls view cfg) (hpre : PreDefsB E B view cfg P)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    {all lvls : List Name} (hB : BlockOf view cfg decls all lvls) (hbX : ∀ g ∈ all, ¬ NatIntX g ∧ g ≠ ``Nat.rec)
    {h : Name} (hh : h ∈ all) {ci : ConstantInfo} (hci : findDecl decls h = some ci) {p : Lean.Expr}
    (hp : preDef? view cfg ci = some p) {fuel : Nat} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {t : LBTerm}
    (hcfg : tc.config = cfg) (hfx : ∀ g ∈ all, BindsFix g tc.fixvars)
    (hrun : (visitExpr (m := PureM) fuel p).runPure st tc ⟨decls, view⟩ ps = .ok ((t, st'), ps')) :
    ∀ g ∈ all, st.constants[g]? = none → st'.constants[g]? = none := by
  intro g hg hnew
  obtain ⟨hext, hnd, hbool⟩ := frame_sides hG
  have hN := axBranch_natIntX hrax hall (axBranch_of_none hdum0)
  have hX := not_reaches_natIntX (hbX g hg).1 hN
  have hpT : InT (fun d => (fun d => ¬ Reaches ⟨decls, view⟩ cfg d g) d ∨ d ∈ all) p := by
    intro d hd
    by_cases hda : d ∈ all
    · exact .inr hda
    · exact .inl (not_reaches_block hG hpre (hN _ (.inl rfl)) hdum0 hB hh hg hci hp d hd hda)
  have hR := regIn_preScopeB (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) (Bk := (· ∈ all)) hX
    tClosedA_notReach hnat hint rfl hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv)
    fuel p hpT
  cases h2 : st'.constants[g]? with
  | none => rfl
  | some kn =>
    exact absurd (hR _ _ _ _ _ _ ⟨hcfg, hfx⟩ hrun g kn hnew h2)
      (fun h => h.elim (fun h' => h' (.refl g)) (not_natRegX_of (hbX g hg).1 (hbX g hg).2))

/-- The members of a block are outside `NatIntX`. -/
theorem _root_.EraseProof.BlockOf.natIntX {all lvls : List Name} (hB : BlockOf view cfg decls all lvls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {g : Name} (hg : g ∈ all) : ¬ NatIntX g := by
  intro hX
  obtain ⟨d, -, hd, ha, -, -⟩ := hB.mem g hg
  have hd' : findConst decls g = some (.defnInfo d) := hd
  refine hB.len ?_
  rw [← ha]
  by_cases h1 : g = ``Int.neg
  · subst h1
    simp [NatIntX] at hX
  · by_cases h2 : g = `_inhabitedExprDummy
    · subst h2
      rw [hdum0] at hd'
      cases hd'
    · exact hall g hX h1 h2 _ hd'

end

end EraseProof.Machine.Iface6
