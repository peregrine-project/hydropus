import EraseProof.Machine.AppCong
import EraseProof.Machine.Levels
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong

/-!
# Universe instantiation of `ErasesMR`

`ErasesMR.instLevels`: an erasure at universe parameters `lps'` of a closed term that translates is
an erasure of its instantiation; `ErasesMR.instL_gen` is the form under binders and locals. A
literal and the limb split of a literal have no universe, because the constants of the kernel table
have no universe parameters (`tableLvl`). Counterpart: MetaRocq's `erases_subst_instance`
(`erasure/theories/ErasureProperties.v:383`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open EraseProof.RelLevels

namespace EraseProof.MachineMR
open EraseProof.Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {P : List ConstantInfo} {lps₀ : List Name} {lenv : GlobalDeclarations}



/-- Universe instantiation of an erasure under binders and locals, for terms that are `LvlOK`. -/
theorem _root_.EraseProof.Machine.ErasesMR.instL_gen (H : MachineEnv E B lps₀ σ lenv) (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E) (hsub : SubEnv σ.decls P)
    {lps lps' : List Name} {us : List Level} {ls : Fin lps'.length → Metalean.Level lps.length}
    (hus : TrLevels lps us lps'.length = some ls) {n : Nat} {Γ : Metalean.Ctx ζ lps'.length 0 n}
    {Δ : MLCtx ζ lps'.length n} {e : Lean.Expr} {tb : LBTerm} (h : ErasesMR E B lps' σ Γ Δ e tb)
    (hok : LvlOK σ e) :
    ErasesMR E B lps σ (Γ{ls}) (Δ.instL ls) (Pure.instLevels lps' us e) tb := by
  have hty : ∀ c ci, findDecl σ.decls c = some ci → LevelsTr ci.levelParams ci.type :=
    fun _ _ hci => (ProgEnv.levelsInfo henv (Extend.findDecl_sub hsub hci)).1
  have mem : ∀ {l : List Lean.Expr} {i : Nat} {x : Lean.Expr}, l[i]? = some x → x ∈ l :=
    fun h => List.mem_of_getElem? h
  have gmap : ∀ {l : List Lean.Expr} {i : Nat} {x : Lean.Expr},
      (l.map (Pure.instLevels lps' us))[i]? = some x →
        ∃ x₀, l[i]? = some x₀ ∧ Pure.instLevels lps' us x₀ = x := fun h => by
    simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  refine ErasesMR.rec
    (motive_1 := fun Γ Δ e tb _ => LvlOK σ e →
      ErasesMR E B lps σ (Γ{ls}) (Δ.instL ls) (Pure.instLevels lps' us e) tb)
    (motive_2 := fun Γ Δ k e br _ => LvlOK σ e →
      ErasesAltMR E B lps σ (Γ{ls}) (Δ.instL ls) k (Pure.instLevels lps' us e) br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h hok
  case bvar => intros; exact .bvar
  case fvar => intros; exact .fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAt _ ih hok
    have := ih hok
    rw [MLCtx.instL_pushLam] at this
    exact .lam (hA.instL hus) (let ⟨_, h⟩ := hAt; ⟨_, by simpa using h.instLevel ls⟩) this
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv ⟨_, hvt⟩ _ _ ihv ihb hok
    exact .letE (hv.instL hus) ⟨_, by simpa using hvt.instLevel ls⟩ (ihv hok.1) (ihb hok.2)
  case app =>
    intro f _ _ _ _ _ _ hns _ _ ihf iha hok
    refine .app (fun ⟨c, vs, hc, hs⟩ => hns ?_) (ihf hok.1) (iha hok.2)
    rw [instLevels_getAppFn] at hc
    obtain ⟨vs', hvs'⟩ := instLevels_eq_const hc
    exact ⟨c, vs', hvs', hs⟩
  case const => intro _ _ _ _ _ hat hsa hnr _; exact .const hat hsa hnr
  case fixVar =>
    intro _ _ _ _ _ _ _ hat hT hF _
    exact .fixVar hat (hT.instL hus) (by rw [MLCtx.findFix_instL, hF]; rfl)
  case constFix =>
    intro c ci pre us₀ _ _ _ ms i m hci hdef hcas hat hax hpre hB hi hn _ hcl hfv ih hok
    have hlen : us₀.length = ci.levelParams.length := by
      cases ci <;> simp only [ConstantInfo.isDefinition, reduceCtorEq] at hdef
      exact hok _ hci (.inr (.inl ⟨_, rfl⟩))
    rw [← fixDefs_instL ls ms] at hcl hfv ⊢
    refine .constFix hci hdef hcas hat hax hpre (hB.instL hus) (m := m.instL ls) (by rw [List.getElem?_map, hi]; rfl) hn
      (fun m' hm' => ?_) hcl hfv
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨p, hpT⟩ := hB.tr m₀ hm₀
    have hb := ih m₀ hm₀ (LvlOK_instLevels _ _ (TrM.lvlOK henv hE hsub hpT))
    rw [instLevels_comp hlen (TrM.levelsTr hpT), ← fixCtx_instL] at hb
    simpa [FixMember.instL] using hb
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnN hnp hid hle hlen _ ih hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN]
    refine .ctor hcv hnN hnp hid (by simpa using hle) (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ih i a₀ a' ha₀ ha' (has a₀ (mem ha₀))
  case cases =>
    intro c iv _ _ _ _ _ maj _ pre alts extra _ _ hco hnN hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .cases hco hnN (not_casesReduced_map hnr) hss hid (by simpa using hpre)
      (by simpa using halts) (ihm (has maj (by simp))) (by simpa using hbrs) hcf
      (fun i cn alt br k h1 h2 h3 h4 => ?_) (by simpa using hlex) (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap h2
      exact iha i cn a₀ br k h1 ha₀ h3 h4 (has a₀ (by simp [mem ha₀]))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihe i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ maj pre extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .casesReduced hco hfe hcs hcv hidx (by simpa using hpre) (iha (has alt (by simp)))
      (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
  case eta =>
    intro c _ _ _ _ _ _ _ heta _ ih hok
    rw [instLevels_mkAppN]
    exact .eta (etaSpine?_instLevels heta
      (fun ci hci => (LvlOK_mkAppN.1 hok).1 ci hci (etaSpine?_kind heta hci)) (hty c))
      (ih (LvlOK_etaSpine heta hok))
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih hok
    exact .proj hss hid hS hsort (ih hok)
  case litSmall => intro _ _ _ _ hk _; exact .litSmall hk
  case litBig =>
    intro _ _ _ _ _ hk _ ih _
    have h := ih (lvlOK_natLimbSplit H _)
    rw [instLevels_natLimbSplit] at h
    exact .litBig hk h
  case litVal => intro _ _ _ _ _; exact .litVal
  case natZero => intro _ _ _ _ _; exact .natZero
  case natSucc =>
    intro _ _ _ _ _ _ _ ih hok
    exact .natSucc (ih hok.2)
  case casesNat =>
    intros; rename_i hco hnat _ _ _ hlex _ ihd ihz ihs ihe hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .casesNat hco hnat (ihd (has _ (by simp))) (ihz (has _ (by simp)))
      (ihs (has _ (by simp))) (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
  case natRec =>
    intro _ _ _ _ _ _ as _ hcr hall hsat hlen _ hmot ih hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN]
    refine .natRec hcr hall (by simpa using hsat) (by simpa using hlen) (fun i a a' ha ha' => ?_) hmot
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ih i a₀ a' ha₀ ha' (has a₀ (mem ha₀))
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotMk hcq hk (iha (has _ (by simp))) (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotLift hcq hk (ihf (has _ (by simp))) (ihq (has _ (by simp))) (by simpa using hlex)
      fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
  case recLet =>
    intro c rv uc minors F _ _ _ maj maj' ps ms mins is extra mins' is' extra' hcr hnN hF hps hms hmins
      his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN, show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (Pure.instLevels lps' us) =
      ps.map (Pure.instLevels lps' us) ++ ms.map (Pure.instLevels lps' us) ++
        mins.map (Pure.instLevels lps' us) ++ is.map (Pure.instLevels lps' us) ++
          [Pure.instLevels lps' us maj] ++ extra.map (Pure.instLevels lps' us) by simp]
    refine .recLet hcr hnN (RecFixOf.instL hF) (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlm) (fun i a a' ha ha' => ?_) (by simpa using hli)
      (fun i a a' ha ha' => ?_) (ihmaj (has maj (by simp))) (by simpa using hle)
      (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihmin i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihis i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihext i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
  case recFix =>
    intro c rv uc minors F _ _ _ maj maj' ps ms mins is extra ws is' extra' hcr hnN hF hps hms hmins
      his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext hok
    have has := (LvlOK_mkAppN.1 hok).2
    rw [instLevels_mkAppN, show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (Pure.instLevels lps' us) =
      ps.map (Pure.instLevels lps' us) ++ ms.map (Pure.instLevels lps' us) ++
        mins.map (Pure.instLevels lps' us) ++ is.map (Pure.instLevels lps' us) ++
          [Pure.instLevels lps' us maj] ++ extra.map (Pure.instLevels lps' us) by simp]
    refine .recFix hcr hnN (RecFixOf.instL hF) (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlw) (fun i a a' ha ha' => ?_) hws (by simpa using hli)
      (fun i a a' ha ha' => ?_) (ihmaj (has maj (by simp))) (by simpa using hle)
      (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihmin i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihis i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihext i a₀ a' ha₀ ha' (has a₀ (by simp [mem ha₀]))
  case mdata => intro _ _ _ _ _ _ _ ih hok; exact .mdata (ih hok)
  case box =>
    intro _ _ _ _ hb _
    obtain ⟨t, ht, hie⟩ := hb
    exact .box ⟨_, ht.instL hus, IsErasable.instL_ctx ls hie⟩
  case done => intro _ _ _ _ _ _ ih hok; exact .done (ih hok)
  case alam =>
    intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih hok
    have := ih hok
    rw [MLCtx.instL_pushLam] at this
    exact .lam (hA.instL hus) (let ⟨_, h⟩ := hAt; ⟨_, by simpa using h.instLevel ls⟩) this
  case intro =>
    intro _ _ _ e _ _ _ _ _ _ _ he hty' _ ih hok
    have := ih ⟨LvlOK_lift hok, trivial⟩
    rw [MLCtx.instL_pushLam,
      show Pure.instLevels lps' us (.app (e.liftLooseBVars' 0 1) (.bvar 0)) =
        .app ((Pure.instLevels lps' us e).liftLooseBVars' 0 1) (.bvar 0) by
          rw [← instLevels_lift]; rfl] at this
    exact .intro (he.instL hus) (by simpa using hty'.instLevel ls) this


end

/-- **Universe instantiation of closed terms.** -/
theorem _root_.EraseProof.Machine.ErasesMR.instLevels {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {P : List ConstantInfo} {lps₀ lps lps' : List Name} {us : List Level} {lenv : GlobalDeclarations}
    (H : MachineEnv E B lps₀ σ lenv)
    {ls : Fin lps'.length → Metalean.Level lps.length} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps'.length 0} {tb : LBTerm} (henv : ProgEnv P ζ E B)
    (hE : Metalean.EnvWF E) (hsub : SubEnv σ.decls P) (hus : TrLevels lps us lps'.length = some ls)
    (he : TrM E B lps' .nil List.nil e t) (h : ErasesMR E B lps' σ .nil List.nil e tb) :
    ErasesMR E B lps σ .nil List.nil (Pure.instLevels lps' us e) tb := by
  simpa [MLCtx.instL] using
    ErasesMR.instL_gen H henv hE hsub hus h (RelLevels.TrM.lvlOK henv hE hsub he)

end EraseProof.MachineMR
