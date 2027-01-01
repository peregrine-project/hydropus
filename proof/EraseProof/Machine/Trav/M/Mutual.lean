import EraseProof.Machine.Trav.M.Let
import EraseProof.Machine.Trav.M.FVars

/-!
# The values that `visitMutual` erases are read by the traversal

`visitMutual` erases the value of a declaration that is neither a theorem nor a recognized `casesOn`
constant. `value_readM`: such a value is one of the expressions that the traversal reads from the
program's closure (`ReadExpr`), so conditions on the read expressions apply to it.

Counterpart: MetaRocq's `erase_constant_body` (`MR E/ErasureFunction.v:1309`), called in the
`ConstantDecl` step of MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM ErasesDeclM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

/-- The closure conditions of the `visitMutual` step at `.machine` beyond `CoreEnvM`: kernames
are injective, the compiled pre-definitions are related to the program (`PreDefsOK`), mention only
constants of the closure, are closed, pass the fragment test and do not mention `Int.casesOn`, and
the values the traversal reads pass the fragment test. -/
structure MutEnvM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) :
    Prop where
  inj : KernameInj decls
  pre : PreDefsOK E B view cfg P
  preRead : ∀ ci ∈ decls, ∀ p, preDef? view cfg ci = some p →
    (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
    ConstsIn (fun c => (findDecl decls c).isSome) p ∧ FVarsIn (fun _ => False) p ∧ Q p ∧
      FrameM.MachineFreeM cfg p
  readQ : ∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → Q x

/-- `MutEnvM` with the fragment conditions on the values asked only of the declarations whose
names are not excluded by `X` (T7: with `X` the names of `natMachineDeps`, which are registered
before the traversal, so `visitMutual` never reads their values); the constants of every compiled
pre-definition stay in the closure (`preConsts`, for the scopes). -/
structure MutEnvMR {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (X : Name → Prop)
    (Q : Lean.Expr → Prop) : Prop where
  inj : KernameInj decls
  pre : PreDefsOK E B view cfg P
  preConsts : ∀ ci ∈ decls, ∀ p, preDef? view cfg ci = some p →
    (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
    ConstsIn (fun c => (findDecl decls c).isSome) p
  preRead : ∀ ci ∈ decls, ¬ X ci.name → ∀ p, preDef? view cfg ci = some p →
    (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
    ConstsIn (fun c => (findDecl decls c).isSome) p ∧ FVarsIn (fun _ => False) p ∧ Q p ∧
      FrameM.MachineFreeM cfg p
  readQ : ∀ ci ∈ decls, ¬ X ci.name → ∀ x, ReadExpr decls ci x → Q x

theorem MutEnvM.toR {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (h : MutEnvM E B P decls view cfg Q) (X : Name → Prop) : MutEnvMR E B P decls view cfg X Q :=
  ⟨h.inj, h.pre, fun ci hci p hp hcs => (h.preRead ci hci p hp hcs).1,
    fun ci hci _ p hp hcs => h.preRead ci hci p hp hcs, fun ci hci _ x hx => h.readQ ci hci x hx⟩

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- `StateOKM` reads only the registered constants and inductive types and the λ□ environment. -/
theorem StateOKM.congr {st st' : ErasureState} (h : StateOKM E B σ st)
    (hc : st'.constants = st.constants) (hi : st'.inductives = st.inductives)
    (hg : st'.gdecls = st.gdecls) : StateOKM E B σ st' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by rw [hc, hg]; exact h1, by rw [hi, hg]; exact h2, by rw [hc, hi, hg]; exact h3,
    by rw [hi]; exact h4, by rw [hg]; exact h5⟩

/-- `addAxiom` at the pure backend, on an unregistered constant of the closure that has no value or
is remapped and that the λ□ environment holds as a constant: it registers the constant with an
empty body, and the invariant holds after it; the λ□ environment grows by the fresh entry.
Reference: the `None` case of `erase_constant_body` (`MR E/ErasureFunction.v:1309`); the remapped
case of `erases_constant_body`. -/
theorem addAxiom_okM {st : ErasureState} {tc : TravCtx} {pc : PureCtx} {ps : PureState} {c : Name}
    {ci : ConstantInfo} (hok : StateOKM E B σ st) (hinj : KernameInj σ.decls)
    (hc : findDecl σ.decls c = some ci) (hnb : KnNotBlock σ c)
    (hnew : st.constants[c]? = none)
    (hax : ci.value? (allowOpaque := true) = none ∨ σ.axiomatized ci = true) :
    ∃ st', (addAxiom (m := PureM) c).runPure st tc pc ps = .ok (((), st'), ps) ∧
      st'.constants = st.constants.insert c (toKername c) ∧
      StateOKM E B σ st' ∧ LenvExt st.gdecls st'.gdecls := by
  have hd : ErasesDeclM E B σ ci ⟨none⟩ := by
    unfold ErasesDeclM
    split
    · rfl
    · rename_i hv
      rcases hax with hax | hax
      · rw [hax] at hv
        cases hv
      · exact .inl ⟨hax, rfl⟩
  have hmem : ¬ c ∈ st.constants := by
    rw [Erasure.AssocMap.mem_iff_isSome_getElem?, hnew]
    exact Bool.false_ne_true
  refine ⟨_, ?_, rfl, hok.register hinj hc hnb hnew hd fun b hb => nomatch hb⟩
  simp only [EraseT.runPure, addAxiom, Erasure.AssocMap.contains_iff_mem, StateT.run_bind,
    StateT.run_get, pure_bind, hmem, ↓reduceIte, StateT.run_modify, ReaderT.run_pure,
    StateT.run_pure]
  rfl

end

/-- The context of `visitMutual`'s fixpoint branch, whose only fix variable is the visited constant,
avoids `X` when the constant is outside `X`. -/
theorem fixFree_one {X : Name → Prop} {c n : Name} {x : FVarId} {l : LocalContext}
    {ls : List Erasure.Local} {cfg : ErasureConfig} (hc : ¬ X c) :
    FixFree X ⟨l, ls, some (Erasure.AssocMap.ofList [(c, x)]), cfg, n⟩ := by
  intro c' y h
  obtain ⟨h1, -⟩ := ofList_one (n := c) (x := x) h
  rw [h1]
  exact hc

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- A value that `visitMutual` erases (of a declaration of `decls` that is neither a theorem nor a
recognized `casesOn` constant) is read by the traversal (`ReadExpr`). -/
theorem value_readM {d : Name} {cd : ConstantInfo}
    {w : Lean.Expr} (hcd : findDecl decls d = some cd) (hw : cd.value? (allowOpaque := true) = some w)
    (hthm : IsThm cd = false) (hcs : casesInfo? decls d = none) : ReadExpr decls cd w := by
  have hn := (findDecl_eq_some hcd).2
  cases cd with
  | defnInfo dv =>
    cases hw
    refine .inr (.inl ⟨dv, rfl, rfl, ?_⟩)
    have hn' : dv.name = d := hn
    simp [EvalEnv.casesOn?, hn', hcs]
  | opaqueInfo o => cases hw; exact .inr (.inr ⟨o, rfl, rfl⟩)
  | thmInfo _ => cases hthm
  | _ => cases hw

/-- A value that `visitMutual` erases (of a declaration of `decls` that is neither a theorem nor a
recognized `casesOn` constant, that the configuration does not axiomatize, and that has no compiled body) mentions only
constants of `decls` (`CoreEnvM.deps`, `DepClosedA`: an axiomatized declaration takes the axiom
branch, and of one with a compiled body that body is erased; its value is not read). -/
theorem value_constsM (hG : CoreEnvM E B P decls view cfg) {d : Name} {cd : ConstantInfo}
    {w : Lean.Expr} (hcd : findDecl decls d = some cd) (hw : cd.value? (allowOpaque := true) = some w)
    (hthm : IsThm cd = false) (hcs : casesInfo? decls d = none)
    (hax : axiomatized view cfg cd = false) (hp : preDef? view cfg cd = none) :
    ConstsIn (fun x => (findDecl decls x).isSome) w ∧ ReadExpr decls cd w := by
  have hr := value_readM hcd hw hthm hcs
  exact ⟨(hG.deps _ (findDecl_eq_some hcd).1).1 w hr (.inl (valueUnread_of_none hax hp)), hr⟩

/-- `value_constsM` under `DepClosed` (every value of the closure, axiomatized or not, mentions
only constants of `decls`). -/
theorem value_constsMD (hdc : DepClosed decls) {d : Name} {cd : ConstantInfo}
    {w : Lean.Expr} (hcd : findDecl decls d = some cd) (hw : cd.value? (allowOpaque := true) = some w)
    (hthm : IsThm cd = false) (hcs : casesInfo? decls d = none) :
    ConstsIn (fun x => (findDecl decls x).isSome) w ∧ ReadExpr decls cd w := by
  have hr := value_readM hcd hw hthm hcs
  exact ⟨(hdc _ (findDecl_eq_some hcd).1).1 w hr, hr⟩

/-- The declarations of `decls` after a declaration of the program form a scope: what
`visitMutual` erases for one of them mentions only declarations after it (`ProgEnv.value_suffix`),
or, for a compiled pre-definition, itself and declarations after it (`PreDefsOK`). Reference:
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`), where the declarations are
erased in the order of the environment. -/
theorem suffixScopeMR (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    {X : Name → Prop} (hM : MutEnvMR E B P decls view cfg X Q) {pre post : List ConstantInfo}
    {ci : ConstantInfo} (hsplit : P = pre ++ ci :: post) :
    ScopeOK view cfg decls (fun d => (findDecl decls d).isSome ∧ d ∈ post.map (·.name)) := by
  have hnd := ProgEnv.fresh hG.prog
  rintro d ⟨hds, hdp⟩
  obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.1 hds
  refine ⟨cd, hcd, fun w hw hthm' hcs' d' hd' => ?_⟩
  obtain ⟨cd', hcd', hn'⟩ := List.mem_map.1 hdp
  obtain ⟨hmP, hnP⟩ := findDecl_eq_some (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcd)
  have heq : cd' = cd := List.inj_on_of_nodup_map hnd
    (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hcd')) hmP
    (hn'.trans hnP.symm)
  subst heq
  obtain ⟨post₁, post₂, hpost⟩ := List.append_of_mem hcd'
  have hsplit' : P = (pre ++ ci :: post₁) ++ cd' :: post₂ := by rw [hsplit, hpost]; simp
  have hin : d' ∈ post₂.map (·.name) → d' ∈ post.map (·.name) := fun h => by
    rw [hpost]
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    exact .inr (.inr h)
  rw [TravFrame.declView_value] at hw
  rcases hp : preDef? view cfg cd' with _ | p
  · rw [hp] at hw
    exact ⟨ConstsIn.nameOccurs (value_constsMD hdc hcd hw hthm' hcs').1 hd',
      hin (ConstsIn.nameOccurs (ProgEnv.value_suffix hG.prog hw hthm' _ post₂ hsplit') hd')⟩
  · rw [hp] at hw
    cases hw
    have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ cd'.name).isNone := by
      simp [EvalEnv.casesOn?, hnP, hcs']
    have hpd := hM.preConsts cd' (findDecl_eq_some hcd).1 _ hp hcsn
    obtain ⟨hcons, -⟩ := hM.pre _ _ _ _ hsplit' hp
    refine ⟨ConstsIn.nameOccurs hpd hd', ?_⟩
    rcases ConstsIn.nameOccurs hcons hd' with h | h
    · rw [h, hnP]; exact hdp
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
      exact hin (hz2 ▸ List.mem_map_of_mem hz1)

/-- A declaration of the program is not after itself. -/
theorem not_mem_postM (hG : CoreEnvM E B P decls view cfg) {pre post : List ConstantInfo}
    {ci : ConstantInfo} (hsplit : P = pre ++ ci :: post) : ci.name ∉ post.map (·.name) := by
  have hnd := ProgEnv.fresh hG.prog
  rw [hsplit, List.map_append, List.map_cons] at hnd
  have := (List.nodup_append.1 hnd).2.1
  rw [List.nodup_cons] at this
  exact this.1

/-- The value of a declaration of `decls` that `visitMutual` erases has a scope that does not hold
the declaration: its constants are declarations of `decls` after it in the program. This is what
keeps the traversal from registering a constant while it erases the constant's own value.
Reference: `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`), where the
declarations are erased in the order of the environment. -/
theorem valueScopeMR (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    {X : Name → Prop} (hM : MutEnvMR E B P decls view cfg X Q) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) {v : Lean.Expr} (hv : ci.value? (allowOpaque := true) = some v)
    (hthm : IsThm ci = false) (hcs : casesInfo? decls c = none) :
    ∃ S', ScopeOK view cfg decls S' ∧ (∀ d, nameOccurs d v = true → S' d) ∧ ¬ S' c := by
  obtain ⟨hm, hn⟩ := findDecl_eq_some (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  refine ⟨_, suffixScopeMR hG hdc hM hsplit, fun d hd => ?_, fun h => not_mem_postM hG hsplit (hn ▸ h.2)⟩
  exact ⟨ConstsIn.nameOccurs (value_constsMD hdc hci hv hthm hcs).1 hd,
    ConstsIn.nameOccurs (ProgEnv.value_suffix hG.prog hv hthm pre post hsplit) hd⟩

/-- The compiled pre-definition of a declaration of `decls` has a scope that does not hold the
declaration, apart from the declaration itself, which the fixpoint's variable erases: its other
constants are declarations of `decls` after it in the program (`PreDefsOK`). This is what keeps
the traversal from registering the declaration while it erases its fixpoint's body. Reference:
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem preScopeMR (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    {X : Name → Prop} (hM : MutEnvMR E B P decls view cfg X Q) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) {p : Lean.Expr} (hp : preDef? view cfg ci = some p)
    (hcs : casesInfo? decls c = none) :
    ∃ S', ScopeOK view cfg decls S' ∧ (∀ d, nameOccurs d p = true → d = c ∨ S' d) ∧ ¬ S' c := by
  obtain ⟨hm, hn⟩ := findDecl_eq_some (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
    simp [EvalEnv.casesOn?, hn, hcs]
  have hpd := hM.preConsts ci (findDecl_eq_some hci).1 p hp hcsn
  obtain ⟨hcons, -⟩ := hM.pre _ _ _ _ hsplit hp
  refine ⟨_, suffixScopeMR hG hdc hM hsplit, fun d hd => ?_, fun h => not_mem_postM hG hsplit (hn ▸ h.2)⟩
  rcases ConstsIn.nameOccurs hcons hd with h | h
  · exact .inl (h.trans hn)
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
    exact .inr ⟨ConstsIn.nameOccurs hpd hd, hz2 ▸ List.mem_map_of_mem hz1⟩


/-- The fixpoint branch of the `visitMutual` step, on a definition `c` with a compiled
pre-definition `p` (`Erasure.preDef?`), which `PureM.declInfo?` returns as its value
(`TravFrame.declView`): one fresh fix variable `x` bound to `c` (`TravCtx.fixvars`), the
pre-definition erased in the empty context with `x` a fix-variable local standing for `c`'s
translation at its own level parameters (`CtxOK.fixvars`; every occurrence of `c` in `p` is at
them, `PreDefsOK`), the body closed by `mkDef` (`toBvar x 0`), and `c` registered as the λ□
fixpoint (`StateOK.register` with `ErasesDecl`'s fixpoint disjunct); the traversal cannot
register `c` while it erases the body, whose scope does not hold `c` (`CoreEnv.preScope`). The
inlining bookkeeping keeps the state invariant (`KeepsCG`). Reference: the `tFix` case of `erase`
(`MR E/ErasureFunction.v:1022`) in `erase_constant_body` (`MR E/ErasureFunction.v:1309`);
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem visitMutualM_fix_stepR (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    {X : Name → Prop} (hM : MutEnvMR E B P decls view cfg X Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    {I : ErasureState → Prop} (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (hX : ∀ {st : ErasureState} {c : Name}, I st → st.constants[c]? = none → ¬ X c)
    (ih : StepIHMI E B view cfg decls I X Q fuel) {c : Name} {ci : ConstantInfo} {p : Lean.Expr}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    (hsc : ScopeOKX view cfg decls X S) (hS : S c) (hcfg : tc.config = cfg)
    (hcs : casesInfo? decls c = none) (hci : findDecl decls c = some ci)
    (hp : preDef? view cfg ci = some p) (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hI : I st) (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps =
      .ok (((), st'), ps')) :
    GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ ∃ kn, st'.constants[c]? = some kn := by
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci with
    | defnInfo d => exact ⟨d, rfl⟩
    | _ => simp [preDef?] at hp
  have hciP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
  obtain ⟨hmP, hname⟩ := findDecl_eq_some hciP
  have hci' : ConstantInfo.defnInfo d ∈ decls := (findDecl_eq_some hci).1
  have hnb : KnNotBlock (evalEnvOf view cfg decls) c := knNotBlock_of_emits hG.bn hci rfl
  have hall : d.all = [c] := by
    rw [← hname]; exact hM.pre.single _ hmP
  have hocclam : nameOccurs d.name p = true ∧ p.isLambda = true := by
    simp only [preDef?] at hp
    split at hp
    · split at hp
      · rename_i hcond
        cases hp
        simp only [Bool.and_eq_true] at hcond
        have h1 := hcond.1.2
        rw [hall] at h1
        simpa using And.intro h1 hcond.2
      · cases hp
    · cases hp
  obtain ⟨hocc, hlam⟩ := hocclam
  have hlen : (ConstantInfo.defnInfo d).all.length = 1 := by
    rw [show (ConstantInfo.defnInfo d).all = d.all from rfl, hall]; rfl
  have hcsN : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩
      (ConstantInfo.defnInfo d).name).isNone := by simp [EvalEnv.casesOn?, hname, hcs]
  obtain ⟨-, hpcl, hpq, hpmf⟩ := hM.preRead _ hci' (by rw [hname]; exact hX hI hnew) p hp hcsN
  obtain ⟨P₁, P₀, hsplit⟩ := List.append_of_mem hmP
  obtain ⟨-, hcat, pM, TM, hptr, -, hpty⟩ := hM.pre P₁ _ P₀ p hsplit hp
  obtain ⟨η, hBc, -⟩ := ProgEnv.lookup_def hG.prog hciP
  obtain ⟨-, -, -, tf, -, htf, -⟩ := ProgEnv.lookup hG.prog hG.wf hciP
  have hdv : TravFrame.declView view cfg (.defnInfo d) = .defnInfo { d with value := p } := by
    unfold TravFrame.declView
    rw [hp]
  -- an axiom: `addAxiom` registers it
  have haxiom : ∀ {sd : ErasureState}, sd.constants = st.constants →
      sd.inductives = st.inductives → sd.gdecls = st.gdecls →
      axiomatized view cfg (.defnInfo d) = true →
      (addAxiom (m := PureM) c).runPure sd tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧
        ∃ kn, st'.constants[c]? = some kn := by
    intro sd hcd hid hgd hax hrun
    obtain ⟨st'', hrun'', hc'', hok'', hext''⟩ :=
      addAxiom_okM (StateOKM.congr hok hcd hid hgd) hM.inj hci hnb (by rw [hcd]; exact hnew) (.inr hax)
    rw [hrun''] at hrun
    cases hrun
    refine ⟨⟨hok'', by rw [← hgd]; exact hext'', Nat.le_refl _, fun c' kn h0 h1 => ?_⟩,
      toKername c, by rw [hc'']; exact Erasure.AssocMap.getElem?_insert_self⟩
    rw [hc'', Erasure.AssocMap.getElem?_insert] at h1
    split at h1
    · rename_i hcc
      rw [← beq_iff_eq.1 hcc]
      exact hS
    · rw [hcd, h0] at h1
      cases h1
  rw [visitMutual, runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM)
      tc.config c) : EraseT PureM _).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.defnInfo { d with value := p }), st), ps) by
    show Except.ok (((findConst decls c).map (TravFrame.declView view tc.config), st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hci, hcfg]
    show Except.ok ((some (TravFrame.declView view cfg (.defnInfo d)), st), ps) = _
    rw [hdv], ok_bind'] at hrun
  generalize hci₁ : ConstantInfo.defnInfo { d with value := p } = ci₁ at hrun
  have hall₁ : ci₁.all = [c] := by rw [← hci₁]; exact hall
  have hname₁ : ci₁.name = c := by rw [← hci₁]; exact hname
  have hv₁ : ci₁.value? (allowOpaque := true) = some p := by rw [← hci₁]; rfl
  have hv₁' : ci₁.value! (allowOpaque := true) = p := by rw [← hci₁]; rfl
  have hlen₁ : ci₁.all.length = 1 := by rw [hall₁]; rfl
  dsimp only at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some ci₁)
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((ci₁, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure
    st tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure
    st tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  simp only [hlen₁, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hrun
  generalize view.inlineAttr? c = ia at hrun
  rcases ia with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] at hrun
  -- the `@[inline]` bookkeeping before the value touches only `inlinings`
  all_goals first
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sa⟩, pa⟩, h1, hrun⟩ := hrun
       obtain ⟨ca, ia, ga, hpa⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pa
       dsimp only at hrun
       rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sb⟩, pb⟩, h2, hrun⟩ := hrun
       obtain ⟨cb, ib, gb, hpb⟩ :=
         KeepsCG.modify (pc := ⟨decls, view⟩) (fun _ => ⟨rfl, rfl, rfl⟩) _ _ _ _ _ _ h2
       subst pb
       dsimp only at hrun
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
    rw [runPure_bind, show (liftM (Backend.isExtern (m := PureM) c) : EraseT PureM Bool).runPure
      sb tc ⟨decls, view⟩ ps = .ok ((view.isExtern c, sb), ps) from rfl, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_read_bind, hcfg] at hrun
  all_goals
    cases hie : view.isExtern c <;> cases hext : cfg.1 <;> simp only [hv₁, hie, hext] at hrun
  all_goals try first
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sd⟩, pd⟩, h1, hrun⟩ := hrun
       obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pd
       dsimp only at hrun
       exact haxiom (cd.trans hcb) (id.trans hib) (gd.trans hgb)
         (by rw [axiomatized, hlen, hname, hie, hext]; decide) hrun)
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sb⟩, pd⟩, h1, hrun⟩ := hrun
       obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pd
       dsimp only at hrun
       replace hcb := cd.trans hcb
       replace hib := id.trans hib
       replace hgb := gd.trans hgb
       clear cd id gd h1)
  -- the fixpoint: one fix variable, the pre-definition erased under it, then registered
  all_goals
    have hax : axiomatized view cfg (.defnInfo d) = false := by
      rw [axiomatized, hlen, hname, hie, hext]; decide
    have hno : name_occurs (m := PureM) c p = true := by rw [name_occurs_eq, ← hname]; exact hocc
    simp only [Option.getD_some, hno, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
    rw [hall₁] at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨ids, s0⟩, p0⟩, hids, hrun⟩ := OracleWhnf.ok_of_bind hrun
    change Except.ok (([pureFVar ps.next], sb), (⟨ps.next + 1⟩ : PureState)) = _ at hids
    cases hids
    dsimp only at hrun
    rw [runPure_withReader, runPure_bind] at hrun
    obtain ⟨⟨⟨defs, st₃⟩, ps₃⟩, hdefs, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [List.mapM_cons, List.mapM_nil, runPure_bind] at hdefs
    obtain ⟨⟨⟨df, s1⟩, p1⟩, hdf, hdefs⟩ := OracleWhnf.ok_of_bind hdefs
    change Except.ok (([df], s1), p1) = _ at hdefs
    cases hdefs
    rw [ite_eq_left (by rw [hname₁]; exact beq_self_eq_true c), runPure_bind] at hdf
    obtain ⟨⟨⟨ci₂, s2⟩, p2⟩, hci₂, hdf⟩ := OracleWhnf.ok_of_bind hdf
    cases hci₂
    dsimp only at hdf
    rw [runPure_bind] at hdf
    obtain ⟨⟨⟨t, st₂⟩, ps₂⟩, hW, hdf⟩ := OracleWhnf.ok_of_bind hdf
    rw [runPure_withReader, runPure_read_bind, runPure_bind] at hW
    obtain ⟨⟨⟨v₁, s₁⟩, p₁⟩, hpr, hW⟩ := OracleWhnf.ok_of_bind hW
    cases hpr
    rw [hv₁'] at hW
    rw [runPure_bind, etaFixBody_of_isLambda (by rw [hv₁']; exact hlam), ok_bind'] at hdf
    change (mkDef (m := PureM) c (List.cons c List.nil) t).runPure st₂ _ ⟨decls, view⟩ ps₂ = _ at hdf
    rw [mkDef_one rfl] at hdf
    simp only [Except.ok.injEq, Prod.mk.injEq] at hdf
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdf
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨u0, s6⟩, p6⟩, hloop, hrun⟩ := OracleWhnf.ok_of_bind hrun
    have hend : st' = s6 ∧ ps' = p6 := by cases hrun; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hend
    rw [show (List.map (remove_unsafe_rec (m := PureM)) (List.cons c List.nil)).zipIdx = [(c, 0)] from rfl,
      List.forIn_cons, runPure_bind] at hloop
    obtain ⟨⟨⟨r0, s4⟩, p4⟩, hbody, hloop⟩ := OracleWhnf.ok_of_bind hloop
    dsimp only at hbody
    rw [runPure_bind] at hbody
    obtain ⟨⟨⟨_, s5⟩, p5⟩, hm, hbody⟩ := OracleWhnf.ok_of_bind hbody
    cases hm
    obtain ⟨hc', hi', hg', hps⟩ := (by
      repeat' first
        | with_reducible_and_instances first
          | exact KeepsCG.pure _
          | exact KeepsCG.get
          | refine KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩
          | refine KeepsCG.bind ?_ fun _ => ?_ : KeepsCG ⟨decls, view⟩ _) _ _ _ _ _ _ hbody
    have hend : st' = s4 ∧ ps' = p4 := by
      cases r0 <;> dsimp only at hloop <;> (try rw [List.forIn_nil] at hloop) <;> cases hloop <;>
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hend
    -- the pre-definition erased in the empty context, the fix variable a fix-variable local
    have hctx0 : CtxOK E B (ConstantInfo.defnInfo d).levelParams
        (.nil : Metalean.Ctx ζ (ConstantInfo.defnInfo d).levelParams.length 0 0)
        (List.cons (some (pureFVar ps.next), MLDecl.vfix tf) List.nil) cfg
        (⟨tc.lctx, List.nil, some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]), tc.config, c⟩ : TravCtx) ⟨ps.next + 1⟩ := by
      refine ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun k hk => ?_, fun c' y hy => ?_, hcfg⟩
      · have hne : (pureFVar ps.next == pureFVar k) = false := by
          rcases Bool.eq_false_or_eq_true (pureFVar ps.next == pureFVar k) with h' | h'
          · have := pureFVar_inj ((fvarId_beq_iff _ _).mp h')
            dsimp only at hk; omega
          · exact h'
        simp [MLCtx.findF, hne]
      · obtain ⟨hc'', hy'⟩ := ofList_one hy
        rw [hc'', hy']
        refine ⟨fun b hb => ?_, tf, ?_, ?_⟩
        · rw [hBc] at hb; cases hb; rfl
        · rw [← hname]; exact htf.mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · simp [MLCtx.findFix, MLDecl.fixVal?]
    have hW' : (visitExpr (m := PureM) fuel p).runPure sb
        (⟨tc.lctx, List.nil, some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]), tc.config, c⟩ : TravCtx) ⟨decls, view⟩ ⟨ps.next + 1⟩ = .ok ((t, st₂), ps₂) := by
      rw [← hW]
      exact (((FrameM.trav hD fuel).expr (S := fun _ => False) ⟨hpcl, hpmf⟩ sb ⟨ps.next + 1⟩
        ⟨tc.lctx, [], some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]), tc.config, c⟩
        tc.locals List.nil hcfg (fun _ h => h.elim) (fun _ h => h.elim)).1).symm
    have hokb := StateOKM.congr hok hcb hib hgb
    have htrp : TrM E B (ConstantInfo.defnInfo d).levelParams Metalean.Ctx.nil
        (List.cons (some (pureFVar ps.next), MLDecl.vfix tf) List.nil) p pM :=
      hptr.mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    have hpS : ∀ d', nameOccurs d' p = true → S d' := by
      obtain ⟨ci₀, hci₀, hval₀⟩ := ScopeOKX.get hsc hS (hX hI hnew)
      rw [hci] at hci₀
      cases hci₀
      exact hval₀ p (by rw [hdv]; rfl) rfl hcs
    have hinS : ∀ {S₀ : Name → Prop}, (∀ d', nameOccurs d' p = true → d' = c ∨ S₀ d') →
        ∀ d' us, OccursAt d' us p →
          InScope ⟨tc.lctx, [], some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]), tc.config, c⟩
            (ConstantInfo.defnInfo d).levelParams S₀ d' us := by
      intro S₀ h d' us ho
      refine ⟨fun hn => ?_, fun hs => ?_⟩
      · rcases h d' ho.nameOccurs with rfl | h'
        · simp [Erasure.AssocMap.ofList_singleton] at hn
        · exact h'
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
        obtain ⟨hd', -⟩ := ofList_one hy
        rw [hd', ← hname] at ho
        exact ConstAt.occursAt hcat ho
    have ⟨her, hdeps, hgr⟩ := ih.expr fuel (Nat.le_refl _) p hctx0 hsc
      (hinS fun d' h => .inr (hpS d' h)) hpq hokb (hK.congr hcb hI) (fixFree_one (hX hI hnew)) htrp ⟨TM, hpty⟩ hW'
    obtain ⟨S', hsc', hpS', hcS'⟩ := preScopeMR hG hdc hM hci hp hcs
    obtain ⟨-, -, hgr'⟩ := ih.expr fuel (Nat.le_refl _) p hctx0 (ScopeOK.toX hsc') (hinS hpS') hpq
      hokb (hK.congr hcb hI) (fixFree_one (hX hI hnew)) htrp ⟨TM, hpty⟩ hW'
    have hnew₂ : st₂.constants[c]? = none := by
      cases h : st₂.constants[c]? with
      | none => rfl
      | some kn => exact (hcS' (hgr'.scope c kn (by rw [hcb]; exact hnew) h)).elim
    have hcl0 : closedn 0 t = true := by
      have := ErasesM.closed htrp her
      rwa [countP_none hctx0.nobv] at this
    have hcl1 := closedn_toBvar (pureFVar ps.next) t 0 hcl0
    have hfv1 : ∀ y, hasFVar y (toBvar (pureFVar ps.next) 0 t) = false := by
      intro y
      cases hy : hasFVar y (toBvar (pureFVar ps.next) 0 t)
      · rfl
      · obtain ⟨h1, h2⟩ := hasFVar_toBvar _ y t 0 hy
        refine (h2 (ErasesM.hasFVar_of her (· = pureFVar ps.next) (fun y' t' h => ?_)
          (KFV.of_fvarsIn (fvarsIn_mono (fun _ h => h.elim) hpcl)) y h1)).elim
        simp only [MLCtx.findFix] at h
        split at h
        · exact ((fvarId_beq_iff _ _).mp ‹_›).symm
        · cases h
    have hd : ErasesDeclM E B (evalEnvOf view cfg decls) (.defnInfo d)
        ⟨some (.fix [⟨fixDefName c, toBvar (pureFVar ps.next) 0 t, 0⟩] 0)⟩ := by
      unfold ErasesDeclM
      rw [show (ConstantInfo.defnInfo d).value? (allowOpaque := true) = some d.value from rfl]
      exact .inr (.inr ⟨hax, erasesDeclM_fix1 (by rw [hname]; exact hci) hp (by rw [hname]) hcat ⟨pM, hptr⟩ htf her hcl1 hfv1⟩)
    obtain ⟨hok₃, hext₃⟩ := hgr.inv.register hM.inj hci hnb hnew₂ hd fun b hb => by
      cases hb
      refine ⟨.fix fun d' hd' => ?_, ?_, fun y => ?_⟩
      · simp only [List.mem_singleton] at hd'
        subst hd'
        exact ErasesDepsM.toBvar hdeps 0
      · simpa [closedn, closednD] using hcl1
      · simpa [hasFVar, hasFVarD] using hfv1 y
    refine ⟨⟨StateOKM.congr hok₃ hc' hi' hg', ?_, hps ▸ Nat.le_trans (Nat.le_succ _) hgr.next, ?_⟩,
      toKername c, ?_⟩
    · rw [hg', ← hgb]
      exact LenvExt.trans hgr.ext hext₃
    · intro c' kn h0 h1
      rw [hc'] at h1
      change (st₂.constants.insert c (toKername c))[c']? = some kn at h1
      rw [Erasure.AssocMap.getElem?_insert] at h1
      split at h1
      · rename_i hcc
        rw [← beq_iff_eq.1 hcc]
        exact hS
      · exact hgr.scope c' kn (by rw [hcb]; exact h0) h1
    · rw [hc']
      exact Erasure.AssocMap.getElem?_insert_self

/-- The `visitMutual` step, from `visitExpr` at `fuel`: an axiom, or a remapped declaration, is
registered by `addAxiom` (`addAxiom_ok`); a definition's or an opaque's value, which is not
recursive (`isRecursiveDecl_false`), is erased in the empty context (it is closed, so as under the
caller's locals, `FrameM.visit_agreeM`), and registered with its erasure (`StateOKM.register`); the
traversal cannot register the constant while it erases the value, whose scope does not hold it
(`CoreEnv.valueScope`). The inlining bookkeeping keeps the state invariant (`KeepsCG`). A
definition with a compiled pre-definition is erased as a fixpoint (`visitMutual_fix_step`).
Reference: `erase_constant_body` (`MR E/ErasureFunction.v:1309`) in the `ConstantDecl` step of
`erase_global_deps` (`MR E/ErasureFunction.v:1602`); `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem visitMutualM_stepR (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    {X : Name → Prop} (hM : MutEnvMR E B P decls view cfg X Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    {I : ErasureState → Prop} (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (hX : ∀ {st : ErasureState} {c : Name}, I st → st.constants[c]? = none → ¬ X c)
    (ih : StepIHMI E B view cfg decls I X Q fuel) {c : Name} :
    MutualSpecMI E B view cfg decls I X (fuel + 1) c := by
  intro S st tc ps st' ps' hsc hS hcfg hnt hcs hemc hok hI hnew hrun
  obtain ⟨ci, hci, hem⟩ := hemc
  rcases hpd : preDef? view cfg ci with _ | p
  swap
  · exact visitMutualM_fix_stepR hG hdc hM hD hK hX ih hsc hS hcfg hcs hci hpd hok hI hnew hrun
  have hdv : TravFrame.declView view cfg ci = ci := by
    unfold TravFrame.declView
    rw [hpd]
    cases ci <;> rfl
  have hciP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
  obtain ⟨hmP, hname⟩ := findDecl_eq_some hciP
  have hnb : KnNotBlock (evalEnvOf view cfg decls) c := by
    rcases hem with hem | ⟨q, rfl, hk⟩
    · exact knNotBlock_of_emits hG.bn hci hem
    · exact quot_knNotBlock hG.prog hciP hk
  have hci' : ci ∈ decls := (findDecl_eq_some hci).1
  have hthm : IsThm ci = false := by
    cases ci with
    | thmInfo v => exact absurd hci (hnt v)
    | _ => rfl
  have hall : ci.all.length = 1 := by
    cases hv : ci.value? (allowOpaque := true) with
    | some v =>
      rw [(NonRec.ProgEnv.scoped hG.prog hmP (NonRec.single_of_phase (hG.phase _ hci') hpd) hv).1]; rfl
    | none =>
      rcases hem with hem | ⟨q, rfl, -⟩
      · cases ci <;> simp_all [ConstantInfo.value?, EmitsConst, ConstantInfo.all]
      · rfl
  -- an axiom: `addAxiom` registers it
  have haxiom : ∀ {sd : ErasureState}, sd.constants = st.constants →
      sd.inductives = st.inductives → sd.gdecls = st.gdecls →
      (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true) →
      (addAxiom (m := PureM) c).runPure sd tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧
        ∃ kn, st'.constants[c]? = some kn := by
    intro sd hcd hid hgd hax hrun
    obtain ⟨st'', hrun'', hc'', hok'', hext''⟩ :=
      addAxiom_okM (StateOKM.congr hok hcd hid hgd) hM.inj hci hnb (by rw [hcd]; exact hnew) hax
    rw [hrun''] at hrun
    cases hrun
    refine ⟨⟨hok'', by rw [← hgd]; exact hext'', Nat.le_refl _, fun c' kn h0 h1 => ?_⟩,
      toKername c, by rw [hc'']; exact Erasure.AssocMap.getElem?_insert_self⟩
    rw [hc'', Erasure.AssocMap.getElem?_insert] at h1
    split at h1
    · rename_i hcc
      rw [← beq_iff_eq.1 hcc]
      exact hS
    · rw [hcd, h0] at h1
      cases h1
  rw [visitMutual, runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM) tc.config c) :
      EraseT PureM _).runPure st tc ⟨decls, view⟩ ps = .ok ((some ci, st), ps) by
    show Except.ok (((findConst decls c).map (TravFrame.declView view tc.config), st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hci, hcfg]
    show Except.ok ((some (TravFrame.declView view cfg ci), st), ps) = _
    rw [hdv], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some ci)
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((ci, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  simp only [hall, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hrun
  generalize view.inlineAttr? c = ia at hrun
  rcases ia with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] at hrun
  -- the `@[inline]` bookkeeping before the value touches only `inlinings`
  all_goals first
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sa⟩, pa⟩, h1, hrun⟩ := hrun
       obtain ⟨ca, ia, ga, hpa⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pa
       dsimp only at hrun
       rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sb⟩, pb⟩, h2, hrun⟩ := hrun
       obtain ⟨cb, ib, gb, hpb⟩ :=
         KeepsCG.modify (pc := ⟨decls, view⟩) (fun _ => ⟨rfl, rfl, rfl⟩) _ _ _ _ _ _ h2
       subst pb
       dsimp only at hrun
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
    rw [runPure_read_bind, hcfg] at hrun
  all_goals
    rcases hv : ci.value? (allowOpaque := true) with _ | v <;> cases hie : view.isExtern c <;>
      cases hext : cfg.1 <;> simp only [hv, hie, hext] at hrun
  all_goals try first
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sd⟩, pd⟩, h1, hrun⟩ := hrun
       obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pd
       dsimp only at hrun
       exact haxiom (cd.trans hcb) (id.trans hib) (gd.trans hgb)
         (by first
           | exact .inl hv
           | exact .inr (by simp [axiomatized, hall, hname, hie, hext] ; rfl)) hrun)
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sb⟩, pd⟩, h1, hrun⟩ := hrun
       obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pd
       dsimp only at hrun
       replace hcb := cd.trans hcb
       replace hib := id.trans hib
       replace hgb := gd.trans hgb
       clear cd id gd h1)
  -- a definition or an opaque: its value is erased in the empty context, then registered
  all_goals
    have hax : axiomatized view cfg ci = false := by
      simp [axiomatized, hall, hname, hie, hext] <;> rfl
    have hnr := isRecursiveDecl_false hG.prog hciP (NonRec.single_of_phase (hG.phase _ hci') hpd) hv
    have hval : ci.value! (allowOpaque := true) = v := by cases ci <;> cases hv <;> rfl
    have hno : name_occurs (m := PureM) c v = false := by
      rw [name_occurs_eq]
      unfold isRecursiveDecl at hnr
      simp only [Bool.or_eq_false_iff, hall, hval, hname] at hnr
      exact hnr.2
    simp only [Option.getD_some, hno, Bool.not_false, ↓reduceIte] at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨e0, s0⟩, p0⟩, hg0, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hg0
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨t, st₂⟩, ps₂⟩, hW, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [runPure_withReader, runPure_read_bind, runPure_bind] at hW
    obtain ⟨⟨⟨v₁, s₁⟩, p₁⟩, hp, hW⟩ := OracleWhnf.ok_of_bind hW
    cases hp
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨_, st₃⟩, ps₃⟩, hm, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hm
    obtain ⟨hc', hi', hg', hps⟩ := (by
      repeat' first
        | with_reducible_and_instances first
          | exact KeepsCG.pure _
          | exact KeepsCG.get
          | exact KeepsCG.log _
          | exact KeepsCG.isInstance _
          | refine KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩
          | refine KeepsCG.read_bind fun _ => ?_
          | refine KeepsCG.bind ?_ fun _ => ?_
          | refine KeepsCG.ite (fun _ => ?_) (fun _ => ?_) : KeepsCG ⟨decls, view⟩ _) _ _ _ _ _ _ hrun
    dsimp only at hW
    have hread := value_readM hci hv hthm hcs
    have hvcl : FVarsIn (fun _ => False) v := hD.closed ci hci' v (.inl hread)
    have hmfv : FrameM.MachineFreeM cfg v := hD.mf ci hci' v hread
    have hqv : Q v := hM.readQ ci hci' (by rw [hname]; exact hX hI hnew) v hread
    have hW' : (visitExpr (m := PureM) fuel v).runPure sb
        (⟨tc.lctx, List.nil, none, tc.config, c⟩ : TravCtx) ⟨decls, view⟩ ps =
          .ok ((t, st₂), ps₂) := by
      rw [← hW]
      exact (((FrameM.trav hD fuel).expr (S := fun _ => False) ⟨hvcl, hmfv⟩ sb ps
        (⟨tc.lctx, List.nil, none, tc.config, c⟩ : TravCtx)
        tc.locals List.nil hcfg (fun _ h => h.elim) (fun _ h => h.elim)).1).symm
    have hctx0 : CtxOK E B ci.levelParams (.nil : Metalean.Ctx ζ ci.levelParams.length 0 0) List.nil
        cfg (⟨tc.lctx, List.nil, none, tc.config, c⟩ : TravCtx) ps :=
      ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, (fun _ _ h => by cases h), hcfg⟩
    obtain ⟨e₀, T₀, htr, hty⟩ := ProgEnv.value_typed hG.prog hG.wf hmP hv hthm
    have hoccS : ∀ d, nameOccurs d v = true → S d := by
      obtain ⟨ci₀, hci₀, hval₀⟩ := ScopeOKX.get hsc hS (hX hI hnew)
      rw [hci] at hci₀
      cases hci₀
      exact hval₀ v (by rw [hdv]; exact hv) hthm hcs
    have hokb := StateOKM.congr hok hcb hib hgb
    have hin : ∀ {S₀ : Name → Prop}, (∀ d, nameOccurs d v = true → S₀ d) → ∀ d us, OccursAt d us v →
        InScope (⟨tc.lctx, List.nil, none, tc.config, c⟩ : TravCtx) ci.levelParams
          S₀ d us :=
      fun h d _ ho => ⟨fun _ => h d ho.nameOccurs, fun h' => absurd h' (by simp)⟩
    have ⟨her, hdeps, hgr⟩ := ih.expr fuel (Nat.le_refl _) v hctx0 hsc (hin hoccS) hqv hokb (hK.congr hcb hI)
      (fun _ _ h => by cases h) htr ⟨T₀, hty⟩ hW'
    obtain ⟨S', hsc', hvS', hcS'⟩ := valueScopeMR hG hdc hM hci hv hthm hcs
    obtain ⟨-, -, hgr'⟩ := ih.expr fuel (Nat.le_refl _) v hctx0 (ScopeOK.toX hsc') (hin hvS') hqv hokb (hK.congr hcb hI)
      (fun _ _ h => by cases h) htr ⟨T₀, hty⟩ hW'
    have hnew₂ : st₂.constants[c]? = none := by
      cases h : st₂.constants[c]? with
      | none => rfl
      | some kn => exact (hcS' (hgr'.scope c kn (by rw [hcb]; exact hnew) h)).elim
    have hd : ErasesDeclM E B (evalEnvOf view cfg decls) ci ⟨some t⟩ := by
      unfold ErasesDeclM
      rw [hv]
      exact .inr (.inl ⟨hax, hpd, t, rfl, her⟩)
    obtain ⟨hok₃, hext₃⟩ := hgr.inv.register hM.inj hci hnb hnew₂ hd fun b hb => by
      cases hb
      refine ⟨hdeps, by simpa using ErasesM.closed htr her, fun x => ?_⟩
      cases hx : hasFVar x t
      · rfl
      · exact (ErasesM.hasFVar_of her (fun _ => False) (fun _ _ h => nomatch h)
          (KFV.of_fvarsIn hvcl) x hx).elim
    refine ⟨⟨StateOKM.congr hok₃ hc' hi' hg', ?_, hps ▸ hgr.next, ?_⟩, toKername c, ?_⟩
    · rw [hg', ← hgb]
      exact LenvExt.trans hgr.ext hext₃
    · intro c' kn h0 h1
      rw [hc'] at h1
      change (st₂.constants.insert c (toKername c))[c']? = some kn at h1
      rw [Erasure.AssocMap.getElem?_insert] at h1
      split at h1
      · rename_i hcc
        rw [← beq_iff_eq.1 hcc]
        exact hS
      · exact hgr.scope c' kn (by rw [hcb]; exact h0) h1
    · rw [hc']
      exact Erasure.AssocMap.getElem?_insert_self

/-! ### With every value in the fragment (`MutEnvM`, `I := fun _ => True`) -/

theorem suffixScopeM (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    (hM : MutEnvM E B P decls view cfg Q) {pre post : List ConstantInfo}
    {ci : ConstantInfo} (hsplit : P = pre ++ ci :: post) :
    ScopeOK view cfg decls (fun d => (findDecl decls d).isSome ∧ d ∈ post.map (·.name)) :=
  suffixScopeMR hG hdc (hM.toR fun _ => False) hsplit

theorem valueScopeM (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    (hM : MutEnvM E B P decls view cfg Q) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) {v : Lean.Expr} (hv : ci.value? (allowOpaque := true) = some v)
    (hthm : IsThm ci = false) (hcs : casesInfo? decls c = none) :
    ∃ S', ScopeOK view cfg decls S' ∧ (∀ d, nameOccurs d v = true → S' d) ∧ ¬ S' c :=
  valueScopeMR hG hdc (hM.toR fun _ => False) hci hv hthm hcs

theorem preScopeM (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    (hM : MutEnvM E B P decls view cfg Q) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) {p : Lean.Expr} (hp : preDef? view cfg ci = some p)
    (hcs : casesInfo? decls c = none) :
    ∃ S', ScopeOK view cfg decls S' ∧ (∀ d, nameOccurs d p = true → d = c ∨ S' d) ∧ ¬ S' c :=
  preScopeMR hG hdc (hM.toR fun _ => False) hci hp hcs

theorem visitMutualM_fix_step (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    (hM : MutEnvM E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {c : Name} {ci : ConstantInfo} {p : Lean.Expr}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    (hsc : ScopeOK view cfg decls S) (hS : S c) (hcfg : tc.config = cfg)
    (hcs : casesInfo? decls c = none) (hci : findDecl decls c = some ci)
    (hp : preDef? view cfg ci = some p) (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps =
      .ok (((), st'), ps')) :
    GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ ∃ kn, st'.constants[c]? = some kn :=
  visitMutualM_fix_stepR (I := fun _ => True) (X := fun _ => False) hG hdc (hM.toR fun _ => False) hD keepI_true
    (fun _ _ h => h) ih.toI (ScopeOK.toX hsc) hS hcfg hcs hci hp hok trivial hnew hrun

theorem visitMutualM_step (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls)
    (hM : MutEnvM E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {c : Name} :
    MutualSpecM E B view cfg decls (fuel + 1) c :=
  (visitMutualM_stepR (I := fun _ => True) (X := fun _ => False) hG hdc (hM.toR fun _ => False) hD keepI_true (fun _ _ h => h)
    ih.toI).toM

end

end EraseProof.Machine.Trav.M
