import NaturalModel.Er.Gen.AccApp
import NaturalModel.Er.Gen.AccBlock
import EraseProof.Core.StepsRecMut

/-!
# A kept constant

At the first occurrence of a definition the traversal erases its value, below the locals of the occurrence, and declares it. The
class asks that the value is accepted at each pattern of `S`; so the run on the value serves all patterns (`visit_const`). A
definition with a pre-definition is erased with its block (`bodies_ok`), and all members are declared.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open EraseProof.StateLemmas (kername_eq_of_beq kername_beq_self)
open NaturalModel.Struct3.Anon (an anD anD_eq)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

theorem StOK.congr {st sb : ErasureState} (h : StOK decls S view cfg st) (h1 : sb.constants = st.constants)
    (h2 : sb.inductives = st.inductives) (h3 : sb.gdecls = st.gdecls) : StOK decls S view cfg sb := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨?_, ?_, ?_, ?_, by rw [h2, h3]; exact e⟩
  · rw [h2, h3]; exact a
  · intro x kn hx
    rw [h1] at hx
    obtain ⟨k1, d', b', k2, k3, k8, k9, k4⟩ := b x kn hx
    refine ⟨k1, d', b', k2, by rw [h3]; exact k3, k8, by rw [h1]; exact k9, fun p hp => ?_⟩
    obtain ⟨⟨as, k5, k6⟩, k7⟩ := k4 p hp
    exact ⟨⟨as, k5, by unfold Reg; rw [h1, h2]; exact k6⟩, by rw [h3]; exact k7⟩
  · rw [h1, h2, h3]; exact c
  · rw [h3]; exact d

theorem Ext.congr {st sb : ErasureState} (h1 : sb.constants = st.constants) (h2 : sb.inductives = st.inductives)
    (h3 : sb.gdecls = st.gdecls) : Ext Sc st sb :=
  ⟨by rw [h3]; exact .refl _, fun c kn h => by rw [h1]; exact h, fun T r h => by rw [h2]; exact h,
    fun c kn h h' => by rw [h1, h'] at h; cases h⟩

theorem Ext.to {Sc' : Scp} {st sb : ErasureState} (h : Ext Sc st sb) (e : Sc.own = Sc'.own) : Ext Sc' st sb :=
  ⟨h.later, h.cst, h.ind, e ▸ h.new⟩

theorem nameOccurs_false {P : Name → Prop} {c : Name} {e : Expr} (h : ConstsIn P e) (hc : ¬ P c) : nameOccurs c e = false := by
  cases ho : nameOccurs c e with
  | false => rfl
  | true => exact absurd (Steps.ConstsIn.nameOccurs h ho) hc

/-- **The run on a definition**: the run on its value, and the declaration. -/
theorem mutual_run (hS : Setting decls S view cfg) {fuel : Nat} {c : Name} {d : DefinitionVal}
    (hc : findConst decls c = some (.defnInfo d)) (hpd : preDef? view cfg (.defnInfo d) = none)
    (hno : nameOccurs c d.value = false) {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} (hcfg : tc.config = cfg)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps')) :
    ∃ sb t st₂, sb.constants = st.constants ∧ sb.inductives = st.inductives ∧ sb.gdecls = st.gdecls ∧
      (visitExpr (m := PureM) fuel d.value).runPure sb { tc with fixvars := none, decl := c } ⟨decls, view⟩ ps = .ok ((t, st₂), ps') ∧
      st'.constants = st₂.constants.insert c (toKername c) ∧ st'.inductives = st₂.inductives ∧
      st'.gdecls = (toKername c, .constantDecl ⟨some t⟩) :: st₂.gdecls := by
  have hdv : TravFrame.declView view cfg (.defnInfo d) = .defnInfo d := by
    unfold TravFrame.declView
    rw [hpd]
  have hall : (ConstantInfo.defnInfo d).all.length = 1 := by
    show d.all.length = 1
    rw [hS.single hc hpd]; rfl
  rw [visitMutual, runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM) tc.config c) :
      EraseT PureM _).runPure st tc ⟨decls, view⟩ ps = .ok ((some (.defnInfo d), st), ps) by
    show Except.ok (((findConst decls c).map (TravFrame.declView view tc.config), st), ps) = _
    rw [hc, hcfg]
    show Except.ok ((some (TravFrame.declView view cfg (.defnInfo d)), st), ps) = _
    rw [hdv], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some (ConstantInfo.defnInfo d))
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((.defnInfo d, st), ps) from rfl, ok_bind'] at hrun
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
    rw [runPure_read_bind, hcfg, show cfg.extern = _ from hS.ext,
      show (ConstantInfo.defnInfo d).value? (allowOpaque := true) = some d.value from rfl] at hrun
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
  all_goals
    have hno' : name_occurs (m := PureM) c d.value = false := by rw [name_occurs_eq]; exact hno
    simp only [Option.getD_some, hno', Bool.not_false, ↓reduceIte] at hrun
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
    subst hps
    exact ⟨sb, t, st₂, hcb, hib, hgb, hW, hc', hi', hg'⟩

/-- The walks at a value of a definition start without locals; the run has those of the occurrence. -/
def valWit (self : List (Name × FVarId)) (L : List Local) (lps : List Name) (p : List Bool) : Wit :=
  ⟨id, L, .nil, .nil, 0, lps, p, self⟩

/-- The variables `self` of a block fit the counter `N`. -/
structure VarsOK (vs : List (Name × FVarId)) (N : Nat) : Prop where
  run : ∀ q ∈ vs, ∃ i < N, q.2 = fv i
  names : (vs.map (·.1)).Nodup
  vars : (vs.map (·.2)).Nodup

theorem VarsOK.nil {N : Nat} : VarsOK .nil N := ⟨nofun, List.nodup_nil, List.nodup_nil⟩

theorem VarsOK.mono {self : List (Name × FVarId)} {N N' : Nat} (h : VarsOK self N) (hN : N ≤ N') : VarsOK self N' :=
  ⟨fun q hq => let ⟨i, hi, e⟩ := h.run q hq; ⟨i, by omega, e⟩, h.names, h.vars⟩

theorem valWit_ok {self : List (Name × FVarId)} (L : List Local) (lps : List Name) (p : List Bool) {N : Nat} (h : VarsOK self N) :
    (valWit self L lps p).OK N where
  supp := nofun
  loc := nofun
  run := nofun
  walk := nofun
  inj := nofun
  selfRun := h.run
  selfNew := fun _ _ h => nomatch h
  names := h.names
  vars := h.vars

theorem ren_id' (e : Expr) : ren id e = e := by
  induction e <;> simp_all [ren]

/-- **The run on the term of a definition**, at a pattern of `S`. -/
theorem val_run (hS : Setting decls S view cfg) {j : Nat} (ih : VisitOK decls S view cfg j) (hSc : Scoped decls view cfg Sc)
    {self : List (Name × FVarId)} (hmem : Sc.mem = self.map (·.1)) {N : Nat} (hself : VarsOK self N) {m : Name} {d : DefinitionVal}
    (hd : findConst decls m = some (.defnInfo d)) (hcv : ConstsIn Sc.all (valOf view cfg d)) {st st' : ErasureState}
    (hst : StOK decls S view cfg st) {tc : TravCtx} (hcfg : tc.config = cfg)
    (hfix : tc.fixvars = if self = .nil then none else some (Erasure.AssocMap.ofList self)) {ps' : PureState} {t : LBTerm}
    (hrun : (visitExpr (m := PureM) j (valOf view cfg d)).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((t, st'), ps')) {p : List Bool}
    (hpS : (m, p) ∈ S) : ∃ as, srcOK (sAt decls d.levelParams p) travFuel true .nil 0 (valOf view cfg d) = .ok as ∧
      Res decls S view cfg Sc st st' N ps'.next (valWit self tc.locals d.levelParams p) travFuel true (valOf view cfg d) t as := by
  obtain ⟨d', as, hd', -, hsrc, hins, -⟩ := hS.src m p hpS
  rw [hd] at hd'; cases hd'
  refine ⟨as, hsrc, ih Sc hSc _ hcv (valWit_ok _ _ _ hself) (fvarsIn_mono (fun _ h => h.elim) (hS.valFV hd)) hst
    ⟨hcfg, hfix, rfl, hmem⟩ hrun travFuel as ?_ hins⟩
  unfold SrcAt
  rw [show ren (valWit self tc.locals d.levelParams p).π (valOf view cfg d) = valOf view cfg d from ren_id' _]
  exact hsrc

theorem srcBody_none {d : DefinitionVal} (h : preDef? view cfg (.defnInfo d) = none) :
    srcBody view cfg decls d = srcM decls .nil travFuel true .nil .nil 0 d.value := by
  unfold srcBody
  rw [h, ite_eq_right (by simp)]

theorem srcBody_some {d : DefinitionVal} {e : Expr} (h : preDef? view cfg (.defnInfo d) = some e) :
    srcBody view cfg decls d =
      .fix (d.all.map fun m => ⟨.anon, srcM decls d.all travFuel true .nil .nil 0 (valN view cfg decls m), 0⟩) (d.all.idxOf d.name) := by
  unfold srcBody
  rw [h, ite_eq_left (by simp)]

/-! ## The terms of a block -/

theorem hasFVar_closeAt {y : FVarId} : ∀ {zs : List (Option FVarId)} (d : Nat) {t : LBTerm}, hasFVar y (closeAt d zs t) = true →
    hasFVar y t = true ∧ some y ∉ zs
  | .nil, _, _, h => ⟨h, List.not_mem_nil⟩
  | none :: zs, d, t, h => by
    obtain ⟨h1, h2⟩ := hasFVar_closeAt (d + 1) h
    exact ⟨h1, by simpa using h2⟩
  | some z :: zs, d, t, h => by
    obtain ⟨h1, h2⟩ := hasFVar_closeAt (d + 1) h
    obtain ⟨h3, h4⟩ := hasFVar_toBvar _ y t d h1
    exact ⟨h3, by simpa using ⟨h4, h2⟩⟩

/-- What the run gives for the term `t` of the member `m`. -/
structure BodyOK (decls : List ConstantInfo) (S : List At) (view : EnvView) (cfg : ErasureConfig) (vs : List (Name × FVarId))
    (st : ErasureState) (m : Name) (t : LBTerm) : Prop where
  closed : closedn 0 t = true
  fvs : ∀ x, hasFVar x t = true → ∃ q ∈ vs, q.2 = x
  mod : an (closeAt 0 (selfZ vs.reverse) t) = srcM decls (vs.map (·.1)) travFuel true .nil .nil 0 (valN view cfg decls m)
  acc : ∀ d, findConst decls m = some (.defnInfo d) → ∀ p, (m, p) ∈ S → ∃ as,
    srcOK (sAt decls d.levelParams p) travFuel true .nil 0 (valOf view cfg d) = .ok as ∧ Reg (vs.map (·.1)) st as

theorem valN_some {m : Name} {d : DefinitionVal} (h : findConst decls m = some (.defnInfo d)) :
    valN view cfg decls m = valOf view cfg d := by
  unfold valN; rw [h]

theorem bodies_ok (hS : Setting decls S view cfg) {j : Nat} (ih : VisitOK decls S view cfg j) (hSc : Scoped decls view cfg Sc)
    {self : List (Name × FVarId)} (hmem : Sc.mem = self.map (·.1)) {tc : TravCtx} (hcfg : tc.config = cfg)
    (hfix : tc.fixvars = if self = .nil then none else some (Erasure.AssocMap.ofList self)) {ms : List Name}
    {st st' : ErasureState} {ps ps' : PureState} {ts : List LBTerm} (h : BodyRuns decls view cfg j tc ms st ps ts st' ps') :
    VarsOK self ps.next → StOK decls S view cfg st →
    (∀ m ∈ ms, ∃ d, findConst decls m = some (.defnInfo d) ∧ ConstsIn Sc.all (valOf view cfg d) ∧ ∃ p, (m, p) ∈ S) →
    StepOK decls S view cfg Sc st st' ps.next ps'.next ∧ ts.length = ms.length ∧
      ∀ x ∈ ms.zip ts, BodyOK decls S view cfg self st' x.1 x.2 := by
  induction h with
  | nil => exact fun _ hst _ => ⟨.refl hst _, rfl, nofun⟩
  | @cons m ms t ts st st₁ st₂ ps ps₁ ps₂ hrun _ ihr =>
    intro hself hst hm
    obtain ⟨d, hd, hcv, p₀, hp₀⟩ := hm m (.head _)
    rw [valN_some hd] at hrun
    have hv := fun {p} => val_run hS ih hSc hmem hself hd hcv hst (tc := { tc with decl := m }) hcfg hfix hrun (p := p)
    obtain ⟨as₀, -, R⟩ := hv hp₀
    obtain ⟨h1, h2, h3⟩ := ihr (hself.mono R.next) R.inv fun m hm' => hm m (.tail _ hm')
    refine ⟨R.toStepOK.trans h1, congrArg (· + 1) h2, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨R.out.closed, fun x hx => (R.out.fvs x hx).resolve_left List.not_mem_nil, ?_, fun d' hd' p hp => ?_⟩
      · have := R.mod
        unfold ModAt at this
        rw [show ren (valWit self tc.locals d.levelParams p₀).π (valOf view cfg d) = valOf view cfg d from ren_id' _] at this
        rw [valN_some hd]
        exact this
      · rw [hd] at hd'; cases hd'
        obtain ⟨as, e, R⟩ := hv hp
        exact ⟨as, e, hmem ▸ R.reg.mono h1.ext⟩
    · exact h3 x hx

theorem find?_fixDecls (hS : Setting decls S view cfg) {defs : List (@FixDef LBTerm)} {ms : List Name} (hn : ms.Nodup)
    (hm : ∀ m ∈ ms, ∃ d, findConst decls m = some (.defnInfo d)) {m : Name} (h : m ∈ ms) :
    (fixDecls defs ms).find? (·.1 == toKername m) = some (toKername m, .constantDecl ⟨some (.fix defs (ms.idxOf m))⟩) := by
  have hall : ∀ x ∈ fixDecls defs ms, ∃ c ∈ ms, x = (toKername c, .constantDecl ⟨some (.fix defs (ms.idxOf c))⟩) := by
    intro x hx
    obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    have hc' := List.mem_zipIdx_iff_getElem?.1 hc
    dsimp only at hc'
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hc'
    refine ⟨c, List.mem_of_getElem? hc', ?_⟩
    rw [← e, hn.idxOf_getElem i hi]
  have hin : (toKername m, GlobalDecl.constantDecl ⟨some (.fix defs (ms.idxOf m))⟩) ∈ fixDecls defs ms := by
    refine List.mem_reverse.2 (List.mem_map.2 ⟨(m, ms.idxOf m), ?_, rfl⟩)
    have hlt : ms.idxOf m < ms.length := List.idxOf_lt_length_iff.2 h
    rw [List.mem_zipIdx_iff_getElem?]
    dsimp only
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  cases hf : (fixDecls defs ms).find? (·.1 == toKername m) with
  | none => exact absurd (kername_beq_self (toKername m)) (List.find?_eq_none.1 hf _ hin)
  | some y =>
    obtain ⟨c, hc, rfl⟩ := hall y (List.mem_of_find?_eq_some hf)
    have hk := kername_eq_of_beq (List.find?_some (p := fun x : Kername × GlobalDecl => x.1 == toKername m) hf)
    obtain ⟨d, hd⟩ := hm m h
    obtain ⟨d', hd'⟩ := hm c hc
    have : c = m := hS.inj c m (by rw [show findDecl decls c = _ from hd']; rfl) (by rw [show findDecl decls m = _ from hd]; rfl) hk
    rw [this]

/-- The declared fixpoint is the one of the model. -/
theorem blockFix_mod {self : List (Name × FVarId)} {st : ErasureState} {ms : List Name} {ts : List LBTerm} (hl : ts.length = ms.length)
    (h : ∀ x ∈ ms.zip ts, BodyOK decls S view cfg self st x.1 x.2) (i : Nat) :
    an (.fix (blockFix ms self ts) i) =
      .fix (ms.map fun m => ⟨.anon, srcM decls (self.map (·.1)) travFuel true .nil .nil 0 (valN view cfg decls m), 0⟩) i := by
  show LBTerm.fix (anD _) i = _
  rw [anD_eq, blockFix, List.map_map]
  congr 1
  have : ms.map (fun m => (⟨.anon, srcM decls (self.map (·.1)) travFuel true .nil .nil 0 (valN view cfg decls m), 0⟩ : @FixDef LBTerm)) =
      (ms.zip ts).map ((fun m => ⟨.anon, srcM decls (self.map (·.1)) travFuel true .nil .nil 0 (valN view cfg decls m), 0⟩) ∘ Prod.fst) := by
    rw [← List.map_map, List.map_fst_zip (by omega)]
  rw [this]
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp, (h x hx).mod]

theorem blockFix_closed {self : List (Name × FVarId)} {st : ErasureState} {ms : List Name} {ts : List LBTerm}
    (hl : ts.length = ms.length) (hs : self.length = ms.length) (h : ∀ x ∈ ms.zip ts, BodyOK decls S view cfg self st x.1 x.2) (i : Nat) :
    closedn 0 (.fix (blockFix ms self ts) i) = true ∧ ∀ x, hasFVar x (.fix (blockFix ms self ts) i) = false := by
  constructor
  · show closednD (0 + (blockFix ms self ts).length) (blockFix ms self ts) = true
    rw [MutFrag.closednD_iff]
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
    have := closedn_closeAt (zs := selfZ self.reverse) 0 (h x hx).closed
    rw [show (blockFix ms self ts).length = (selfZ self.reverse).length by
      simp [blockFix, selfZ, hl, hs]]
    exact this
  · intro y
    show hasFVarD y (blockFix ms self ts) = false
    rw [MutFrag.hasFVarD_iff]
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
    cases e : hasFVar y (closeAt 0 (selfZ self.reverse) x.2) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨h1, h2⟩ := hasFVar_closeAt 0 e
      obtain ⟨q, hq, rfl⟩ := (h x hx).fvs y h1
      exact absurd (List.mem_map.2 ⟨q, List.mem_reverse.2 hq, rfl⟩) h2

/-! ## The node -/

theorem srcAt_const {w : Wit} {f : Nat} {c : Name} {us : List Level} {as : List At}
    (hh : headW (sAt decls .nil .nil) (.const c us) = .cst c us) (hs : SrcAt decls w (f + 1) false (.const c us) as) :
    (∃ d, findConst decls c = some (.defnInfo d)) ∧ (sAt decls w.lps w.p).isData w.L' (.const c us) = true ∧
      as = (c, us.map (zAt w.lps w.p)) :: .nil := by
  have hs := src_spine (e := .const c us) True.intro hs
  rw [show ren w.π (.const c us) = .const c us from rfl] at hs
  unfold Src.spineS at hs
  rw [show spine (.const c us) = (.const c us, .nil) from rfl] at hs
  dsimp only at hs
  rw [headW_sAt (lps' := .nil) (p' := .nil), hh] at hs
  dsimp only at hs
  rw [ite_eq_right (by simp [HeadW.arity]), ite_eq_left (by rfl)] at hs
  unfold Src.head at hs
  dsimp only at hs
  split at hs
  · rename_i d hd
    obtain ⟨u, hu, hs⟩ := bind_ok hs
    cases hs
    exact ⟨⟨d, hd⟩, need_ok hu, rfl⟩
  · cases hs

/-- The variables of the block in the context of the run. -/
theorem AtPos.get {w : Wit} {tc : TravCtx} (hp : AtPos cfg Sc w tc) (c : Name) :
    (tc.fixvars.bind fun h => h[c]?) = (Erasure.AssocMap.ofList w.self)[c]? := by
  rw [hp.fix]
  split
  · rename_i h; rw [h]; exact (self_none List.not_mem_nil).symm
  · rfl

theorem visit_const (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k)
    (hSc : Scoped decls view cfg Sc) {c : Name} {us : List Level} (hcS : Sc.all c)
    (hh : headW (sAt decls .nil .nil) (.const c us) = .cst c us) :
    NodeOK decls S view cfg Sc (visitConst (m := PureM) g (.const c us)) false (.const c us) := by
  intro w N st st' tc ps' t hw he hst hp hrun f as hs hin
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  obtain ⟨⟨d, hd⟩, hdata, rfl⟩ := srcAt_const hh hs
  have hSp : (c, us.map (zAt w.lps w.p)) ∈ S := (hin _ (.head _)).resolve_left fun ⟨iv, hiv⟩ => by
    rw [show findConst decls c = _ from hd] at hiv; cases hiv
  -- the term of the model
  have hmod : srcM decls w.mem (f + 1) false w.zsM w.L' w.k (ren w.π (.const c us)) =
      if c ∈ w.mem then .bvar (w.zsM.length + w.mem.reverse.idxOf c) else .const (toKername c) := by
    rw [srcM_false, show ren w.π (.const c us) = .const c us from rfl, node_spine (e := .const c us) True.intro]
    unfold Mod.spineS
    rw [show spine (.const c us) = (.const c us, .nil) from rfl]
    dsimp only
    rw [show headW (Mod.w₀ decls) (.const c us) = .cst c us from hh]
    dsimp only
    rw [ite_eq_right (by simp [HeadW.arity]), ite_eq_left (by rfl)]
    rfl
  -- a member of the block
  by_cases hcm : c ∈ w.mem
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hcm
    cases g with
    | zero => rw [visitConst] at hrun; cases hrun
    | succ i =>
    rw [visitConst] at hrun
    rw [runPure_read_bind, hp.get, self_get hw.names hq] at hrun
    cases hrun
    obtain ⟨h1, h2⟩ := Wit.pos_self hw hq
    refine ⟨.refl hst _, ⟨rfl, fun y hy => ?_⟩, ?_, fun h0 => ?_, ?_⟩
    · have : y = q.2 := by simpa [hasFVar] using hy
      exact .inr ⟨q, hq, this.symm⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      exact .inr (.inl (hp.mem ▸ hcm))
    · rw [h0] at hq; cases hq
    · unfold ModAt
      rw [closeAt_pos 0 h1, h2, hmod, ite_eq_left hcm, Nat.zero_add]
      rfl
  have hcO : Sc.own c := hcS.resolve_right (hp.mem ▸ hcm)
  -- a registered constant
  have fin : ∀ {st' : ErasureState} {N' : Nat}, StepOK decls S view cfg Sc st st' N N' → (st'.constants[c]?).isSome = true →
      Res decls S view cfg Sc st st' N N' w (f + 1) false (.const c us) (.const (toKername c)) ((c, us.map (zAt w.lps w.p)) :: .nil) := by
    intro st' N' h hr
    refine ⟨h, ⟨rfl, fun y hy => by cases hy⟩, ?_, fun _ lenv hl => ?_, by
      unfold ModAt; rw [closeAt_const, hmod, ite_eq_right hcm]; rfl⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      exact .inr (.inr hr)
    · rw [closeAt_const, show ren w.π (.const c us) = .const c us from rfl,
        walk_spine (e := .const c us) True.intro (fun h => by cases h)]
      unfold walkSpine
      rw [show spine (.const c us) = (.const c us, .nil) from rfl]
      dsimp only
      rw [headW_eq (lps' := .nil) (p' := .nil), hh]
      dsimp only
      rw [ite_eq_right (by simp [HeadW.arity]), ite_eq_left (by rfl)]
      unfold walkHead
      dsimp only
      rw [show (wAt decls S lenv w.lps w.p).isData w.L' (.const c us) = true from hdata, List.contains_iff_mem.2 hSp]
      simp
  cases g with
  | zero => rw [visitConst] at hrun; cases hrun
  | succ i =>
  rw [visitConst] at hrun
  rw [runPure_read_bind, hp.get, self_none hcm] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [get_constant_kername] at hk; cases hk
  | succ j =>
  obtain ⟨hcase, huniq⟩ := get_constant_kername_ok hk
  rcases hcase with ⟨hreg, rfl, rfl⟩ | ⟨hnew, hmut⟩
  · obtain ⟨rfl, -⟩ := hst.cst c kn hreg
    exact fin (.refl hst _) (by rw [hreg]; rfl)
  cases j with
  | zero => rw [visitMutual] at hmut; cases hmut
  | succ j =>
  obtain ⟨own, hSc', hnc, hval'⟩ := hS.scope hd
  obtain ⟨hcSv, hblk⟩ := hSc c d hcO hd
  cases hpd : preDef? view cfg (.defnInfo d) with
  | none =>
    rw [blockOf_none hpd] at hSc' hval'
    have hcSc' := (hval' c d (.inl rfl) hd).2
    have hv := valOf_none hpd
    have hSc₀ : Scoped decls view cfg ⟨Sc.own, .nil⟩ := hSc
    obtain ⟨sb, t, st₂, hcb, hib, hgb, hval, e1, e2, e3⟩ :=
      mutual_run hS hd hpd (nameOccurs_false (hv ▸ hcSc') (fun h => h.elim hnc List.not_mem_nil)) hp.cfg hmut
    have hsb := hst.congr hcb hib hgb
    rw [← hv] at hval
    -- the run on the value, at a pattern of `S`
    have hrunv := fun {Sc} hSc hm hcv {p} => val_run (Sc := Sc) hS (ih j (by omega)) hSc (self := .nil) hm (VarsOK.nil (N := N)) hd hcv hsb
      (tc := { tc with fixvars := none, decl := c }) hp.cfg rfl hval (p := p)
    have hcSv₀ : ConstsIn (Scp.all ⟨Sc.own, .nil⟩) (valOf view cfg d) := NonRec.ConstsIn_mono (fun _ h => .inl h) hcSv
    obtain ⟨as₀, -, R⟩ := hrunv hSc₀ rfl hcSv₀ hSp
    obtain ⟨as₁, -, R'⟩ := hrunv hSc' rfl hcSc' hSp
    have hnew₂ : st₂.constants[c]? = none := by
      cases h : st₂.constants[c]? with
      | none => rfl
      | some kn => exact absurd (R'.ext.new c kn h (by rw [hcb]; exact hnew)) hnc
    obtain ⟨k1, k2, k3⟩ := register_block hS (Sc := Sc) (cs := c :: .nil) (bd := fun _ => t) (st := st₂) (st' := st₁)
      (new := (toKername c, .constantDecl ⟨some t⟩) :: .nil) R.inv
      (fun c' hc' => by
        rw [List.mem_singleton] at hc'
        subst hc'
        refine ⟨d, hd, hcO, hnew₂, R.out.closed, fun x => ?_, ?_, fun m hm => (by rw [blockOf_none hpd] at hm; cases hm), fun p hpS => ?_⟩
        · cases hx : hasFVar x t with
          | false => rfl
          | true =>
            rcases R.out.fvs x hx with h | ⟨q, h, -⟩
            · exact absurd h (by unfold Wit.In valWit; exact List.not_mem_nil)
            · cases h
        · have := R.mod
          unfold ModAt at this
          rw [show ren (valWit .nil tc.locals d.levelParams _).π (valOf view cfg d) = valOf view cfg d from ren_id' _, hv] at this
          rw [srcBody_none hpd]
          exact this
        · obtain ⟨as, h1, R⟩ := hrunv hSc₀ rfl hcSv₀ hpS
          refine ⟨⟨as, h1, fun a ha => ?_⟩, fun _ lenv hl => ?_⟩
          · exact (R.reg a ha).imp id fun h => .inr (h.resolve_left List.not_mem_nil)
          · have := R.acc rfl lenv hl
            rw [show ren (valWit .nil tc.locals d.levelParams p).π (valOf view cfg d) = valOf view cfg d from ren_id' _, hv] at this
            exact this)
      (fun c' => by
        rw [e1, Erasure.AssocMap.getElem?_insert]
        by_cases h : c = c'
        · subst h; rw [ite_eq_left (BEq.refl c), ite_eq_left (List.mem_singleton.2 rfl)]
        · rw [ite_eq_right (by simpa using h), ite_eq_right (fun h' => h (List.mem_singleton.1 h').symm)]) e2 e3
      (fun c' hc' => by rw [List.mem_singleton.1 hc', List.find?_cons, kername_beq_self])
      (fun x hx => ⟨c, List.mem_singleton.2 rfl, List.mem_singleton.1 hx⟩)
    have k3 := k3 c (List.mem_singleton.2 rfl)
    obtain rfl := huniq _ k3
    exact fin ⟨k1, (((Ext.congr hcb hib hgb).trans R.ext).to (Sc' := Sc) rfl).trans k2, R.next⟩ (by rw [k3]; rfl)
  | some pre =>
    have hbk := blockOf_some hpd
    rw [hbk] at hSc' hval' hblk
    obtain ⟨hnd, hcd, hms⟩ := hS.block hd hpd
    have hSc₀ : Scoped decls view cfg ⟨Sc.own, d.all⟩ := hSc
    obtain ⟨sb, ts, st₂, hcb, hib, hgb, hbr, e1, e2, e3⟩ := block_run hd hpd hnd (fun m hm => by
      obtain ⟨dm, em, h1, -, h2⟩ := hms m hm; exact ⟨dm, em, h1, h2⟩) hp.cfg hS.ext hmut
    have hsb := hst.congr hcb hib hgb
    have hfst := blockVars_fst d.all N
    have hself : VarsOK (blockVars N d.all) (N + d.all.length) :=
      ⟨fun q hq => let ⟨i, _, h2, h3⟩ := blockVars_mem hq; ⟨i, h2, h3⟩, by rw [hfst]; exact hnd, blockVars_vars _ _⟩
    have hne : blockVars N d.all ≠ .nil := fun h => by
      rw [h] at hfst; rw [← hfst] at hcd; cases hcd
    have hpS : ∀ m ∈ d.all, ∃ p, (m, p) ∈ S := by
      obtain ⟨d', _, hd', -, -, -, h⟩ := hS.src c _ hSp
      rw [hd] at hd'; cases hd'
      rw [hbk] at h; exact h
    have hrunb := fun {Sc} hSc hm hcv => bodies_ok (Sc := Sc) hS (ih j (by omega)) hSc (self := blockVars N d.all) hm
      (tc := { tc with fixvars := some (Erasure.AssocMap.ofList (blockVars N d.all)) }) hp.cfg (ite_eq_right hne).symm hbr hself hsb hcv
    obtain ⟨R, hlen, hB⟩ := hrunb hSc₀ hfst.symm (fun m hm => by
      obtain ⟨dm, em, h1, -, -⟩ := hms m hm
      exact ⟨dm, h1, NonRec.ConstsIn_mono (fun _ h => .inl h) (hSc m dm (hblk m hm) h1).1, hpS m hm⟩)
    obtain ⟨R', -, -⟩ := hrunb hSc' hfst.symm (fun m hm => by
      obtain ⟨dm, em, h1, -, -⟩ := hms m hm
      exact ⟨dm, h1, (hval' m dm (.inr hm) h1).2, hpS m hm⟩)
    -- no member is registered, for a registered member has its block registered
    have hnew₂ : ∀ m ∈ d.all, st₂.constants[m]? = none := by
      intro m hm
      obtain ⟨dm, em, h1, h2, h3⟩ := hms m hm
      cases h : st₂.constants[m]? with
      | none => rfl
      | some kn =>
        refine absurd (R'.ext.new m kn h ?_) (hval' m dm (.inr hm) h1).1
        cases h' : sb.constants[m]? with
        | none => rfl
        | some kn' =>
          obtain ⟨-, d'', b, k2, -, -, k9, -⟩ := hsb.cst m kn' h'
          rw [h1] at k2; cases k2
          have := k9 c (by rw [blockOf_some h3, h2]; exact hcd)
          rw [hcb, hnew] at this
          cases this
    have hzip : ∀ m ∈ d.all, ∃ t, (m, t) ∈ d.all.zip ts := fun m hm => by
      rw [← List.map_fst_zip (l₁ := d.all) (l₂ := ts) (by omega)] at hm
      obtain ⟨⟨m', t⟩, h, rfl⟩ := List.mem_map.1 hm
      exact ⟨t, h⟩
    have hcl := blockFix_closed hlen (by rw [← List.length_map (f := (·.1)), hfst]) hB
    obtain ⟨k1, k2, k3⟩ := register_block hS (Sc := Sc) (cs := d.all)
      (bd := fun m => .fix (blockFix d.all (blockVars N d.all) ts) (d.all.idxOf m)) (st := st₂) (st' := st₁) R.inv
      (fun m hm => by
        obtain ⟨dm, em, h1, h2, h3⟩ := hms m hm
        refine ⟨dm, h1, hblk m hm, hnew₂ m hm, (hcl _).1, (hcl _).2, ?_, fun m' hm' => ?_, fun p hpS => ⟨?_, fun h => ?_⟩⟩
        · rw [blockFix_mod hlen hB, hfst, srcBody_some h3, h2, show dm.name = m from (findDecl_eq_some h1).2]
        · rw [blockOf_some h3, h2] at hm'; exact hm'
        · obtain ⟨t, ht⟩ := hzip m hm
          have := (hB _ ht).acc dm h1 p hpS
          rw [hfst] at this
          exact this
        · rw [h3] at h; cases h) e1 e2 e3
      (fun m hm => find?_fixDecls hS hnd (fun m hm => let ⟨dm, _, h1, _⟩ := hms m hm; ⟨dm, h1⟩) hm)
      (fun x hx => by
        obtain ⟨⟨m, i⟩, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
        have hc' := List.mem_zipIdx_iff_getElem?.1 hc
        dsimp only at hc'
        obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hc'
        refine ⟨m, List.mem_of_getElem? hc', ?_⟩
        rw [← e, hnd.idxOf_getElem i hi])
    have k3 := k3 c hcd
    obtain rfl := huniq _ k3
    exact fin ⟨k1, (((Ext.congr hcb hib hgb).trans R.ext).to (Sc' := Sc) rfl).trans k2, Nat.le_trans (Nat.le_add_right _ _) R.next⟩ (by rw [k3]; rfl)

end NaturalModel.E4.Gen
