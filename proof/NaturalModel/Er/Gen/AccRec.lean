import NaturalModel.Er.Gen.AccCases
import EraseProof.Core.StepsRec

/-!
# A recursor

The run on a recursor declares the types of its block, and then visits the minor premises, bound by `let`, the indices and
the major premise (`rec_run`). The class asks that the emitted fixpoint is the one of the walk.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open Src (recFixD recMems ctorN fixClosed)
open NaturalModel.Struct3.Anon (an)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

/-- What the eraser does at a recursor `r` with its arguments; `F` is the emitted fixpoint. -/
def recK (fuel : Nat) (r : RecursorVal) (minors : List RecMinor) (F : Bool → LBTerm) (args : Array Expr) : EraseT PureM LBTerm := do
  let maj ← getOrFail (m := PureM) args[r.numParams + r.numMotives + r.numMinors + r.numIndices + 1 - 1]? "visitRec: no major premise"
  let direct := !(← Backend.typeLevel (m := PureM) (← read).lctx (← read).locals maj).isNeverZero
  let ms ← (args.extract (r.numParams + r.numMotives) (r.numParams + r.numMotives + r.numMinors)).toList.mapM (visitExpr (m := PureM) fuel)
  let applied ← visitAppArgs (m := PureM) fuel (F direct)
    (args.extract (r.numParams + r.numMotives + r.numMinors) (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1))
  let t := (ms.zip minors).foldr (fun (m, mi) b => .letIn (binderNameOf mi.name) m b) applied
  visitAppArgs (m := PureM) fuel t (args.extract (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1))

/-- The loop that declares the types of the block. -/
theorem recLoop (hS : Setting decls S view cfg) {minors : List RecMinor} {tc : TravCtx} (hp : tc.config = cfg)
    {body : InductiveVal → Array RecMember × Nat × List (List Name) →
      EraseT PureM (ForInStep (Array RecMember × Nat × List (List Name)))}
    (hbody : ∀ iv xs rest arr gi st ps r st' ps', (body iv (arr, gi, xs :: rest)).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      ∃ x : InductiveId × InductiveArgMasks, (register_inductive (m := PureM) iv).runPure st tc ⟨decls, view⟩ ps = .ok ((x, st'), ps') ∧
        r = .yield (arr.push ⟨iv.name, xs, x.1, (List.range ((minors.drop gi).take iv.ctors.length).length).map fun c =>
          (gi + c, ((minors.drop gi).take iv.ctors.length).getD c default, x.2.getD c #[])⟩, gi + iv.ctors.length, rest)) :
    ∀ (ivs : List InductiveVal) {ms : List (List Name)} {arr : Array RecMember} {gi : Nat} {st st' : ErasureState} {ps ps' : PureState}
      {res : Array RecMember × Nat × List (List Name)}, ms.length = ivs.length →
      (∀ iv ∈ ivs, (∃ T, findConst decls T = some (.inductInfo iv)) ∧ ∀ c ∈ iv.ctors, ∃ cv, findConst decls c = some (.ctorInfo cv)) →
      StOK decls S view cfg st → (forIn ivs (arr, gi, ms) body).runPure st tc ⟨decls, view⟩ ps = .ok ((res, st'), ps') →
      res.1.toList = arr.toList ++ recMems decls minors ivs ms gi ∧ ps' = ps ∧ StOK decls S view cfg st' ∧ Ext Sc st st' ∧
        Reg Sc.mem st' (ivs.flatMap Src.natAt) ∧ ∀ iv ∈ ivs, Declared decls S st'.gdecls iv
  | [], ms, arr, gi, st, st', ps, ps', res, hl, _, hst, hr => by
    rw [List.forIn_nil] at hr
    cases hr
    exact ⟨by simp [recMems], rfl, hst, .refl _, .nil, nofun⟩
  | iv :: ivs, [], _, _, _, _, _, _, _, hl, _, _, _ => by cases hl
  | iv :: ivs, xs :: ms, arr, gi, st, st', ps, ps', res, hl, hiv, hst, hr₀ => by
    rw [List.forIn_cons, runPure_bind] at hr₀
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hr⟩ := OracleWhnf.ok_of_bind hr₀
    obtain ⟨⟨id, masks⟩, hreg, rfl⟩ := hbody iv xs ms arr gi st ps x st₁ ps₁ hx
    obtain ⟨⟨T, hT⟩, hct⟩ := hiv iv (.head _)
    obtain ⟨k1, k2, rfl, k3, k4, k5, k6⟩ := register_ok hS (Sc := Sc) hT hp hst hreg
    dsimp only at hr k3 k4
    obtain ⟨h1, rfl, h2, h3, h4, h5⟩ := recLoop hS hp hbody ivs (by simpa using hl) (fun iv h => hiv iv (.tail _ h)) k1 hr
    refine ⟨?_, rfl, h2, k2.trans h3, ?_, fun iv' h => ?_⟩
    · rw [h1, recMems, k3]
      simp only [Array.toList_push, List.append_assoc, List.singleton_append]
      congr 3
      refine List.map_congr_left fun c hc => ?_
      have hc' : c < iv.ctors.length := by
        have := List.mem_range.1 hc
        rw [List.length_take] at this
        omega
      obtain ⟨cv, hcv⟩ := hct _ (List.getElem_mem hc')
      have := k4.2 c _ cv (List.getElem?_eq_getElem hc') hcv
      have e1 : ctorN decls (iv.ctors.getD c .anonymous) = cv.numFields := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
        unfold ctorN; rw [hcv]
      rw [e1, List.getD_eq_getElem?_getD (l := masks), this]; rfl
    · rw [List.flatMap_cons]
      exact ((reg_natAt hT (by rw [k5]; rfl)).mono h3).append h4
    · rcases List.mem_cons.1 h with rfl | h
      · exact k6.mono h3.later
      · exact h5 iv' h

/-- The run on a recursor before its arguments are read. -/
theorem rec_run (hS : Setting decls S view cfg) {g : Nat} {r : RecursorVal} {e : Expr} {F : Bool → LBTerm}
    (hF : recFixD decls r = some F) {ivs : List InductiveVal} {minors : List RecMinor} {j : Nat}
    (hD : recData decls r = some (ivs, minors, j)) {st st' : ErasureState} {tc : TravCtx} (hp : tc.config = cfg)
    (hst : StOK decls S view cfg st) {ps ps' : PureState} {t : LBTerm}
    (hrun : (visitRec (m := PureM) g r e).runPure st tc ⟨decls, view⟩ ps = .ok ((t, st'), ps')) :
    ∃ i st₁, g = i + 1 ∧ StOK decls S view cfg st₁ ∧ Ext Sc st st₁ ∧ Reg Sc.mem st₁ (ivs.flatMap Src.natAt) ∧
      (∀ iv ∈ ivs, Declared decls S st₁.gdecls iv) ∧
      (withAppEtaToMinArity (m := PureM) i e (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1)
        fun _ args => recK i r minors F args).runPure st₁ tc ⟨decls, view⟩ ps = .ok ((t, st'), ps') := by
  cases g with
  | zero => rw [visitRec] at hrun; cases hrun
  | succ i =>
  unfold recFixD at hF
  unfold recData at hD
  split at hF
  case h_2 => cases hF
  rename_i ivs' cvs hblk
  rw [hblk] at hD
  dsimp only at hD
  split at hF
  · cases hF
  rename_i hnsc
  split at hF
  case h_2 => cases hF
  rename_i motives minors' j' hsh hj
  rw [hsh] at hD
  dsimp only at hD
  rw [hj] at hD
  cases hD
  split at hF
  case isFalse => cases hF
  rename_i hml
  cases hF
  rw [visitRec, runPure_bind] at hrun
  obtain ⟨⟨⟨ivs₁, st₁⟩, ps₁⟩, hivs0, hr1⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hivs, rfl, rfl⟩ := mapM_run_lookup (g := EvalEnv.indOf? ⟨decls, fun _ => false, fun _ => none⟩)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> try cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.indOf?]
      rw [show findDecl decls x = _ from hci]) _ hivs0
  dsimp only at hr1
  rw [runPure_bind] at hr1
  obtain ⟨⟨⟨cvs', st₂⟩, ps₂⟩, hcvs0, hr2⟩ := OracleWhnf.ok_of_bind hr1
  obtain ⟨hcvs, rfl, rfl⟩ := mapM_run_lookup (g := EvalEnv.ctorOf? ⟨decls, fun _ => false, fun _ => none⟩)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> try cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.ctorOf?]
      rw [show findDecl decls x = _ from hci]) _ hcvs0
  dsimp only at hr2
  have hblk' : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r = some (ivs₁, cvs') := by
    unfold EvalEnv.recBlock?
    rw [hivs]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hcvs]
    rfl
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [runPure_read_bind, hp, hS.nat, ite_eq_right hnsc] at hr2
  rw [hsh] at hr2
  dsimp only at hr2
  rw [runPure_bind] at hr2
  obtain ⟨⟨⟨s3, st₃⟩, ps₃⟩, hloop, hr3⟩ := OracleWhnf.ok_of_bind hr2
  dsimp only at hr3
  rw [runPure_bind] at hr3
  obtain ⟨⟨⟨j₁, st₆⟩, ps₆⟩, hj0, hr4⟩ := OracleWhnf.ok_of_bind hr3
  obtain ⟨hj', rfl, rfl⟩ := getOrFail_run hj0
  rw [hj] at hj'; cases hj'
  dsimp only at hr4
  have hget : ∀ {α β : Type} {f : α → Option β} {l : List α} {bs : List β}, l.mapM f = some bs → ∀ b ∈ bs, ∃ a ∈ l, f a = some b := by
    intro α β f l bs h b hb
    obtain ⟨hl, hg⟩ := RecWhred.mapM_get h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hb
    have hk' := (List.getElem?_eq_some_iff.1 hk).1
    obtain ⟨b', h1, h2⟩ := hg k _ (List.getElem?_eq_getElem (by omega : k < l.length))
    rw [hk] at h1; cases h1
    exact ⟨_, List.getElem_mem _, h2⟩
  have hget' : ∀ {α β : Type} {f : α → Option β} {l : List α} {bs : List β}, l.mapM f = some bs → ∀ a ∈ l, ∃ b, f a = some b := by
    intro α β f l bs h a ha
    obtain ⟨hl, hg⟩ := RecWhred.mapM_get h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨b', h1, h2⟩ := hg k _ hk
    exact ⟨_, h2⟩
  obtain ⟨h1, rfl, h2, h3, h4, h5⟩ := recLoop hS (Sc := Sc) (minors := minors) hp (fun iv xs rest arr gi st ps r st' ps' h => by
      simp only [show ∀ (a : List Name) (l : List (List Name)), Std.Stream.next? (a :: l) = some (a, l) from fun _ _ => rfl] at h
      rw [runPure_bind] at h
      obtain ⟨⟨⟨x, st₄⟩, ps₄⟩, hreg, h⟩ := OracleWhnf.ok_of_bind h
      cases h
      exact ⟨x, hreg, rfl⟩) ivs hml (fun iv h => by
        refine ⟨?_, fun c hc => ?_⟩
        · obtain ⟨T, -, hT⟩ := hget hivs iv h
          refine ⟨T, ?_⟩
          simp only [EvalEnv.indOf?] at hT
          split at hT
          · rename_i hT'; cases hT; exact hT'
          · cases hT
        · obtain ⟨cv, hcv⟩ := hget' hcvs c (List.mem_flatMap.2 ⟨iv, h, hc⟩)
          refine ⟨cv, ?_⟩
          simp only [EvalEnv.ctorOf?] at hcv
          split at hcv
          · rename_i hT'; cases hcv; exact hT'
          · cases hcv) hst hloop
  rw [List.nil_append] at h1
  rw [h1] at hr4
  exact ⟨i, _, rfl, h2, h3, h4, h5, hr4⟩

/-! ## The arguments -/

/-- The `let`s of the minor premises. -/
def lets (ts : List LBTerm) (mis : List RecMinor) (b : LBTerm) : LBTerm :=
  (ts.zip mis).foldr (fun (m, mi) b => .letIn (binderNameOf mi.name) m b) b

/-- Below `n` `let`s of λ□. -/
def skips : Nat → Wit → Wit
  | 0, w => w
  | n + 1, w => skips n w.skip

theorem skips_In : ∀ (n : Nat) {w : Wit} {y : FVarId}, (skips n w).In y ↔ w.In y
  | 0, _, _ => .rfl
  | n + 1, _, _ => (skips_In n).trans Wit.skip_In

theorem skips_ok : ∀ (n : Nat) {w : Wit} {N : Nat}, w.OK N → (skips n w).OK N
  | 0, _, _, h => h
  | n + 1, _, _, h => skips_ok n h.skip

theorem skips_same : ∀ (n : Nat) (w : Wit), (skips n w).π = w.π ∧ (skips n w).L = w.L ∧ (skips n w).L' = w.L' ∧
    (skips n w).k = w.k ∧ (skips n w).lps = w.lps ∧ (skips n w).p = w.p ∧ (skips n w).self = w.self
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, w => skips_same n w.skip

theorem skips_Fr {n : Nat} {w : Wit} {y : FVarId} : (skips n w).Fr y ↔ w.Fr y := by
  unfold Wit.Fr
  rw [skips_In, (skips_same n w).2.2.2.2.2.2]

/-- **The minor premises**, each bound by a `let` of λ□. -/
theorem lets_ok {g : Nat} (ih : VisitOK decls S view cfg g) (hSc : Scoped decls view cfg Sc) {tc : TravCtx} {f : Nat} :
    ∀ (es : List Expr) {mis : List RecMinor} {w : Wit} {N : Nat} {st st' : ErasureState} {ps' : PureState} {ts : List LBTerm}
      {as : List At}, w.OK N → StOK decls S view cfg st → AtPos cfg Sc w tc → (∀ a ∈ es, FVarsIn w.In a ∧ ConstsIn Sc.all a) →
      mis.length = es.length → (es.mapM (visitExpr (m := PureM) g)).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((ts, st'), ps') →
      Src.args (srcOK (sAt decls w.lps w.p) f) w.L' w.k (es.map (ren w.π)) = .ok as → InS decls S as →
      StepOK decls S view cfg Sc st st' N ps'.next ∧ Reg Sc.mem st' as ∧
      (∀ d b, closedn (d + es.length) b = true → closedn d (lets ts mis b) = true) ∧
      (∀ b, (∀ y, hasFVar y b = true → w.Fr y) → ∀ y, hasFVar y (lets ts mis b) = true → w.Fr y) ∧
      (w.self = .nil → ∀ lenv, Later st'.gdecls lenv → ∀ (body : List Slot → LBTerm → Bool) b,
        body (skips es.length w).slots (closeAt 0 (skips es.length w).zs b) = true →
        walkLets (walk (wAt decls S lenv w.lps w.p) f) w.L' w.k body w.slots (es.map (ren w.π)) (closeAt 0 w.zs (lets ts mis b)) = true) ∧
      ∀ (body : List (Option FVarId) → LBTerm) b, an (closeAt 0 (skips es.length w).scope b) = body (skips es.length w).zsM →
        an (closeAt 0 w.scope (lets ts mis b)) = Mod.lets (srcM decls w.mem f) w.L' w.k body w.zsM (es.map (ren w.π))
  | [], mis, w, N, st, st', ps', ts, as, hw, hst, hp, _, _, hr, hs, _ => by
    cases hr; cases hs
    exact ⟨.refl hst _, .nil, fun d b h => h, fun b h => h, fun _ lenv _ body b h => h, fun body b h => h⟩
  | e :: es, [], _, _, _, _, _, _, _, _, _, _, _, hl, _, _, _ => by cases hl
  | e :: es, mi :: mis, w, N, st, st', ps', ts, as, hw, hst, hp, ha, hl, hr, hs, hin => by
    rw [List.mapM_cons, runPure_bind] at hr
    obtain ⟨⟨⟨t, st₁⟩, ps₁⟩, h1, hr1⟩ := OracleWhnf.ok_of_bind hr
    rw [runPure_bind] at hr1
    obtain ⟨⟨⟨ts', st₂⟩, ps₂⟩, h2, hr2⟩ := OracleWhnf.ok_of_bind hr1
    cases hr2
    rw [List.map_cons, Src.args] at hs
    obtain ⟨as₁, hs1, hs'⟩ := bind_ok hs
    obtain ⟨as₂, hs2, hs3⟩ := bind_ok hs'
    cases hs3
    have R := ih Sc hSc e (ha e (.head _)).2 hw (ha e (.head _)).1 hst hp h1 f as₁ hs1 hin.left
    have hI : w.skip.In = w.In := funext fun y => propext Wit.skip_In
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := lets_ok ih hSc es (mis := mis) (w := w.skip) (hw.skip.mono R.next) R.inv
      (by exact ⟨hp.cfg, hp.fix, hp.locals, hp.mem⟩) (fun a h => by rw [hI]; exact ha a (.tail _ h)) (by simpa using hl) h2 hs2 hin.right
    refine ⟨R.toStepOK.trans k1, (R.reg.mono k1.ext).append k2, fun d b h => ?_, fun b h y hy => ?_, fun h0 lenv hl' body b h => ?_,
      fun body b h => ?_⟩
    · show (closedn d t && closedn (d + 1) (lets ts' mis b)) = true
      rw [k3 (d + 1) b (by rw [show d + 1 + es.length = d + (es.length + 1) by omega]; exact h),
        TargetLift.closedn_mono t 0 d R.out.closed (by omega)]
      rfl
    · have hy : (hasFVar y t || hasFVar y (lets ts' mis b)) = true := hy
      rcases Bool.or_eq_true_iff.1 hy with hy | hy
      · exact R.out.fvs y hy
      · exact Wit.skip_Fr.1 (k4 b (fun y h' => Wit.skip_Fr.2 (h y h')) y hy)
    · show walkLets _ _ _ _ _ _ (closeAt 0 w.zs (.letIn (binderNameOf mi.name) t (lets ts' mis b))) = true
      rw [closeAt_letIn, List.map_cons, walkLets, R.acc h0 lenv (k1.ext.later.trans hl')]
      exact k5 h0 lenv hl' body b h
    · show an (closeAt 0 w.scope (.letIn (binderNameOf mi.name) t (lets ts' mis b))) = _
      rw [closeAt_letIn, List.map_cons, Mod.lets]
      show LBTerm.letIn .anon (an (closeAt 0 w.scope t)) (an (closeAt 0 w.skip.scope (lets ts' mis b))) = _
      rw [show an (closeAt 0 w.scope t) = _ from R.mod, k6 body b h]
      rfl

/-- An erased term. -/
theorem visit_erased {g : Nat} {a : Expr} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {t : LBTerm}
    (h : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals a = .ok true)
    (hr : (visitExpr (m := PureM) g a).runPure st tc ⟨decls, view⟩ ps = .ok ((t, st'), ps')) : t = .box ∧ st' = st ∧ ps' = ps := by
  cases g with
  | zero => rw [visitExpr] at hr; cases hr
  | succ g =>
    rw [Erasure.visitExpr.eq_def] at hr
    rcases oracle_run hr with ⟨-, h1, h2, h3⟩ | ⟨h', -⟩
    · exact ⟨h1, h2, h3⟩
    · rw [show Pure.isErasable _ _ _ _ = _ from h] at h'; cases h'

theorem args_erased {g : Nat} {tc : TravCtx} : ∀ (es : List Expr) {st st' : ErasureState} {ps ps' : PureState} {t t' : LBTerm},
    (∀ a ∈ es, Pure.isErasable ⟨decls⟩ oracleFuel tc.locals a = .ok true) →
    (es.foldlM (argStep g) t).runPure st tc ⟨decls, view⟩ ps = .ok ((t', st'), ps') →
    t' = mkApps t (List.replicate es.length .box) ∧ st' = st ∧ ps' = ps
  | [], _, _, _, _, _, _, _, hr => by cases hr; exact ⟨rfl, rfl, rfl⟩
  | a :: es, st, st', ps, ps', t, t', h, hr => by
    rw [List.foldlM_cons, runPure_bind] at hr
    obtain ⟨⟨⟨x, st₃⟩, ps₃⟩, hx, hr1⟩ := OracleWhnf.ok_of_bind hr
    obtain ⟨ta, rfl, hy⟩ := argStep_run hx
    obtain ⟨rfl, rfl, rfl⟩ := visit_erased (h a (.head _)) hy
    obtain ⟨rfl, rfl, rfl⟩ := args_erased es (fun b hb => h b (.tail _ hb)) hr1
    exact ⟨rfl, rfl, rfl⟩

theorem allErased_ren (hS : Setting decls S view cfg) {w : Wit} {N : Nat} (hw : w.OK N) {es : List Expr} (he : ∀ a ∈ es, FVarsIn w.In a)
    (h : Src.allErased (sAt decls w.lps w.p) w.L' (es.map (ren w.π)) = true) :
    ∀ a ∈ es, Pure.isErasable ⟨decls⟩ oracleFuel w.L a = .ok true := by
  intro a ha
  unfold Src.allErased at h
  have := List.all_eq_true.1 h _ (List.mem_map_of_mem ha)
  split at this
  case h_2 => cases this
  rename_i b hb
  subst this
  have := erased_ok hb
  rw [show Pure.isErasable ⟨(sAt decls w.lps w.p).decls⟩ oracleFuel w.L' (ren w.π a) = _ from erasable_ren hS hw (he a ha) _] at this
  exact this

/-- The run at a recursor with its arguments. -/
theorem recK_run {g : Nat} {r : RecursorVal} {minors : List RecMinor} {F : Bool → LBTerm} {as₁ as₂ : List Expr}
    (hl : as₁.length = r.numParams + r.numMotives + r.numMinors + r.numIndices + 1)
    {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx} {ps ps' : PureState} {t : LBTerm}
    (hr : (recK g r minors F (as₁ ++ as₂).toArray).runPure st tc pc ps = .ok ((t, st'), ps')) :
    ∃ i m u ts st₁ ps₁ app st₂ ps₂, g = i + 1 ∧ as₁.getLast? = some m ∧ Pure.typeLevel ⟨pc.decls⟩ oracleFuel tc.locals m = .ok u ∧
      (((as₁.drop (r.numParams + r.numMotives)).take r.numMinors).mapM (visitExpr (m := PureM) (i + 1))).runPure st tc pc ps =
        .ok ((ts, st₁), ps₁) ∧
      ((as₁.drop (r.numParams + r.numMotives + r.numMinors)).foldlM (argStep i) (F (!u.isNeverZero))).runPure st₁ tc pc ps₁ =
        .ok ((app, st₂), ps₂) ∧
      (as₂.foldlM (argStep i) (lets ts minors app)).runPure st₂ tc pc ps₂ = .ok ((t, st'), ps') := by
  unfold recK at hr
  rw [runPure_bind] at hr
  obtain ⟨⟨⟨m, st₇⟩, ps₇⟩, hm0, hr1⟩ := OracleWhnf.ok_of_bind hr
  obtain ⟨hm, rfl, rfl⟩ := getOrFail_run hm0
  dsimp only at hr1
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, typeLevel_run] at hr1
  rcases hTL : Pure.typeLevel ⟨pc.decls⟩ oracleFuel tc.locals m with err | u
  · rw [hTL] at hr1; cases hr1
  rw [hTL] at hr1
  dsimp only [Except.map] at hr1
  rw [ok_bind', ok_bind'] at hr1
  dsimp only at hr1
  rw [runPure_bind] at hr1
  obtain ⟨⟨⟨ts, st₁⟩, ps₁⟩, hts, hr2⟩ := OracleWhnf.ok_of_bind hr1
  dsimp only at hr2
  rw [runPure_bind] at hr2
  obtain ⟨⟨⟨app, st₂⟩, ps₂⟩, happ, hr3⟩ := OracleWhnf.ok_of_bind hr2
  dsimp only at hr3
  have e1 : ((as₁ ++ as₂).toArray.extract (r.numParams + r.numMotives) (r.numParams + r.numMotives + r.numMinors)).toList =
      (as₁.drop (r.numParams + r.numMotives)).take r.numMinors := by
    simp only [List.extract_toArray, List.toList_toArray, List.extract_eq_take_drop]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    congr 1; omega
  have e2 : (as₁ ++ as₂).toArray.extract (r.numParams + r.numMotives + r.numMinors)
      (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) = (as₁.drop (r.numParams + r.numMotives + r.numMinors)).toArray := by
    simp only [List.extract_toArray, List.extract_eq_take_drop]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
      List.take_of_length_le (by rw [List.length_drop]; omega)]
  have e3 : (as₁ ++ as₂).toArray.extract (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) = as₂.toArray := by
    simp only [List.extract_toArray, List.extract_eq_take_drop]
    rw [← hl, List.drop_left, List.take_of_length_le (by simp)]
  rw [e1] at hts
  rw [e2] at happ
  rw [e3] at hr3
  obtain ⟨i, rfl, h1⟩ := visitAppArgs_run happ
  obtain ⟨i', h, h2⟩ := visitAppArgs_run hr3
  cases h
  refine ⟨i, m, u, ts, st₁, ps₁, app, st₂, ps₂, rfl, ?_, hTL, hts, h1, h2⟩
  rw [List.getLast?_eq_getElem?, hl, ← hm, List.getElem?_toArray, List.getElem?_append_left (by omega)]

theorem recFixD_fix {r : RecursorVal} {F : Bool → LBTerm} (h : recFixD decls r = some F) (d : Bool) : ∃ ds n, F d = .fix ds n := by
  unfold recFixD at h
  repeat' split at h
  all_goals cases h
  exact ⟨_, _, rfl⟩

theorem fixClosed_ok {r : RecursorVal} {t : LBTerm} (h : fixClosed r t = true) : closedn r.numMinors t = true ∧ ∀ y, hasFVar y t = false := by
  unfold fixClosed at h
  rw [Bool.and_eq_true] at h
  exact ⟨h.1, fun y => NaturalModel.Struct3.EmitDefK.noFV_sound y t h.2⟩

/-! ## The three cases -/

/-- The state after the types of the block are declared. -/
def RecSt (decls : List ConstantInfo) (S : List At) (mem : List Name) (ivs : List InductiveVal) (st : ErasureState) : Prop :=
  Reg mem st (ivs.flatMap Src.natAt) ∧ ∀ iv ∈ ivs, Declared decls S st.gdecls iv

theorem srcM_erased {mem : List Name} {f : Nat} {zs : List (Option FVarId)} {ls : List Local} {k : Nat} {e : Expr}
    (h : Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok true) : srcM decls mem f true zs ls k e = .box := by
  cases f with
  | zero => rfl
  | succ f => exact srcM_box h

/-- The arguments of the fixpoint of a recursor, in the model. -/
def recSpine (rec : Mod.T) (ls : List Local) (k : Nat) (t : LBTerm) (es : List Expr) (zs : List (Option FVarId)) : LBTerm :=
  mkApps (an t) (es.map (rec true zs ls k))

/-- The model of a recursor. -/
theorem recr_eq {r : RecursorVal} {F : Bool → LBTerm} (hF : recFixD decls r = some F) {rec : Mod.T} {zs : List (Option FVarId)}
    {ls : List Local} {k : Nat} {as : List Expr} {m : Expr} (hm : as.getLast? = some m) {u : Level}
    (hu : Pure.typeLevel ⟨decls⟩ oracleFuel ls m = .ok u) : Mod.recr decls rec r zs ls k as =
      Mod.lets rec ls k (recSpine rec ls k (F (!u.isNeverZero)) (as.drop (r.numParams + r.numMotives + r.numMinors))) zs
        ((as.drop (r.numParams + r.numMotives)).take r.numMinors) := by
  unfold Mod.recr
  rw [hF, hm]
  dsimp only
  rw [hu]
  rfl

/-- **A recursor on data without indices.** -/
theorem visit_recD (hS : Setting decls S view cfg) {i : Nat} (ih : ∀ k ≤ i + 1, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {r : RecursorVal} {ivs : List InductiveVal} {minors : List RecMinor} {j : Nat} {F : Bool → LBTerm}
    (hD : recData decls r = some (ivs, minors, j)) (hnm : r.name = mkRecName r.getMajorInduct) (hlm : minors.length = r.numMinors)
    {as : List Expr} (hl : as.length = r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) {w : Wit} {N : Nat}
    {tc : TravCtx} (hw : w.OK N) (hp : AtPos cfg Sc w tc) (ha : ∀ a ∈ as, FVarsIn w.In a ∧ ConstsIn Sc.all a)
    {st st₁ st₂ : ErasureState} {ps₁ ps₂ : PureState} (hst : StOK decls S view cfg st) (hQ : RecSt decls S Sc.mem ivs st) {m : Expr} {u : Level}
    (hm : as.getLast? = some m) (hu : Pure.typeLevel ⟨decls⟩ oracleFuel w.L m = .ok u) {ts : List LBTerm} {app : LBTerm}
    (h1 : (((as.drop (r.numParams + r.numMotives)).take r.numMinors).mapM (visitExpr (m := PureM) (i + 1))).runPure st tc
      ⟨decls, view⟩ ⟨N⟩ = .ok ((ts, st₁), ps₁))
    (h2 : ((as.drop (r.numParams + r.numMotives + r.numMinors)).foldlM (argStep i) (F (!u.isNeverZero))).runPure st₁ tc
      ⟨decls, view⟩ ps₁ = .ok ((app, st₂), ps₂)) {f : Nat} {e : Expr} {bs : List At}
    (hs : Src.recD (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) r ivs minors j F w.L' w.k (ren w.π e) (as.map (ren w.π))
      (ren w.π m) = .ok bs) (hin : InS decls S bs) :
    StepOK decls S view cfg Sc st st₂ N ps₂.next ∧ OutOK w (lets ts minors app) ∧ Reg Sc.mem st₂ bs ∧
      closeAt 0 w.zs (lets ts minors app) ≠ .box ∧
      (w.self = .nil → ∀ lenv, Later st₂.gdecls lenv →
        walkRecD (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) r w.L' w.slots w.k
          (ren w.π e) (as.map (ren w.π)) (closeAt 0 w.zs (lets ts minors app)) = true) ∧
      an (closeAt 0 w.scope (lets ts minors app)) = Mod.lets (srcM decls w.mem f) w.L' w.k (recSpine (srcM decls w.mem f) w.L' w.k
        (F (!u.isNeverZero)) ((as.map (ren w.π)).drop (r.numParams + r.numMotives + r.numMinors))) w.zsM
        (((as.map (ren w.π)).drop (r.numParams + r.numMotives)).take r.numMinors) := by
  unfold Src.recD at hs
  obtain ⟨u1, hu1, hs⟩ := bind_ok hs
  obtain ⟨u2, hu2, hs⟩ := bind_ok hs
  obtain ⟨u3, hu3, hs⟩ := bind_ok hs
  obtain ⟨u4, hu4, hs⟩ := bind_ok hs
  obtain ⟨u5, hu5, hs⟩ := bind_ok hs
  obtain ⟨u6, hu6, hs⟩ := bind_ok hs
  obtain ⟨bs₁, hs1, hs⟩ := bind_ok hs
  obtain ⟨bs₂, hs2, hs⟩ := bind_ok hs
  cases hs
  have hma : m ∈ as := List.mem_of_getLast? hm
  have hu2 := need_ok hu2
  have hu3 := need_ok hu3
  simp only [Bool.and_eq_true, beq_iff_eq] at hu2 hu3
  obtain ⟨hF1, hF2⟩ := fixClosed_ok hu3.1
  -- the major premise is no proof
  unfold Src.major at hu5
  split at hu5
  case h_2 => cases hu5
  rename_i u' hu'
  rw [show Pure.typeLevel ⟨(sAt decls w.lps w.p).decls⟩ oracleFuel w.L' (ren w.π m) = _ from level_ren hS hw (ha m hma).1 _, hu] at hu'
  cases hu'
  obtain ⟨u7, hu7, hu8⟩ := bind_ok hu5
  rw [need_ok hu7, show (!true) = false from rfl] at h2 ⊢
  -- the minor premises
  rw [← List.map_drop, ← List.map_take] at hs1
  have hle : ((as.drop (r.numParams + r.numMotives)).take r.numMinors).length = r.numMinors := by
    rw [List.length_take, List.length_drop]; omega
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := lets_ok (ih (i + 1) (Nat.le_refl _)) hSc _ (mis := minors) hw hst hp
    (fun a h => ha a (List.mem_of_mem_drop (List.mem_of_mem_take h))) (by rw [hle, hlm]) h1 hs1 hin.left.right
  rw [hle] at k3 k5 k6
  -- the major premise
  have hlast : as.drop (r.numParams + r.numMotives + r.numMinors) = m :: .nil := by
    have h0 : (as.drop (r.numParams + r.numMotives + r.numMinors)).length = 1 := by rw [List.length_drop]; omega
    obtain ⟨m', hm'⟩ := List.length_eq_one_iff.1 h0
    rw [hm']
    have : as = as.take (r.numParams + r.numMotives + r.numMinors) ++ [m'] := by rw [← hm']; exact (List.take_append_drop _ _).symm
    rw [this, List.getLast?_concat] at hm
    cases hm; rfl
  rw [hlast, List.foldlM_cons, runPure_bind] at h2
  obtain ⟨⟨⟨x, st₃⟩, ps₃⟩, hx, hy⟩ := OracleWhnf.ok_of_bind h2
  cases hy
  obtain ⟨tm, rfl, hvis⟩ := argStep_run hx
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := skips_same r.numMinors w
  have e8 : (skips r.numMinors w).mem = w.mem := by unfold Wit.mem; rw [e7]
  have hI : (skips r.numMinors w).In = w.In := funext fun y => propext (skips_In _)
  have R := ih i (by omega) Sc hSc m (ha m hma).2 (w := skips r.numMinors w) (skips_ok _ (hw.mono k1.next))
    (by rw [hI]; exact (ha m hma).1) k1.inv (by exact ⟨hp.cfg, by rw [e7]; exact hp.fix, by rw [e2]; exact hp.locals, by rw [e8]; exact hp.mem⟩) hvis f bs₂
    (by unfold SrcAt; rw [e1, e3, e4, e5, e6]; exact hs2) hin.right
  have hcl : closedn (0 + r.numMinors) (.app (F false) tm) = true := by
    simp only [closedn, Bool.and_eq_true, Nat.zero_add]
    exact ⟨hF1, TargetLift.closedn_mono tm 0 _ R.out.closed (by omega)⟩
  have hfv : ∀ y, hasFVar y (.app (F false) tm) = true → w.Fr y := by
    intro y hy
    simp only [hasFVar, hF2 y, Bool.false_or] at hy
    exact skips_Fr.1 (R.out.fvs y hy)
  refine ⟨k1.trans R.toStepOK, ⟨k3 0 _ hcl, k4 _ hfv⟩, ((hQ.1.mono (k1.ext.trans R.ext)).append (k2.mono R.ext)).append R.reg, ?_, fun h0 lenv hl' => ?_, ?_⟩
  · unfold lets
    cases ts.zip minors with
    | nil => rw [List.foldr_nil, closeAt_app]; exact fun h => by cases h
    | cons x l => rw [List.foldr_cons, closeAt_letIn]; exact fun h => by cases h
  · unfold walkRecD
    rw [show recData (wAt decls S lenv w.lps w.p).decls r = _ from hD, List.getLast?_map, hm]
    dsimp only [Option.map]
    have hdecl : (ivs.all ((wAt decls S lenv w.lps w.p).declB · false)) = true := by
      rw [List.all_eq_true]
      intro iv hiv
      refine hQ.2 iv hiv lenv ((k1.ext.trans R.ext).later.trans hl') false ?_
      have := List.all_eq_true.1 (need_ok hu6) iv hiv
      cases h : Src.ind (sAt decls w.lps w.p) iv false with
      | error _ => rw [h] at this; cases this
      | «ok» v => exact h
    rw [hnm, beq_self_eq_true, hu2.1, need_ok hu1, hdecl, show (wAt decls S lenv w.lps w.p).isData w.L' (ren w.π e) = true from need_ok hu4,
      show (wAt decls S lenv w.lps w.p).isData w.L' (ren w.π m) = true from need_ok hu8, ← List.map_drop, ← List.map_take]
    refine k5 h0 lenv (R.ext.later.trans hl') _ _ ?_
    rw [closeAt_app, closeAt_closed _ _ hF2]
    dsimp only
    have hacc := R.acc (e7.trans h0) lenv hl'
    rw [e1, e3, e4, e5, e6] at hacc
    rw [hu3.2, hacc]; rfl
  · rw [← List.map_drop, ← List.map_drop, ← List.map_take, hlast]
    refine k6 _ _ ?_
    have hm := R.mod
    unfold ModAt at hm
    rw [e1, e3, e4, e8] at hm
    rw [closeAt_app, closeAt_closed _ _ hF2]
    show LBTerm.app (an (F false)) (an (closeAt 0 (skips r.numMinors w).scope tm)) = _
    rw [hm]
    rfl

/-- **A recursor with at least its arguments.** -/
theorem visit_recr (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k ≤ g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {c : Name} {us : List Level} {r : RecursorVal} (hh : headW (sAt decls .nil .nil) (.const c us) = .recr r)
    {ivs : List InductiveVal} {minors : List RecMinor} {j : Nat} (hD : recData decls r = some (ivs, minors, j))
    {F : Bool → LBTerm} (hF : recFixD decls r = some F) :
    KontAt decls S view cfg Sc (RecSt decls S Sc.mem ivs) (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) c us
      fun _ args => recK g r minors F args := by
  intro as hlen hcs w N st st' tc ps' t hQ hw he hst hp hrun
  have he := fvarsIn_mk.1 he
  dsimp only at hrun
  have hsplit := (List.take_append_drop (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) as).symm
  have hlen' : (as.take (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1)).length =
      r.numParams + r.numMotives + r.numMinors + r.numIndices + 1 := by rw [List.length_take]; omega
  generalize as.take (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) = as₁ at hsplit hlen'
  generalize as.drop (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) = as₂ at hsplit
  subst hsplit
  obtain ⟨i, m, u, ts, st₁, ps₁, app, st₂, ps₂, rfl, hm, hu, h1, h2, h3⟩ := recK_run hlen' hrun
  have hhar : (HeadW.recr r).arity = as₁.length := hlen'.symm
  have ha : ∀ a ∈ as₁, FVarsIn w.In a ∧ ConstsIn Sc.all a := fun a h => ⟨he a (List.mem_append_left _ h), hcs a (List.mem_append_left _ h)⟩
  refine exact_ok hh nofun hhar (ih i (by omega)) hSc hp hw (N₁ := ps₂.next) (fun f bs hs hin => ?_)
    (fun a h => ⟨he a (List.mem_append_right _ h), hcs a (List.mem_append_right _ h)⟩) h3
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  replace hs := src_head hh nofun nofun hhar hs
  rw [hp.locals] at hu
  have hma : m ∈ as₁ := List.mem_of_getLast? hm
  -- the walk, from the walk through the recursor
  have fin : ∀ {tb}, tb ≠ .box → ∀ lenv, walkRec (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) r w.L' w.slots w.k
      (ren w.π (mkAppN (.const c us) as₁.toArray)) (as₁.map (ren w.π)) tb = true →
      walk (wAt decls S lenv w.lps w.p) (f + 1) w.L' w.slots w.k (ren w.π (mkAppN (.const c us) as₁.toArray)) tb = true :=
    fun hb lenv h => walk_head hh nofun nofun hhar hb h
  have hmod : ∀ {tb}, an (closeAt 0 w.scope tb) = Mod.lets (srcM decls w.mem f) w.L' w.k (recSpine (srcM decls w.mem f) w.L' w.k
        (F (!u.isNeverZero)) ((as₁.map (ren w.π)).drop (r.numParams + r.numMotives + r.numMinors))) w.zsM
        (((as₁.map (ren w.π)).drop (r.numParams + r.numMotives)).take r.numMinors) →
      ModAt decls w (f + 1) false (mkAppN (.const c us) as₁.toArray) tb := by
    intro tb h
    unfold ModAt
    rw [mod_head hh nofun nofun hhar, h]
    show _ = Mod.recr decls _ r _ _ _ _
    rw [recr_eq hF (m := ren w.π m) (by rw [List.getLast?_map, hm]; rfl) (u := u)
      (by rw [level_ren hS hw (ha m hma).1]; exact hu)]
  unfold Src.head at hs
  dsimp only at hs
  unfold Src.recr at hs
  rw [show recData (sAt decls w.lps w.p).decls r = _ from hD, show recFixD (sAt decls w.lps w.p).decls r = _ from hF,
    List.getLast?_map, hm] at hs
  dsimp only [Option.map] at hs
  obtain ⟨u1, hu1, hs'⟩ := bind_ok hs
  clear hs
  obtain ⟨u2, hu2, hs⟩ := bind_ok hs'
  clear hs'
  have hnm := beq_iff_eq.1 (need_ok hu1)
  have hlm := beq_iff_eq.1 (need_ok hu2)
  -- on data
  have data : Src.recD (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) r ivs minors j F w.L' w.k
      (ren w.π (mkAppN (.const c us) as₁.toArray)) (as₁.map (ren w.π)) (ren w.π m) = .ok bs →
      Res decls S view cfg Sc st st₂ N ps₂.next w (f + 1) false (mkAppN (.const c us) as₁.toArray) (lets ts minors app) bs := by
    intro hs
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := visit_recD hS ih hSc hD hnm hlm hlen' hw hp ha hst hQ hm hu h1 h2 hs hin
    exact ⟨k1, k2, k3, fun h0 lenv hl => fin k4 lenv (by unfold walkRec; rw [k5 h0 lenv hl, Bool.or_true]), hmod k6⟩
  split at hs
  · -- a type without constructors
    rename_i h0
    have h0 := beq_iff_eq.1 h0
    obtain ⟨u3, hu3, hs⟩ := bind_ok hs
    obtain ⟨u4, hu4, hs⟩ := bind_ok hs
    cases hs
    have hu3 := need_ok hu3
    rw [Bool.and_eq_true] at hu3
    obtain rfl : minors = .nil := List.length_eq_zero_iff.1 (by rw [hlm, h0])
    rw [h0, List.take_zero] at h1
    cases h1
    rw [h0, Nat.add_zero] at h2
    have hFd : ∀ d, closedn 0 (F d) = true ∧ ∀ y, hasFVar y (F d) = false := fun d => by
      have := fixClosed_ok (r := r) (t := F d) (by cases d; exact hu3.1; exact hu3.2)
      rw [h0] at this; exact this
    have her := allErased_ren hS hw (es := as₁.drop (r.numParams + r.numMotives)) (fun a h => (ha a (List.mem_of_mem_drop h)).1)
      (by rw [List.map_drop]; exact need_ok hu4)
    obtain ⟨rfl, rfl, rfl⟩ := args_erased _ (by rw [hp.locals]; exact her) h2
    generalize hbx : List.replicate (as₁.drop (r.numParams + r.numMotives)).length LBTerm.box = bx
    have hout : OutOK w (mkApps (F !u.isNeverZero) bx) :=
      .mkApps _ ⟨(hFd _).1, fun y h => by rw [(hFd _).2 y] at h; cases h⟩ fun x h => by
        rw [← hbx, List.mem_replicate] at h; rw [h.2]; exact ⟨rfl, fun y h => by cases h⟩
    refine ⟨.refl hst _, hout, hQ.1, fun _ lenv hl => fin ?_ lenv ?_, hmod ?_⟩
    rotate_right
    · show an (closeAt 0 w.scope (mkApps (F !u.isNeverZero) bx)) = _
      rw [h0, List.take_zero, closeAt_mkApps, closeAt_closed _ _ (hFd _).2, an_mkApps', ← hbx, Nat.add_zero, ← List.map_drop]
      have e1 : ((as₁.drop (r.numParams + r.numMotives)).map (ren w.π)).map (srcM decls w.mem f true w.zsM w.L' w.k) =
          (as₁.drop (r.numParams + r.numMotives)).map fun _ => LBTerm.box := by
        rw [List.map_map]
        exact List.map_congr_left fun a h => srcM_erased (by
          rw [erasable_ren hS hw (ha a (List.mem_of_mem_drop h)).1]; exact her a h)
      show _ = mkApps _ (((as₁.drop (r.numParams + r.numMotives)).map (ren w.π)).map (srcM decls w.mem f true w.zsM w.L' w.k))
      rw [e1]
      simp [closeAt_box, an]
    · show closeAt 0 w.zs (mkApps (F !u.isNeverZero) bx) ≠ .box
      rw [closeAt_mkApps, closeAt_closed _ _ (hFd _).2]
      obtain ⟨ds, n, e⟩ := recFixD_fix hF (!u.isNeverZero)
      rw [e]; exact mkApps_ne_box _ (fun h => by cases h)
    · unfold walkRec
      have : walkEmpty (wAt decls S lenv w.lps w.p) r w.slots (closeAt 0 w.zs (mkApps (F !u.isNeverZero) bx)) = true := by
        unfold walkEmpty
        rw [show recData (wAt decls S lenv w.lps w.p).decls r = _ from hD]
        dsimp only
        have := closedn_closeAt w.zs 0 hout.closed
        rw [Nat.zero_add] at this
        rw [closedn_an, Wit.slots_length, this, ← hnm, h0]
        simp
      exact Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inl this)))
  split at hs
  case h_2 => exact data hs
  rename_i iv q₁ q₂ q₃ m₀ b₀ p₀ heq
  split at hs
  case isFalse => exact data hs
  -- a cast
  rename_i hEq
  have hl6 : as₁.length = 6 := by simpa using congrArg List.length heq
  obtain ⟨a1, a2, a3, m1, b1, p1, rfl⟩ : ∃ a1 a2 a3 m1 b1 p1, as₁ = [a1, a2, a3, m1, b1, p1] := by
    match as₁, hl6 with
    | [a1, a2, a3, m1, b1, p1], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
  obtain ⟨-, -, -, rfl, rfl, rfl⟩ := heq
  obtain rfl : p1 = m := by simpa using hm
  obtain ⟨u3, hu3, hs⟩ := bind_ok hs
  obtain ⟨u4, hu4, hs⟩ := bind_ok hs
  obtain ⟨u5, hu5, hs⟩ := bind_ok hs
  obtain ⟨bs₁, hs1, hs⟩ := bind_ok hs
  obtain ⟨bs₂, hs2, hs⟩ := bind_ok hs
  cases hs
  have hu3 := need_ok hu3
  simp only [Bool.and_eq_true, beq_iff_eq] at hu3
  obtain ⟨⟨⟨⟨hfl, hN⟩, h4⟩, hF1⟩, hF2⟩ := hu3
  have hm1 := ha m1 (by simp)
  have hb1 := ha b1 (by simp)
  have hp1 := ha p1 (by simp)
  have hnz : u.isNeverZero = false := by
    have := need_ok hu5
    split at this
    · rename_i u' hu'
      rw [show Pure.typeLevel ⟨decls⟩ oracleFuel w.L' (ren w.π p1) = _ from level_ren hS hw hp1.1 _, hu] at hu'
      cases hu'; simpa using this
    · cases this
  obtain ⟨mi, rfl⟩ := List.length_eq_one_iff.1 (hlm.trans h4)
  rw [hN, h4] at h1 h2
  rw [hnz] at h2
  obtain ⟨hFc, hFv⟩ := fixClosed_ok hF1
  rw [h4] at hFc
  -- the minor premise
  have h1 : (([m1] : List Expr).mapM (visitExpr (m := PureM) (i + 1))).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((ts, st₁), ps₁) := h1
  rw [List.mapM_cons, runPure_bind] at h1
  obtain ⟨⟨⟨tm, st₃⟩, ps₃⟩, hv1, h1⟩ := OracleWhnf.ok_of_bind h1
  cases h1
  have R1 := ih (i + 1) (Nat.le_refl _) Sc hSc m1 hm1.2 hw hm1.1 hst hp hv1 f bs₁ hs1 hin.left.right
  -- the index and the proof
  have h2 : (([b1, p1] : List Expr).foldlM (argStep i) (F true)).runPure st₃ tc ⟨decls, view⟩ ps₃ = .ok ((app, st₂), ps₂) := h2
  rw [List.foldlM_cons, runPure_bind] at h2
  obtain ⟨⟨⟨x, st₄⟩, ps₄⟩, hx, h2⟩ := OracleWhnf.ok_of_bind h2
  obtain ⟨tb, rfl, hv2⟩ := argStep_run hx
  have hI : w.skip.In = w.In := funext fun y => propext Wit.skip_In
  have R2 := ih i (by omega) Sc hSc b1 hb1.2 (w := w.skip) (hw.skip.mono R1.next) (by rw [hI]; exact hb1.1) R1.inv
    (by exact ⟨hp.cfg, hp.fix, hp.locals, hp.mem⟩) hv2 f bs₂ hs2 hin.right
  have her := allErased_ren hS hw (es := p1 :: .nil) (fun a h => by rw [List.mem_singleton] at h; rw [h]; exact hp1.1) (need_ok hu4)
  obtain ⟨rfl, rfl, rfl⟩ := args_erased (p1 :: .nil) (by rw [hp.locals]; exact her) h2
  refine ⟨R1.toStepOK.trans R2.toStepOK, ⟨?_, fun y hy => ?_⟩, ((hQ.1.mono (R1.ext.trans R2.ext)).append (R1.reg.mono R2.ext)).append R2.reg, fun h0 lenv hl => ?_, hmod ?_⟩
  · show (closedn 0 tm && (closedn 1 (F true) && closedn 1 tb && true)) = true
    rw [R1.out.closed, hFc, TargetLift.closedn_mono tb 0 1 R2.out.closed (by omega)]; rfl
  · have hy : (hasFVar y tm || (hasFVar y (F true) || hasFVar y tb || false)) = true := hy
    rw [hFv y, Bool.false_or, Bool.or_false] at hy
    rcases Bool.or_eq_true_iff.1 hy with hy | hy
    · exact R1.out.fvs y hy
    · exact Wit.skip_Fr.1 (R2.out.fvs y hy)
  · have e : closeAt 0 w.zs (lets (tm :: .nil) (mi :: .nil) (mkApps ((F true).app tb) (List.replicate (p1 :: List.nil).length .box))) =
        .letIn (binderNameOf mi.name) (closeAt 0 w.zs tm) (.app (.app (F true) (closeAt 0 w.skip.zs tb)) .box) := by
      show closeAt 0 w.zs (.letIn (binderNameOf mi.name) tm (.app (.app (F true) tb) .box)) = _
      rw [closeAt_letIn, closeAt_app, closeAt_app, closeAt_box, closeAt_closed _ _ hFv]; rfl
    refine Eq.trans (congrArg (walk _ _ _ _ _ _) e) ?_
    refine fin (fun h => by cases h) lenv ?_
    unfold walkRec
    have : walkCast (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) r w.L' w.slots w.k
        (([a1, a2, a3, m1, b1, p1] : List Expr).map (ren w.π))
        (.letIn (binderNameOf mi.name) (closeAt 0 w.zs tm) (.app (.app (F true) (closeAt 0 w.skip.zs tb)) .box)) = true := by
      unfold walkCast
      rw [show recData (wAt decls S lenv w.lps w.p).decls r = _ from hD]
      simp only [List.map_cons, List.map_nil]
      have hacc := R2.acc h0 lenv hl
      rw [Wit.slots_skip] at hacc
      rw [← hnm, beq_self_eq_true, hEq, hfl, hF2, R1.acc h0 lenv (R2.ext.later.trans hl)]
      exact hacc
    rw [this, Bool.or_true, Bool.true_or]
  · rw [hN, h4, hnz]
    show an (closeAt 0 w.scope (.letIn (binderNameOf mi.name) tm (.app (.app (F true) tb) .box))) =
      .letIn .anon (srcM decls w.mem f true w.zsM w.L' w.k (ren w.π m1)) (.app (.app (an (F true))
        (srcM decls w.mem f true (none :: w.zsM) w.L' w.k (ren w.π b1))) (srcM decls w.mem f true (none :: w.zsM) w.L' w.k (ren w.π p1)))
    rw [closeAt_letIn, closeAt_app, closeAt_app, closeAt_box, closeAt_closed _ _ hFv,
      srcM_erased (e := ren w.π p1) (by rw [erasable_ren hS hw hp1.1]; exact her p1 (.head _))]
    show LBTerm.letIn .anon (an (closeAt 0 w.scope tm)) (.app (.app (an (F true)) (an (closeAt 0 w.skip.scope tb))) .box) = _
    rw [show an (closeAt 0 w.scope tm) = _ from R1.mod, show an (closeAt 0 w.skip.scope tb) = _ from R2.mod]
    rfl

/-- If the walk accepts a spine, then it accepts its head with exactly its arguments, after `η` or without the others. -/
theorem src_headOK {lps : List Name} {p : List Bool} {hw : HeadW} (hb : hw ≠ .bad) (ho : hw ≠ .other) :
    ∀ (f : Nat) {ls : List Local} {k : Nat} {e : Expr} {bs : List At},
    IsApp e → headW (sAt decls .nil .nil) (spine e).1 = hw → srcOK (sAt decls lps p) f false ls k e = .ok bs →
    ∃ rec ls' k' e' as' bs', Src.head (sAt decls lps p) rec hw ls' k' e' as' = .ok bs'
  | 0, _, _, _, _, _, _, h => by cases h
  | f + 1, ls, k, e, bs, ha, hh, h => by
    have h : Src.spineS (sAt decls lps p) (srcOK (sAt decls lps p) f) ls k e = .ok bs := by
      unfold srcOK Src.step at h
      obtain ⟨er, -, h⟩ := bind_ok h
      simp only [Bool.false_and] at h
      cases e <;> first | exact h | cases ha
    unfold Src.spineS at h
    rw [headW_sAt (lps' := .nil) (p' := .nil), hh] at h
    replace h : (if (spine e).2.length < hw.arity then Src.eta (sAt decls lps p) (srcOK (sAt decls lps p) f) ls k e
        else if (spine e).2.length = hw.arity then Src.head (sAt decls lps p) (srcOK (sAt decls lps p) f) hw ls k e (spine e).2
        else Src.app (sAt decls lps p) (srcOK (sAt decls lps p) f) ls k e) = .ok bs := by
      cases hw <;> first | exact absurd rfl hb | exact absurd rfl ho | exact h
    split at h
    · unfold Src.eta at h
      split at h
      case h_2 => cases h
      split at h
      case h_2 => cases h
      exact src_headOK hb ho f (e := .app e _) True.intro hh h
    split at h
    · exact ⟨_, _, _, _, _, _, h⟩
    · unfold Src.app at h
      split at h
      case h_2 => cases h
      rename_i g a _ _ _
      obtain ⟨u, hu, h'⟩ := bind_ok h
      obtain ⟨as₁, hs1, -⟩ := bind_ok h'
      have hh : headW (sAt decls .nil .nil) (spine g).1 = hw := hh
      have hg : IsApp g := by
        cases g <;> first | exact True.intro | exact absurd hh.symm ho
      rw [visitsHead_isApp hg] at hs1
      exact src_headOK hb ho f hg hh hs1

/-- **A spine with a recursor at its head.** -/
theorem visit_rec (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {c : Name} {us : List Level} {r : RecursorVal} (hh : headW (sAt decls .nil .nil) (.const c us) = .recr r) {as : List Expr}
    (hc : ∀ a ∈ as, ConstsIn Sc.all a) : NodeOK decls S view cfg Sc (visitRec (m := PureM) g r (mkAppN (.const c us) as.toArray)) false
      (mkAppN (.const c us) as.toArray) := by
  intro w N st st' tc ps' t hw he hst hp hr f bs hs hin
  obtain ⟨⟨ivs, minors, j⟩, F, hD, hF⟩ : ∃ D F, recData decls r = some D ∧ recFixD decls r = some F := by
    obtain ⟨rec, ls', k', e', as', bs', h⟩ := src_headOK (hw := .recr r) nofun nofun f (isApp_ren (isApp_mk _ _ _))
      (by rw [spine_ren, spine_mk]; exact hh) hs
    unfold Src.head at h
    dsimp only at h
    unfold Src.recr at h
    split at h
    case h_2 => cases h
    rename_i h1 h2 _
    exact ⟨_, _, h1, h2⟩
  obtain ⟨i, st₁, rfl, h1, h2, h3, h4, h5⟩ := rec_run hS (Sc := Sc) hF hD hp.cfg hst hr
  have R := eta_at hS (visit_recr hS (fun k hk => ih k (by omega)) hSc hh hD hF) hh nofun nofun rfl hc (fuel := i) ⟨h3, h4⟩ hw he h1 hp h5
    f bs hs hin
  exact ⟨⟨R.inv, h2.trans R.ext, R.next⟩, R.out, R.reg, R.acc, R.mod⟩

end NaturalModel.E4.Gen
