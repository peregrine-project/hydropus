import NaturalModel.Er.Gen.AccNode

/-!
# The nodes that are no spine: a variable, metadata, an abstraction, a `let`, a projection, a literal

Each lemma speaks of the function that the traversal calls after its question to the oracle, and uses the statement of the
induction (`VisitOK`) at smaller fuels.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open NaturalModel.Struct3.Anon (an)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

/-- An accepted node has fuel, and an answer to the question whether it is erased. -/
theorem src_false {w : Wit} {f : Nat} {e : Expr} {as : List At} (h : SrcAt decls w f false e as) :
    ∃ f' er, f = f' + 1 ∧ Pure.isErasable ⟨decls⟩ oracleFuel w.L' (ren w.π e) = .ok er := by
  cases f with
  | zero => cases h
  | succ f =>
    unfold SrcAt srcOK Src.step at h
    obtain ⟨b, hb, -⟩ := bind_ok h
    refine ⟨f, b, rfl, ?_⟩
    unfold Src.erased at hb
    split at hb <;> cases hb
    assumption

theorem erased_ok {w : WCtx} {ls : List Local} {e : Expr} {b : Bool} (h : Src.erased w ls e = .ok b) :
    Pure.isErasable ⟨w.decls⟩ oracleFuel ls e = .ok b := by
  unfold Src.erased at h
  split at h <;> cases h
  assumption

theorem visit_fvar {x : FVarId} : NodeOK decls S view cfg Sc (Pure.pure (.fvar x)) false (.fvar x) := by
  intro w N st st' tc ps' t hw he hst hp hr f as hs hin
  cases hr
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  unfold SrcAt srcOK Src.step at hs
  obtain ⟨er', her', hs⟩ := bind_ok hs
  cases hs
  refine ⟨.refl hst _, ⟨rfl, fun y hy => ?_⟩, .nil, fun _ lenv _ => ?_, ?_⟩
  · obtain rfl : y = x := by simpa [hasFVar] using hy
    exact .inl he
  swap
  · unfold ModAt
    rw [closeAt_pos 0 (show some x ∈ w.scope from List.mem_append_left _ (show some x ∈ w.zs from he)), srcM_false, Nat.zero_add, Wit.pos_In hw he]
    rfl
  · obtain ⟨i, h1, h2⟩ := closeAt_fvar w.zs 0 (show some x ∈ w.zs from he)
    rw [h2, Nat.zero_add]
    have h3 : w.slots[i]? = some (some (w.π x, ⟨.no, none⟩)) := by
      unfold Wit.slots; rw [List.getElem?_map, h1]; rfl
    show (match w.slots[i]? with | some (some (y, _)) => y == w.π x | _ => false) = true
    rw [h3]
    exact (fvarId_beq_iff _ _).2 rfl

theorem visit_mdata {g : Nat} (ih : VisitOK decls S view cfg g) (hSc : Scoped decls view cfg Sc)
    {d : MData} {e : Expr} (hc : ConstsIn Sc.all e) : NodeOK decls S view cfg Sc (visitExpr (m := PureM) g e) false (.mdata d e) := by
  intro w N st st' tc ps' t hw he hst hp hr f as hs hin
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  unfold SrcAt srcOK Src.step at hs
  obtain ⟨er', her', hs⟩ := bind_ok hs
  simp only [Bool.false_and, ren] at hs
  obtain ⟨b, hb, hs⟩ := bind_ok hs
  obtain ⟨u, hu, hs⟩ := bind_ok hs
  obtain ⟨u', hu', hsf⟩ := bind_ok hs
  have hb0 : b = false := by have := need_ok hu; simpa using this
  subst hb0
  have hbox : (wAt decls S .nil w.lps w.p).isBox w.L' (ren w.π e) = false := by
    have hd : (sAt decls w.lps w.p).isData w.L' (ren w.π e) = true := need_ok hu'
    unfold WCtx.isBox
    unfold WCtx.isData at hd
    rw [show Pure.isErasable ⟨(wAt decls S .nil w.lps w.p).decls⟩ oracleFuel w.L' (ren w.π e) = .ok false from erased_ok hb]
    dsimp only at hd ⊢
    split at hd
    · simpa using hd
    · cases hd
  have R := ih Sc hSc e hc hw he hst hp hr f as hsf hin
  refine ⟨R.toStepOK, R.out, R.reg, fun h0 lenv hl => ?_, by unfold ModAt; rw [srcM_false]; exact R.mod⟩
  have h := R.acc h0 lenv hl
  show walkStep _ _ _ _ _ (.mdata d (ren w.π e)) _ = true
  generalize closeAt 0 w.zs t = t' at h ⊢
  cases t' with
  | box =>
    exfalso
    cases f with
    | zero => cases h
    | succ f =>
      have h' : (wAt decls S lenv w.lps w.p).isBox w.L' (ren w.π e) = true := by
        unfold walk walkStep at h; exact h
      exact absurd (h'.symm.trans hbox) (by decide)
  | _ => exact h

theorem visit_lam {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {x : Name} {A b : Expr} {bi : BinderInfo} (hc : ConstsIn Sc.all (.lam x A b bi)) :
    NodeOK decls S view cfg Sc (visitLambda (m := PureM) g (.lam x A b bi)) false (.lam x A b bi) := by
  intro w N st st' tc ps' t hw he hst hp hrun f as hs hin
  cases g with
  | zero => rw [visitLambda] at hrun; cases hrun
  | succ k =>
  rw [visitLambda] at hrun
  simp only [lambdaMonocular, withLocalDecl] at hrun
  rw [runPure_bind, fresh_run, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_withReader, runPure_bind] at hrun
  obtain ⟨⟨⟨r₀, st₁⟩, ps₁⟩, hbody, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [mkLambda_run (l := ⟨pureFVar N, x, A, none⟩) rfl rfl] at hrun
  cases hrun
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  unfold SrcAt srcOK Src.step at hs
  obtain ⟨er', her', hs⟩ := bind_ok hs
  simp only [Bool.false_and, ren] at hs
  have R := ih k (Nat.lt_succ_self _) Sc hSc _ (ConstsIn_inst_fvar hc.2) (w := w.push N x A none) (N := N + 1)
    (hw.push x he.1 (by nofun)) (Wit.fvarsIn_open he.2) hst
    (by exact ⟨hp.cfg, hp.fix, by simp only [Wit.push, hp.locals]; rfl, hp.mem⟩) hbody f as
    (by unfold SrcAt; rw [Wit.ren_open hw he.2]; exact hs) hin
  refine ⟨⟨R.inv, R.ext, by have := R.next; omega⟩, ⟨R.out.abs.1, R.out.abs.2⟩, R.reg, fun h0 lenv hl => ?_, ?_⟩
  · rw [closeAt_lambda]
    exact AccAt.body hw he.2 R.acc h0 hl
  · unfold ModAt
    rw [closeAt_lambda, srcM_false]
    show LBTerm.lambda .anon (an (closeAt 1 w.scope (_root_.abstract (fv N) r₀))) = _
    rw [ModAt.body hw he.2 R.mod]; rfl

theorem tagOf_slots {w : Wit} (e : Expr) : tagOf w.slots e = .no := by
  cases e with
  | fvar x =>
    simp only [tagOf]
    split
    · rename_i y g h
      have := List.mem_of_find?_eq_some h
      obtain ⟨z, -, hz⟩ := List.mem_map.1 this
      cases z <;> cases hz
      rfl
    · rfl
  | _ => rfl

/-- A local that the scope does not have. -/
theorem Wit.OK.under {w : Wit} {N : Nat} (h : w.OK N) (l : Local) (hl : l.fvarId = fv N) :
    ({ w with L := l :: w.L } : Wit).OK (N + 1) := by
  have hf : ∀ y, w.In y → Pure.findLocal (l :: w.L) y = Pure.findLocal w.L y := fun y hy =>
    findLocal_cons_ne (by rw [hl]; exact (h.fresh hy).symm)
  exact ⟨fun y hy m hm => h.supp y hy m (by rw [← hf y hy]; exact hm), fun y hy => by rw [hf y hy]; exact h.loc y hy,
    (h.mono (Nat.le_succ N)).run, h.walk, h.inj, (h.mono (Nat.le_succ N)).selfRun, h.selfNew, h.names, h.vars⟩

theorem visit_let {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {x : Name} {A v b : Expr} {nd : Bool} (hc : ConstsIn Sc.all (.letE x A v b nd)) :
    NodeOK decls S view cfg Sc (visitLet (m := PureM) g (.letE x A v b nd)) false (.letE x A v b nd) := by
  intro w N st st' tc ps' t hw he hst hp hrun f as hs hin
  cases g with
  | zero => rw [visitLet] at hrun; cases hrun
  | succ k =>
  rw [visitLet] at hrun
  simp only [letMonocular, withLocalDef] at hrun
  rw [runPure_bind, fresh_run, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_withReader, runPure_bind] at hrun
  obtain ⟨⟨⟨tv, st₁⟩, ps₁⟩, hval, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨tb, st₂⟩, ps₂⟩, hbody, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hrun
  rw [mkLetIn_run (l := ⟨pureFVar N, x, A, some v⟩) rfl rfl] at hrun
  cases hrun
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  unfold SrcAt srcOK Src.step at hs
  obtain ⟨er', her', hs⟩ := bind_ok hs
  simp only [Bool.false_and, ren] at hs
  obtain ⟨as₁, hs1, hs⟩ := bind_ok hs
  obtain ⟨as₂, hs2, hs⟩ := bind_ok hs
  cases hs
  obtain ⟨hA, hv, hb⟩ := he
  have R1 := ih k (Nat.lt_succ_self _) Sc hSc v hc.2.1 (w := { w with L := ⟨fv N, x, A, some v⟩ :: w.L }) (N := N + 1)
    (hw.under _ rfl) hv hst (by exact ⟨hp.cfg, hp.fix, by simp only [hp.locals]; rfl, hp.mem⟩) hval f as₁ hs1 hin.left
  have R2 := ih k (Nat.lt_succ_self _) Sc hSc _ (ConstsIn_inst_fvar hc.2.2) (w := w.push N x A (some v)) (N := ps₁.next)
    ((hw.push x hA (by rintro _ ⟨⟩; exact hv)).mono R1.next) (Wit.fvarsIn_open hb) R1.inv
    (by exact ⟨hp.cfg, hp.fix, by simp only [Wit.push, hp.locals]; rfl, hp.mem⟩) hbody f as₂
    (by unfold SrcAt; rw [Wit.ren_open hw hb]; exact hs2) hin.right
  refine ⟨⟨R2.inv, R1.ext.trans R2.ext, by have := R1.next; have := R2.next; omega⟩, ⟨?_, fun y hy => ?_⟩,
    (R1.reg.mono R2.ext).append R2.reg, fun h0 lenv hl => ?_, ?_⟩
  · simp only [closedn, Bool.and_eq_true]
    exact ⟨R1.out.closed, R2.out.abs.1⟩
  · simp only [hasFVar, Bool.or_eq_true] at hy
    exact hy.elim (R1.out.fvs y) (R2.out.abs.2 y)
  · rw [closeAt_letIn]
    show (walk _ f _ _ _ _ _ && walk _ f _ (some (fv w.k, ⟨tagOf w.slots (ren w.π v), none⟩) :: _) _ _ _) = true
    rw [tagOf_slots, Bool.and_eq_true]
    exact ⟨R1.acc h0 lenv (R2.ext.later.trans hl), AccAt.body hw hb R2.acc h0 hl⟩
  · unfold ModAt
    rw [closeAt_letIn, srcM_false]
    show LBTerm.letIn .anon (an (closeAt 0 w.scope tv)) (an (closeAt 1 w.scope (_root_.abstract (fv N) tb))) = _
    rw [ModAt.body hw hb R2.mod, show an (closeAt 0 w.scope tv) = _ from R1.mod]; rfl

/-! ## Constructors, literals and projections -/

theorem reg_natAt {st : ErasureState} {T : Name} {iv : InductiveVal} (hT : findConst decls T = some (.inductInfo iv))
    (h : (st.inductives[T]?).isSome = true) {mem : List Name} : Reg mem st (Src.natAt iv) := by
  have hnm : iv.name = T := (findDecl_eq_some hT).2
  intro a ha
  rw [List.mem_singleton.1 ha]
  exact .inl (by rw [hnm]; exact h)

/-- **A run on a constructor**: it registers the type and visits the arguments. -/
theorem ctor_run (hS : Setting decls S view cfg) {j : Nat} {c : Name} {cv : ConstructorVal} {args : List Expr}
    (hc : findConst decls c = some (.ctorInfo cv)) (hlen : cv.numParams + cv.numFields ≤ args.length)
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {t : LBTerm} (hcfg : tc.config = cfg) (hst : StOK decls S view cfg st)
    (hrun : (visitConstructor (m := PureM) (j + 1) c args.toArray).runPure st tc ⟨decls, view⟩ ps = .ok ((t, st'), ps')) :
    ∃ iv st₁, findConst decls cv.induct = some (.inductInfo iv) ∧ StOK decls S view cfg st₁ ∧ Ext Sc st st₁ ∧
      (st₁.inductives[cv.induct]?).isSome = true ∧ Declared decls S st₁.gdecls iv ∧
      (visitAppArgs (m := PureM) j (.construct (WCtx.iid iv) cv.cidx .nil) args.toArray).runPure st₁ tc ⟨decls, view⟩ ps =
        .ok ((t, st'), ps') := by
  rw [visitConstructor, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  rw [show findConst decls c = _ from hc] at hfc
  cases hfc
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfi, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  cases ci with
  | inductInfo iv =>
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨k1, k2, h1, k3, k4, k5, k6⟩ := register_ok hS (Sc := Sc) hfi hcfg hst hreg
    subst ps₁
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
    subst st₂ ps₂
    dsimp only at hrun
    rw [runPure_bind, isExtern_runPure, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_read_bind] at hrun
    have hne : (view.isExtern c && tc.config.1 == .preferAxiom) = false := by
      rw [hcfg, show cfg.1 = _ from hS.ext]; cases view.isExtern c <;> rfl
    rw [hne, ite_eq_right Bool.false_ne_true, runPure_read_bind, hcfg, hS.nat] at hrun
    have hmask' : mask = Array.replicate cv.numFields .keep := by
      have := k4.2 cv.cidx _ cv (hS.ctorOf hc hfi) hc
      rw [hmk] at this
      cases this; rfl
    rw [hmask'] at hrun
    dsimp only at hrun
    rw [extracts_keep args cv.numParams cv.numFields hlen, k3] at hrun
    exact ⟨iv, st₁, hfi, k1, k2, by rw [k5]; rfl, k6, hrun⟩
  | _ => dsimp only at hrun; cases hrun

theorem erasable_lit (f : Nat) (ls : List Local) (n m : Nat) :
    Pure.isErasable ⟨decls⟩ f ls (.lit (.natVal n)) = Pure.isErasable ⟨decls⟩ f ls (.lit (.natVal m)) := by
  cases f <;> rfl

theorem lit_run (hS : Setting decls S view cfg) {iv : InductiveVal} (hiv : findConst decls ``Nat = some (.inductInfo iv)) :
    ∀ (n : Nat) {g : Nat} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {t : LBTerm}, tc.config = cfg →
      Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.lit (.natVal n)) = .ok false → StOK decls S view cfg st →
      (visitLiteral (m := PureM) g (.natVal n)).runPure st tc ⟨decls, view⟩ ps = .ok ((t, st'), ps') →
      StOK decls S view cfg st' ∧ Ext Sc st st' ∧ ps' = ps ∧ isNum (WCtx.iid iv) n t = true ∧ closedn 0 t = true ∧
        (∀ x, hasFVar x t = false) ∧ (st'.inductives[``Nat]?).isSome = true ∧ Declared decls S st'.gdecls iv := by
  intro n
  induction n with
  | zero =>
    intro g st st' tc ps ps' t hcfg her hst hrun
    cases g with
    | zero => rw [visitLiteral] at hrun; cases hrun
    | succ g =>
    rw [visitLiteral, runPure_read_bind, hcfg, hS.nat] at hrun
    dsimp only at hrun
    rw [ite_eq_right (by decide), ite_eq_left rfl] at hrun
    cases g with
    | zero => rw [visitConstructor] at hrun; cases hrun
    | succ j =>
    obtain ⟨cv, hcv⟩ := visitConstructor_ctor hrun
    obtain ⟨hind, hcidx, hnp0, hnf0⟩ := hS.natCtors.1 cv hcv
    obtain ⟨iv', st₁, h1, h2, h3, h4, h5, hrun⟩ := ctor_run (args := []) hS (Sc := Sc) hcv (by simp; omega) hcfg hst hrun
    rw [hind] at h1 h4
    rw [hiv] at h1; cases h1
    cases j with
    | zero => rw [visitAppArgs] at hrun; cases hrun
    | succ i =>
    rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
    cases hrun
    rw [hcidx]
    exact ⟨h2, h3, rfl, by simp [isNum, iidB], rfl, fun _ => rfl, h4, h5⟩
  | succ n ihn =>
    intro g st st' tc ps ps' t hcfg her hst hrun
    cases g with
    | zero => rw [visitLiteral] at hrun; cases hrun
    | succ g =>
    rw [visitLiteral, runPure_read_bind, hcfg, hS.nat] at hrun
    dsimp only at hrun
    by_cases hb : n + 1 > peanoMaxLiteral
    · rw [ite_eq_left hb, runPure_read_bind] at hrun; cases hrun
    rw [ite_eq_right hb, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel] at hrun
    cases g with
    | zero => rw [visitConstructor] at hrun; cases hrun
    | succ j =>
    obtain ⟨cv, hcv⟩ := visitConstructor_ctor hrun
    obtain ⟨hind, hcidx, hnp0, hnf0⟩ := hS.natCtors.2 cv hcv
    obtain ⟨iv', st₁, h1, h2, h3, h4, h5, hrun⟩ := ctor_run (args := [.lit (.natVal n)]) hS (Sc := Sc) hcv
      (by simp; omega) hcfg hst hrun
    rw [hind] at h1 h4
    rw [hiv] at h1; cases h1
    cases j with
    | zero => rw [visitAppArgs] at hrun; cases hrun
    | succ i =>
    rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray, List.foldlM_cons, runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₂⟩, ps₂⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₃⟩, ps₃⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    cases hrun
    cases i with
    | zero => rw [visitExpr] at ha; cases ha
    | succ i =>
    rw [visitExpr] at ha
    rw [erasable_lit _ _ _ n] at her
    rcases oracle_run ha with ⟨hor, -⟩ | ⟨-, ha⟩
    · rw [her] at hor; cases hor
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := ihn hcfg her h2 ha
    rw [hcidx]
    exact ⟨g1, h3.trans g2, g3, by simp [isNum, iidB, g4], by simp [closedn, g5, closednL], fun x => by simp [hasFVar, g6 x, hasFVarL],
      g7, g8⟩

theorem visit_lit (hS : Setting decls S view cfg) {g : Nat} {l : Literal} :
    NodeOK decls S view cfg Sc (visitLiteral (m := PureM) g l) false (.lit l) := by
  intro w N st st' tc ps' t hw he hst hp hrun f as hs hin
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  unfold SrcAt srcOK Src.step at hs
  obtain ⟨er', her', hs⟩ := bind_ok hs
  simp only [Bool.false_and, ren] at hs
  cases l with
  | strVal s => cases hs
  | natVal n =>
  obtain ⟨iv, hiv⟩ := hS.natInd
  dsimp only at hs
  rw [show findConst (sAt decls w.lps w.p).decls ``Nat = _ from hiv] at hs
  dsimp only at hs
  obtain ⟨u, hu, hs⟩ := bind_ok hs
  obtain ⟨u', hu', hs⟩ := bind_ok hs
  cases hs
  have her : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.lit (.natVal n)) = .ok false := by
    have h1 := erased_ok her'
    have h2 : er' = false := by simpa using need_ok hu
    rw [hp.locals, ← erasable_ren hS hw he, ← h2]
    exact h1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := lit_run hS (Sc := Sc) hiv n hp.cfg her hst hrun
  subst g3
  refine ⟨⟨g1, g2, Nat.le_refl _⟩, ⟨g5, fun x hx => by rw [g6 x] at hx; cases hx⟩, reg_natAt hiv g7, fun _ lenv hl => ?_, ?_⟩
  swap
  · unfold ModAt
    rw [closeAt_closed _ _ g6, srcM_false, isNum_num g4]
    show _ = (match findConst decls ``Nat with | some (.inductInfo iv) => Mod.num (WCtx.iid iv) n | _ => .box)
    rw [hiv]
  rw [closeAt_closed _ _ g6]
  show walkStep _ _ _ _ _ (.lit (.natVal n)) t = true
  have hd : (wAt decls S lenv w.lps w.p).declB iv true = true := g8 lenv hl true hu'
  have key : (match findConst (wAt decls S lenv w.lps w.p).decls ``Nat with
      | some (.inductInfo iv) => (wAt decls S lenv w.lps w.p).declB iv true && isNum (WCtx.iid iv) n t
      | _ => false) = true := by
    rw [show findConst (wAt decls S lenv w.lps w.p).decls ``Nat = _ from hiv]
    dsimp only
    rw [hd, g4]; rfl
  cases t with
  | box => cases n <;> cases g4
  | _ => exact key

theorem visit_proj (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {s : Name} {i : Nat} {e : Expr} (hc : ConstsIn Sc.all e) :
    NodeOK decls S view cfg Sc (visitProj (m := PureM) g s i e) false (.proj s i e) := by
  intro w N st st' tc ps' t hw he hst hp hrun f as hs hin
  cases g with
  | zero => rw [visitProj] at hrun; cases hrun
  | succ k =>
  rw [visitProj, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hci, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hci
  subst st₁ ps₁
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  unfold SrcAt srcOK Src.step at hs
  obtain ⟨er', her', hs⟩ := bind_ok hs
  simp only [Bool.false_and, ren] at hs
  cases ci with
  | inductInfo iv =>
    have hfd : findConst decls s = some (.inductInfo iv) := hfc
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨k1, k2, h1, k3, k4, k5, k6⟩ := register_ok hS (Sc := Sc) hfd hp.cfg hst hreg
    subst ps₁
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
    subst st₂ ps₂
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rb, st₃⟩, ps₃⟩, hb, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hrun
    rw [show findConst (sAt decls w.lps w.p).decls s = _ from hfd] at hs
    dsimp only at hs
    obtain ⟨u1, hu1, hs⟩ := bind_ok hs
    obtain ⟨u2, hu2, hs⟩ := bind_ok hs
    obtain ⟨u3, hu3, hs⟩ := bind_ok hs
    obtain ⟨u4, hu4, hs⟩ := bind_ok hs
    obtain ⟨as₁, hs1, hs⟩ := bind_ok hs
    cases hs
    have R := ih k (Nat.lt_succ_self _) Sc hSc e hc hw he k1 hp hb f as₁ hs1 hin.right
    -- the field is one of the constructor
    have hcount : Array.count ConstructorArgRelevance.keep (mask.extract 0 i) = i := by
      have h := need_ok hu1
      split at h
      · rename_i cv hcv
        obtain ⟨cn, hcn, hcv⟩ := Option.bind_eq_some_iff.1 hcv
        have := k4.2 0 cn cv (by rw [← List.head?_eq_getElem?]; exact hcn) hcv
        rw [hmk] at this
        cases this
        exact count_keep_extract (Nat.le_of_lt (of_decide_eq_true h))
      · cases h
    refine ⟨⟨R.inv, k2.trans R.ext, R.next⟩, ⟨R.out.closed, R.out.fvs⟩,
      (Reg.mono (reg_natAt hfd (by rw [k5]; rfl)) R.ext).append R.reg, fun h0 lenv hl => ?_, ?_⟩
    swap
    · unfold ModAt
      rw [closeAt_proj, hcount, k3, srcM_false]
      show LBTerm.proj _ (an _) = (match findConst decls s with
        | some (.inductInfo iv) => .proj ⟨WCtx.iid iv, iv.numParams, i⟩ (srcM decls w.mem f true w.zsM w.L' w.k (ren w.π e))
        | _ => .box)
      rw [hfd, show an (closeAt 0 w.scope rb) = _ from R.mod]
    rw [closeAt_proj, hcount, k3]
    have hd : (wAt decls S lenv w.lps w.p).declB iv false = true := k6 lenv (R.ext.later.trans hl) false hu2
    have hd1 : (wAt decls S lenv w.lps w.p).isData w.L' (.proj s i (ren w.π e)) = true := need_ok hu3
    have hd2 : (wAt decls S lenv w.lps w.p).isData w.L' (ren w.π e) = true := need_ok hu4
    have hacc := R.acc h0 lenv hl
    show walkStep _ _ _ _ _ (.proj s i (ren w.π e)) (.proj ⟨WCtx.iid iv, iv.numParams, i⟩ (closeAt 0 w.zs rb)) = true
    unfold walkStep
    dsimp only at hacc ⊢
    split
    · rename_i pi te iv' h1 h2
      cases h1
      rw [show findConst _ s = _ from hfd] at h2
      cases h2
      rw [hd, hd1, hd2, hacc]
      simp [iidB]
    · rename_i h
      exact absurd hfd (h _ _ _ rfl)
  | _ => dsimp only at hrun; cases hrun

end NaturalModel.E4.Gen
