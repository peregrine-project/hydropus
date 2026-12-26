import LcnfProof.PassBN.WShape
import LcnfProof.PassBN.WLit

/-!
# `chk` of pass B's bodies, from the code invariants and the callee signatures

The emitter's fragment check `chk R Pg none (jpCtx b) .obj (declCtx d tys b) b` of a body `b` is assembled by
induction over `chkB` (`chk_asm`) from:

* the typed reads (`WTyped.lean`): every variable read at a type has that type in `declCtx`;
* the binders: every binder has in `declCtx` the type of its binding (`WFresh.lean`);
* the join points: `jpCtx` gives each join point its parameter types (one `obj`, `WShape.lean`);
* the code shapes (`WShape.lean`), the `cases` type names and tags (`WCases.lean`), the
  constructor bounds (`WCtorI.lean`) and the literal bounds (`WLit.lean`);
* the callee signatures `sigOK Pg b`: every call `fap f` has a signature of `obj` parameters and
  of the binder's result type, every partial application `pap f` an object signature with more
  parameters than arguments.

`B_chk_decls_of_sig`: `B_chk_decls_statement` follows from the callee signatures of pass B's
output (`B_sig_statement`), which are proved in `WCallee.lean` (`B_sig`).

Counterpart: CertiRocq's well-typedness of the generated Clight (none per pass); the shape of
MetaRocq's `EWellformed` checks.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB.Asm

open LcnfProof.PassB.N.WfB.Typed (readsT readsT_let readsT_jp readsT_cases scrTy)

/-! ## The alternatives -/

theorem sh_alt {sv : Name} : ∀ {l : List (Alt .impure)}, Sh.altlF sv l = true → ∀ a ∈ l,
    Sh.tyOK sv a.getCode = true
  | [], _, a, h => by cases h
  | b :: l, h, a, ha => by
    simp only [Sh.altlF, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · cases a <;> simp_all [Sh.altF, Alt.getCode]
    · exact sh_alt h.2 a ha

theorem cs_alt {sv : Name} : ∀ {l : List (Alt .impure)}, Cs.altlF sv l = true → ∀ a ∈ l,
    Cs.fapOK sv a.getCode = true
  | [], _, a, h => by cases h
  | b :: l, h, a, ha => by
    simp only [Cs.altlF, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · cases a <;> simp_all [Cs.altF, Alt.getCode]
    · exact cs_alt h.2 a ha

theorem ct_alt {sv : Name} : ∀ {l : List (Alt .impure)}, Ct.altlF sv l = true → ∀ a ∈ l,
    Ct.fapOK sv a.getCode = true
  | [], _, a, h => by cases h
  | b :: l, h, a, ha => by
    simp only [Ct.altlF, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · cases a <;> simp_all [Ct.altF, Alt.getCode]
    · exact ct_alt h.2 a ha

theorem lit_alt {sv : Name} : ∀ {l : List (Alt .impure)}, Lit.altlF sv l = true → ∀ a ∈ l,
    Lit.fapOK sv a.getCode = true
  | [], _, a, h => by cases h
  | b :: l, h, a, ha => by
    simp only [Lit.altlF, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · cases a <;> simp_all [Lit.altF, Alt.getCode]
    · exact lit_alt h.2 a ha

/-! ## The callee signatures -/

/-- The signature of the callee of a `let`: a call `fap f args` at a signature of `obj` parameters
and of the binder's type, a partial application `pap f args` at an object signature with more
parameters than arguments. -/
def sigL (Pg : PureVeir.Impure.IProg) (d : LetDecl .impure) : Prop :=
  match d.value with
  | .fap f args _ => ∃ dd rt, fsigB Pg f = some (dd, args.toList.map (fun _ => RTy.obj), rt) ∧
      rtyOf d.type = .ok rt
  | .pap f args _ => ∃ dd, objSigB Pg f = some dd ∧ args.size < dd.params.size
  | _ => True

/-- The signatures of the callees of the code. -/
def sigOK (Pg : PureVeir.Impure.IProg) : Code .impure → Prop
  | .let d k => sigL Pg d ∧ sigOK Pg k
  | .jp d k => sigOK Pg d.value ∧ sigOK Pg k
  | .cases cs => ∀ j : Fin cs.alts.size, sigOK Pg cs.alts[j].getCode
  | _ => True
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (apply sizeOf_alt_lt)

/-! ## The assembly -/

/-- The facts about a piece of code that `chk` uses. -/
structure Facts (Pg : PureVeir.Impure.IProg) (Δ : FVarId → Option (List RTy)) (G : PureVeir.Proof.Ctx)
    (sv : Name) (c : Code .impure) : Prop where
  reads : ∀ y ∈ readsT c, G y.1 = some y.2
  binds : ∀ p ∈ ctxList c, G p.1 = some p.2
  jps : ∀ p ∈ jpList c, Δ p.1 = some p.2
  sh : Sh.tyOK sv c = true
  cs : Cs.fapOK sv c = true
  ct : Ct.fapOK sv c = true
  lit : Lit.fapOK sv c = true
  sig : sigOK Pg c

section
variable {Pg : PureVeir.Impure.IProg} {Δ : FVarId → Option (List RTy)} {G : PureVeir.Proof.Ctx}
  {sv : Name}

theorem Facts.let_k {d : LetDecl .impure} {k : Code .impure} (h : Facts Pg Δ G sv (.let d k)) :
    Facts Pg Δ G sv k := by
  obtain ⟨hr, hb, hj, hsh, hcs, hct, hlit, hsig⟩ := h
  refine ⟨fun y hy => hr y ?_, fun p hp => hb p ?_, fun p hp => hj p ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readsT_let]; exact List.mem_append_right _ hy
  · rw [ctxList]; exact List.mem_append_right _ hp
  · rw [jpList]; exact hp
  · rw [Sh.tyOK_let] at hsh; simp only [Bool.and_eq_true] at hsh; exact hsh.2
  · rw [Cs.fapOK_let] at hcs; simp only [Bool.and_eq_true] at hcs; exact hcs.2
  · rw [Ct.fapOK_let] at hct; simp only [Bool.and_eq_true] at hct; exact hct.2
  · rw [Lit.fapOK_let] at hlit; simp only [Bool.and_eq_true] at hlit; exact hlit.2
  · rw [sigOK] at hsig; exact hsig.2

theorem Facts.jp_parts {x : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Lean.Expr}
    {v k : Code .impure} (h : Facts Pg Δ G sv (.jp (.mk x n ps t v) k)) :
    Facts Pg Δ G sv v ∧ Facts Pg Δ G sv k := by
  obtain ⟨hr, hb, hj, hsh, hcs, hct, hlit, hsig⟩ := h
  rw [Sh.tyOK_jp] at hsh
  rw [Cs.fapOK_jp] at hcs
  rw [Ct.fapOK_jp] at hct
  rw [Lit.fapOK_jp] at hlit
  rw [sigOK] at hsig
  simp only [Bool.and_eq_true] at hsh hcs hct hlit
  rw [readsT_jp] at hr
  rw [ctxList] at hb
  rw [jpList] at hj
  refine ⟨⟨fun y hy => hr y (List.mem_append_left _ hy),
    fun p hp => hb p (List.mem_append_left _ (List.mem_append_right _ hp)),
    fun p hp => hj p (List.mem_append_left _ (List.mem_append_right _ hp)),
    hsh.1.2, hcs.1, hct.1, hlit.1, hsig.1⟩,
    ⟨fun y hy => hr y (List.mem_append_right _ hy),
    fun p hp => hb p (List.mem_append_right _ hp),
    fun p hp => hj p (List.mem_append_right _ hp),
    hsh.2, hcs.2, hct.2, hlit.2, hsig.2⟩⟩

theorem Facts.alt {tn : Name} {rt : Lean.Expr} {x : FVarId} {l : List (Alt .impure)}
    (h : Facts Pg Δ G sv (.cases ⟨tn, rt, x, l.toArray⟩)) : ∀ a ∈ l, Facts Pg Δ G sv a.getCode := by
  obtain ⟨hr, hb, hj, hsh, hcs, hct, hlit, hsig⟩ := h
  intro a ha
  rw [Sh.tyOK_cases] at hsh
  rw [Cs.fapOK_cases] at hcs
  rw [Ct.fapOK_cases] at hct
  rw [Lit.fapOK_cases] at hlit
  simp only [Bool.and_eq_true] at hcs
  rw [Typed.readsT_cases] at hr
  rw [Typed.ctxList_cases] at hb
  rw [jpList] at hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  refine ⟨fun y hy => hr y (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, ha, hy⟩)),
    fun p hp => hb p (List.mem_flatMap.mpr ⟨_, ha, hp⟩), fun p hp => hj p ?_,
    sh_alt hsh _ ha, cs_alt hcs.2 _ ha, ct_alt hct _ ha, lit_alt hlit _ ha, ?_⟩
  · refine List.mem_flatMap.mpr ⟨⟨i, by show i < l.toArray.size; simpa using hi⟩,
      List.mem_finRange _, ?_⟩
    exact hp
  · rw [sigOK] at hsig
    exact hsig ⟨i, by show i < l.toArray.size; simpa using hi⟩

theorem tagsB_of_below {alts : Array (Alt .impure)} (h : tagsBelow alts 250 = true) :
    tagsB alts 8 = true := by
  simp only [tagsBelow, tagsB, List.all_eq_true] at h ⊢
  intro a ha
  have := h a ha
  split at this
  · simp only [decide_eq_true_eq] at this ⊢
    omega
  · rfl

theorem argTyB_obj {a : Arg .impure} (h : ∀ x, a = .fvar x → G x = some .obj) :
    argTyB G a .obj = true := by
  cases a with
  | fvar x => simp only [argTyB, decide_eq_true_eq]; exact h x rfl
  | _ => rfl

theorem argObjB_of {a : Arg .impure} (h : ∀ x, a = .fvar x → G x = some .obj) :
    argObjB G a = true := by
  cases a with
  | fvar x => simp only [argObjB, decide_eq_true_eq]; exact h x rfl
  | _ => rfl

theorem mem_readsL_fvar {v : LetValue .impure} {args : Array (Arg .impure)} {x : FVarId}
    (hv : readsL v = args.toList.filterMap fun a => match a with | .fvar x => some x | _ => none)
    (ha : Arg.fvar x ∈ args.toList) : x ∈ readsL v := by
  rw [hv]
  exact List.mem_filterMap.mpr ⟨_, ha, rfl⟩


theorem objR_ok {e : Lean.Expr} (h : Sh.objR e = true) : rtyOf e = .ok .obj := by
  unfold Sh.objR at h
  split at h
  · assumption
  · cases h

theorem read_let {d : LetDecl .impure} {k : Code .impure}
    (hr : ∀ y ∈ readsT (.let d k), G y.1 = some y.2) {x : FVarId} (hx : x ∈ readsL d.value) :
    G x = some .obj :=
  hr (x, .obj) (by rw [readsT_let]; exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))

theorem bind_let {d : LetDecl .impure} {k : Code .impure}
    (hb : ∀ p ∈ ctxList (.let d k), G p.1 = some p.2) {t : RTy} (ht : rtyOf d.type = .ok t) :
    G d.fvarId = some t :=
  hb (d.fvarId, t) (by rw [ctxList]; simp [ht])

theorem objBinderB_of {d : LetDecl .impure} (ht : rtyOf d.type = .ok .obj)
    (hx : G d.fvarId = some .obj) : objBinderB G d = true := by
  simp only [objBinderB, rtyIs, ht, hx, decide_true, Bool.and_self]

theorem mem_readsL_args {args : Array (Arg .impure)} {x : FVarId} (ha : Arg.fvar x ∈ args.toList) :
    x ∈ args.toList.filterMap (fun a => match a with | .fvar x => some x | _ => none) :=
  List.mem_filterMap.mpr ⟨_, ha, rfl⟩

theorem argsObj_of {args : Array (Arg .impure)}
    (h : ∀ x, Arg.fvar x ∈ args.toList → G x = some .obj) : args.toList.all (argObjB G) = true := by
  rw [List.all_eq_true]
  intro a ha
  exact argObjB_of fun x e => h x (e ▸ ha)

theorem argsTyB_objs {args : Array (Arg .impure)}
    (h : ∀ x, Arg.fvar x ∈ args.toList → G x = some .obj) :
    argsTyB G args (args.toList.map fun _ => RTy.obj) = true := by
  simp only [argsTyB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    Array.length_toList]
  refine ⟨trivial, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := List.of_mem_zip hp
  obtain ⟨a, -, e⟩ := List.mem_map.mp h2
  rw [← e]
  exact argTyB_obj fun x ex => h x (ex ▸ h1)

theorem chainB_id {R : RtCtx} {x : FVarId} {i : CtorInfo} {keys : List Nat} {k : Code .impure}
    (h : Sh.tyOK sv k = true) : chainB R G x i keys k = some k := by
  cases k with
  | sset => simp [Sh.tyOK] at h
  | uset => simp [Sh.tyOK] at h
  | _ => rw [chainB] <;> simp

theorem jp1 {ps : Array (Param .impure)} (hl : (ps.toList.length == 1) = true)
    (ho : ps.toList.all (fun p => Sh.objR p.type) = true) :
    ∃ p, ps.toList = [p] ∧ rtyOf p.type = .ok .obj := by
  match h : ps.toList, hl with
  | [p], _ =>
    rw [h] at ho
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ho
    exact ⟨p, rfl, objR_ok ho⟩

/-- **The assembly of `chk`.** -/
theorem chk_asm {R : RtCtx} (hΔ : ∀ j ps, Δ j = some ps → ∀ t ∈ ps, t = .obj) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → Facts Pg Δ G sv c →
      chkB false R Pg none Δ .obj G c = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, c, hN, hF => by
    cases c with
    | «let» d k =>
      have hk := hF.let_k
      have ihk := chk_asm (R := R) hΔ N k (by simp only [Code.let.sizeOf_spec] at hN; omega) hk
      obtain ⟨x, bn, ty, v⟩ := d
      obtain ⟨hr, hb, hj, hsh, hcs, hct, hlit, hsig⟩ := hF
      rw [Sh.tyOK_let] at hsh
      rw [Ct.fapOK_let] at hct
      rw [Lit.fapOK_let] at hlit
      rw [sigOK] at hsig
      simp only [Bool.and_eq_true] at hsh hct hlit
      unfold chkB
      cases v with
      | fap f args _ =>
        unfold sigL at hsig
        obtain ⟨dd, rt, hsf, hrt⟩ := hsig.1
        dsimp only
        simp only [fapB, hsf, Bool.and_eq_true]
        refine ⟨⟨⟨argsTyB_objs fun y hy => read_let hr (mem_readsL_args hy), ?_⟩,
          by simpa using bind_let hb hrt⟩, ihk⟩
        simp only [rtyIs, hrt, decide_true]
      | ctor i args _ =>
        have hty := objR_ok (by simpa [Sh.letT] using hsh.1.1)
        have hx := bind_let hb hty
        have hargs := argsObj_of fun y hy => read_let hr (mem_readsL_args hy)
        have hob := objBinderB_of hty hx
        simp only [Sh.letF, Bool.and_eq_true, beq_iff_eq] at hsh
        simp only [Ct.letF, Bool.and_eq_true, decide_eq_true_eq] at hct
        dsimp only
        split
        · simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨by omega, hob⟩, hargs⟩, ihk⟩
        · simp only [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · simp only [initB, Bool.and_eq_true, decide_eq_true_eq, ctorBytes, hsh.1.2.1, hsh.1.2.2]
            exact ⟨⟨⟨⟨by omega, hct.1.2⟩, by omega⟩, hob⟩, hargs⟩
          · split
            · rename_i k' hch
              rw [chainB_id hsh.2] at hch
              cases hch
              exact ihk
            · rename_i hch
              rw [chainB_id hsh.2] at hch
              cases hch
      | lit l =>
        have hty := objR_ok (by simpa [Sh.letT] using hsh.1.1)
        have hx := bind_let hb hty
        cases l with
        | nat n =>
          simp only [Lit.letF, decide_eq_true_eq] at hlit
          dsimp only
          simp only [litUInt, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hlit.1, objBinderB_of hty hx⟩, ihk⟩
        | _ => simp [Sh.letF] at hsh
      | oproj n y _ =>
        have hty := objR_ok (by simpa [Sh.letT] using hsh.1.1)
        dsimp only
        simp only [Bool.and_eq_true]
        exact ⟨objBinderB_of hty (bind_let hb hty), ihk⟩
      | fvar g args =>
        have hty := objR_ok (by simpa [Sh.letT] using hsh.1.1)
        dsimp only
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hg : g ∈ readsL (LetValue.fvar g args : LetValue .impure) := by simp [readsL]
        have hys : ∀ y, Arg.fvar y ∈ args.toList →
            y ∈ readsL (LetValue.fvar g args : LetValue .impure) := fun y hy => by
          simp only [readsL]
          exact List.mem_cons_of_mem g (mem_readsL_args hy)
        refine ⟨⟨⟨objBinderB_of hty (bind_let hb hty), read_let hr hg⟩,
          argsObj_of fun y hy => read_let hr (hys y hy)⟩, ihk⟩
      | pap f args _ =>
        have hty := objR_ok (by simpa [Sh.letT] using hsh.1.1)
        unfold sigL at hsig
        obtain ⟨dd, hsf, hlt⟩ := hsig.1
        dsimp only
        simp only [hsf, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hlt, objBinderB_of hty (bind_let hb hty)⟩,
          argsObj_of fun y hy => read_let hr (mem_readsL_args hy)⟩, ihk⟩
      | _ => simp [Sh.letF] at hsh
    | jp d k =>
      obtain ⟨j, n, ps, ty, v⟩ := d
      obtain ⟨hv, hk⟩ := hF.jp_parts
      have ihv := chk_asm (R := R) hΔ N v (by
        simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN; omega) hv
      have ihk := chk_asm (R := R) hΔ N k (by simp only [Code.jp.sizeOf_spec] at hN; omega) hk
      obtain ⟨hr, hb, hj, hsh, -, -, -, -⟩ := hF
      rw [Sh.tyOK_jp] at hsh
      simp only [Bool.and_eq_true] at hsh
      obtain ⟨p, hp, hpt⟩ := jp1 hsh.1.1.1 hsh.1.1.2
      have hm : ps.toList.mapM (fun p => rtyOf p.type) = .ok [.obj] := by
        rw [hp]; simp [hpt]
      unfold chkB
      rw [show (FunDecl.mk j n ps ty v).params = ps from rfl, hm]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_⟩, ihv⟩, ihk⟩
      · exact hj (j, [.obj]) (by rw [jpList]; simp [FunDecl.params, hm, FunDecl.fvarId])
      · have hG : G p.fvarId = some .obj := hb (p.fvarId, .obj) (by
          rw [ctxList]
          simp [FunDecl.params, hp, hpt])
        simp only [paramsB, hp, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
          Bool.and_true, decide_eq_true_eq]
        exact hG
    | cases cs =>
      obtain ⟨tn, rt, x, ⟨l⟩⟩ := cs
      have hFa := Facts.alt (Pg := Pg) (Δ := Δ) (G := G) (sv := sv) (tn := tn) (rt := rt) (x := x)
        (l := l) hF
      have hx : G x = some (scrTy tn) := hF.reads (x, scrTy tn) (by
        rw [show (Code.cases ⟨tn, rt, x, ⟨l⟩⟩ : Code .impure) = .cases ⟨tn, rt, x, l.toArray⟩ from rfl,
          Typed.readsT_cases]
        exact List.mem_cons_self)
      have hcs := hF.cs
      rw [show (Code.cases ⟨tn, rt, x, ⟨l⟩⟩ : Code .impure) = .cases ⟨tn, rt, x, l.toArray⟩ from rfl,
        Cs.fapOK_cases] at hcs
      simp only [Bool.and_eq_true] at hcs
      have hall : ((List.finRange (Cases.mk tn rt x ⟨l⟩).alts.size).all fun j =>
          chkB false R Pg none Δ .obj G (Cases.mk tn rt x ⟨l⟩).alts[j].getCode) = true := by
        rw [List.all_eq_true]
        intro j _
        have hmem : (Cases.mk tn rt x ⟨l⟩).alts[j] ∈ l := by
          show l[j.1]'(j.2) ∈ l
          exact List.getElem_mem _
        exact chk_asm (R := R) hΔ N _ (by
          have := sizeOf_alt_lt ⟨tn, rt, x, ⟨l⟩⟩ j
          simp only [Code.cases.sizeOf_spec] at hN
          omega) (hFa _ hmem)
      unfold chkB
      rw [show (Cases.mk tn rt x ⟨l⟩).discr = x from rfl, hx]
      simp only [Cs.tnB, Bool.or_eq_true, beq_iff_eq] at hcs
      rcases hcs.1.1 with rfl | rfl
      · rw [Typed.scrTy_passB]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨show `passB ∉ scalarTypeNames by decide, hcs.1.2⟩, hall⟩
      · have hs : scrTy ``UInt8 = .u 8 := by decide
        rw [hs]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨show ``UInt8 ∈ scalarTypeNames by decide, tagsB_of_below hcs.1.2⟩, hall⟩
    | jmp j args =>
      unfold chkB
      split
      · rename_i ps hps
        rw [List.all_eq_true]
        intro q hq
        obtain ⟨h1, h2⟩ := List.of_mem_zip hq
        rw [hΔ j ps hps q.2 h2]
        refine argTyB_obj fun y e => hF.reads (y, .obj) ?_
        rw [readsT]
        rw [e] at h1
        exact List.mem_map.mpr ⟨y, List.mem_filterMap.mpr ⟨_, h1, rfl⟩, rfl⟩
      · rfl
    | «return» x =>
      unfold chkB
      simp only [decide_eq_true_eq]
      exact hF.reads (x, .obj) (by rw [readsT]; exact List.mem_singleton_self _)
    | unreach t => unfold chkB; rfl
    | _ => have := hF.sh; simp [Sh.tyOK] at this

end

/-! ## Join points -/

/-- Every join point of the code takes one `obj`. -/
theorem jpList_one {sv : Name} : ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
    Sh.tyOK sv c = true → ∀ e ∈ jpList c, e.2 = [.obj]
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, c, hN, hf => by
    intro e he
    cases c with
    | «let» d k =>
      rw [Sh.tyOK_let] at hf
      simp only [Bool.and_eq_true] at hf
      rw [jpList] at he
      exact jpList_one N k (by simp only [Code.let.sizeOf_spec] at hN; omega) hf.2 e he
    | jp d k =>
      obtain ⟨x, n, ps, t, v⟩ := d
      rw [Sh.tyOK_jp] at hf
      simp only [Bool.and_eq_true] at hf
      obtain ⟨p, hp, hpt⟩ := jp1 hf.1.1.1 hf.1.1.2
      have hm : ps.toList.mapM (fun p => rtyOf p.type) = .ok [.obj] := by rw [hp]; simp [hpt]
      rw [jpList] at he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · rw [show (FunDecl.mk x n ps t v).params = ps from rfl, hm] at he
        simp only [List.mem_singleton] at he
        subst he
        rfl
      · exact jpList_one N v
          (by simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN; omega) hf.1.2 e he
      · exact jpList_one N k (by simp only [Code.jp.sizeOf_spec] at hN; omega) hf.2 e he
    | cases cs =>
      obtain ⟨tn, rt, d, ⟨l⟩⟩ := cs
      rw [Sh.tyOK, Sh.altsF] at hf
      rw [jpList] at he
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp he
      have ha0 : (⟨l⟩ : Array (Alt .impure))[j] ∈ (⟨l⟩ : Array (Alt .impure)) := Array.getElem_mem _
      have ha' : (⟨l⟩ : Array (Alt .impure))[j] ∈ l := by simp
      have h1 := Array.sizeOf_lt_of_mem ha0
      have h2 := PureVeir.Compiler.Alt.sizeOf_getCode_lt (⟨l⟩ : Array (Alt .impure))[j]
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN
      exact jpList_one N _ (by omega) (sh_alt hf _ ha') e hj
    | jmp _ _ => simp [jpList] at he
    | «return» _ => simp [jpList] at he
    | unreach _ => simp [jpList] at he
    | _ => simp [Sh.tyOK] at hf

theorem lookup_const {α β : Type} [BEq α] [LawfulBEq α] {v : β} :
    ∀ {l : List (α × β)}, (∀ e ∈ l, e.2 = v) → ∀ {j : α} {w : β}, (j, w) ∈ l → l.lookup j = some w
  | [], _, _, _, h => by cases h
  | (a, b) :: l, hv, j, w, h => by
    have hb : b = v := hv (a, b) List.mem_cons_self
    have hw : w = v := hv (j, w) h
    by_cases e : j = a
    · subst e
      simp [List.lookup, hb, hw]
    · have : (j == a) = false := by simpa using e
      simp only [List.lookup, this]
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.1 e
      · exact lookup_const (fun e he => hv e (List.mem_cons_of_mem _ he)) h

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {j : α} {w : β}, l.lookup j = some w → (j, w) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: l, j, w, h => by
    by_cases e : j = a
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have : (j == a) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-! ## The reduction -/

/-- **The callee signatures of pass B's output** (proved in `WCallee.lean`): every call and
partial application in the body of a declaration of pass B's output has, in the program `IProg.ofDeclsP (wrapDs ds)`, the
signature that `chk` asks for. -/
def B_sig_statement : Prop :=
  ∀ (p : Pipeline.Spec.LProg) (out : PassBOut), WfLBE3 p → passBOut p.1 p.2 = .ok out →
    ∀ f ps b, mkDecl f ps b ∈ out.decls.toList.map E2E.NatW.wrapDecl →
      sigOK (IProg.ofDeclsP (wrapDs out.decls)) b

/-- **`B_chk_decls_statement` from the callee signatures**: the typing of the variables (freshness,
typed scoping), the join points, the shapes and the bounds are proved for every program. -/
theorem B_chk_decls_of_sig (H : B_sig_statement) : B_chk_decls_statement := by
  intro p out hp ho f ps b hm
  have hmW : mkDecl f ps b ∈ wrapDs out.decls := by
    unfold wrapDs
    exact List.mem_append_left _ hm
  obtain ⟨f1, ps1, b, e1, hsh⟩ := Sh.declH_wrapDs hp.self ho _ hmW
  obtain ⟨rfl, -, rfl⟩ := mkDecl_inj e1
  obtain ⟨-, hcs, hct, hlit⟩ := chk_parts hp ho f ps b hmW
  have hone := jpList_one (sizeOf b + 1) b (Nat.lt_succ_self _) hsh
  have hΔ : ∀ j ts, jpCtx b j = some ts → ∀ t ∈ ts, t = .obj := by
    intro j ts hj t ht
    have := hone _ (lookup_mem hj)
    simp only at this
    subst this
    simpa using ht
  have hF : Facts (IProg.ofDeclsP (wrapDs out.decls)) (jpCtx b)
      (declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b) f b :=
    ⟨Typed.declCtx_readsT_passBOut ho hm,
      fun q hq => (Fresh.declCtx_passBOut ho hm).2 q.1 q.2 hq,
      fun q hq => lookup_const hone hq,
      hsh, hcs, hct, hlit, H p out hp ho f ps b hm⟩
  exact chk_asm hΔ (sizeOf b + 1) b (Nat.lt_succ_self _) hF

/-- **The third corrected `pass_wf` of B from the callee signatures.** -/
theorem B_wf_corrected3_of_sig (H : B_sig_statement) : B_wf_corrected3_statement :=
  B_wf_corrected3_of_chk (B_chk_of_decls (B_chk_decls_of_sig H))

end LcnfProof.PassB.N.WfB.Asm
